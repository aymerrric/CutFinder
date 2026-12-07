"""
The reference outside our MIPs: Google OR-Tools CP-SAT, with its own natural model of each problem
(no Gurobi, no cut), on the public benchmark sets, under the same limits as benchmark_cut.py
(2000 s, 8 threads, same CPU model, relative gap 1e-5). Saved as the "cpsat" row of the same
results (runs/benchmark/<problem>/tl2000/cpsat/), so `benchmark_cut.py --report` compares it with
default Gurobi and with the cuts.
    tsp   one literal per arc and the circuit constraint      jssp  intervals, no-overlap per machine
    cwlp  assignment, capacities, x <= y                      gisp  the same 0-1 model as ours
Run from src/ (needs `pip install ortools`):
    python industry.py --problem_name jssp --shard 1/8        # what fleet.py's night job launches
    python industry.py --problem_name tsp --any_cpu --time_limit 60
"""
import argparse
import json
import os
import time
from typing import Any, Callable, Dict, List, Optional

from ortools.sat.python import cp_model

from benchmark_cut import check_cpu, result_to_json, results_dir, select, slug
from loaders.base import Instance
from problems import PROBLEMS
from solvers.solver import SolveResult, machine_info
from utils import parameters

LABEL: str = "cpsat"
NO_SOLUTION: float = 1e100  # Gurobi's value in a trajectory before the first solution


def tsp(n: int, c: Dict) -> cp_model.CpModel:
    m = cp_model.CpModel()
    x = {arc: m.new_bool_var(f"x{arc}") for arc in c}
    m.add_circuit([(i, j, x[i, j]) for i, j in c])
    m.minimize(sum(c[arc] * x[arc] for arc in c))
    return m


def jssp(n_jobs: int, n_machines: int, times: List, machines: List) -> cp_model.CpModel:
    m = cp_model.CpModel()
    horizon: int = sum(sum(row) for row in times)
    end = m.new_int_var(0, horizon, "Cmax")
    on_machine: Dict[int, List] = {k: [] for k in range(n_machines)}
    for j in range(n_jobs):
        ready: Any = 0
        for k in range(n_machines):
            start = m.new_int_var(0, horizon, f"s{j}_{k}")
            m.add(start >= ready)
            on_machine[machines[j][k]].append(m.new_fixed_size_interval_var(start, times[j][k], f"i{j}_{k}"))
            ready = start + times[j][k]
        m.add(end >= ready)
    for intervals in on_machine.values():
        m.add_no_overlap(intervals)
    m.minimize(end)
    return m


def cwlp(I: List, J: List, d: Dict, u: Dict, f: Dict, c: Dict) -> cp_model.CpModel:
    m = cp_model.CpModel()
    x = {p: m.new_bool_var(f"x{p}") for p in c}
    y = {j: m.new_bool_var(f"y{j}") for j in J}
    for i in I:
        m.add_exactly_one(x[i, j] for j in J)
    for j in J:
        m.add(sum(d[i] * x[i, j] for i in I) <= u[j] * y[j])
        for i in I:
            m.add_implication(x[i, j], y[j])
    m.minimize(sum(f[j] * y[j] for j in J) + sum(c[p] * x[p] for p in c))
    return m


def gisp(nodes: List, permanent: List, removable: List, weight: int, cost: int) -> cp_model.CpModel:
    m = cp_model.CpModel()
    x = {i: m.new_bool_var(f"x{i}") for i in nodes}
    y = {e: m.new_bool_var(f"y{e}") for e in removable}
    for i, j in permanent:
        m.add_at_most_one(x[i], x[j])
    for i, j in removable:
        m.add_bool_or(~x[i], ~x[j], y[i, j])
    m.minimize(cost * sum(y.values()) - weight * sum(x.values()))
    return m


MODELS: Dict[str, Callable[..., cp_model.CpModel]] = {"tsp": tsp, "jssp": jssp, "cwlp": cwlp, "gisp": gisp}


class Trajectory(cp_model.CpSolverSolutionCallback):
    """(seconds, best, bound) at every new solution and every better bound."""

    def __init__(self) -> None:
        super().__init__()
        self.start: float = time.time()
        self.best: float = NO_SOLUTION
        self.bound: float = -NO_SOLUTION
        self.points: List[tuple] = []

    def add(self) -> None:
        self.points.append((time.time() - self.start, self.best, self.bound))

    def on_solution_callback(self) -> None:
        self.best, self.bound = self.objective_value, max(self.bound, self.best_objective_bound)
        self.add()

    def on_bound(self, bound: float) -> None:
        self.bound = max(self.bound, bound)
        self.add()


def solve(problem: str, instance: Instance, time_limit: float, threads: int) -> SolveResult:
    model: cp_model.CpModel = MODELS[problem](**instance["args"])
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_workers = threads
    solver.parameters.random_seed = parameters.BENCHMARK_SEED
    solver.parameters.relative_gap_limit = parameters.BENCHMARK_GAP_TOLERANCE
    watch = Trajectory()
    solver.best_bound_callback = watch.on_bound
    status = solver.solve(model, watch)
    found: bool = status in (cp_model.OPTIMAL, cp_model.FEASIBLE)
    best: Optional[float] = solver.objective_value if found else None
    bound: float = solver.best_objective_bound
    if best is not None:
        watch.best, watch.bound = best, bound
        watch.add()
    host, cpu = machine_info()
    name: str = {cp_model.OPTIMAL: "OPTIMAL", cp_model.FEASIBLE: "TIME_LIMIT", cp_model.UNKNOWN: "TIME_LIMIT"}.get(
        status, solver.status_name(status))
    return SolveResult(
        instance["name"], LABEL, parameters.BENCHMARK_SEED, name, solver.wall_time, None, solver.num_branches,
        int(found), best, bound, None if best is None else abs(best - bound) / max(abs(best), 1e-10),
        threads=threads, machine=host, cpu=cpu, trajectory=watch.points)


def main(argv: Optional[List[str]] = None) -> None:
    parser = argparse.ArgumentParser(description="OR-Tools CP-SAT on the public benchmark sets")
    parser.add_argument("--problem_name", choices=sorted(MODELS), required=True)
    parser.add_argument("--shard", default=None, help="i/n: every n-th instance, from the i-th")
    parser.add_argument("--instances", nargs="*", default=None)
    parser.add_argument("--time_limit", type=float, default=parameters.BENCHMARK_TIME_LIMIT)
    parser.add_argument("--threads", type=int, default=parameters.THREADS)
    parser.add_argument("--data_dir", default=parameters.BENCHMARK_DIR)
    parser.add_argument("--out_dir", default=parameters.BENCHMARK_RUNS_DIR)
    parser.add_argument("--any_cpu", action="store_true")
    args: argparse.Namespace = parser.parse_args(argv)
    check_cpu(machine_info()[1], args.any_cpu)
    folder: str = os.path.join(results_dir(args.out_dir, args.problem_name, args.time_limit), LABEL,
                               slug(machine_info()[1]))
    os.makedirs(folder, exist_ok=True)
    instances: List[Instance] = PROBLEMS[args.problem_name].loader(args.data_dir).load(parameters.BENCHMARK_FILE)
    for instance in select(instances, args.instances, args.shard):
        path: str = os.path.join(folder, f"{instance['name']}.json")
        if os.path.exists(path):
            continue
        result: SolveResult = solve(args.problem_name, instance, args.time_limit, args.threads)
        with open(path + ".part", "w") as f:
            json.dump(result_to_json(result), f)
        os.replace(path + ".part", path)
        print(f"{result.instance}: {result.status} {result.obj_val} bound {result.obj_bound} {result.runtime:.1f} s",
              flush=True)


if __name__ == "__main__":
    main()
