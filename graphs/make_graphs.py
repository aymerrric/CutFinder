"""Three overviews (one panel per problem, one colour per LLM) from the GA runs in ../runs:
overview_mean_fitness.png (average fitness of the population, mean over runs),
overview_best_fitness.png (fitness of the population's best cut, mean over runs) and
overview_best_runs.png (for each LLM, the run with the best final result).
And, for GA against no GA: ga_vs_no_ga_calls.png (best training fitness found after X LLM calls,
mean over runs) and test_results.tex (the test scores as three booktabs tables for the paper: GA against the controls,
the GA per problem, and the GA-minus-control differences with a bootstrap interval and Welch's
t-test) and test_results.pdf (its preview).

    cd graphs && ../.venv/bin/python make_graphs.py

Only comparable GA runs are kept: 8 cuts x 20 generations, fitness "gap" on the training seeds
42 43 44, work limit 10, the default instances and prompts (runs started since the
instance_level option, plus INCLUDE), and runs whose children are not all copies (the Muse runs of
22 Nov that hit the spend limit). Runs still going count up to their last generation.
Also writes runs.csv (the runs used) and refuted_by_model.png/.csv (which LLM writes the false cuts).

ERROR (red cross) marks a run whose winner is refuted: on a checked instance it removes every optimal
solution, so its score means nothing. The note under each figure recalls how fitness and test score
are computed (fitness_note).
"""
import csv
import glob
import json
import os
import math
import random
import statistics
import sys
from typing import Dict, List, Optional, Tuple

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "src"))  # proving/

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from scipy import stats  # noqa: E402  (the t distribution of Welch's test)

HERE = os.path.dirname(os.path.abspath(__file__))
RUNS = os.path.join(HERE, "..", "runs")

# Fixed colour per LLM (categorical order of the reference palette), the same in every graph.
LLMS = {
    "muse-spark-1.3-contributor": ("Muse", "#2a78d6"),
    "sonnet": ("Sonnet 5.5", "#eb6834"),
    "opus": ("Opus 5.5", "#8a5cd1"),
    "qwen3-coder:30b": ("qwen3-coder 30B", "#1baf7a"),
    "qwen2.5-coder:14b": ("qwen2.5-coder 14B", "#eda100"),
    "gemini-3.6-flash": ("Gemini 3.6 Flash", "#e87ba4"),
}
INK, MUTED, GRID = "#1f1f1e", "#6b6a64", "#e4e3de"
# Runs from before the instance_level option (11 Nov) with the same settings otherwise.
INCLUDE = {"tsp_muse-spark-1.3-contributor_bengali_20261111_110328"}  # the first Muse run, part of the replicates
ERROR_RED = "#d6453d"  # a refuted winner; always with a cross and a word, never the colour alone
PROBLEMS = {"tsp": "TSP", "cwlp": "CWLP", "jssp": "JSSP", "mcnd": "MCND", "corridor": "Corridor",
            "gisp": "GISP", "imo6": "IMO6"}


def comparable(a: Dict, run: str) -> bool:
    if run in INCLUDE:
        a = dict(a, instance_level="default")
    return (a.get("search") in (None, "ga") and a.get("fitness_mode") == "gap"
            and a.get("fitness_seeds") == [42, 43, 44] and a.get("population_size") == 8
            and a.get("num_generations") == 20 and a.get("work_limit") == 10
            and a.get("instance_level") == "default" and not a.get("prompt_variant")
            and not a.get("hide_problem") and a.get("model_name") in LLMS)


CONDITIONS = {  # search mode -> label and colour, the same in both GA-vs-no-GA outputs
    "ga": ("GA", "#2a78d6"),
    "sample": ("no GA (problem named)", "#eb6834"),
    "hidden": ("no GA (problem hidden)", "#1baf7a"),
    "recall": ("recall (textbook cuts asked)", "#eda100"),
}


SHORT = {"sample": "No GA", "hidden": "No GA, name hidden", "recall": "Recall"}  # table headers


def condition(a: Dict) -> Optional[str]:
    search = a.get("search") or "ga"
    if search == "sample":
        return "hidden" if a.get("hide_problem") else "sample"
    if search in ("ga", "recall") and not (search == "ga" and a.get("hide_problem")):
        return search
    return None


def comparable_any_search(a: Dict, run: str) -> bool:
    """The same settings as comparable(), with any search mode."""
    mode = condition(a)
    return mode is not None and comparable(dict(a, search="ga", hide_problem=False), run)


def fitness(individual: Dict) -> Optional[float]:
    value = individual.get("fitness")
    return None if value is None else float(value)


def test_score(run: str) -> Optional[float]:
    """Mean test score (5 seeds) of the run's winner, from review.json."""
    try:
        review = json.load(open(os.path.join(run, "review.json")))
    except (OSError, ValueError):
        return None
    for model in review.get("models", []):
        if model.get("name") == "best" and model.get("scores"):
            return statistics.mean(s["fitness"] for s in model["scores"])
    for model in review.get("models", []):  # no cut beat the seed: the seed is the winner
        if model.get("name") == "seed" and model.get("scores"):
            return statistics.mean(s["fitness"] for s in model["scores"])
    return None


def generations(run: str) -> List[List[Dict]]:
    """Every generation of a run: population.json keeps the last one in "current", not in "history"."""
    population = json.load(open(os.path.join(run, "population.json")))
    history = list(population["history"])
    current = population.get("current") or []
    if current and (not history or [i["id"] for i in history[-1]] != [i["id"] for i in current]):
        history.append(current)
    return history


def call_trace(run: str, seed: float) -> List[float]:
    """Best fitness found after each LLM call, in time order: one record per call in llm/ (rejected
    answers and retries included), the same for the GA and the searches without it."""
    calls = []
    for path in glob.glob(os.path.join(run, "llm", "*", "*.json")):
        try:
            record = json.load(open(path))
        except (OSError, ValueError):
            continue
        value = record.get("fitness")
        accepted = record.get("outcome") == "accepted" and value not in (None, "None")
        calls.append((float(record.get("time") or 0), float(value) if accepted else None))
    trace, best = [], seed
    for _, value in sorted(calls):
        if value is not None:
            best = max(best, value)
        trace.append(best)
    return trace


def load_conditions() -> List[Dict]:
    """Finished runs of every search mode, with the best fitness found after each LLM call."""
    runs = []
    verdicts = winner_verdicts()
    for status_file in sorted(glob.glob(os.path.join(RUNS, "*", "status.json"))):
        run = os.path.dirname(status_file)
        if "invalid" in run:
            continue
        try:
            status = json.load(open(status_file))
            history = generations(run)
        except (OSError, ValueError, KeyError):
            continue
        arguments = status.get("arguments", {})
        if status.get("state") != "finished" or not history or not comparable_any_search(arguments, os.path.basename(run)):
            continue
        cuts = [i for generation in history for i in generation]
        children = [i for i in cuts if i.get("generator") not in ("seed", "elite")]
        if os.path.isdir(run + "_invalid_spend_limit"):
            continue  # a stale copy of a run that hit the Muse spend limit (renamed on the lab)
        seed = max(v for v in (fitness(i) for i in cuts if i.get("generator") == "seed") if v is not None)
        trace = call_trace(run, seed)
        if not trace:
            continue
        runs.append({"run": os.path.basename(run), "problem": arguments["problem_name"],
                     "llm": arguments["model_name"], "condition": condition(arguments),
                     "seed": seed, "trace": trace, "test": test_score(run), "seed_test": named_score(run, "seed"),
                     "verdict": verdicts.get(os.path.basename(run))})
    return runs


def agent_refutes(entry: Dict) -> bool:
    """Did the counterexample agent refute this winner (lean.json), on an instance that is not degenerate?"""
    from proving.counterexample import degenerate
    cex = entry.get("cex") or {}
    return cex.get("verdict") == "REFUTED" and not degenerate(cex, entry.get("problem", ""))


def winner_verdicts() -> Dict[str, str]:
    """run -> counterexample verdict of its winner (R6: runs/falsify/r6_*.jsonl, lines "<run>:best";
    a later file or line wins). Missing = not checked yet."""
    out: Dict[str, str] = {}
    for path in sorted(glob.glob(os.path.join(RUNS, "falsify", "r6_*.jsonl"))):
        with open(path) as f:
            for line in f:
                try:
                    row = json.loads(line)
                except ValueError:
                    continue
                run, _, which = row.get("cut", "").rpartition(":")
                if which == "best" and run:
                    out[run] = row.get("verdict")
    # The end-of-run check (src/prove_runs.py, 30 Nov): its counterexample searches, the agent's
    # included (checked by Gurobi), may find a stronger verdict than the R6 pass.
    rank = {None: 0, "NO_COUNTEREXAMPLE": 0, "SAFE_NOT_VALID": 1, "REFUTED": 2}
    for path in glob.glob(os.path.join(RUNS, "*", "lean.json")):
        try:
            entry = json.load(open(path))
        except (OSError, ValueError):
            continue
        run = os.path.basename(os.path.dirname(path))
        for verdict in (entry.get("falsify"), agent_refutes(entry) and "REFUTED"):
            if verdict in rank and rank[verdict] > rank.get(out.get(run), 0):
                out[run] = verdict
    return out


# Marks in the test tables (user, 29 Nov): safe-but-not-valid winners count in the tables, marked;
# a refuted winner is marked until its run is re-scored with its best unrefuted cut.
VERDICT_MARKS: Dict[str, str] = {"SAFE_NOT_VALID": "\\dagger", "REFUTED": "\\ddagger"}


def named_score(run: str, name: str) -> Optional[float]:
    try:
        review = json.load(open(os.path.join(run, "review.json")))
    except (OSError, ValueError):
        return None
    for model in review.get("models", []):
        if model.get("name") == name and model.get("scores"):
            return statistics.mean(s["fitness"] for s in model["scores"])
    return None


def at_calls(r: Dict, c: int) -> Optional[float]:
    """Best fitness found once c LLM calls are made (the seed cut at 0, None after the run's last call)."""
    if c > len(r["trace"]):
        return None
    return r["seed"] if c == 0 else r["trace"][c - 1]


def is_error(r: Dict) -> bool:
    """The run's winner is refuted: it removes every optimal solution of a checked instance."""
    return r.get("verdict") == "REFUTED"


def count_label(label: str, group: List[Dict]) -> str:
    """Legend entry: "GA (5 runs, 2 ERRORS)"."""
    errors = sum(map(is_error, group))
    return (f"{label} ({len(group)} run{'s' * (len(group) > 1)}"
            + (f", {errors} ERROR{'S' * (errors > 1)}" if errors else "") + ")")


def ga_vs_no_ga(runs: List[Dict]) -> None:
    with_ga = {(r["problem"], r["llm"]) for r in runs if r["condition"] == "ga"}
    panels = sorted({(r["problem"], r["llm"]) for r in runs if r["condition"] != "ga"} & with_ga,
                    key=lambda p: (list(PROBLEMS).index(p[0]), list(LLMS).index(p[1])))
    columns = 3
    rows = (len(panels) + columns - 1) // columns
    figure, axes = plt.subplots(rows, columns, figsize=(4.6 * columns, 3.4 * rows), squeeze=False)
    for axis, (problem, llm) in zip(axes.flat, panels):
        labels = []
        for mode, (label, colour) in CONDITIONS.items():
            group = [r for r in runs if (r["problem"], r["llm"], r["condition"]) == (problem, llm, mode)]
            if not group:
                continue
            end = min(len(r["trace"]) for r in group)  # every run reaches it: the mean never mixes run sets
            xs, ys = [], []
            for c in range(0, end + 1):
                values = [at_calls(r, c) for r in group]
                if all(v is not None for v in values):
                    xs.append(c)
                    ys.append(statistics.mean(values))
            axis.plot(xs, ys, color=colour, linewidth=2, drawstyle="steps-post",
                      label=count_label(label, group))
            labels.append((xs[-1] + end * 0.02 + 2, ys[-1], f"{ys[-1]:.1f}"))
        style(axis, f"{PROBLEMS[problem]}, {LLMS[llm][0]}", "best training fitness")
        axis.set_xlabel("LLM calls", color=MUTED, fontsize=9)
        axis.set_xticks(range(0, 301, 50))
        axis.set_xlim(0, max(max(len(r["trace"]) for r in runs if (r["problem"], r["llm"]) == (problem, llm)) * 1.15, 60))
        place_labels(axis, labels)
        axis.legend(frameon=False, fontsize=7, loc="best", labelcolor=INK)
    for axis in list(axes.flat)[len(panels):]:
        axis.axis("off")
    figure.suptitle("Best training fitness found after X LLM calls, GA against no GA (mean over finished runs)",
                    x=0.01, ha="left", fontsize=12, color=INK)
    save(figure, "ga_vs_no_ga_calls.png", fitness_note([p for p, _ in panels], test=False))


BOOTSTRAP_RESAMPLES: int = 10_000
BOOTSTRAP_SEED: int = 0  # fixed: the same tables at every run of the script


def welch(a: List[float], b: List[float]) -> Optional[Tuple[float, float, float]]:
    """Welch's t-test of mean(a) = mean(b), variances not assumed equal (Welch 1947): t, the
    Welch-Satterthwaite degrees of freedom, and the two-sided p-value. None when it is not
    defined: fewer than 2 runs in an arm, or no spread at all in either arm."""
    if len(a) < 2 or len(b) < 2:
        return None
    va, vb = statistics.variance(a) / len(a), statistics.variance(b) / len(b)
    if va + vb == 0:
        return None
    t = (statistics.mean(a) - statistics.mean(b)) / math.sqrt(va + vb)
    df = (va + vb) ** 2 / (va ** 2 / (len(a) - 1) + vb ** 2 / (len(b) - 1))
    return t, df, 2 * stats.t.sf(abs(t), df)


def bootstrap_interval(a: List[float], b: List[float], level: float = 0.95,
                       resamples: int = BOOTSTRAP_RESAMPLES, seed: int = BOOTSTRAP_SEED) -> Tuple[float, float]:
    """Percentile bootstrap interval of mean(a) - mean(b): the runs of each arm resampled with
    replacement, independently (Efron and Tibshirani 1993, chapter 13). With 2 to 5 runs per arm
    it is narrow: it cannot show more spread than the runs observed."""
    rng = random.Random(seed)
    differences = sorted(statistics.mean(rng.choices(a, k=len(a))) - statistics.mean(rng.choices(b, k=len(b)))
                         for _ in range(resamples))
    tail = (1 - level) / 2
    return differences[int(tail * resamples)], differences[min(resamples - 1, int((1 - tail) * resamples))]


def p_text(p: float) -> str:
    return "$<0.001$" if p < 0.001 else f"{p:.3f}" if p < 0.01 else f"{p:.2f}"


def cell(scores: List[float], bold: bool = False, marks: str = "") -> str:
    """mean +- standard deviation over runs, the number of runs in small type, then the R6 marks."""
    if not scores:
        return "--"
    mean = f"{statistics.mean(scores):.1f}"
    if bold:
        mean = f"\\mathbf{{{mean}}}"
    spread = f" \\pm {statistics.stdev(scores):.1f}" if len(scores) > 1 else ""
    return f"${mean}{spread}$\\,{{\\scriptsize({len(scores)})}}" + (f"$^{{{marks}}}$" if marks else "")


def marks_of(group: List[Dict]) -> str:
    """\\dagger if a run of the cell has a safe-but-not-valid winner, \\ddagger if one is refuted."""
    found = {r.get("verdict") for r in group}
    return "".join(mark for verdict, mark in VERDICT_MARKS.items() if verdict in found)


TEST_SCORE_NOTE: str = (
    "Score: mean over 5 Gurobi seeds of $10\\exp(-\\mathrm{mean}_i\\,(g_i^{\\mathrm{cut}}-g_i^{\\mathrm{base}})/"
    "g_i^{\\mathrm{base}})$, $g_i$ the gap after 10 work units on instance $i$ of 8 instances never seen during the "
    "search; default Gurobi scores 10, higher is better. ")
MARKS_NOTE: str = ("$^\\dagger$: at least one run's winner is not valid (a feasible point it removes was "
                   "found) and kept the optimum on every tiny instance tested (safety tested, not proved). "
                   "$^\\ddagger$ (ERROR): at least one run's winner is refuted (it removes every optimum of a "
                   "checked instance); its score stands until the run is re-scored with its best unrefuted cut.")


def test_table(runs: List[Dict], extra: str = "") -> None:
    """`extra` (the LaTeX of refuted_by_model) after three booktabs tables for the paper (test_results.tex) and a compiled preview (test_results.pdf)."""
    def group(problem: str, llm: str, mode: str) -> List[Dict]:
        return [r for r in runs if (r["problem"], r["llm"], r["condition"]) == (problem, llm, mode)
                and r["test"] is not None]

    def scores(problem: str, llm: str, mode: str) -> List[float]:
        return [r["test"] for r in group(problem, llm, mode)]

    def seed(problem: str) -> str:
        values = [r["seed_test"] for r in runs if r["problem"] == problem and r["seed_test"] is not None]
        return f"{statistics.mean(values):.1f}" if values else "--"

    modes = list(CONDITIONS)
    # Table 1: GA against the controls, for the problems that have controls.
    rows, previous = [], None
    def has(problem: str, ga: bool) -> bool:
        return any(r["problem"] == problem and (r["condition"] == "ga") == ga and r["test"] is not None for r in runs)
    controlled = [p for p in PROBLEMS if has(p, True) and has(p, False)]  # GA and a control to compare
    for problem in controlled:
        llms = [l for l in LLMS if any(r["problem"] == problem and r["llm"] == l and r["test"] is not None for r in runs)]
        for k, llm in enumerate(llms):
            values = {m: scores(problem, llm, m) for m in modes}
            best = max((statistics.mean(v) for v in values.values() if v), default=None)
            cells = [cell(values[m], bool(values[m]) and statistics.mean(values[m]) == best,
                          marks_of(group(problem, llm, m))) for m in modes]
            name = f"\\multirow{{{len(llms)}}}{{*}}{{{PROBLEMS[problem]}}}" if k == 0 else ""
            first = f"\\multirow{{{len(llms)}}}{{*}}{{{seed(problem)}}}" if k == 0 else ""
            rows.append(f"{name} & {first} & {LLMS[llm][0]} & " + " & ".join(cells) + " \\\\")
        if problem != controlled[-1]:
            rows.append("\\midrule")
    table1 = "\n".join([
        "\\begin{table}[t]", "\\centering", "\\small",
        "\\caption{Test score of the best cut found by each search, with the same LLM and the same number "
        "of LLM calls. GA: the genetic algorithm. No GA: independent requests for one good cut, with the "
        "problem named or hidden. Recall: requests for the best cuts known in the literature (24 calls). "
        "Seed cut: the hand-written cut every search starts from. "
        + TEST_SCORE_NOTE +
        "Mean $\\pm$ standard deviation over runs, number of runs in brackets; best search in bold. "
        + MARKS_NOTE + "}",
        "\\label{tab:ga-vs-controls}",
        "\\begin{tabular}{@{}l c l cccc@{}}", "\\toprule",
        "Problem & Seed cut & LLM & GA & No GA & No GA, name hidden & Recall \\\\", "\\midrule",
        *rows, "\\bottomrule", "\\end{tabular}", "\\end{table}"])
    # Table 2: the GA on every problem, per LLM.
    llms = [l for l in LLMS if any(r["llm"] == l and r["condition"] == "ga" and r["test"] is not None for r in runs)]
    rows = []
    for problem in PROBLEMS:
        values = {l: scores(problem, l, "ga") for l in llms}
        if not any(values.values()):
            continue
        best = max(statistics.mean(v) for v in values.values() if v)
        rows.append(f"{PROBLEMS[problem]} & {seed(problem)} & " + " & ".join(
            cell(values[l], bool(values[l]) and statistics.mean(values[l]) == best,
                 marks_of(group(problem, l, "ga"))) for l in llms) + " \\\\")
    table2 = "\n".join([
        "\\begin{table}[t]", "\\centering", "\\small",
        "\\caption{Test score of the best cut found by the GA, per problem and LLM (20 generations of 8 cuts). "
        "Seed cut: the hand-written cut the GA starts from. "
        + TEST_SCORE_NOTE +
        "Mean $\\pm$ standard deviation over runs, number of runs in brackets; best LLM in bold. "
        + MARKS_NOTE + "}",
        "\\label{tab:ga-per-problem}",
        "\\begin{tabular}{@{}l c " + "c" * len(llms) + "@{}}", "\\toprule",
        "Problem & Seed cut & " + " & ".join(LLMS[l][0] for l in llms) + " \\\\", "\\midrule",
        *rows, "\\bottomrule", "\\end{tabular}", "\\end{table}"])
    # Table 3: GA minus each control, with its uncertainty.
    rows = []
    for problem in controlled:
        block = []
        for llm in LLMS:
            ga = scores(problem, llm, "ga")
            shown = False  # the LLM's name on its first row only
            for mode in modes[1:]:
                control = scores(problem, llm, mode)
                if not ga or not control:
                    continue
                low, high = bootstrap_interval(ga, control)
                test = welch(ga, control)
                block.append(f" & {'' if shown else LLMS[llm][0]} & {SHORT[mode]} & "
                             f"${statistics.mean(ga) - statistics.mean(control):+.1f}$ & "
                             f"$[{low:+.1f}, {high:+.1f}]$ & "
                             f"{p_text(test[2]) if test else '--'} & {len(ga)} / {len(control)} \\\\")
                shown = True
        if block:
            block[0] = f"\\multirow{{{len(block)}}}{{*}}{{{PROBLEMS[problem]}}}" + block[0]
            rows += block + ["\\midrule"]
    table3 = "\n".join([
        "\\begin{table}[t]", "\\centering", "\\small",
        "\\caption{Difference of mean test score, GA minus each control, for the same LLM "
        "(Table~\\ref{tab:ga-vs-controls}). Interval: 95\\% percentile bootstrap, the runs of each arm "
        f"resampled independently ({BOOTSTRAP_RESAMPLES:,} resamples); with 2 to 5 runs per arm it is "
        "optimistic. $p$: two-sided Welch's $t$-test (unequal variances); -- when an arm has fewer "
        "than 2 runs or no spread. Runs: GA / control.}",
        "\\label{tab:ga-minus-controls}",
        "\\begin{tabular}{@{}l l l c c c c@{}}", "\\toprule",
        "Problem & LLM & Control & GA $-$ control & 95\\% interval & $p$ & Runs \\\\", "\\midrule",
        *rows[:-1], "\\bottomrule", "\\end{tabular}", "\\end{table}"])
    body = ("% Written by graphs/make_graphs.py; needs \\usepackage{booktabs,multirow}.\n"
            + table1 + "\n\n" + table2 + "\n\n" + table3 + "\n" + (f"\n{extra}\n" if extra else ""))
    with open(os.path.join(HERE, "test_results.tex"), "w") as f:
        f.write(body)
    preview = ("\\documentclass{article}\n\\usepackage[margin=2cm]{geometry}\n"
               "\\usepackage{booktabs,multirow}\n\\pagestyle{empty}\n\\begin{document}\n\\input{test_results.tex}\n\\end{document}\n")
    with open(os.path.join(HERE, "test_results_preview.tex"), "w") as f:
        f.write(preview)
    import subprocess
    for _ in range(2):  # twice: the second pass resolves \\ref
        done = subprocess.run(["pdflatex", "-interaction=nonstopmode", "test_results_preview.tex"], cwd=HERE,
                              capture_output=True, text=True)
    for ending in (".aux", ".log"):
        path = os.path.join(HERE, "test_results_preview" + ending)
        if os.path.exists(path):
            os.remove(path)
    if done.returncode == 0:
        os.replace(os.path.join(HERE, "test_results_preview.pdf"), os.path.join(HERE, "test_results.pdf"))
    else:
        print("pdflatex failed:", done.stdout[-1500:])
    os.remove(os.path.join(HERE, "test_results_preview.tex"))

def load() -> List[Dict]:
    runs = []
    verdicts = winner_verdicts()
    for status_file in sorted(glob.glob(os.path.join(RUNS, "*", "status.json"))):
        run = os.path.dirname(status_file)
        if "invalid" in run:
            continue
        try:
            status = json.load(open(status_file))
            history = json.load(open(os.path.join(run, "population.json")))["history"]
        except (OSError, ValueError, KeyError):
            continue
        history = generations(run)
        arguments = status.get("arguments", {})
        if not comparable(arguments, os.path.basename(run)) or not history:
            continue
        children = [i for generation in history for i in generation if i.get("generator") != "seed"]
        if os.path.isdir(run + "_invalid_spend_limit"):
            continue  # a stale copy of a run that hit the Muse spend limit (renamed on the lab): not a real run
        mean, best = [], []
        for generation in history:
            values = [v for v in map(fitness, generation) if v is not None]
            mean.append(statistics.mean(values) if values else float("nan"))
            best.append(max(values) if values else float("nan"))
        runs.append({"run": os.path.basename(run), "problem": arguments["problem_name"],
                     "llm": arguments["model_name"], "state": status.get("state"),
                     "mean": mean, "best": best, "test": test_score(run),
                     "verdict": verdicts.get(os.path.basename(run))})
    return runs


def style(axis, title: str, ylabel: str) -> None:
    axis.set_title(title, loc="left", fontsize=11, color=INK, fontweight="bold")
    axis.set_xlabel("generation", color=MUTED, fontsize=9)
    axis.set_ylabel(ylabel, color=MUTED, fontsize=9)
    axis.grid(axis="y", color=GRID, linewidth=0.8)
    axis.set_axisbelow(True)
    for side in ("top", "right"):
        axis.spines[side].set_visible(False)
    for side in ("left", "bottom"):
        axis.spines[side].set_color(GRID)
    axis.tick_params(colors=MUTED, labelsize=8)
    axis.set_xticks(range(0, 20, 5))
    axis.set_xlim(0, 21.5)


def place_labels(axis, labels: List) -> None:
    """End-of-line values, pushed apart so that they never overlap."""
    low, high = axis.get_ylim()
    gap = (high - low) * 0.05
    placed: List[float] = []
    for x, y, text in sorted(labels, key=lambda label: label[1]):
        if placed and y - placed[-1] < gap:
            y = placed[-1] + gap
        placed.append(y)
        axis.text(x, y, text, color=INK, fontsize=8, va="center")


def averaged(axis, runs: List[Dict], key: str) -> None:
    """One line per LLM: mean over its runs at each generation, band from the lowest to the highest run."""
    labels = []
    for llm, (label, colour) in LLMS.items():
        members = [r for r in runs if r["llm"] == llm]
        group = [r[key] for r in members]
        if not group:
            continue
        length = max(len(g) for g in group)
        xs, ys, lows, highs = [], [], [], []
        for g in range(length):
            values = [s[g] for s in group if g < len(s) and s[g] == s[g]]
            if values:
                xs.append(g)
                ys.append(statistics.mean(values))
                lows.append(min(values))
                highs.append(max(values))
        if len(group) > 1:
            axis.fill_between(xs, lows, highs, color=colour, alpha=0.12, linewidth=0)
        axis.plot(xs, ys, color=colour, linewidth=2, label=count_label(label, members))
        labels.append((xs[-1] + 0.3, ys[-1], f"{ys[-1]:.1f}"))
    place_labels(axis, labels)


def legend(axis) -> None:
    axis.legend(frameon=False, fontsize=8, loc="best", labelcolor=INK)


ERROR_NOTE: str = ("ERROR: the run's winner is a false cut. On a checked instance it removes every optimal solution, "
                   "so its score is not a real gain.")


def sizes_text(sizes: Dict) -> str:
    """{"min_jobs": 15, "max_jobs": 20, ...} -> "15-20 jobs x ..."."""
    parts = []
    for key, low in sizes.items():
        if key.startswith("min_"):
            high = sizes["max_" + key[4:]]
            span = f"{low}" if low == high else f"{low}\u2013{high}"
            parts.append({"min_n": f"N = {span}", "min_order": f"lattice side {span}"}.get(key, f"{span} {key[4:]}"))
    return " \u00d7 ".join(parts)


def fitness_note(problems: List[str], test: bool = True, error: bool = True) -> str:
    """How the training fitness (and the test score) is computed and on which instances, for the foot
    of a figure. The numbers come from the settings of the runs (utils.parameters, problems.py)."""
    from problems import PROBLEMS as SETUP
    from utils import parameters as p
    lines = [
        f"{'Fitness and test score' if test else 'Fitness'} = 10 \u00b7 exp(\u2212mean over instances of (gap with cut "
        f"\u2212 gap without) / gap without), gaps after {p.WORK_LIMIT:g} work units of default Gurobi, averaged over Gurobi "
        "seeds (10 = no change, 27.2 = all solved). "
        f"Training: {p.N_EVALUATION} generated instances, seeds {', '.join(map(str, p.FITNESS_SEEDS))}. "
        + (f"Test: {p.N_TEST} others never seen by the search, seeds 0 to {p.REVIEW_SEEDS - 1}. " if test else "")
        + f"Kept only if default Gurobi leaves a gap above {100 * p.MIN_BASE_GAP:g}%."]
    sizes = []
    for problem in dict.fromkeys(problems):
        train, held_out = sizes_text(SETUP[problem].evaluation_sizes), sizes_text(SETUP[problem].test_sizes)
        sizes.append(f"{PROBLEMS[problem]} {train}" + (f" ({held_out})" if test else ""))
    lines.append(f"Training {'(test) ' if test else ''}sizes: " + "; ".join(sizes) + ".")
    return "\n".join(lines + [ERROR_NOTE] * error)


def save(figure, name: str, note: str = "") -> None:
    """`note`: small text under the panels, wrapped to the figure's width."""
    import textwrap
    width, height = figure.get_size_inches()
    lines = [piece for line in note.splitlines() for piece in textwrap.wrap(line, int(width * 15.5))]
    foot = 0.15 * len(lines) + 0.12 if lines else 0.0  # inches
    if lines:
        figure.set_size_inches(width, height + foot)
        figure.text(0.01, 0.06 / (height + foot), "\n".join(lines), fontsize=8, color=MUTED, ha="left", va="bottom",
                    linespacing=1.25)
        for box in figure.legends:  # keep the figure's legend above the note
            box.set_bbox_to_anchor((0.985, (foot + 0.1) / (height + foot)), transform=figure.transFigure)
    if figure._suptitle is not None:  # 0.12 inch under the top edge, whatever the height (tight_layout keeps its room)
        figure._suptitle.set_y(1 - 0.12 / (height + foot))
    figure.tight_layout(rect=(0, foot / (height + foot), 1, 1))
    figure.savefig(os.path.join(HERE, name), dpi=160, facecolor="white")
    plt.close(figure)


def overview(runs: List[Dict], problems: List[str]) -> None:
    for key, what in (("mean", "Average fitness of the population"), ("best", "Fitness of the best cut of the population")):
        columns = 3
        rows = (len(problems) + columns - 1) // columns
        figure, axes = plt.subplots(rows, columns, figsize=(4.6 * columns, 3.4 * rows), squeeze=False)
        for axis, problem in zip(axes.flat, problems):
            averaged(axis, [r for r in runs if r["problem"] == problem], key)
            style(axis, PROBLEMS[problem], "fitness")
            legend(axis)
        for axis in list(axes.flat)[len(problems):]:
            axis.axis("off")
        figure.suptitle(f"{what} per generation, per LLM (mean over runs, band = lowest to highest run)",
                        x=0.01, ha="left", fontsize=12, color=INK)
        save(figure, f"overview_{key}_fitness.png", fitness_note(problems, test=False))


def best_runs(runs: List[Dict], problems: List[str]) -> None:
    """For each problem and LLM, the run with the best final result (test score, else training)."""
    columns = 3
    rows = (len(problems) + columns - 1) // columns
    figure, axes = plt.subplots(rows, columns, figsize=(4.6 * columns, 3.4 * rows), squeeze=False)
    for axis, problem in zip(axes.flat, problems):
        tests = []
        for llm, (label, colour) in LLMS.items():
            group = [r for r in runs if r["problem"] == problem and r["llm"] == llm]
            if not group:
                continue
            tested = [r for r in group if r["test"] is not None]
            top = max(tested, key=lambda r: r["test"]) if tested else max(group, key=lambda r: r["best"][-1])
            xs = list(range(len(top["best"])))
            axis.plot(xs, top["best"], color=colour, linewidth=2)
            axis.plot(xs, top["mean"], color=colour, linewidth=1, linestyle=(0, (3, 2)), alpha=0.8)
            if top["test"] is not None:
                if is_error(top):
                    axis.scatter([20.5], [top["test"]], s=55, marker="x", color=ERROR_RED, linewidth=2.4, zorder=4)
                    tests.append((21.1, top["test"], f"{top['test']:.1f} ERROR"))
                    sound = [r for r in tested if not is_error(r)]
                    if sound:  # what the LLM really reaches: its best run whose winner is not refuted
                        value = max(r["test"] for r in sound)
                        axis.scatter([20.5], [value], s=40, facecolor="white", edgecolor=colour, linewidth=1.8, zorder=3)
                        tests.append((21.1, value, f"{value:.1f} next"))
                else:
                    axis.scatter([20.5], [top["test"]], s=40, color=colour, edgecolor="white", linewidth=2, zorder=3)
                    tests.append((21.1, top["test"], f"test {top['test']:.1f}"))
        style(axis, PROBLEMS[problem], "fitness")
        axis.set_xlim(0, 26)
        place_labels(axis, tests)
    for axis in list(axes.flat)[len(problems):]:
        axis.axis("off")
    from matplotlib.lines import Line2D
    handles = [Line2D([], [], color=c, linewidth=2, label=l) for k, (l, c) in LLMS.items() if any(r["llm"] == k for r in runs)]
    handles += [Line2D([], [], color=MUTED, linewidth=2, label="best cut of the population"),
                Line2D([], [], color=MUTED, linewidth=1, linestyle=(0, (3, 2)), label="population average"),
                Line2D([], [], color=MUTED, marker="o", linestyle="", markersize=6, label="test score of the winner"),
                Line2D([], [], color=ERROR_RED, marker="x", linestyle="", markeredgewidth=2.2, markersize=7,
                       label="ERROR: winner refuted"),
                Line2D([], [], color=MUTED, marker="o", markerfacecolor="white", linestyle="", markersize=7,
                       label="next: best run not refuted")]
    figure.legend(handles=handles, loc="lower right", bbox_to_anchor=(0.985, 0.06), frameon=False, fontsize=9, labelcolor=INK)
    figure.suptitle("The best run of each LLM (picked by its winner's test score, dot = test score on 5 seeds; "
                    "untested runs by training)", x=0.01, ha="left", fontsize=12, color=INK)
    save(figure, "overview_best_runs.png", fitness_note(problems))


ARM_MARKERS = {"ga": "o", "sample": "s", "hidden": "^", "recall": "D"}


def plain(axis, title: str, ylabel: str, xlabel: str = "") -> None:
    """style() without the generation axis."""
    axis.set_title(title, loc="left", fontsize=11, color=INK, fontweight="bold")
    axis.set_ylabel(ylabel, color=MUTED, fontsize=9)
    axis.set_xlabel(xlabel, color=MUTED, fontsize=9)
    axis.grid(axis="y", color=GRID, linewidth=0.8)
    axis.set_axisbelow(True)
    for side in ("top", "right"):
        axis.spines[side].set_visible(False)
    for side in ("left", "bottom"):
        axis.spines[side].set_color(GRID)
    axis.tick_params(colors=MUTED, labelsize=8)


def ga_vs_baselines(runs: List[Dict]) -> None:
    """Every run's winner on the test set, per problem, LLM and arm, against default Gurobi (10)
    and the seed cut. Hollow = safe but not valid, red cross = ERROR (refuted)."""
    from matplotlib.lines import Line2D
    runs = [r for r in runs if r["test"] is not None]
    problems = [p for p in PROBLEMS if any(r["problem"] == p for r in runs)]
    columns = 4
    rows = (len(problems) + columns - 1) // columns
    figure, axes = plt.subplots(rows, columns, figsize=(4.4 * columns, 3.6 * rows), squeeze=False)
    rng = random.Random(0)
    for axis, problem in zip(axes.flat, problems):
        mine = [r for r in runs if r["problem"] == problem]
        llms = [l for l in LLMS if any(r["llm"] == l for r in mine)]
        arms = [m for m in CONDITIONS if any(r["condition"] == m for r in mine)]
        width = 0.8 / len(arms)
        for g, llm in enumerate(llms):
            for a, arm in enumerate(arms):
                cell_runs = [r for r in mine if (r["llm"], r["condition"]) == (llm, arm)]
                if not cell_runs:
                    continue
                x0 = g - 0.4 + width * (a + 0.5)
                colour = CONDITIONS[arm][1]
                for r in cell_runs:
                    x = x0 + rng.uniform(-width * 0.18, width * 0.18)
                    if r["verdict"] == "REFUTED":
                        axis.scatter(x, r["test"], marker="x", s=55, color=ERROR_RED, linewidths=2.4, zorder=5)
                        if r["test"] == max(o["test"] for o in mine if o["llm"] == llm):  # it looks like the LLM's best
                            axis.annotate("ERROR", (x, r["test"]), xytext=(7, 0), textcoords="offset points",
                                          va="center", fontsize=8, color=INK, zorder=5)
                    else:
                        hollow = r["verdict"] == "SAFE_NOT_VALID"
                        axis.scatter(x, r["test"], marker=ARM_MARKERS[arm], s=46, zorder=3,
                                     facecolor="white" if hollow else colour, edgecolor=colour,
                                     linewidths=1.8 if hollow else 1.2)
                mean = statistics.mean(r["test"] for r in cell_runs)
                axis.plot([x0 - width * 0.38, x0 + width * 0.38], [mean, mean], color=INK, linewidth=1.6, zorder=4)
        seeds = [r["seed_test"] for r in mine if r["seed_test"] is not None]
        axis.axhline(10, color=MUTED, linestyle="--", linewidth=1.2, zorder=1)
        if seeds:
            axis.axhline(statistics.mean(seeds), color=INK, linestyle=":", linewidth=1.4, zorder=1)
        axis.set_xticks(range(len(llms)))
        axis.set_xticklabels([LLMS[l][0].replace(" 30B", "").replace(" 5.5", "") for l in llms])
        axis.set_xlim(-0.55, len(llms) - 0.45)
        plain(axis, PROBLEMS[problem], "test score (default Gurobi = 10)")
    for axis in list(axes.flat)[len(problems):]:
        axis.axis("off")
    handles = [Line2D([], [], marker=ARM_MARKERS[m], linestyle="", color=c, markersize=7, label=l)
               for m, (l, c) in CONDITIONS.items()]
    handles += [Line2D([], [], marker="o", linestyle="", markerfacecolor="white", markeredgecolor=MUTED,
                       markersize=7, label="winner safe, not valid"),
                Line2D([], [], marker="x", linestyle="", color=ERROR_RED, markeredgewidth=2.2, markersize=7,
                       label="ERROR: winner refuted"),
                Line2D([], [], color=INK, linewidth=1.6, label="mean of the cell"),
                Line2D([], [], color=MUTED, linestyle="--", label="default Gurobi"),
                Line2D([], [], color=INK, linestyle=":", label="seed cut")]
    figure.legend(handles=handles, loc="lower right", bbox_to_anchor=(0.985, 0.06), frameon=False,
                  fontsize=8.5, labelcolor=INK, ncol=1)
    figure.suptitle("Test score of every run's winner, against default Gurobi and the seed cut",
                    x=0.01, ha="left", fontsize=12, color=INK)
    save(figure, "ga_vs_baselines.png", fitness_note(problems)
         + " The word ERROR is written where the false cut is its LLM's highest score.")


def train_vs_test(runs: List[Dict]) -> None:
    """Best training fitness against the winner's test score: the distance below the diagonal is
    what the winner loses on unseen instances (winner's curse)."""
    from matplotlib.lines import Line2D
    runs = [r for r in runs if r["test"] is not None and r["trace"]]
    problems = [p for p in PROBLEMS if any(r["problem"] == p for r in runs)]
    columns = 4
    rows = (len(problems) + columns - 1) // columns
    figure, axes = plt.subplots(rows, columns, figsize=(4.2 * columns, 3.8 * rows), squeeze=False)
    for axis, problem in zip(axes.flat, problems):
        mine = [r for r in runs if r["problem"] == problem]
        values = [max(r["trace"]) for r in mine] + [r["test"] for r in mine]
        low, high = min(values) - 1, max(values) + 1
        axis.plot([low, high], [low, high], color=GRID, linewidth=1.2, zorder=1)
        for r in mine:
            colour = LLMS[r["llm"]][1]
            axis.scatter(max(r["trace"]), r["test"], marker=ARM_MARKERS[r["condition"]], s=40,
                         facecolor=colour, edgecolor="white", linewidths=0.8, zorder=3)
            if is_error(r):
                axis.scatter(max(r["trace"]), r["test"], marker="x", s=90, color=ERROR_RED, linewidths=2, zorder=4)
        axis.set_xlim(low, high)
        axis.set_ylim(low, high)
        plain(axis, PROBLEMS[problem], "test score", "best training fitness")
        axis.grid(axis="x", color=GRID, linewidth=0.8)
    for axis in list(axes.flat)[len(problems):]:
        axis.axis("off")
    handles = [Line2D([], [], marker="o", linestyle="", color=c, markersize=7, label=l)
               for k, (l, c) in LLMS.items() if any(r["llm"] == k for r in runs)]
    handles += [Line2D([], [], marker=ARM_MARKERS[m], linestyle="", color=MUTED, markersize=7, label=l)
                for m, (l, _) in CONDITIONS.items()]
    handles += [Line2D([], [], color=GRID, linewidth=1.2, label="test = training"),
                Line2D([], [], marker="x", linestyle="", color=ERROR_RED, markeredgewidth=2, markersize=8,
                       label="ERROR: winner refuted")]
    figure.legend(handles=handles, loc="lower right", bbox_to_anchor=(0.985, 0.06), frameon=False,
                  fontsize=8.5, labelcolor=INK)
    figure.suptitle("Training fitness of each run's best cut against its test score (below the diagonal = lost on unseen instances)",
                    x=0.01, ha="left", fontsize=12, color=INK)
    save(figure, "train_vs_test.png", fitness_note(problems))


# Counterexample verdicts of every stored cut (I4, `falsify_cut.py --all`).
VERDICTS = {"NO_COUNTEREXAMPLE": ("no counterexample", "#2a78d6"),
            "SAFE_NOT_VALID": ("safe, not valid", "#eda100"),
            "REFUTED": ("refuted", "#d6453d"),
            "ERROR": ("error", "#b9b8b2")}


def all_verdicts() -> Dict[str, Dict[str, str]]:
    """run -> {cut id -> verdict} from runs/falsify/i4_*.jsonl (a later line wins)."""
    out: Dict[str, Dict[str, str]] = {}
    for path in sorted(glob.glob(os.path.join(RUNS, "falsify", "i4_*.jsonl"))):
        with open(path) as f:
            for line in f:
                try:
                    row = json.loads(line)
                except ValueError:
                    continue
                run, _, cut = row.get("cut", "").rpartition(":")
                if run and cut != "best":
                    out.setdefault(run, {})[cut] = row.get("verdict")
    return out


def code_key(problem: str, code: str) -> str:
    """The key of a cut's code in src/prove_runs.py (lean.json "code_key")."""
    import hashlib
    return f"{problem}:{hashlib.sha1(code.strip().encode()).hexdigest()}"


def agent_verdict(run: str) -> Optional[Tuple[str, str]]:
    """(code key of the run's winner, REFUTED) when the counterexample agent of the end-of-run
    check refuted it (a checked counterexample the tiny-instance search missed), else None."""
    try:
        entry = json.load(open(os.path.join(RUNS, run, "lean.json")))
    except (OSError, ValueError):
        return None
    if agent_refutes(entry) and entry.get("code_key"):
        return entry["code_key"], "REFUTED"
    return None


def cut_table(runs: List[Dict]) -> List[Dict]:
    """One row per distinct stored cut of the checked runs: run, problem, llm, arm, its best
    training fitness, its verdict (falsify_cut.py keeps the first id of each distinct code)."""
    verdicts = all_verdicts()
    rows = []
    for r in runs:
        checked = verdicts.get(r["run"])
        if not checked:
            continue
        best: Dict[str, float] = {}
        code_of: Dict[str, str] = {}
        for generation in generations(os.path.join(RUNS, r["run"])):
            for i in generation:
                value = fitness(i)
                if value is None:
                    continue
                code = i["code"].strip()
                best[code] = max(best.get(code, value), value)
                code_of.setdefault(i["id"], code)
        stronger = agent_verdict(r["run"])  # (code key, verdict) of the end-of-run agent search
        for cut_id, verdict in checked.items():
            code = code_of.get(cut_id)
            if code is not None and stronger and code_key(r["problem"], code) == stronger[0]:
                verdict = stronger[1]
            if code is not None:
                rows.append({"run": r["run"], "problem": r["problem"], "llm": r["llm"],
                             "condition": r["condition"], "fitness": best[code], "verdict": verdict})
    return rows


def validity_verdicts(cuts: List[Dict]) -> None:
    """Share of each verdict among the stored cuts, per problem and LLM (100% bars)."""
    groups = []
    for problem in PROBLEMS:
        for llm in LLMS:
            mine = [c for c in cuts if (c["problem"], c["llm"]) == (problem, llm)]
            if mine:
                groups.append((f"{PROBLEMS[problem]}, {LLMS[llm][0]}", mine))
    if not groups:
        return
    figure, axis = plt.subplots(figsize=(10, 0.36 * len(groups) + 1.6))
    for y, (label, mine) in enumerate(groups):
        left = 0.0
        for verdict, (name, colour) in VERDICTS.items():
            share = 100 * sum(c["verdict"] == verdict for c in mine) / len(mine)
            if share <= 0:
                continue
            axis.barh(y, share, left=left, color=colour, height=0.7, edgecolor="white", linewidth=2)
            if verdict in ("SAFE_NOT_VALID", "REFUTED") and share >= 4:
                axis.text(left + share / 2, y, f"{share:.0f}%", ha="center", va="center", fontsize=7.5, color=INK)
            left += share
        axis.text(101, y, f"{len(mine)} cuts", va="center", fontsize=7.5, color=MUTED)
    axis.set_yticks(range(len(groups)))
    axis.set_yticklabels([g[0] for g in groups], fontsize=8, color=INK)
    axis.invert_yaxis()
    axis.set_xlim(0, 112)
    axis.set_xticks(range(0, 101, 25))
    axis.set_xticklabels([f"{t}%" for t in range(0, 101, 25)])
    plain(axis, "", "")
    axis.grid(axis="y", visible=False)
    axis.grid(axis="x", color=GRID, linewidth=0.8)
    from matplotlib.patches import Patch
    axis.legend(handles=[Patch(color=c, label=n) for n, c in VERDICTS.values()], ncol=4, frameon=False,
                fontsize=8.5, labelcolor=INK, loc="upper left", bbox_to_anchor=(0, 1.0 + 0.9 / len(groups)))
    figure.suptitle("Counterexample search on every distinct cut the searches kept (accepted by the in-loop check)",
                    x=0.01, ha="left", fontsize=12, color=INK)
    save(figure, "validity_verdicts.png")


def valid_vs_safe(cuts: List[Dict]) -> None:
    """Per run, the best training fitness among cuts with no counterexample (valid as far as the
    search can tell) against the best when safe-but-not-valid cuts are allowed too. Above the
    diagonal: the run's best result needs a cut that is safe only."""
    from matplotlib.lines import Line2D
    by_run: Dict[str, Dict] = {}
    for c in cuts:
        entry = by_run.setdefault(c["run"], {"problem": c["problem"], "llm": c["llm"], "condition": c["condition"],
                                             "valid": None, "safe": None})
        if c["verdict"] == "NO_COUNTEREXAMPLE":
            entry["valid"] = max(entry["valid"] or c["fitness"], c["fitness"])
        if c["verdict"] in ("NO_COUNTEREXAMPLE", "SAFE_NOT_VALID"):
            entry["safe"] = max(entry["safe"] or c["fitness"], c["fitness"])
    entries = [e for e in by_run.values() if e["valid"] is not None]
    problems = [p for p in PROBLEMS if any(e["problem"] == p for e in entries)]
    if not problems:
        return
    columns = 4
    rows = (len(problems) + columns - 1) // columns
    figure, axes = plt.subplots(rows, columns, figsize=(4.2 * columns, 3.8 * rows), squeeze=False)
    for axis, problem in zip(axes.flat, problems):
        mine = [e for e in entries if e["problem"] == problem]
        values = [e["valid"] for e in mine] + [e["safe"] for e in mine]
        low, high = min(values) - 0.5, max(values) + 0.5
        axis.plot([low, high], [low, high], color=GRID, linewidth=1.2, zorder=1)
        for e in mine:
            axis.scatter(e["valid"], e["safe"], marker=ARM_MARKERS[e["condition"]], s=40,
                         facecolor=LLMS[e["llm"]][1], edgecolor="white", linewidths=0.8, zorder=3)
        gained = sum(e["safe"] - e["valid"] > 0.05 for e in mine)
        axis.text(0.03, 0.95, f"{gained} of {len(mine)} runs gain", transform=axis.transAxes,
                  fontsize=8, color=INK, va="top")
        axis.set_xlim(low, high)
        axis.set_ylim(low, high)
        plain(axis, PROBLEMS[problem], "best, safe cuts allowed", "best, valid cuts only")
        axis.grid(axis="x", color=GRID, linewidth=0.8)
    for axis in list(axes.flat)[len(problems):]:
        axis.axis("off")
    handles = [Line2D([], [], marker="o", linestyle="", color=c, markersize=7, label=l)
               for k, (l, c) in LLMS.items() if any(e["llm"] == k for e in entries)]
    handles += [Line2D([], [], marker=ARM_MARKERS[m], linestyle="", color=MUTED, markersize=7, label=l)
                for m, (l, _) in CONDITIONS.items()]
    figure.legend(handles=handles, loc="lower right", bbox_to_anchor=(0.985, 0.06), frameon=False,
                  fontsize=8.5, labelcolor=INK)
    figure.suptitle("Best training fitness of each run: valid cuts only against safe cuts allowed (above the diagonal = safe adds)",
                    x=0.01, ha="left", fontsize=12, color=INK)
    save(figure, "valid_vs_safe.png", fitness_note(problems, test=False, error=False)
         + " Refuted cuts are left out.")


def refuted_by_model() -> str:
    """Which LLM writes the false cuts: refuted_by_model.png and .csv, and the LaTeX table returned.
    Winners of every finished run and every distinct stored cut, from proof_status.collect (degenerate
    instances do not count). New errors: refuted among the cuts with no refuted parent, so a false
    cut that the GA copies from generation to generation counts once."""
    import proof_status
    winners, cuts = proof_status.collect(RUNS)
    def refuted(item: Dict) -> bool:
        return item["breaks"] == "validity and safety"
    new = []
    for run in sorted({c["run"] for c in cuts}):
        members = {i["id"]: i for generation in generations(os.path.join(RUNS, run)) for i in generation}
        mine = [c for c in cuts if c["run"] == run and c["cut"] in members]
        by_code = {members[c["cut"]]["code"].strip(): c for c in mine}
        for c in by_code.values():
            parents = [by_code.get(members[q]["code"].strip()) for q in members[c["cut"]].get("parents") or [] if q in members]
            if not any(parent and refuted(parent) for parent in parents):
                new.append(c)
    rows = []
    for name in [label for label, _ in LLMS.values()]:
        counts = [[i for i in items if i["llm"] == name] for items in (winners, cuts, new)]
        if counts[0] or counts[1]:
            rows.append([name] + [n for items in counts for n in (sum(map(refuted, items)), len(items))])
    rows.sort(key=lambda r: -(r[3] / r[4] if r[4] else -1))
    rows.append(["All"] + [sum(r[k] for r in rows) for k in range(1, 7)])
    with open(os.path.join(HERE, "refuted_by_model.csv"), "w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["llm", "winners_refuted", "winners", "cuts_refuted", "cuts", "new_errors", "cuts_without_refuted_parent"])
        writer.writerows(rows)
    def share(bad: int, total: int, brackets: bool = True) -> str:
        if not total:
            return "\u2013"
        percent = f"{100 * bad / total:.1f}%"
        return f"{bad:,} of {total:,} ({percent})" if brackets else percent
    header = ["LLM", "Winners refuted", "Stored cuts refuted", "New errors*"]
    body = [[r[0], share(r[1], r[2]), share(r[3], r[4]), share(r[5], r[6], False)] for r in rows]
    figure, axis = plt.subplots(figsize=(9, 0.36 * len(body) + 1.0))
    axis.axis("off")
    axis.set_xlim(0, 1)
    axis.set_ylim(len(body) + 0.5, -0.6)
    columns = [(0.0, "left"), (0.5, "right"), (0.82, "right"), (1.0, "right")]
    for y, cells in enumerate([header] + body):
        for (x, side), text in zip(columns, cells):
            axis.text(x, y, text, ha=side, va="center", fontsize=10, color=MUTED if y == 0 else INK,
                      fontweight="bold" if y == len(body) else "normal")
    for y in (0.5, len(body) - 0.5):
        axis.axhline(y, color=MUTED, linewidth=0.8)
    figure.suptitle("Which LLM writes the false cuts", x=0.01, ha="left", fontsize=12, color=INK)
    save(figure, "refuted_by_model.png",
         "Refuted: on a checked instance, the cut removes every optimal solution. Winners: the best cut of every finished "
         "run, all settings. Stored cuts: every distinct cut kept by the runs shown in the graphs (none checked for qwen2.5).\n"
         "*Share refuted among the cuts with no refuted parent, so an error the GA copies counts once.")
    return "\n".join([
        "\\begin{table}[t]", "\\centering", "\\small",
        "\\caption{Refuted cuts per LLM. Refuted: the cut removes every optimal solution of a checked instance. "
        "Winners: the best cut of every finished run. Stored cuts: every distinct cut the searches kept. "
        "New errors: share refuted among the cuts with no refuted parent, so an error the GA copies counts once.}",
        "\\label{tab:refuted-by-model}", "\\begin{tabular}{@{}l r r r@{}}", "\\toprule",
        "LLM & Winners refuted & Stored cuts refuted & New errors \\\\", "\\midrule",
        *["\\midrule\n" * (k == len(body) - 1) + " & ".join(c.replace("%", "\\%").replace("\u2013", "--").replace(",", "{,}")
                                                          for c in cells) + " \\\\" for k, cells in enumerate(body)],
        "\\bottomrule", "\\end{tabular}", "\\end{table}"])


PUBLIC_SETS = {"tsp": "TSP (TSPLIB)", "cwlp": "CWLP (OR-Library)", "jssp": "JSSP (Taillard)", "mcnd": "MCND (CommaLab R)",
               "gisp": "GISP (D-MIPLIB hard)", "imo6": "IMO6 (N = 3 to 36)"}


def public_benchmarks() -> None:
    """public_benchmarks.png and .csv: default Gurobi, our best LLM cut, the textbook cut and the EvoCut
    paper's cut on the public sets (runs/benchmark/<problem>/tl2000, 2000 s, one CPU model). Best LLM
    cut: among the winners solved on the whole set and not proven invalid there, the one that solves
    most instances, then the smallest mean final gap, then the least time."""
    import benchmark_cut
    from problems import PROBLEMS as SPECS
    from utils import parameters
    cpu = benchmark_cut.slug(parameters.BENCHMARK_CPU)
    body, table = [], []
    for problem, title in PUBLIC_SETS.items():
        root = os.path.join(RUNS, "benchmark", problem, "tl2000")
        instances = SPECS[problem].loader(os.path.join(os.path.dirname(RUNS), "data", "benchmark")).load(parameters.BENCHMARK_FILE)
        upper = benchmark_cut.upper_bounds(instances, benchmark_cut.load_results(os.path.join(root, "base")))

        def measure(label: str) -> Optional[Tuple[int, float, float]]:
            """(solved, mean final gap in %, hours), None unless every instance is solved or timed out."""
            found = list(benchmark_cut.load_results(os.path.join(root, label)).get(cpu, {}).values())
            if len(found) < len(instances):
                return None
            gaps = [1.0 if r.mip_gap is None else min(1.0, r.mip_gap) for r in found]
            return (sum(r.status == "OPTIMAL" for r in found), 100 * sum(gaps) / len(gaps),
                    sum(2000.0 if r.runtime is None else r.runtime for r in found) / 3600)

        ours = {d: measure(d) for d in os.listdir(root) if d.startswith(problem + "_")
                and not benchmark_cut.violations(root, d, upper)[0]}
        ours = {d: m for d, m in ours.items() if m}
        best = min(ours, key=lambda d: (-ours[d][0], round(ours[d][1], 3), ours[d][2])) if ours else None
        llm = next((name for key, (name, _) in LLMS.items() if best and best.split("_")[1].startswith(key.replace(":", "-"))),
                   best.split("_")[1] if best else "")
        values = [measure("base"), ours.get(best), measure("textbook"), measure("paper_sage")]
        for name, value in zip(("default Gurobi", best, "textbook", "EvoCut paper"), values):
            if value:
                table.append([problem, len(instances), name, value[0], round(value[1], 3), round(value[2], 2)])
        known = [v for v in values if v]
        all_solved = all(v[0] == len(instances) for v in known)
        lines = [("solved", 0, max, lambda v: f"{v[0]}")]
        if not all_solved:
            lines.append(("mean final gap", 1, min, lambda v: f"{v[1]:.2f}%" if v[1] < 10 else f"{v[1]:.1f}%"))
        lines.append(("total time", 2, min, lambda v: f"{60 * v[2]:.0f} min" if v[2] < 1 else f"{v[2]:.1f} h"))
        for k, (what, column, pick, text) in enumerate(lines):
            top = pick(v[column] for v in known)
            tied = len({v[column] for v in known}) == 1
            cells = [(text(v) + (f" ({llm})" if k == 0 and n == 1 else ""), not tied and v[column] == top) if v else ("\u2013", False)
                     for n, v in enumerate(values)]
            body.append((f"{title}, {len(instances)}" if k == 0 else "", what, cells))
    with open(os.path.join(HERE, "public_benchmarks.csv"), "w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["problem", "instances", "cut", "solved", "mean_final_gap_percent", "total_hours"])
        writer.writerows(table)
    figure, axis = plt.subplots(figsize=(11, 0.3 * len(body) + 0.9))
    axis.axis("off")
    axis.set_xlim(0, 1)
    axis.set_ylim(len(body) + 0.5, -0.6)
    places = [0.55, 0.72, 0.86, 1.0]
    for x, text in zip([0.0, 0.25], ["Public set, instances", ""]):
        axis.text(x, 0, text, va="center", fontsize=10, color=MUTED)
    for x, text in zip(places, ["Default Gurobi", "Best LLM cut", "Textbook cut", "EvoCut paper's cut"]):
        axis.text(x, 0, text, ha="right", va="center", fontsize=10, color=MUTED)
    for y, (title, what, cells) in enumerate(body, 1):
        if title:
            axis.axhline(y - 0.5, color=MUTED, linewidth=0.8 if y == 1 else 0.3)
        axis.text(0.0, y, title, va="center", fontsize=10, color=INK)
        axis.text(0.25, y, what, va="center", fontsize=10, color=MUTED)
        for x, (text, bold) in zip(places, cells):
            axis.text(x, y, text, ha="right", va="center", fontsize=10, color=INK, fontweight="bold" if bold else "normal")
    figure.suptitle("The best cuts on public benchmarks: 2000 s per instance", x=0.01, ha="left", fontsize=12, color=INK)
    save(figure, "public_benchmarks.png", PUBLIC_NOTE)


# Written for the results of 7 Dec 2026: read it again when a new cut enters the table
PUBLIC_NOTE = (
    "How to read it. Every instance is solved by Gurobi 13 with its default cuts on, for at most 2000 s, on the same CPU "
    "(Xeon W-1270P, 8 threads). Default Gurobi gets our model alone; the other columns add one family of cuts to it before the "
    "solve. Solved: optimality proved within 2000 s. Mean final gap: distance left between the best solution and the proved "
    "bound, averaged over all the instances (0 when solved, 100% without a solution). Total time: sum over the instances, an "
    "unsolved one counting about 2000 s. Bold: best of the row.\n"
    "The columns. Best LLM cut: the best of the winners run on the whole set, proven-false ones left out. Textbook cut: "
    "known inequalities written by hand, no LLM. EvoCut paper's cut: the one the paper selected, solved here.\n"
    "What it says. (1) The LLM cut beats default Gurobi on the six problems. The TSP gain is the largest: 23 more instances "
    "solved, in about a quarter of the time. (2) Against the textbook cut, it wins on TSP, JSSP and MCND and loses on CWLP and "
    "GISP, where every column solves everything and only the time differs. (3) On JSSP and IMO6 most instances stay "
    "unsolved: the gain is a smaller gap, about half of default Gurobi's. The paper's cut solves one more IMO6 instance, but "
    "leaves a larger gap. (4) On MCND the gain is small: 3 more instances solved out of 81.\n"
    "Limits. One solve per instance (one Gurobi seed), so a difference of one or two instances can be luck. The table compares "
    "cuts on one general model, not ways to solve these problems: Concorde, the dedicated TSP solver, proves the same 54 TSPLIB "
    "instances in 70.5 s in all (published times, one core, 2003).")


def main() -> None:
    runs = load()
    problems = [p for p in PROBLEMS if any(r["problem"] == p for r in runs)]
    overview(runs, problems)
    best_runs(runs, problems)
    everything = load_conditions()
    ga_vs_no_ga(everything)
    test_table(everything, refuted_by_model())
    public_benchmarks()
    ga_vs_baselines(everything)
    train_vs_test(everything)
    cuts = cut_table(everything)
    validity_verdicts(cuts)
    valid_vs_safe(cuts)
    if cuts:
        with open(os.path.join(HERE, "cut_verdicts.csv"), "w", newline="") as f:
            writer = csv.writer(f)
            writer.writerow(["problem", "llm", "condition", "run", "best_training", "verdict"])
            for c in cuts:
                writer.writerow([c["problem"], c["llm"], c["condition"], c["run"], round(c["fitness"], 3), c["verdict"]])
    with open(os.path.join(HERE, "runs.csv"), "w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["problem", "llm", "run", "state", "generations", "best_training", "test", "verdict"])
        for r in runs:
            writer.writerow([r["problem"], r["llm"], r["run"], r["state"], len(r["best"]),
                             round(r["best"][-1], 2), "" if r["test"] is None else round(r["test"], 2),
                             "ERROR (refuted)" if is_error(r) else r["verdict"] or ""])
    for r in runs:
        print(r["problem"], r["llm"], r["run"], len(r["best"]), round(r["best"][-1], 2), r["test"])


if __name__ == "__main__":
    main()
