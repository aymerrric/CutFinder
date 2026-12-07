"""industry.py: CP-SAT finds the optimum of our own models on tiny instances."""
import pytest

pytest.importorskip("ortools")

from gurobipy import GRB  # noqa: E402

import industry  # noqa: E402
from problems import PROBLEMS  # noqa: E402
from proving.falsify import tiny_instances  # noqa: E402


@pytest.mark.parametrize("problem", sorted(industry.MODELS))
def test_same_optimum_as_the_mip(problem: str) -> None:
    for instance in tiny_instances(problem, 8):
        m = PROBLEMS[problem].base(**instance["args"])
        m.Params.OutputFlag = 0
        m.optimize()
        result = industry.solve(problem, instance, 20, 4)
        if m.Status != GRB.OPTIMAL:
            assert result.status == "INFEASIBLE"
            continue
        assert result.status == "OPTIMAL" and result.obj_val == pytest.approx(m.ObjVal, abs=1e-4)
        assert result.trajectory[-1][1] == result.obj_val
