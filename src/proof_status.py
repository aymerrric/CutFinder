"""
The record of every cut's proof status, as an Excel workbook (user, 30 Nov 2026):
proof_status.xlsx at the project root, rebuilt from the files at each call (never edit it by hand).

Five statuses, the first that applies:
    Valid                   a Lean proof of `cut_valid` (every feasible point satisfies the cut)
    Safe                    a Lean proof of `cut_safe` (an optimal point always satisfies it)
    Counter example         a counterexample checked by Gurobi: the cut removes a feasible point
                            ("validity" broken) or every optimal point ("validity and safety")
    Studied but not found   a Lean proof was tried (and the counterexample search), neither found
    Not studied             no Lean proof tried yet (the automatic counterexample search may have
                            run and found nothing: see its column)

Sheets: Summary (counts per problem, for the runs' winners and for every stored cut, and the
legend), Winners (one row per finished run: its final cut), All stored cuts (every distinct cut
the searches kept, from the counterexample search of all populations).
Sources: runs/<run>/lean.json (prove_runs.py), runs/falsify/r6_*.jsonl (winners) and
i4_*.jsonl (all cuts), runs/proofs/by_code.json (Lean results by code), lean/library/index.json.
prove_runs.py rebuilds it after each batch; by hand, from src/:
    ../.venv/bin/python proof_status.py
"""
import argparse
import glob
import hashlib
import json
import os
import statistics
import time
from typing import Any, Dict, List, Optional, Tuple

from proving.counterexample import degenerate
from utils import parameters

OUT_FILE: str = os.path.join(parameters.PROJECT_ROOT, "proof_status.xlsx")
VALID, SAFE, COUNTER, STUDIED, NOT_STUDIED = (
    "Valid", "Safe", "Counter example", "Studied but not found", "Not studied")
STATUSES: List[str] = [VALID, SAFE, COUNTER, STUDIED, NOT_STUDIED]
FILLS: Dict[str, str] = {VALID: "C6EFCE", SAFE: "DDEBF7", COUNTER: "FFC7CE", STUDIED: "FFEB9C", NOT_STUDIED: "EDEDED"}
LEGEND: Dict[str, str] = {
    VALID: "Lean proof of cut_valid: every feasible point of every instance satisfies the cut "
           "(under the data assumptions of the Lean model).",
    SAFE: "Lean proof of cut_safe: the cut may remove feasible points, but always keeps one at least "
          "as good, so the optimum is unchanged.",
    COUNTER: "A counterexample checked by Gurobi on a small instance: the cut removes a feasible point "
             "(validity broken) or every optimal point (validity and safety broken).",
    STUDIED: "A Lean proof was tried (Sonnet, then Opus) and a counterexample searched for; neither "
             "was found.",
    NOT_STUDIED: "No Lean proof tried yet. The automatic counterexample search may have run and found "
                 "nothing (column 'Counterexample search').",
}
LLM_NAMES: Dict[str, str] = {"muse-spark-1.3-contributor": "Muse", "sonnet": "Sonnet 5.5", "opus": "Opus 5.5",
                             "qwen3-coder:30b": "qwen3-coder 30B", "qwen2.5-coder:14b": "qwen2.5-coder 14B"}
FOUND: Tuple[str, ...] = ("REFUTED", "SAFE_NOT_VALID")
FAILED: Tuple[str, ...] = ("not_proved", "claimed_invalid", "no_statement")

ROUNDING: float = 1e-4  # a smaller row violation is solver rounding when Lean proved the cut valid
DEGENERATE_NOTE: str = " (only on a degenerate instance: 1x1 grid, or a corridor with a single reserve)"


def status(lean: Optional[str], falsify: Optional[str], cex: Optional[str]) -> Tuple[str, str]:
    """(status, what a counterexample breaks) from the Lean result and the two searches."""
    breaks: str = ""
    if "REFUTED" in (falsify, cex) or lean == "skipped_refuted":
        breaks = "validity and safety"
    elif "SAFE_NOT_VALID" in (falsify, cex):
        breaks = "validity"
    if lean == "proved_valid":
        return VALID, breaks
    if lean == "proved_safe":
        return SAFE, breaks
    if breaks:
        return COUNTER, breaks
    if lean in FAILED:
        return STUDIED, ""
    return NOT_STUDIED, ""


def code_key(problem: str, code: str) -> str:
    return f"{problem}:{hashlib.sha1(code.strip().encode()).hexdigest()}"


def read_jsonl(pattern: str) -> List[Dict[str, Any]]:
    rows: List[Dict[str, Any]] = []
    for path in sorted(glob.glob(pattern)):
        with open(path) as f:
            for line in f:
                try:
                    rows.append(json.loads(line))
                except ValueError:
                    continue
    return rows


def search_of(arguments: Dict[str, Any]) -> str:
    search: str = arguments.get("search") or "ga"
    if search == "sample":
        return "no GA, name hidden" if arguments.get("hide_problem") else "no GA"
    return {"ga": "GA", "recall": "recall"}.get(search, search)


def test_score(run_dir: str) -> Optional[float]:
    try:
        review: Dict[str, Any] = json.load(open(os.path.join(run_dir, "review.json")))
    except (OSError, ValueError):
        return None
    for name in ("best", "seed"):
        for model in review.get("models", []):
            if model.get("name") == name and model.get("scores"):
                return round(statistics.mean(s["fitness"] for s in model["scores"]), 2)
    return None


def collect(runs_dir: str, since: str = "20261110") -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    """(one row per run's winner, one row per stored cut)."""
    winners_r6: Dict[str, Dict[str, Any]] = {r["cut"].rsplit(":", 1)[0]: r for r in
                                             read_jsonl(os.path.join(runs_dir, "falsify", "r6_*.jsonl"))
                                             if r.get("cut", "").endswith(":best")}
    cache: Dict[str, Dict[str, Any]] = {}
    cache_path: str = os.path.join(runs_dir, "proofs", "by_code.json")
    if os.path.exists(cache_path):
        cache = json.load(open(cache_path))
    library: Dict[str, str] = {}
    index_path: str = os.path.join(parameters.LEAN_DIR, "library", "index.json")
    if os.path.exists(index_path):
        library = {e.get("source", ""): os.path.join("lean", "library", e["path"]) for e in json.load(open(index_path))}
    winners: List[Dict[str, Any]] = []
    info: Dict[str, Dict[str, Any]] = {}
    for status_file in sorted(glob.glob(os.path.join(runs_dir, "*", "status.json"))):
        run_dir: str = os.path.dirname(status_file)
        name: str = os.path.basename(run_dir)
        parts: List[str] = name.split("_")
        lean_path: str = os.path.join(run_dir, "lean.json")
        if "invalid" in name or len(parts) < 3 or not parts[-2].isdigit():
            continue
        if parts[-2] < since and name not in winners_r6 and not os.path.exists(lean_path):
            continue
        try:
            st: Dict[str, Any] = json.load(open(status_file))
        except (OSError, ValueError):
            continue
        if st.get("state") != "finished" or not os.path.exists(os.path.join(run_dir, "population.json")):
            continue
        arguments: Dict[str, Any] = st.get("arguments", {})
        meta: Dict[str, Any] = {"problem": arguments.get("problem_name", parts[0]),
                                "llm": LLM_NAMES.get(arguments.get("model_name"), arguments.get("model_name")),
                                "search": search_of(arguments), "run": name}
        info[name] = meta
        entry: Dict[str, Any] = json.load(open(lean_path)) if os.path.exists(lean_path) else {}
        r6: Dict[str, Any] = winners_r6.get(name, {})
        falsify: Optional[str] = entry.get("falsify") or r6.get("verdict")
        counterexample: Dict[str, Any] = entry.get("counterexample") or r6.get("counterexample") or {}
        cex: Dict[str, Any] = entry.get("cex") or {}
        lean: Optional[str] = entry.get("lean")
        if lean == "proved_valid" and falsify == "SAFE_NOT_VALID" and 0 < (counterexample.get("violation") or 1) < ROUNDING:
            falsify = "NO_COUNTEREXAMPLE"  # Lean proved it valid: a "violation" of 3e-6 is Gurobi's tolerance times big-M
            counterexample = {}
        state, breaks = status(lean, falsify, cex.get("verdict"))
        if state == COUNTER and falsify not in ("REFUTED", "SAFE_NOT_VALID") and degenerate(cex, meta["problem"]):
            breaks += DEGENERATE_NOTE
        proof_folder: str = entry.get("proof_folder") or ""
        winners.append({
            **meta, "test": test_score(run_dir), "in_tables": "yes" if name in winners_r6 else "no",
            "status": state, "breaks": breaks, "lean": lean or "", "prover": entry.get("prover") or "",
            "proof": library.get(os.path.basename(proof_folder), os.path.join("runs", proof_folder) if proof_folder else ""),
            "falsify": falsify or "", "row": str(counterexample.get("row") or "")[:300],
            "instance": counterexample.get("instance") or "", "cex": cex.get("verdict") or "",
            "cex_row": str((cex.get("counterexample") or {}).get("row") or "")[:300],
            "checked": entry.get("time") or "",
            "conflict": "YES: proved but a counterexample exists" if state in (VALID, SAFE) and (
                breaks == "validity and safety" or (state == VALID and breaks)) else ""})
    winner_keys: Dict[str, str] = {}
    for w in winners:
        entry_path: str = os.path.join(runs_dir, w["run"], "lean.json")
        if os.path.exists(entry_path):
            winner_keys[w["run"]] = json.load(open(entry_path)).get("code_key", "")
    cuts: List[Dict[str, Any]] = []
    fitness_cache: Dict[str, Dict[str, float]] = {}
    last: Dict[str, Dict[str, Any]] = {}  # a later line (e.g. i4_zz_agent_instances.jsonl) wins
    for row in read_jsonl(os.path.join(runs_dir, "falsify", "i4_*.jsonl")):
        last[row.get("cut", "")] = row
    for row in last.values():
        run, _, cut_id = row.get("cut", "").rpartition(":")
        if run not in fitness_cache:
            fitness_cache[run] = {}
            try:
                population: Dict[str, Any] = json.load(open(os.path.join(runs_dir, run, "population.json")))
                for generation in population.get("history", []) + [population.get("current") or []]:
                    for ind in generation:
                        if ind.get("fitness") is not None:
                            fitness_cache[run][ind["id"]] = max(fitness_cache[run].get(ind["id"], -1e9), ind["fitness"])
            except (OSError, ValueError):
                pass
        key: str = code_key(row["problem"], row.get("code", ""))
        known: Dict[str, Any] = cache.get(key, {})
        state, breaks = status(known.get("lean"), row.get("verdict"), (known.get("cex") or {}).get("verdict"))
        if state == COUNTER and row.get("verdict") == "NO_COUNTEREXAMPLE" and degenerate(known.get("cex") or {}, row["problem"]):
            breaks += DEGENERATE_NOTE
        meta = info.get(run, {"problem": row["problem"], "llm": "", "search": "", "run": run})
        ce: Dict[str, Any] = row.get("counterexample") or row.get("not_valid_example") or {}
        cuts.append({**meta, "cut": cut_id, "fitness": round(fitness_cache[run].get(cut_id, float("nan")), 3)
                     if cut_id in fitness_cache[run] else None,
                     "winner": "yes" if winner_keys.get(run) == key else "", "status": state, "breaks": breaks,
                     "lean": known.get("lean") or "", "falsify": row.get("verdict") or "",
                     "row": str(ce.get("row") or "")[:300], "instance": ce.get("instance") or ""})
    return winners, cuts


def write(winners: List[Dict[str, Any]], cuts: List[Dict[str, Any]], out: str = OUT_FILE) -> str:
    from openpyxl import Workbook
    from openpyxl.styles import Alignment, Font, PatternFill
    from openpyxl.utils import get_column_letter

    font, bold = Font(name="Arial", size=10), Font(name="Arial", size=10, bold=True)
    header_fill = PatternFill("solid", start_color="1F3864")
    header_font = Font(name="Arial", size=10, bold=True, color="FFFFFF")
    wb = Workbook()

    def table(ws, start_row: int, columns: List[Tuple[str, str, int]], rows: List[Dict[str, Any]]) -> None:
        for c, (title, _, width) in enumerate(columns, 1):
            cell = ws.cell(row=start_row, column=c, value=title)
            cell.font, cell.fill = header_font, header_fill
            cell.alignment = Alignment(wrap_text=True, vertical="center")
            ws.column_dimensions[get_column_letter(c)].width = width
        for r, row in enumerate(rows, start_row + 1):
            for c, (_, key, _) in enumerate(columns, 1):
                cell = ws.cell(row=r, column=c, value=row.get(key))
                cell.font = font
                if key == "status" and row.get(key) in FILLS:
                    cell.fill = PatternFill("solid", start_color=FILLS[row[key]])
                    cell.font = bold
                if key == "test" and row.get(key) is not None:
                    cell.number_format = "0.00"
                if key == "fitness" and row.get(key) is not None:
                    cell.number_format = "0.000"
        ws.freeze_panes = ws.cell(row=start_row + 1, column=5)
        ws.auto_filter.ref = f"A{start_row}:{get_column_letter(len(columns))}{start_row + max(len(rows), 1)}"

    # Summary
    ws = wb.active
    ws.title = "Summary"
    ws["A1"] = "Proof status of the cuts found by the searches"
    ws["A1"].font = Font(name="Arial", size=14, bold=True)
    ws["A2"] = (f"Rebuilt by src/proof_status.py on {time.strftime('%Y-%m-%d %H:%M')} from the run files; "
                "do not edit (the counts are values written by the script, not formulas).")
    ws["A2"].font = Font(name="Arial", size=9, italic=True, color="595959")
    row: int = 4
    problems: List[str] = sorted({w["problem"] for w in winners} | {c["problem"] for c in cuts})
    for title, items in (("Winners (the final cut of each finished run)", winners),
                         ("All stored cuts (every distinct cut the searches kept)", cuts)):
        ws.cell(row=row, column=1, value=title).font = Font(name="Arial", size=11, bold=True)
        row += 1
        heads: List[str] = ["Problem", *STATUSES, "Total"]
        for c, head in enumerate(heads, 1):
            cell = ws.cell(row=row, column=c, value=head)
            cell.font, cell.fill = header_font, (PatternFill("solid", start_color=FILLS[head]) if head in FILLS
                                                 else header_fill)
            if head in FILLS:
                cell.font = bold
        for problem in problems + ["All"]:
            row += 1
            mine = [i for i in items if problem == "All" or i["problem"] == problem]
            ws.cell(row=row, column=1, value=problem.upper() if problem != "All" else "All").font = (
                bold if problem == "All" else font)
            for c, state in enumerate(STATUSES, 2):
                ws.cell(row=row, column=c, value=sum(i["status"] == state for i in mine)).font = (
                    bold if problem == "All" else font)
            ws.cell(row=row, column=len(heads), value=len(mine)).font = bold
        row += 2
    ws.cell(row=row, column=1, value="The five statuses (the first that applies)").font = Font(
        name="Arial", size=11, bold=True)
    for state in STATUSES:
        row += 1
        cell = ws.cell(row=row, column=1, value=state)
        cell.font, cell.fill = bold, PatternFill("solid", start_color=FILLS[state])
        ws.cell(row=row, column=2, value=LEGEND[state]).font = font
    row += 2
    notes: List[str] = [
        "A proof certifies its Lean statement under the data assumptions of the Lean model "
        "(lean/EvoCut/Problems/<Problem>.lean). The statements written by the agents, and the MCND, GISP, "
        "Corridor and IMO6 models (30 Nov), are not reviewed by a human yet.",
        "A counterexample is an instance and a point checked by Gurobi (proving/falsify.py); its instance "
        "may lie outside the Lean assumptions (column 'Counterexample instance' names it).",
        "'Conflict' flags a cut both proved and refuted: a sign that a Lean model or statement differs "
        "from the Python code.",
    ]
    for note in notes:
        ws.cell(row=row, column=1, value=note).font = Font(name="Arial", size=9, italic=True)
        row += 1
    ws.column_dimensions["A"].width = 26
    for c in range(2, 9):
        ws.column_dimensions[get_column_letter(c)].width = 16

    winner_columns: List[Tuple[str, str, int]] = [
        ("Problem", "problem", 9), ("LLM", "llm", 15), ("Search", "search", 17), ("Run", "run", 46),
        ("Status", "status", 20), ("Counterexample breaks", "breaks", 19), ("Test score", "test", 9),
        ("In the test tables", "in_tables", 9), ("Lean result", "lean", 15), ("Prover", "prover", 9),
        ("Proof file", "proof", 50), ("Counterexample search", "falsify", 20),
        ("Counterexample row", "row", 40), ("Counterexample instance", "instance", 22),
        ("Agent counterexample search", "cex", 20), ("Agent counterexample row", "cex_row", 40),
        ("Checked on", "checked", 17), ("Conflict", "conflict", 14)]
    ws = wb.create_sheet("Winners")
    table(ws, 1, winner_columns, sorted(winners, key=lambda w: (w["problem"], w["llm"] or "", w["search"], w["run"])))

    cut_columns: List[Tuple[str, str, int]] = [
        ("Problem", "problem", 9), ("LLM", "llm", 15), ("Search", "search", 17), ("Run", "run", 46),
        ("Status", "status", 20), ("Counterexample breaks", "breaks", 19), ("Cut id", "cut", 34),
        ("Training fitness", "fitness", 10), ("Winner of its run", "winner", 9), ("Lean result", "lean", 15),
        ("Counterexample search", "falsify", 20), ("Counterexample row", "row", 40),
        ("Counterexample instance", "instance", 22)]
    ws = wb.create_sheet("All stored cuts")
    table(ws, 1, cut_columns, sorted(cuts, key=lambda c: (c["problem"], c["run"], -(c["fitness"] or 0))))
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    wb.save(out)
    return out


def build(out: str = OUT_FILE, runs_dir: str = parameters.RUNS_DIR) -> str:
    winners, cuts = collect(runs_dir)
    return write(winners, cuts, out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Rebuild proof_status.xlsx")
    parser.add_argument("--out", default=OUT_FILE)
    path: str = build(parser.parse_args().out)
    print(f"written {path}")
