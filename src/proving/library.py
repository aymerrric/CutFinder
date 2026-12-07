"""
The library of proofs already checked by Lean (user, 30 Nov 2026): a prover reuses what an earlier
one wrote, above all the many lemmas a valid-cut proof needs about the model (a tour enters each
city once, an MTZ chain is increasing, a job's operations do not overlap, ...).

    lean/library/
      README.md                  how to use it (written once, by hand)
      index/<problem>.md         generated, what a prover reads: the shared lemmas, the proofs by family
      INDEX.md                   generated: the table of contents
      index.json                 every entry, for programs (the .md files are written from it)
      lemmas/<problem>.lean      the lemmas many proofs share, in one file that compiles (kept by hand)
      valid/<problem>/<name>.lean   proofs of `cut_valid`  (every feasible point satisfies the cut)
      safe/<problem>/<name>.lean    proofs of `cut_safe`   (an optimal point satisfies the cut)

Each .lean file is the exact CutProof.lean that Lean checked (header, frozen statement, proof),
preceded by a comment block of labels: the cut families (proving/families.py, a fixed list), the proof techniques and a summary
(written by an LLM from the statement and the proof), and the facts taken from the text (the
lemmas with their statements, the lines, the prover, the source run). The proving agent is told
to read its problem's index first and to copy what it can use: final proofs may import only Mathlib, so
a library proof is reused by copying its definitions and lemmas, never by importing it.

Filled by prove_cut.py after every proof (`add`), and from the earlier proofs by
    python -m proving.library --rebuild            (from src/)
    python -m proving.library --reindex            (after a change of families.py or of lemmas/)
"""
import argparse
import glob
import hashlib
import json
import logging
import os
import re
import time
from typing import Any, Dict, List, Optional

from proving import certificate, families
from proving.problems import LEAN_PROBLEMS
from utils import parameters

logger: logging.Logger = logging.getLogger(__name__)
LIBRARY_DIR: str = os.path.join(parameters.LEAN_DIR, "library")
INDEX_JSON: str = "index.json"
INDEX_MD: str = "INDEX.md"
INDEX_DIR: str = "index"  # <problem>.md, what a prover reads
LEMMA_DIR: str = "lemmas"  # <problem>.lean, the lemmas shared by many proofs (compiled, kept by hand)
CLAIM_DIRS: Dict[str, str] = {"valid": "valid", "safe": "safe"}
LABEL_START, LABEL_END = "/- LIBRARY LABELS", "END LIBRARY LABELS -/"
_DECL_RE = re.compile(r"^\s*(?:(?:private|protected|noncomputable)\s+)*(lemma|theorem|def|abbrev)\s+([^\s:({\[]+)(.*)$")

LABEL_PROMPT: str = """You label a Lean 4 proof for a library that other provers will search.
The proof shows that a cut of a MILP model ({problem}) is {claim_text}.

Answer with ONE JSON object and nothing else:
{{"families": [...], "techniques": [...], "summary": "..."}}
- families: the constraint families of the cut, 1 to 6 names copied EXACTLY from this list: {known}.
  Only for a family that is not in the list, write a short standard name of your own.
- techniques: the proof steps another prover could reuse, 2 to 8 short phrases naming the facts
  proved (e.g. "a tour enters each city exactly once", "MTZ positions strictly increase along the tour",
  "sum of binaries equal to 1 has one nonzero term", "exchange argument building a better point").
- summary: two sentences: what the cut says and how the proof goes.

STATEMENT:
```lean
{statement}
```
PROOF (may be cut short):
```lean
{proof}
```"""


def slug(text: str) -> str:
    return re.sub(r"[^A-Za-z0-9._-]+", "-", text).strip("-")[:90] or "cut"


def declarations(text: str) -> List[Dict[str, str]]:
    """The lemmas, theorems and definitions of a Lean text: kind, name, the first line of its type."""
    out: List[Dict[str, str]] = []
    for line in text.splitlines():
        match = _DECL_RE.match(line)
        if match:
            out.append({"kind": match.group(1), "name": match.group(2),
                        "type": match.group(3).strip().rstrip(":= by").strip()[:160]})
    return out


def ask_labels(llm: Any, problem: str, claim: str, statement: str, proof: str) -> Dict[str, Any]:
    """families / techniques / summary from an LLM; empty lists when it fails (never raises)."""
    if llm is None:
        return {}
    claim_text = ("valid (every feasible point satisfies it)" if claim == "valid"
                  else "safe (it keeps at least one optimal point)")
    prompt = LABEL_PROMPT.format(problem=problem.upper(), claim_text=claim_text,
                                 known=", ".join(f'"{n}"' for n in families.names(problem)),
                                 statement=statement[:6000], proof=proof[:14000])
    try:
        answer: str = llm.send([{"role": "user", "content": prompt}])
        found = re.search(r"\{.*\}", answer, re.DOTALL)
        labels: Dict[str, Any] = json.loads(found.group(0)) if found else {}
    except Exception as error:  # a label is a convenience: the proof goes in the library anyway
        logger.warning(f"labels not written ({type(error).__name__}: {error})")
        return {}
    free: List[str] = [str(x) for x in labels.get("families", [])][:6]
    return {"families": families.canonical(problem, free), "labels": free,
            "techniques": [str(x) for x in labels.get("techniques", [])][:8],
            "summary": str(labels.get("summary", ""))[:600]}


def comment_safe(text: str) -> str:
    """Text that cannot close or open a Lean block comment (Lean's block comments nest)."""
    return text.replace("-/", "- /").replace("/-", "/ -")


def label_block(entry: Dict[str, Any]) -> str:
    idea: str = " ".join((entry.get("idea") or "(none)").split())
    lines: List[str] = [LABEL_START, f"name:       {entry['name']}", f"claim:      {entry['claim']}",
                        f"problem:    {entry['problem']}",
                        f"python:     {os.path.basename(entry['python']) if entry.get('python') else '(not kept)'}"
                        "   (the cut's Python code and idea, next to this file)",
                        f"idea:       {idea[:400]}{'...' if len(idea) > 400 else ''}",
                        f"families:   {'; '.join(entry.get('families') or []) or '(not labelled)'}",
                        f"labels:     {'; '.join(entry.get('labels') or []) or '-'}",
                        f"techniques: {'; '.join(entry.get('techniques') or []) or '(not labelled)'}",
                        f"summary:    {entry.get('summary') or '(not labelled)'}",
                        f"lines:      {entry['lines']} (proof part {entry['proof_lines']})",
                        f"prover:     {entry.get('prover') or '?'}   source: {entry.get('source') or '?'}   "
                        f"added: {entry['added']}",
                        "lemmas:"]
    lines += [f"  {d['kind']} {d['name']} {d['type']}" for d in entry["declarations"]]
    lines.append(LABEL_END)
    inside: str = comment_safe("\n".join(lines[1:-1]))  # the labels may quote code: keep the comment closed
    return f"{LABEL_START}\n{inside}\n{LABEL_END}\n\n"


def python_twin(entry: Dict[str, Any], code: str) -> str:
    """<name>.py: the cut as the search wrote it, with its idea, for a prover to compare codes."""
    quotes: str = '"' * 3
    idea: str = (entry.get("idea") or "(none)").replace(quotes, "'''")
    lines: List[str] = [
        quotes,
        f"Library entry {entry['name']}: claim {entry['claim']}, problem {entry['problem']}.",
        f"Lean proof: {os.path.basename(entry['path'])} (same folder). Source: {entry.get('source') or '?'}.",
        "",
        f"IDEA: {idea}",
        "The code runs right after the model is built (m, its variables and the instance data in scope).",
        quotes]
    return "\n".join(lines) + "\n" + code.strip() + "\n"



def load_index(library: str = LIBRARY_DIR) -> List[Dict[str, Any]]:
    path: str = os.path.join(library, INDEX_JSON)
    if not os.path.exists(path):
        return []
    with open(path) as f:
        return json.load(f)


def index_path(problem: str, library: str = LIBRARY_DIR) -> str:
    """The index a prover of `problem` reads; written again from index.json when missing (the .md
    files are not in git)."""
    path: str = os.path.join(library, INDEX_DIR, f"{problem}.md")
    if not os.path.exists(path):
        write_index(load_index(library), library)
    return path


def lemma_lines(problem: str, library: str) -> List[str]:
    """The shared lemmas of lemmas/<problem>.lean with their whole statement, one line each ([]
    without that file)."""
    path: str = os.path.join(library, LEMMA_DIR, f"{problem}.lean")
    if not os.path.exists(path):
        return []
    with open(path) as f:
        lines: List[str] = f.read().splitlines()
    out: List[str] = []
    for k, line in enumerate(lines):
        match = _DECL_RE.match(line)
        if match:
            rest: str = " ".join([match.group(3), *lines[k + 1:k + 12]])
            statement: str = " ".join(re.split(r":=|\s\|\s+0,", rest, maxsplit=1)[0].split())
            out.append(f"- {match.group(1)} `{match.group(2)}` {statement[:400]}".rstrip())
    return out


def problem_index(problem: str, entries: List[Dict[str, Any]], library: str) -> str:
    """index/<problem>.md: the shared lemmas, the proofs of each family, then one line per proof."""
    mine = [e for e in entries if e["problem"] == problem]
    shared: List[str] = lemma_lines(problem, library)
    known = {line.split("`")[1] for line in shared}
    md: List[str] = [
        f"# {problem.upper()}: checked Lean proofs to reuse", "",
        f"Generated by `src/proving/library.py`; do not edit. Paths are relative to `{library}`.",
        "Reuse by COPYING definitions and lemmas into your file, never by importing.", "",
        f"1. Start with the shared lemmas, `{LEMMA_DIR}/{problem}.lean` (it compiles as it is)." if shared
        else "1. There is no shared lemma file for this problem yet.",
        "2. Find your cut's families below and open the shortest proof that has them.",
        "3. To find a cut with code like yours, grep a characteristic line of it in the `.py` twins:",
        f"   `grep -rln \"<text>\" --include=*.py \"{library}\"/*/{problem}`", ""]
    if shared:
        md += ["## Shared lemmas", "", *shared, ""]
    md += ["## Proofs by cut family", ""]
    for family in families.names(problem) + [families.OTHER, None]:
        rows = [(k, e) for k, e in enumerate(mine, 1)
                if (family in (e.get("families") or []) if family else not e.get("families"))]
        if rows:
            rows.sort(key=lambda r: r[1]["proof_lines"])
            md.append(f"- **{family or 'not labelled'}** ({len(rows)}): " + ", ".join(f"#{k}" for k, _ in rows))
    md += ["", "(shortest proof first)", ""]
    for claim, title in (("valid", "Valid cuts (`cut_valid`)"), ("safe", "Safe cuts (`cut_safe`)")):
        rows = [(k, e) for k, e in enumerate(mine, 1) if e["claim"] == claim]
        if not rows:
            continue
        md += [f"## {title}", "", "| # | File | Families | What it says | Lines | Own lemmas |", "|---|---|---|---|---|---|"]
        for k, e in rows:
            own = ", ".join(d["name"] for d in e["declarations"] if d["kind"] == "lemma" and d["name"] not in known)
            said: str = re.split(r"(?<=[.]) ", e.get("summary") or "", maxsplit=1)[0].replace("|", "/").replace("\n", " ")
            md.append(f"| {k} | `{e['path']}` | {'; '.join(e.get('families') or []) or '?'} | {said[:220]} | "
                      f"{e['lines']} | {own[:160]} |")
        md.append("")
    return "\n".join(md) + "\n"


def write_index(entries: List[Dict[str, Any]], library: str = LIBRARY_DIR) -> None:
    """index.json, index/<problem>.md for the provers, and INDEX.md, the table of contents."""
    os.makedirs(os.path.join(library, INDEX_DIR), exist_ok=True)
    entries = sorted(entries, key=lambda e: (e["claim"] != "valid", e["problem"], e["name"]))
    with open(os.path.join(library, INDEX_JSON), "w") as f:
        json.dump(entries, f, indent=1, ensure_ascii=False)
    md: List[str] = [
        "# Library of checked Lean proofs", "",
        "Generated by `src/proving/library.py`; do not edit by hand. Open the index of your problem.", "",
        "| Problem | Index | Shared lemmas | Valid | Safe |", "|---|---|---|---|---|"]
    for problem in sorted({e["problem"] for e in entries} | set(LEAN_PROBLEMS)):
        with open(os.path.join(library, INDEX_DIR, f"{problem}.md"), "w") as f:
            f.write(problem_index(problem, entries, library))
        count = {c: sum(e["problem"] == problem and e["claim"] == c for e in entries) for c in CLAIM_DIRS}
        md.append(f"| {problem.upper()} | `{INDEX_DIR}/{problem}.md` | {len(lemma_lines(problem, library))} | "
                  f"{count['valid']} | {count['safe']} |")
    with open(os.path.join(library, INDEX_MD), "w") as f:
        f.write("\n".join(md) + "\n")


def write_labels(entry: Dict[str, Any], library: str) -> None:
    """Write the label block of an entry's .lean file again; the proof below it is untouched."""
    path: str = os.path.join(library, entry["path"])
    with open(path) as f:
        body: str = f.read().split(LABEL_END, 1)[-1].lstrip("\n")
    with open(path, "w") as f:
        f.write(label_block(entry) + body)


def reindex(library: str = LIBRARY_DIR) -> int:
    """After a change of families.py, or of a lemma file: the families of every entry from its
    labels, its label block, the indexes. No LLM call. Returns how many entries changed."""
    entries: List[Dict[str, Any]] = load_index(library)
    changed: int = 0
    for e in entries:
        labels: List[str] = e.get("labels") or e.get("families") or []
        found: List[str] = families.canonical(e["problem"], labels)
        if e.get("labels") != labels or e.get("families") != found:
            e["labels"], e["families"] = labels, found
            write_labels(e, library)
            changed += 1
    write_index(entries, library)
    return changed


def add(problem: str, statement: str, proof: str, claim: Optional[str] = None, source: str = "",
        prover: str = "", llm: Any = None, library: str = LIBRARY_DIR, idea: str = "",
        code: str = "") -> Optional[str]:
    """Put a checked proof in the library; returns its path (relative to the library), or None
    when the same statement is already there with the same claim."""
    claim = claim or certificate.claim_of(proof)
    if claim not in CLAIM_DIRS or problem not in LEAN_PROBLEMS:
        return None
    entries: List[Dict[str, Any]] = load_index(library)
    key: str = hashlib.sha1(statement.strip().encode()).hexdigest()[:12]
    if any(e["statement_key"] == key and e["claim"] == claim for e in entries):
        return None
    text, offset = certificate.proof_file(LEAN_PROBLEMS[problem], statement, proof)
    name: str = slug(f"{source or 'proof'}")
    relative: str = os.path.join(CLAIM_DIRS[claim], problem, f"{name}.lean")
    while any(e["path"] == relative for e in entries):
        name += "-b"
        relative = os.path.join(CLAIM_DIRS[claim], problem, f"{name}.lean")
    entry: Dict[str, Any] = {
        "name": name, "claim": claim, "problem": problem, "path": relative, "statement_key": key,
        "lines": text.count("\n"), "proof_lines": proof.count("\n") + 1, "source": source, "prover": prover,
        "added": time.strftime("%Y-%m-%d"), "declarations": declarations(statement + "\n" + proof),
        "idea": idea[:2000], "python": relative[:-len(".lean")] + ".py" if code.strip() else None,
        **ask_labels(llm, problem, claim, statement, proof)}
    path: str = os.path.join(library, relative)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    if entry["python"]:
        with open(os.path.join(library, entry["python"]), "w") as f:
            f.write(python_twin(entry, code))
    with open(path, "w") as f:
        f.write(label_block(entry) + text)
    write_index(entries + [entry], library)
    logger.info(f"library: {relative} added")
    return relative


def rebuild(llm: Any = None, library: str = LIBRARY_DIR) -> List[str]:
    """Add every proved result of runs/proofs/<problem>/*/result.json (the earlier proofs)."""
    added: List[str] = []
    for path in sorted(glob.glob(os.path.join(parameters.PROOFS_DIR, "*", "*", "result.json"))):
        try:
            result: Dict[str, Any] = json.load(open(path))
        except (OSError, ValueError):
            continue
        if result.get("status") != "proved" or not result.get("statement") or not result.get("proof"):
            continue
        problem: str = path.split(os.sep)[-3]
        prover: str = (f"{result.get('agent_model')} agent" if result.get("harness") == "agent"
                       else f"{result.get('model_name')} loop")
        done = add(problem, result["statement"], result["proof"], result.get("claim"),
                   source=os.path.basename(os.path.dirname(path)), prover=prover, llm=llm, library=library,
                   idea=result.get("idea") or "", code=result.get("code") or "")
        if done:
            added.append(done)
    refresh(library)
    return added


def refresh(library: str = LIBRARY_DIR) -> int:
    """Entries added without their Python code (before 30 Nov 17:00, or by an older process): the
    code and idea from runs/proofs/<problem>/<source>/result.json, the .py twin, a new label block.
    Returns how many entries changed. No LLM call."""
    entries: List[Dict[str, Any]] = load_index(library)
    changed: int = 0
    for e in entries:
        if e.get("python"):
            continue
        result_path: str = os.path.join(parameters.PROOFS_DIR, e["problem"], e.get("source") or "", "result.json")
        if not os.path.exists(result_path):
            continue
        result: Dict[str, Any] = json.load(open(result_path))
        if not (result.get("code") or "").strip():
            continue
        e["idea"] = (result.get("idea") or "")[:2000]
        e["python"] = e["path"][:-len(".lean")] + ".py"
        with open(os.path.join(library, e["python"]), "w") as f:
            f.write(python_twin(e, result["code"]))
        write_labels(e, library)
        changed += 1
    if changed:
        write_index(entries, library)
    return changed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="The library of checked Lean proofs")
    parser.add_argument("--rebuild", action="store_true", help="add every earlier proved result")
    parser.add_argument("--reindex", action="store_true", help="families, label blocks and indexes again (no LLM call)")
    parser.add_argument("--no_labels", action="store_true", help="no LLM call: only the labels read from the text")
    parser.add_argument("--label_model", default="sonnet", help="Claude Code model that writes the labels")
    arguments = parser.parse_args()
    if arguments.reindex:
        print(f"{reindex()} entries changed")
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(name)s: %(message)s")
    labeller = None
    if arguments.rebuild and not arguments.no_labels:
        from llm.claude_code import ClaudeCodeClient
        labeller = ClaudeCodeClient(arguments.label_model)
    if arguments.rebuild:
        print("\n".join(rebuild(labeller)) or "nothing new")
