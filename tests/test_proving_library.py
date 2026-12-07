"""proving/library.py: the library of checked proofs, valid and safe in separate folders, labelled."""
import json
from pathlib import Path

from llm.fake import FakeLLM
from proving import families, library
from proving.problems import LEAN_PROBLEMS

STATEMENT = "/-- 2-cycle elimination -/\ndef Cut (p : Params) (v : Vars p) : Prop :=\n  ∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1"
VALID = ("/-- one nonzero term -/\nprivate lemma one_term {n : ℕ} (f : Fin n → ℤ) : True := trivial\n\n"
         "theorem cut_valid : formulation.ValidCut Cut := by\n  sorry")
SAFE = "theorem cut_safe : formulation.SafeCut Cut := by\n  sorry"
LABELS = json.dumps({"families": ["2-cycle elimination"], "techniques": ["MTZ positions increase"],
                     "summary": "At most one arc per pair. MTZ rows forbid a 2-cycle."})


def test_valid_and_safe_go_to_their_folders_with_labels(tmp_path: Path) -> None:
    lib = str(tmp_path / "library")
    valid = library.add("tsp", STATEMENT, VALID, source="run A", prover="sonnet agent",
                        llm=FakeLLM([f"Here: {LABELS}"]), library=lib, idea="no 2-cycle; ends with -/ /-",
                        code="m.addConstrs(x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i < j)")
    safe = library.add("tsp", STATEMENT, SAFE, source="run B", prover="opus agent", llm=None, library=lib)
    assert valid == "valid/tsp/run-A.lean" and safe == "safe/tsp/run-B.lean"
    text = (tmp_path / "library" / valid).read_text()
    assert text.startswith(library.LABEL_START) and "families:   2-cycle elimination" in text
    assert "lemma one_term" in text.split(library.LABEL_END)[0]  # lemmas listed in the labels
    assert "import EvoCut.Problems.Tsp" in text and text.rstrip().endswith("sorry")  # the full checked file
    assert "(not labelled)" in (tmp_path / "library" / safe).read_text()
    twin = (tmp_path / "library" / "valid/tsp/run-A.py").read_text()  # the cut's Python code, next to its proof
    assert "x[i, j] + x[j, i] <= 1" in twin and "run-A.lean" in twin and "IDEA: no 2-cycle" in twin
    labels = text.split(library.LABEL_END)[0]
    assert "python:     run-A.py" in labels and "-/" not in labels[len(library.LABEL_START):]  # comment stays closed
    assert not (tmp_path / "library" / "safe/tsp/run-B.py").exists()  # no code given
    assert "| TSP | `index/tsp.md` | 0 | 1 | 1 |" in (tmp_path / "library" / "INDEX.md").read_text()
    index = (tmp_path / "library" / "index" / "tsp.md").read_text()
    assert "**2-cycle elimination** (1): #1" in index and "**not labelled** (1): #2" in index
    assert "one_term" in index and "At most one arc per pair." in index and "MTZ rows forbid" not in index
    assert index.index("## Valid cuts") < index.index("valid/tsp/run-A.lean") < index.index("## Safe cuts")
    assert index.index("## Safe cuts") < index.index("safe/tsp/run-B.lean")
    entries = json.loads((tmp_path / "library" / "index.json").read_text())
    assert [(e["claim"], e["source"]) for e in entries] == [("valid", "run A"), ("safe", "run B")]


def test_same_statement_and_claim_once_and_bad_labels(tmp_path: Path) -> None:
    lib = str(tmp_path / "library")
    assert library.add("tsp", STATEMENT, VALID, source="x", llm=FakeLLM(["not json"]), library=lib)
    assert library.add("tsp", STATEMENT, VALID, source="y", library=lib) is None  # already there
    assert library.add("mcnd", STATEMENT, VALID, source="z", library=lib) is None  # no Lean model
    assert library.add("tsp", STATEMENT, "lemma nothing : True := trivial", library=lib) is None  # no claim
    assert len(json.loads((tmp_path / "library" / "index.json").read_text())) == 1


def test_refresh_adds_the_code_of_older_entries(tmp_path: Path, monkeypatch) -> None:
    lib = str(tmp_path / "library")
    proofs = tmp_path / "proofs"
    (proofs / "tsp" / "old").mkdir(parents=True)
    (proofs / "tsp" / "old" / "result.json").write_text(json.dumps({"code": "m.addConstr(x >= 0)", "idea": "trivial"}))
    monkeypatch.setattr(library.parameters, "PROOFS_DIR", str(proofs))
    library.add("tsp", STATEMENT, VALID, source="old", library=lib)  # added without its code
    assert library.refresh(lib) == 1 and library.refresh(lib) == 0
    assert "m.addConstr(x >= 0)" in (tmp_path / "library" / "valid/tsp/old.py").read_text()
    text = (tmp_path / "library" / "valid/tsp/old.lean").read_text()
    assert text.count(library.LABEL_START) == 1 and "idea:       trivial" in text


def test_free_labels_become_the_fixed_families() -> None:
    wordings = ["2-cycle elimination (x_ij + x_ji <= 1)", "MTZ-derived arc exclusion", "subtour elimination of size 2"]
    assert families.canonical("tsp", wordings) == ["2-cycle elimination"]
    assert families.canonical("tsp", ["Desrochers-Laporte lifted MTZ", "subtour elimination on node sets (DFJ)"]) == [
        "lifted MTZ", "subtour on node sets"]
    assert families.canonical("tsp", ["something new"]) == [families.OTHER] and families.canonical("tsp", []) == []
    for problem in families.FAMILIES:  # a name of the list stands for itself
        assert families.canonical(problem, families.names(problem)) == families.names(problem)
    assert set(families.FAMILIES) == set(LEAN_PROBLEMS)


def test_reindex_maps_old_labels_and_keeps_the_proof(tmp_path: Path) -> None:
    lib = tmp_path / "library"
    library.add("tsp", STATEMENT, VALID, source="old", library=str(lib))
    entries = json.loads((lib / "index.json").read_text())
    entries[0]["families"] = ["subtour of length 2 (arc pair)"]  # as written before 7 Dec
    (lib / "index.json").write_text(json.dumps(entries))
    (lib / "lemmas").mkdir()
    (lib / "lemmas" / "tsp.lean").write_text("noncomputable def nxt (n : ℕ) : ℕ := n\nlemma one_term : True := trivial\n")
    proof = (lib / "valid/tsp/old.lean").read_text().split(library.LABEL_END)[1]
    assert library.reindex(str(lib)) == 1 and library.reindex(str(lib)) == 0
    text = (lib / "valid/tsp/old.lean").read_text()
    assert text.split(library.LABEL_END)[1] == proof and "families:   2-cycle elimination\n" in text
    assert "labels:     subtour of length 2 (arc pair)" in text
    index = (lib / "index" / "tsp.md").read_text()
    assert "- def `nxt`" in index and index.count("one_term") == 1  # a shared lemma is not listed again as its own
    (lib / "index" / "tsp.md").unlink()  # a fresh clone: the .md files are not in git
    assert Path(library.index_path("tsp", str(lib))).read_text() == index
