# Library of checked Lean proofs

Every proof of a cut that Lean accepted (`src/proving/certificate.py`), kept so that later
provers can reuse its definitions and lemmas. Filled by `src/prove_cut.py` after each proof, or
from the earlier proofs with `cd src && ../.venv/bin/python -m proving.library --rebuild`.

    valid/<problem>/<name>.lean   theorem cut_valid : formulation.ValidCut Cut   (every feasible point satisfies the cut)
    safe/<problem>/<name>.lean    theorem cut_safe  : formulation.SafeCut Cut    (an optimal point satisfies the cut)
    lemmas/<problem>.lean         the lemmas many proofs share, one file per problem that compiles (kept by hand)
    index/<problem>.md            generated, what a prover reads: shared lemmas, proofs by cut family
    INDEX.md                      generated: the table of contents
    index.json                    every entry, for programs (`python -m proving.library --reindex` writes the .md files)

Each file is the complete `CutProof.lean` that compiled (header, frozen statement, proof), with
a label block at the top: cut families (the fixed list of `src/proving/families.py`), proof techniques, summary (written by an LLM from the
statement and the proof), and the lemmas, size, prover and source taken from the text.

For a prover: read `index/<problem>.md`, start from `lemmas/<problem>.lean`, open a proof of the same family, and
COPY the definitions and lemmas you need into your own file. Final proofs may import only
Mathlib, so a library file is never imported. Nobody has yet reviewed the statements against
the Python code: a library proof certifies its Lean statement, not necessarily the cut's code.
