# The exact stretch factor of planar Delaunay triangulations

Supplementary material to *Ramulus: A Multi-Agent System for Sustained Research, from First Idea to Closure* by Guanlin Mo, Kangke Cheng, and Hu Ding.

The worst-case Euclidean stretch factor of planar Delaunay triangulations is $C = 1.59349860184618149762\ldots$, specified by an explicit ODE shooting system. This folder contains two independent, self-contained proofs of this result, their Lean 4 (`v4.37.1`) formalizations, their numerical verification programs, and the problem packs used to launch both campaigns from published bounds.

| Folder | Proof | Document & verification |
|---|---|---|
| [`chains/`](chains/README.md) | Through chains of disks (also proves general-position realization with integer coordinates) | [`proof_chains.pdf`](chains/proof_chains.pdf), 56 pages; Lean 4 formalization and verification programs |
| [`direct/`](direct/README.md) | Directly on planar triangulations, without chains of disks | [`proof_direct.pdf`](direct/proof_direct.pdf), 50 pages; Lean 4 formalization and verification programs |
| [`problem_packs/`](problem_packs/README.md) | Campaign inputs launched from published bounds | Exact `problem.md`, `pack.json`, and published reference list for both routes |
| [`arxiv-v1/`](arxiv-v1/README.md) | The two proofs described in version 1 of the paper | [`proof_chains.pdf`](arxiv-v1/chains/proof_chains.pdf), 101 pages; [`proof_direct.pdf`](arxiv-v1/direct/proof_direct.pdf), 115 pages; Lean 4 formalizations and verification programs |

## Running the verification programs

Requires Python 3.11 or later, `python-flint` (Arb ball arithmetic), and `g++` with C++17 support (for the C++ integer-interval price-bridge check in `direct/`).

```bash
python3 -m pip install -r requirements.txt
bash verify_all.sh
```

The script runs the chains verifiers (`chains/verify_all.sh`) and both direct-proof verification suites (`direct/verify_all.sh`, about 5–6 minutes total on a 4-core machine). Each proof folder's `README.md` lists individual commands and section-by-section mappings.

## Checking the Lean 4 formalizations

Both Lean 4 projects use Lean `v4.37.1` and Mathlib `v4.37.1`. The Lean theorems take the numerical bounds as parameters, and the programs in `verification/` check these bounds.

```bash
cd chains/lean
lake exe cache get
lake --log-level=error build
python3 scripts/audit_lean.py --strict-final
```

Run the same commands inside `direct/lean` to verify the direct-proof formalization.
