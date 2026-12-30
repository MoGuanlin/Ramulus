# The proofs of version 1 of the paper

The two proofs described in version 1 of the paper, with their Lean 4 formalizations and verification programs.

| Folder | Proof | Document |
|---|---|---|
| [`chains/`](chains/README.md) | Through chains of disks | [`proof_chains.pdf`](chains/proof_chains.pdf), 101 pages |
| [`direct/`](direct/README.md) | Directly on triangulations; also proves that no finite point set attains the supremum | [`proof_direct.pdf`](direct/proof_direct.pdf), 115 pages |

## Running the verification programs

The programs require Python 3.11 or later, `python-flint`, and `sympy`:

```bash
python3 -m pip install -r requirements.txt
bash verify_all.sh
```
