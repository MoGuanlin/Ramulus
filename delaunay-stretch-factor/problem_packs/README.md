# Problem Packs for the Two Proofs

This folder contains the exact problem statements (`problem.md`) and machine-readable problem packs (`pack.json`) provided to Ramulux when launching the two standalone campaigns from published bounds, together with the reference list ([`references.md`](references.md)).

| Pack | Starting upper bound $U_D$ | Starting lower bound $L_D$ | Route constraint |
|---|---|---|---|
| [`chains/`](chains/) | `1.59485994` (Mo, Cheng, and Ding 2026) | `1.5932` (Xia and Zhang 2011) | Disk-chain reduction and potential criterion permitted |
| [`direct/`](direct/) | `2.42` (Keil and Gutwin 1992) | `1.5932` (Xia and Zhang 2011) | Both upper and lower bounds must be proved directly on finite planar Delaunay triangulations, without multi-disk chains or circular-arc ladder models |

Both campaigns ran offline and used only the references listed in [`references.md`](references.md).

## Previewing rendered protocol files

Each `pack.json` conforms to the schema of [`engine/ramulus/problems/`](../../engine/ramulus/problems/README.md) and can be rendered offline with the vendored engine:

```bash
ramulus render --pack delaunay-stretch-factor/problem_packs/chains --out /tmp/preview-chains
ramulus render --pack delaunay-stretch-factor/problem_packs/direct --out /tmp/preview-direct
```
