# Published References Provided to the Campaigns

The published papers that the two campaigns received, and the role of each in the two problems.

## Accepted baseline (`references/baseline/`)

| Key | Reference | Official source | Role in `chains/` | Role in `direct/` |
|---|---|---|---|---|
| `mcd` | **Mo, Cheng, and Ding (2026)** — Guanlin Mo, Kangke Cheng, and Hu Ding, *The Stretch Factor of Planar Delaunay Triangulations Is Nearly Determined* | [arXiv:2609.07979](https://arxiv.org/abs/2609.07979) | Accepted upper-bound baseline ($C_D \le 1.59485994$, disk-chain reduction Theorem 2.4, and potential criterion Theorem 3.9) | Non-direct benchmark and background reference only; does not set $U_D$, and its disk-chain transfer (Theorem 2.4) is explicitly forbidden |
| `xz11` | **Xia and Zhang (2011)** — Ge Xia and Liang Zhang, *Toward the Tight Bound of the Stretch Factor of Delaunay Triangulations*, Proc. 23rd CCCG (2011) | [CCCG 2011 PDF](https://cccg.ca/proceedings/2011/papers/paper57.pdf) | Accepted lower-bound baseline ($L_D = 1.5932$, Theorem 3) | Accepted lower-bound baseline ($L_D = 1.5932$, Theorem 3) |
| `bose11` | **Bose et al. (2011)** — Prosenjit Bose, Luc Devroye, Maarten Löffler, Jack Snoeyink, and Vishal Verma, *Almost All Delaunay Triangulations Have Stretch Factor Greater Than $\pi/2$* | [arXiv:1006.0291v1](https://arxiv.org/abs/1006.0291v1) | Accepted lower-bound baseline ($1.5810$ convex, $1.5846$ general) | Accepted lower-bound baseline and source of the classical direct upper-bound benchmark $4\sqrt{3}\pi/9 < 2.42$ ($U_D = 2.42$) |

## Optional background (`references/context/`)

- **`chains/`**: included a transcription of Snoeyink and Verma (FWCG 2012, two-page workshop abstract) and the public interval-arithmetic verification package accompanying Mo, Cheng, and Ding ([arXiv:2609.07979](https://arxiv.org/abs/2609.07979)).
