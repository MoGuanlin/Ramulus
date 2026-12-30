# Changelog

All notable changes to **Ramulux** are documented in this file.

## [1.2.0] - 2026-12-31

### Added
- New proofs of the exact stretch factor of planar Delaunay triangulations, through chains of disks (56 pages) and directly on triangulations (50 pages), each with a Lean 4 formalization and verification programs.
- The problem packs of the two campaigns.

### Changed
- The engine is in `engine/ramulus/`.
- The two proofs described in version 1 of the paper are in `delaunay-stretch-factor/arxiv-v1/`.

## [1.1.0] - 2026-12-28

### Added
- Lean 4 formalizations of the main theorems of the two proofs of the exact stretch factor, in `delaunay-stretch-factor/chains/lean/` and `delaunay-stretch-factor/direct/lean/`, and the programs `lean_hypotheses.py` that prove their numerical hypotheses with interval arithmetic.
- `delaunay-stretch-factor/verify_all.sh` runs the verification programs of both proofs with one command.
- `README.zh-CN.md`, the README in Chinese.
- `docs/`: from the paper to the code, the question loop, and its configuration.
- Release assets: `delaunay-stretch-factor.zip` with the two proofs, their Lean formalizations and their verification programs, and `ramulux-1.1.0.zip` with the system.

### Changed
- The system and the repository are now called Ramulux (枝索). The paper, the engine and its commands keep the earlier name, Ramulus.
- `delaunay-stretch-factor/` has one folder for each proof, `chains/` and `direct/`. Each folder holds the document, the Lean formalization and the verification programs of its proof.
- New README and figures. The detailed instructions have moved to `docs/`.

## [1.0.0] - 2026-12-26

### Added
- **Outer research loop (`qloop`)**: Parallel Survey → Screen → Sharpen question formulation, literature scouting, preliminary exploration, independent checker and second-stage auditor verification, four-judge rubric scoring with veto rules, blind human-review export/import, calibration, rescoring, and automated topic-pack preparation (`./qloop.sh topic`).
- **Inner research-tree engine (`engine/ramulus`)**: Standalone installable Python package (`ramulus` CLI) with read-only root orchestrator, role-gated MCP gateway, single-writer transactional engine, content-ledger and hash-chained audit logs, protocol rule ledger, BM25 workspace search, read-only web dashboard (`ramulus dashboard`), and the bundled `three_dim_emst` reference problem pack.
- **Topic pack (`topics/dt-llm`)**: Modular topic specification, domain map, and control questions on the topic of Section 4 of the paper, with an empty template for calibration examples.
- **Delaunay stretch factor supplementary package (`delaunay-stretch-factor/`)**: Proofs, verification programs, and documentation for the exact worst-case stretch factor of planar Delaunay triangulations.
- **Repository governance & CI**: Paper figures (`assets/`), paper-to-code map, `CITATION.cff`, `SECURITY.md`, `CONTRIBUTING.md`, structured issue templates, automated CI (`ci.yml`), and on-demand full proof verification (`verify-proofs-full.yml`).
