# Changelog

All notable changes to **Ramulus** are documented in this file.

## [Unreleased]

### Added
- `delaunay-stretch-factor/verify_all.sh` runs the 14 verification programs with one command.
- `docs/`: from the paper to the code, the question loop, and its configuration.

### Changed
- New README and figures. The detailed instructions have moved to `docs/`.

## [1.0.0] - 2026-12-26

### Added
- **Outer research loop (`qloop`)**: Parallel Survey → Screen → Sharpen question formulation, literature scouting, preliminary exploration, independent checker and second-stage auditor verification, four-judge rubric scoring with veto rules, blind human-review export/import, calibration, rescoring, and automated topic-pack preparation (`./qloop.sh topic`).
- **Inner research-tree engine (`engine/ramulus-v6`)**: Standalone installable Python package (`ramulus` CLI) with read-only root orchestrator, role-gated MCP gateway, single-writer transactional engine, content-ledger and hash-chained audit logs, 510-rule protocol ledger (299 code/permission-enforced + 211 prompt rules), BM25 workspace search, read-only web dashboard (`ramulus dashboard`), and the bundled `three_dim_emst` reference problem pack.
- **Topic pack (`topics/dt-llm`)**: Modular topic specification, domain map, and control questions, on the topic of Section 4 of the paper, with an empty template for calibration examples.
- **Delaunay stretch factor supplementary package (`delaunay-stretch-factor/`)**: Complete PDFs and LaTeX sources for both proofs of $C_D = U_\ast = 1.5934986\ldots$ (`proof_chains.pdf`, 101 pp.; `proof_direct.pdf`, 115 pp.), campaign problem statements (`problem_chains.md`, `problem_earlier.md`, `problem_direct.md`), published references index (`references.md`), and 14 interval-arithmetic and exact-symbolic verification programs.
- **Release `v1.0` download assets**: One-click downloads for `delaunay-stretch-factor.zip`, `proof_chains.pdf`, and `proof_direct.pdf`.
- **Repository governance & CI**: Added paper figures (`assets/`), Paper-to-Repository and Paper-to-Code maps, `CITATION.cff`, `SECURITY.md`, `CONTRIBUTING.md`, structured issue templates, automated CI (`ci.yml`), and on-demand full proof verification (`verify-proofs-full.yml`).
