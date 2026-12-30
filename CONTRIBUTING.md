# Contributing to Ramulux

Thank you for your interest in **Ramulux**! We welcome bug reports, documentation improvements, new topic packs, and problem packs.

## Ways to Contribute

- **Bug reports & system issues:** Open an issue using the [Bug Report](.github/ISSUE_TEMPLATE/bug_report.yml) template.
- **Topic packs & problem packs:** Follow [topics/README.md](topics/README.md) for outer-loop topic packs and [engine/ramulus/docs/USAGE.md](engine/ramulus/docs/USAGE.md) for standalone inner-engine problem packs.
- **Pull requests:** Fork the repository, create a feature branch off `main`, make focused changes, and run the local checks below before opening a PR.

## Repository Invariants

Please preserve these design invariants in all pull requests:

1. **Zero third-party runtime dependencies:** Both `qloop/` and `engine/ramulus/` must run on Python 3.10+ using the Python standard library only.
2. **Engine integrity hash (`engine/ENGINE.json`):** `qloop` verifies the vendored inner engine against `engine/ENGINE.json`. If you modify any file under `engine/ramulus/ramulus/`, update `engine/ENGINE.json` (`tree_hash` and `files`) so the vendored-engine check continues to pass.
3. **Rule-ledger coverage (`rules.json`):** Every rule in `engine/ramulus/ramulus/protocol/rules.json` with tier `code` or `permission` must map to at least one enforcement mechanism (`ramulus rules` reports `0` unenforced code/permission rules).
4. **Proof verification immutability:** Do not modify files under `delaunay-stretch-factor/chains/` or `delaunay-stretch-factor/direct/` unless fixing a verified issue, in which case `delaunay-stretch-factor/verify_all.sh` and the Lean `audit_lean.py --strict-final` checks must pass without error.
5. **Executable scripts and LF line endings:** Keep `qloop.sh` executable (`chmod +x qloop.sh`) and use LF (`\n`) line endings across all source, script, and documentation files.
6. **Never commit secrets or run outputs:** Keep `config/secrets.env` and `runs/` untracked (both are in `.gitignore`).

## Local Verification Before Opening a PR

On Linux or macOS (Python 3.10+):

```bash
# 1. Shell & Python syntax checks
test -x qloop.sh && bash -n qloop.sh
python3 -m compileall -q qloop engine/ramulus

# 2. Outer-loop offline checks (no API calls)
./qloop.sh --help
./qloop.sh prompts
./qloop.sh plan --loops 2

# 3. Inner-engine editable install & offline checks
python3 -m pip install -e engine/ramulus
ramulus --help
ramulus rules
ramulus render --pack engine/ramulus/problems/three_dim_emst --out /tmp/ramulus-render-check
```

If your PR touches `delaunay-stretch-factor/`, also run the full verification suite documented in [delaunay-stretch-factor/README.md](delaunay-stretch-factor/README.md) (Python 3.11+, `python-flint`, and `g++` with C++17 support).

## License

By contributing to Ramulux, you agree that your contributions will be licensed under the [Apache License 2.0](LICENSE).
