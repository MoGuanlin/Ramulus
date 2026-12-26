# Security Policy

## Reporting a Vulnerability

If you discover a security vulnerability in **Ramulus** (such as sandbox escape, unintended credential exposure, command injection, or protocol-enforcement bypass in `qloop` or `engine/ramulus-v6`), please report it responsibly rather than opening a public issue:

- **Preferred:** Use GitHub's [Private Vulnerability Reporting](https://github.com/MoGuanlin/Ramulus/security/advisories/new) on this repository.
- **Email:** Contact the authors at `moguanlin@mail.ustc.edu.cn` or `huding@ustc.edu.cn` with `[Ramulus Security]` in the subject line.

Please include the affected component (`qloop` or `engine/ramulus-v6`), OS and Codex CLI version, reproduction steps, and potential impact. We will acknowledge receipt and coordinate disclosure as quickly as possible.

## Operational Security Guidance

Ramulus orchestrates autonomous coding agents (`codex`) that execute shell commands, write scripts, and download datasets or references. Treat every campaign workspace as untrusted code execution and follow these precautions:

1. **Use an isolated container or VM.** Run long research campaigns inside a dedicated Linux container or VM that does **not** mount personal SSH keys, cloud credentials, browser profiles, or unrelated repositories.
2. **Use a spend-limited API key.**
   - Store `CODEX_API_KEY` in `config/secrets.env` with `chmod 600 config/secrets.env` (this file is git-ignored).
   - When the inner engine (`engine/ramulus-v6`) is enabled (default: `inner.explore_with: "both"`), child processes read `CODEX_API_KEY` from `config/secrets.env`, and agent commands that can access that path may also read it. Always provision a dedicated key with a strict [API spend limit](https://developers.openai.com/api/docs/guides/spend-limits).
   - If you run only the outer explorer (`--explore-with explorer`), you can export `CODEX_API_KEY` in the environment instead of writing `config/secrets.env` (note `hide_api_key_from_commands: true` in `config/loop.json`).
3. **Keep sandboxing enabled.**
   - Keep `sandbox_mode: "workspace-write"` (the default) whenever Linux user namespaces are available.
   - Only use `danger-full-access` inside an already isolated container or VM without host privileges or sensitive mounts.
   - Verify write confinement before long runs with `./qloop.sh doctor --live` and `ramulus doctor`.
4. **Always set explicit run budgets.**
   - `budget.max_usd` and `budget.max_tasks` default to `null` (unlimited). Always pass `--max-usd` (and `--tasks` on expansions) to bound API spending, and keep `explorer_max_download_gb` sized appropriately for your disk.
5. **Control network access when needed.**
   - In `config/loop.json`, `web_search` and `shell_network` can be disabled per role; for standalone inner-engine campaigns, pass `--no-child-network` to `ramulus new` so child shells have no network access.
