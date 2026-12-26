# Configuration

The settings of the question loop are in [`config/loop.json`](../config/loop.json). They are copied to `runs/<name>/config.json` when a run is created, so later changes do not affect an existing run.

| Setting | Default | Meaning |
|---|---|---|
| `models.default` | `gpt-6.3-astra` | The model of every role. `models.<role>` sets the model of one role |
| `effort.<role>` | `max` | The reasoning effort of a role |
| `web_search.<role>`, `shell_network.<role>` | on, except the shell network of the judges | Whether a role can search the web, and whether its shell commands can use the network |
| `prices_usd_per_million_tokens` | two models | The prices and the estimated cost per task of each model |
| `parallel` | 4 | The number of tasks of the question loop that run at the same time |
| `loop.loops` | 9 | The number of loops. Each loop poses one question, and every fourth loop runs without the map of directions |
| `loop.rounds` | 0 | How often a loop can revise its question after the scoring. The option `--rounds` sets it for one run |
| `explorer_max_download_gb` | 20 | The amount of data that one first attempt should download at most |
| `sandbox_mode` | `workspace-write` | The Codex sandbox. In a container without user namespaces, use `danger-full-access`, and only there |
| `stop.stuck_minutes` | 60 | A task without any activity for this time is stopped |
| `budget.*` | `null` | Limits on cost and tasks. The options `--max-usd` and `--max-tasks` set them for one run |
| `inner.explore_with` | `both` | Who makes the first attempt: a single agent (`explorer`), a short campaign (`ramulus`), or both |
| `inner.probe_tasks` | 15 | The number of research tasks of a short campaign |
| `inner.parallel_probes` | 2 | The number of short campaigns that run at the same time |
| `inner.limits` | 4, 6, 1 | In a short campaign: the most agents at one time, the most open nodes, and the fewest open nodes |
| `inner.expand_limits` | 6, 10, 1 | The same limits in a full campaign |
| `inner.expand_auto_approve` | `false` | Whether a full campaign may start without your approval of the statement of the problem |

The roles are `proposer`, `scout`, `explorer`, `checker`, `judge`, `reviser` and `setup`.

## A campaign without the question loop

A campaign that you start with `ramulus new` does not read `config/loop.json`. Its models and limits are options of the command, for example `--model constructor=MODEL`, `--effort root=high`, `--max-children 4` and `--max-open-nodes 8`. The [usage guide](../engine/ramulus-v6/docs/USAGE.md) of the engine lists them.
