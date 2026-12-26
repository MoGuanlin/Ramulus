# The question loop

The question loop poses research questions on a topic, gives each question a first attempt, and scores the question together with the record of the attempt. It can also revise a question after the scoring. This page explains how to run it, how to limit its cost, and how to use it on your own topic. All commands start with `./qloop.sh`, and `./qloop.sh COMMAND --help` lists the options of a command.

## Set-up

You need Linux or macOS, Python 3.10 or later, and the [Codex CLI](https://github.com/openai/codex), version 0.177.1 or later. The question loop itself needs no Python packages.

```bash
cp config/secrets.env.example config/secrets.env   # then set CODEX_API_KEY in this file
chmod 600 config/secrets.env
./qloop.sh doctor          # check the files and the settings, without model calls
./qloop.sh doctor --live   # also check Codex, the sandbox and the network
```

The agents of a campaign read the key only from `config/secrets.env`, which git ignores. If you run without campaigns (`--explore-with explorer`), you can set `CODEX_API_KEY` in the environment instead. Commands that an agent runs can also read the file, so use a key with a [spending limit](https://developers.openai.com/api/docs/guides/spend-limits). [SECURITY.md](../SECURITY.md) explains how to isolate the agents.

On macOS, a task counts as stuck when its log files and its folder do not change. Set `stop.stuck_minutes` in `config/loop.json` to a larger value, for example 180, or to `null`, so that long silent turns of the model are not stopped.

## Plan a run and limit its cost

```bash
./qloop.sh plan --loops 1   # print the tasks and the estimated cost, start nothing
```

The estimates come from the prices and the cost per task in `config/loop.json`. No spending limit is set by default. The option `--max-usd` pauses a run when it reaches the limit, and running the same command again with a higher limit continues the run.

To change the model, set `models.default` in `config/loop.json`. You can use any model that your Codex CLI supports, once you add its prices to `prices_usd_per_million_tokens`.

## Run it

```bash
./qloop.sh run --name demo --loops 2 --max-usd 300
./qloop.sh status --name demo            # progress, running tasks and cost
./qloop.sh leaderboard --name demo       # the questions in the order of their scores
./qloop.sh show L01 --name demo          # the candidate questions of loop 1
./qloop.sh show Q001 --name demo         # the full record of a question
```

A run prints its plan and asks for your confirmation before it starts. If a run is interrupted, the same command continues it, and finished tasks are not repeated. The option `--explore-with` chooses who makes the first attempt: a single agent (`explorer`), a short campaign (`ramulus`), or both (`both`, the default). Questions that call for an experiment are always attempted by a single agent.

The settings, the prompts and the topic pack are copied into `runs/<name>/` when a run is created, so later changes do not affect it.

## Let a loop revise its question

```bash
./qloop.sh run --name demo --loops 2 --rounds 1 --max-usd 600
```

With `--rounds 1`, each loop can revise its question once after the judges have scored it. An agent reads the question, the record of its first attempt and the reasons that the judges gave for their scores. If the question is still open, the agent changes what the judges criticized most. If the question has already been answered, the agent asks a larger question that the answer brings within reach. The agent can also end the loop without a revision. The revised question passes through the literature search, the first attempt, the checks and the scoring again, and the earlier question keeps its record and its score.

Revision is off by default, because one revision nearly doubles the estimated cost of a loop. To revise the questions of a run that has already finished, run the same command again with `--rounds 1`.

## Use your own topic

```bash
cp topics/_brief-template.md my-brief.md   # describe the topic in one or two paragraphs
./qloop.sh topic --name my-topic --brief my-brief.md
./qloop.sh run --name my-run --topic my-topic --loops 1 --max-usd 150
```

The command `topic` prepares a topic pack in `topics/my-topic/`. It surveys the literature and writes a map of the topic, and it writes control questions with known outcomes. The option `--attach` adds papers or notes. Read `topics/my-topic/setup/REPORT.md` before you start a run: it states how your description was interpreted. [topics/README.md](../topics/README.md) describes the files of a topic pack and how to write one by hand.

## Continue a question in a full campaign

```bash
# show the statement of the problem
./qloop.sh expand --name demo --qid Q001

# approve the statement and start the campaign
./qloop.sh expand --name demo --qid Q001 --approve --by alice --max-usd 200

# summarize all campaigns of the run
./qloop.sh inner --name demo
```

If the first attempt included a short campaign, the full campaign continues it. Otherwise the first command lets an agent draft the statement of the problem and stops for your review. The option `--revise` asks for a new draft, and `--baseline` adds papers that the campaign accepts as proved. A full campaign has no estimate and no limit by default, so set `--max-usd` or `--tasks`.
