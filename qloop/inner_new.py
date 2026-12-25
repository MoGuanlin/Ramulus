"""Create an engine campaign from a question file."""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("campaign")
    ap.add_argument("question")
    ap.add_argument("--overrides", required=True)
    ap.add_argument("--context", action="append", default=[])
    ap.add_argument("--baseline", action="append", default=[])
    ap.add_argument("--auto-approve", action="store_true")
    ap.add_argument("--no-start", action="store_true")
    ap.add_argument("--note", default="")
    a = ap.parse_args(argv)
    from ramulus.engine import Engine

    eng = Engine.create_from_question(a.campaign, Path(a.question).read_text(encoding="utf-8"), list(a.baseline),
                                      context=list(a.context), workspace_note=a.note,
                                      overrides=json.loads(a.overrides), auto_approve=bool(a.auto_approve))
    launched = [] if a.no_start else eng.tick(actor="operator")
    print(json.dumps({"campaign": str(eng.ws.root), "launched": launched}, default=str))
    return 0


if __name__ == "__main__":
    sys.exit(main())
