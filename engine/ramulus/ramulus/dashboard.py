"""A read-only web dashboard for a campaign (standard library only)."""

from __future__ import annotations

import json
import re
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any, Dict
from urllib.parse import parse_qs

from .core import frontmatter, journal
from .core.schema import JOB_PROCESSED
from .engine.engine import Engine

PAGE = Path(__file__).with_name("dashboard.html")
JOURNAL_LIMIT = 1000

PUBLIC_JOB_FIELDS = ("job_id", "kind", "identity", "target", "state", "selector_id", "revision", "deliverable",
                     "selection_mode", "route_position",
                     "writable", "reason", "supersedes", "superseded_by", "model", "effort", "launched_at",
                     "ended_at", "outcome", "attempts", "submitted_at", "processed_at", "result", "violations",
                     "notes")


def public_jobs(engine: Engine) -> list[Dict[str, Any]]:
    rows = [{k: getattr(job, k) for k in PUBLIC_JOB_FIELDS} for job in engine.jobs()]
    missing = {}
    for row in rows:
        if row["state"] == JOB_PROCESSED and row["submitted_at"]:
            row["outcome"] = row["outcome"] or "submitted"
            if not row["ended_at"]:
                missing[row["job_id"]] = row

    if missing:
        for event in journal.read(engine.ws.journal):
            if event["event"] != "job_exited" or event.get("outcome") != "submitted":
                continue
            row = missing.get(event["job_id"])
            if row and event["at"] >= row["submitted_at"]:
                row["ended_at"] = event["at"]
                del missing[event["job_id"]]
                if not missing:
                    break
    return rows


def make_handler(engine: Engine):
    class Handler(BaseHTTPRequestHandler):
        def log_message(self, fmt: str, *args: Any) -> None:
            pass

        def _send(self, status: int, body: bytes, content_type: str) -> None:
            self.send_response(status)
            self.send_header("Content-Type", content_type)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)

        def _json(self, data: Dict[str, Any], status: int = 200) -> None:
            self._send(status, json.dumps(data, default=str).encode(), "application/json")

        def do_GET(self) -> None:  # noqa: N802
            path, _, query = self.path.partition("?")
            try:
                if path == "/":
                    self._send(200, PAGE.read_bytes(), "text/html; charset=utf-8")
                elif path == "/api/status":
                    self._json(engine.status())
                elif path == "/api/jobs":
                    self._json({"jobs": public_jobs(engine)})
                elif path == "/api/journal":
                    limit = parse_qs(query).get("limit", ["100"])[0]
                    limit = min(max(int(limit), 1), JOURNAL_LIMIT) if limit.isdigit() else 100
                    self._json({"events": journal.tail(engine.ws.journal, limit)})
                elif path == "/api/report":
                    from .report import campaign_report
                    self._send(200, campaign_report(engine).encode(), "text/markdown; charset=utf-8")
                elif path == "/api/tree":
                    tree = engine.ws.tree_md
                    self._json({"text": tree.read_text(encoding="utf-8") if tree.is_file() else ""})
                elif re.fullmatch(r"/api/node/N\d{4}", path):
                    node = engine.ws.node_path(path.rsplit("/", 1)[1])
                    if node.is_file():
                        text = node.read_text(encoding="utf-8")
                        try:
                            raw, body = frontmatter.split(text)
                            meta = frontmatter.load(raw)
                        except ValueError:
                            meta, body = {}, text
                        self._json({"text": text, "meta": meta, "body": body})
                    else:
                        self._json({"error": "no such node"}, 404)
                else:
                    self._json({"error": "not found"}, 404)
            except Exception as exc:
                self._json({"error": f"{type(exc).__name__}: {exc}"}, 500)

    return Handler


def serve(engine: Engine, host: str = "127.0.0.1", port: int = 8765) -> None:
    server = ThreadingHTTPServer((host, port), make_handler(engine))
    print(f"Ramulus dashboard on http://{host}:{server.server_address[1]}/ (read-only; Ctrl-C to stop)")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()
