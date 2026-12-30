"""A minimal, dependency-free MCP server over stdio (newline-delimited JSON-RPC 2.0)."""

from __future__ import annotations

import json
import sys
import traceback
from typing import IO, Any, Callable, Dict, List, Optional

SUPPORTED_VERSIONS = ("2025-06-18", "2025-03-26", "2024-11-05")

PARSE_ERROR = -32700
INVALID_REQUEST = -32600
METHOD_NOT_FOUND = -32601
INVALID_PARAMS = -32602
INTERNAL_ERROR = -32603


class ToolFailure(Exception):
    def __init__(self, errors: List[str] | str):
        self.errors = [errors] if isinstance(errors, str) else list(errors)
        super().__init__("; ".join(self.errors))


class Server:
    def __init__(self, name: str, version: str, tools: List[Any], *, instructions: str = "",
                 call_log: Optional[Callable[[str, bool, Optional[str]], None]] = None):
        self.name = name
        self.version = version
        self.tools = {tool.name: tool for tool in tools}
        self.instructions = instructions
        self.call_log = call_log

    def handle(self, message: Any) -> Optional[Dict[str, Any]]:
        if not isinstance(message, dict) or message.get("jsonrpc") != "2.0" or "method" not in message:
            if isinstance(message, dict) and "id" in message and ("result" in message or "error" in message):
                return None
            return _error(message.get("id") if isinstance(message, dict) else None, INVALID_REQUEST, "invalid request")
        method = message["method"]
        msg_id = message.get("id")
        params = message.get("params") or {}
        is_notification = "id" not in message
        try:
            if method == "initialize":
                result = self._initialize(params)
            elif method == "ping":
                result = {}
            elif method == "tools/list":
                result = {"tools": [tool.describe() for tool in self.tools.values()]}
            elif method == "tools/call":
                result = self._call(params)
            elif method.startswith("notifications/"):
                return None
            else:
                return None if is_notification else _error(msg_id, METHOD_NOT_FOUND, f"method not found: {method}")
        except _RpcError as exc:
            return None if is_notification else _error(msg_id, exc.code, exc.message)
        except Exception as exc:
            return None if is_notification else _error(msg_id, INTERNAL_ERROR, f"{type(exc).__name__}: {exc}")
        return None if is_notification else {"jsonrpc": "2.0", "id": msg_id, "result": result}

    def _initialize(self, params: Dict[str, Any]) -> Dict[str, Any]:
        requested = params.get("protocolVersion")
        version = requested if requested in SUPPORTED_VERSIONS else SUPPORTED_VERSIONS[0]
        result = {"protocolVersion": version, "capabilities": {"tools": {"listChanged": False}},
                  "serverInfo": {"name": self.name, "version": self.version}}
        if self.instructions:
            result["instructions"] = self.instructions
        return result

    def _call(self, params: Dict[str, Any]) -> Dict[str, Any]:
        name = params.get("name")
        args = params.get("arguments") or {}
        if not isinstance(args, dict):
            raise _RpcError(INVALID_PARAMS, "arguments must be an object")
        tool = self.tools.get(name)
        if tool is None:
            return _tool_result({"ok": False, "errors": [f"no tool named {name!r} is available to this role"]}, True)
        try:
            missing = [key for key in tool.schema.get("required", []) if key not in args]
            if missing:
                raise ToolFailure([f"missing required argument {key!r}" for key in missing])
            unknown = sorted(set(args) - set(tool.schema.get("properties", {})))
            if unknown:
                raise ToolFailure([f"unknown argument {key!r}" for key in unknown])
            value = tool.handler(args)
            self._log(name, True, None)
            return _tool_result(value, False)
        except ToolFailure as exc:
            self._log(name, False, str(exc))
            return _tool_result({"ok": False, "errors": exc.errors}, True)

    def _log(self, name: str, ok: bool, error: Optional[str]) -> None:
        if self.call_log:
            try:
                self.call_log(name, ok, error)
            except Exception:
                pass

    def serve(self, stdin: IO[str] = sys.stdin, stdout: IO[str] = sys.stdout) -> None:
        for line in stdin:
            line = line.strip()
            if not line:
                continue
            try:
                message = json.loads(line)
            except ValueError:
                _write(stdout, _error(None, PARSE_ERROR, "parse error"))
                continue
            if isinstance(message, list):
                replies = [r for r in (self.handle(m) for m in message) if r is not None]
                if replies:
                    _write(stdout, replies)
                continue
            reply = self.handle(message)
            if reply is not None:
                _write(stdout, reply)


class _RpcError(Exception):
    def __init__(self, code: int, message: str):
        self.code, self.message = code, message
        super().__init__(message)


def _tool_result(value: Any, is_error: bool) -> Dict[str, Any]:
    text = value if isinstance(value, str) else json.dumps(value, indent=2, ensure_ascii=False, default=str)
    return {"content": [{"type": "text", "text": text}], "isError": is_error}


def _error(msg_id: Any, code: int, message: str) -> Dict[str, Any]:
    return {"jsonrpc": "2.0", "id": msg_id, "error": {"code": code, "message": message}}


def _write(stdout: IO[str], payload: Any) -> None:
    stdout.write(json.dumps(payload, ensure_ascii=False, default=str) + "\n")
    stdout.flush()


def log_exception(stream: IO[str] = sys.stderr) -> None:
    traceback.print_exc(file=stream)
