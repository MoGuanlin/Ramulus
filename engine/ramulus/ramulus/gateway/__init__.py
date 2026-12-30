"""The role-gated MCP gateway: every agent's only write path into the campaign."""

from .roles import ROLE_TOOLS, tools_for
from .server import build_server

__all__ = ["ROLE_TOOLS", "tools_for", "build_server"]
