"""The tools that each role receives."""

from __future__ import annotations

from typing import Callable, Dict, List

from .tools import (Context, Tool, assignment_tools, checker_tools, constructor_tools, read_tools,
                    root_tools, selector_tools, setup_tools)

ROLE_TOOLS: Dict[str, List[Callable[[Context], List[Tool]]]] = {
    "root": [read_tools, root_tools],
    "route_selector": [assignment_tools, read_tools, selector_tools],
    "constructor": [assignment_tools, read_tools, constructor_tools],
    "checker": [assignment_tools, read_tools, checker_tools],
    "problem_setup": [assignment_tools, read_tools, setup_tools],
    "observer": [read_tools],
}
CHILD_ROLES = ("route_selector", "constructor", "checker", "problem_setup")


def tools_for(ctx: Context) -> List[Tool]:
    builders = ROLE_TOOLS.get(ctx.role, ROLE_TOOLS["observer"])
    tools: List[Tool] = []
    for build in builders:
        tools.extend(build(ctx))
    return tools
