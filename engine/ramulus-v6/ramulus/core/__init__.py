"""The state layer: research files in the protocol's own formats, plus engine state."""

from .workspace import Workspace, WorkspaceError

__all__ = ["Workspace", "WorkspaceError"]
