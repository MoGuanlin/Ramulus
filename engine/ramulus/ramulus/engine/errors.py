"""The error types of the engine."""

from __future__ import annotations

from typing import Iterable, List


class EngineError(Exception):
    pass


class TransitionError(EngineError):
    def __init__(self, errors: Iterable[str] | str):
        self.errors: List[str] = [errors] if isinstance(errors, str) else list(errors)
        super().__init__("; ".join(self.errors))


class AuthorizationError(EngineError):
    pass


class IntegrityError(EngineError):
    pass
