#!/usr/bin/env bash
# Entry point for the Ramulus outer research loop: ./qloop.sh <command> (use -h for help).
DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
exec env PYTHONPATH="$DIR${PYTHONPATH:+:$PYTHONPATH}" python3 -m qloop "$@"
