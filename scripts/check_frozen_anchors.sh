#!/usr/bin/env bash
# Shell wrapper; the check itself is the portable Python script.
exec python3 "$(dirname "$0")/check_frozen_anchors.py"
