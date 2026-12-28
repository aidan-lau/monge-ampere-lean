#!/usr/bin/env python3
"""Check that every Lean file of the library is a module of at most 1500 lines.

Run from anywhere: `python3 scripts/check_modules.py`. In a Lean module, `module` is the first word
after the opening comments. The check needs only the Python standard library and does not run Lean.
Exit code 0 when every file passes, 1 otherwise.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MAX_LINES = 1500
# Opening comments: `-- ...` lines and `/- ... -/` blocks (not nested, not documentation comments).
OPENING = re.compile(r"(?:\s+|--[^\n]*|/-(?![-!]).*?-/)*", re.S)


def main() -> int:
    files = [*sorted(ROOT.glob("*.lean")), *sorted((ROOT / "MongeAmpere").rglob("*.lean"))]
    errors = []
    for path in files:
        text = path.read_text(encoding="utf-8")
        name = path.relative_to(ROOT).as_posix()
        if not re.match(r"module\b", text[OPENING.match(text).end():]):
            errors.append(f"{name}: does not start with `module`")
        if (lines := len(text.splitlines())) > MAX_LINES:
            errors.append(f"{name}: {lines} lines, more than {MAX_LINES}")
    for error in errors:
        print(f"- {error}", file=sys.stderr)
    print(f"MODULE CHECK {'FAILED' if errors else 'OK'} ({len(files)} files)")
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
