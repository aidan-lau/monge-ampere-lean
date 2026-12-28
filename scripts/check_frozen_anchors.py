#!/usr/bin/env python3
"""Check the frozen statement files against `frozen-manifest.json`.

Run from anywhere: `python3 scripts/check_frozen_anchors.py`. It needs only the Python standard
library and does not run Lean. It checks that

* every definition file listed in the manifest has the recorded SHA-256 hash, and so does every
  definition a theorem depends on (`definition_closure`);
* in every listed theorem file, everything before and after the proof has the recorded hash;
* every such proof is one line, `by exact NAME x y z`, where `NAME` is the recorded proof, and the
  file imports the module of that proof;
* no Lean file of the library contains `sorry`, `admit`, `axiom` or `native_decide` outside
  comments and strings.

Exit code 0 when every check passes, 1 otherwise. Whether each statement says what the paper says
is not checked here, and the axioms of the built library are checked by `scripts/Audit.lean`.
"""
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MARKERS = ("FROZEN_ANCHOR_PREFIX_BEGIN", "FROZEN_ANCHOR_PROOF_BEGIN", "FROZEN_ANCHOR_PROOF_END",
           "FROZEN_ANCHOR_SUFFIX_BEGIN", "FROZEN_ANCHOR_SUFFIX_END")
FORBIDDEN = re.compile(r"(?<![\w.'])(sorry|admit|axiom|native_decide)(?![\w'])")
TOKEN = re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"', re.S)


def digest(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def read(path: Path) -> str:
    return path.read_bytes().decode("utf-8")


def code_only(text: str) -> str:
    """`text` without comments (block comments nest) and string literals."""
    out, depth, pos = [], 0, 0
    while match := TOKEN.search(text, pos):
        token, end = match.group(), match.end()
        if depth == 0:
            out.append(text[pos:match.start()] + " ")
        if token == "/-":
            depth += 1
        elif token == "-/":
            depth = max(depth - 1, 0)
        elif depth:
            end = match.start() + 1  # `--` and quotes mean nothing inside a block comment
        pos = end
    return "".join(out) + (text[pos:] if depth == 0 else "")


def check_theorem(anchor: dict, text: str) -> list[str]:
    positions = [text.find(marker) for marker in MARKERS]
    if positions != sorted(positions) or any(text.count(marker) != 1 for marker in MARKERS):
        return ["the FROZEN_ANCHOR markers must each occur once, in order"]
    start = text.index("\n", positions[1]) + 1
    stop = text.rfind("\n", 0, positions[2]) + 1
    prefix, body, suffix = text[:start], text[start:stop], text[stop:]
    errors = []
    if digest(prefix) != anchor["prefix_sha256"]:
        errors.append("the text before the proof does not match its recorded hash")
    if digest(suffix) != anchor["suffix_sha256"]:
        errors.append("the text after the proof does not match its recorded hash")
    proof = anchor["implementation"]
    if not re.fullmatch(rf"[ ]*by exact {re.escape(proof['export'])}(?: [^\W\d][\w']*)*\n", body):
        errors.append(f"the proof must be the single line `by exact {proof['export']} ...`")
    imports = re.findall(r"(?m)^(?:public )?import (\S+)$", code_only(prefix))
    if proof["module"] not in imports:
        errors.append(f"the file does not import {proof['module']}")
    return errors


def main() -> int:
    anchors = json.loads(read(ROOT / "frozen-manifest.json"))["anchors"]
    errors = []
    for key in ("id", "path", "export"):
        values = [anchor[key] for anchor in anchors]
        repeated = sorted({value for value in values if values.count(value) > 1})
        errors += [f"{value}: duplicate {key}" for value in repeated]
    for anchor in anchors:
        name = anchor["path"]
        if anchor["state"] != "SEALED":
            errors.append(f"{name}: state is not SEALED")
        if not (ROOT / name).is_file():
            errors.append(f"{name}: missing file")
            continue
        text = read(ROOT / name)
        if anchor["kind"] == "definition":
            if digest(text) != anchor["full_file_sha256"]:
                errors.append(f"{name}: the file does not match its recorded hash")
        else:
            errors += [f"{name}: {error}" for error in check_theorem(anchor, text)]
        for entry in anchor["definition_closure"]:
            path = ROOT / entry["path"]
            if not path.is_file() or digest(read(path)) != entry["sha256"]:
                errors.append(f"{name}: definition {entry['path']} does not match its recorded hash")
    files = [ROOT / "MongeAmpere.lean", *sorted((ROOT / "MongeAmpere").rglob("*.lean")),
             *sorted((ROOT / "scripts").rglob("*.lean"))]
    for path in files:
        for match in FORBIDDEN.finditer(code_only(read(path))):
            errors.append(f"{path.relative_to(ROOT).as_posix()}: `{match.group()}` is not allowed")
    for error in errors:
        print(f"- {error}", file=sys.stderr)
    print("FROZEN-ANCHOR GUARD " + ("FAILED" if errors else "OK"),
          f"({len(anchors)} anchors, {len(files)} files)")
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
