#!/usr/bin/env python3
"""extract_props.py — turn the two verified scratch files into the proposition list of the
third package.

The scratch files /workspace/pal2env/scratch_strength.lean and
/workspace/pal2env/scratch_transfer.lean were compiled against Mathlib with zero errors
before this script ran; they are the source of truth for the statements and for the
proofs of the third package.  This script extracts, for every proposition, the docstring,
the statement and the proof, and writes props_c.py.
"""

from __future__ import annotations

import os
import re
import sys
import textwrap

HERE = os.path.dirname(os.path.abspath(__file__))
SOURCES = [
    ("/workspace/pal2env/scratch_strength.lean", "IspAudit3"),
    ("/workspace/pal2env/scratch_transfer.lean", "IspAudit3T"),
]

BLOCK_RE = re.compile(r"/--(.*?)-/\s*(theorem\s+([A-Za-z_][A-Za-z0-9_']*).*?)(?=\n/--|\nend\s|\Z)", re.S)


def read(path):
    with open(path, encoding="utf-8") as handle:
        return handle.read()


def as_literal(text, indent=""):
    """A Python literal for text, triple-quoted when that is safe."""
    if '"""' in text or text.endswith("\\") or "\\" in text:
        raise SystemExit("unsafe literal, needs escaping by hand")
    return '"""' + text + '"""'


def main():
    props = []
    for path, _namespace in SOURCES:
        text = read(path)
        for match in BLOCK_RE.finditer(text):
            doc, block, name = match.group(1), match.group(2), match.group(3)
            index = block.index(":= by")
            stmt = block[:index].rstrip()
            proof = "by" + block[index + 5:]
            doc_body = textwrap.dedent(doc).strip("\n")
            doc_body = doc_body.replace(chr(96), "@BT@")
            stmt = stmt.replace(chr(96), "@BT@")
            proof = proof.replace(chr(96), "@BT@")
            props.append((name, doc_body, stmt, proof))
    out = [
        "# props_c.py — the propositions of the third package.",
        "#",
        "# Each entry is (name, docstring, statement, proof); the statement and the docstring",
        "# are emitted byte-identically into the Challenge and into the Solution.  @BT@ stands",
        "# for a backtick and is turned into one by the generator.",
        "#",
        "# The propositions are the construction-level ones the registry's reviewer asked for:",
        "# each one derives, from the audited construction's own one-step hypotheses, the input",
        "# that the second package had assumed.",
        "",
        "PROPS_C = [",
    ]
    for name, doc, stmt, proof in props:
        out.append("(")
        out.append(as_literal(name))
        out.append(",")
        out.append(as_literal(doc))
        out.append(",")
        out.append(as_literal(stmt))
        out.append(",")
        out.append(as_literal(proof))
        out.append("),")
    out.append("]")
    out.append("")
    with open(os.path.join(HERE, "props_c.py"), "w", encoding="utf-8") as handle:
        handle.write("\n".join(out))
    print("extracted %d propositions" % len(props))
    for name, _, _, _ in props:
        print("   ", name)


if __name__ == "__main__":
    main()
