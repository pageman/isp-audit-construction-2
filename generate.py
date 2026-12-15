#!/usr/bin/env python3
"""generate.py — emit the Challenge and the Solution of the third package.

One source of truth: the proposition list in props_c.py.  The statement and the docstring
of every proposition are emitted byte-identically into both files; the only difference is
the proof, which is a single sorry in the Challenge.
"""

from __future__ import annotations

import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from props_c import PROPS_C

HERE = os.path.dirname(os.path.abspath(__file__))
BT = chr(96)

HEADER_CHALLENGE = """/- IspAudit3/Challenge.lean — the construction-level consequences of the audit,
   stated for the Palomar Comparator.

   These propositions are the answer to the registry's editorial review of the second
   package: each one derives, from the audited construction's own one-step hypotheses,
   the input that the second package's propositions had assumed, and then runs the
   consequence on the derived input.

   The companion file @BT@IspAudit3/Solution.lean@BT@ states the same propositions with the
   same types and proves them.

   This file imports Mathlib only, and so does the Solution.  The audited development is
   not imported: the construction's hypotheses are spelled out here, and each of them is
   attributed to the audited paper and to the audited artifact in the README.

   The propositions are grouped as the audited construction groups them: the Fibers step,
   the Reach step, the Limit step, and the transfer between the audited paper's operator
   and the audited construction's operator. -/"""

HEADER_SOLUTION = """/- IspAudit3/Solution.lean — the construction-level consequences of the audit, proved.

   The statements and docstrings are byte-identical to those in @BT@IspAudit3/Challenge.lean@BT@;
   the proofs are ours.  The file imports Mathlib only, and so does the Challenge.

   Every proposition is a statement about the audited construction: its hypotheses are
   spelled out in the statement, so that the reader can check the consequence without
   taking the audited development on trust. -/"""

PREAMBLE = """
module

public import Mathlib

open Filter Topology
open scoped BigOperators

@[expose] public section

noncomputable section

namespace IspAudit3
"""

SPACES = """variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
"""

GROUPS = [
    ("Fibers", """
section Fibers

""" + SPACES, ["compose_square_sum", "compose_square_sum_prod", "compose_fixed_point",
              "fibers_input_derived", "fibers_mean_sq_derived", "fibers_chebyshev_derived"]),
    ("Reach", """
section Reach

""" + SPACES, ["reach_bound_from_multipliers", "reach_failure_excluded"]),
    ("Limit", """
section Limit

""" + SPACES, ["limit_convergence_from_tower", "limit_contradiction_from_tower"]),
    ("Transfer", """
section Transfer
""", ["transfer_equality_under_actual_hypotheses"]),
]

BY_NAME = {prop[0]: prop for prop in PROPS_C}


def render_prop(prop, is_challenge):
    name, doc, stmt, proof = prop
    doc = doc.replace("@BT@", BT)
    stmt = stmt.replace("@BT@", BT)
    proof = proof.replace("@BT@", BT)
    out = ["/--"]
    for line in doc.split("\n"):
        out.append(("  " + line).rstrip())
    out.append("-/")
    out.append(stmt + " :=")
    out.append("  by sorry" if is_challenge else proof)
    out.append("")
    return out


def render_file(header, is_challenge):
    out = [header.replace("@BT@", BT), PREAMBLE.rstrip("\n"), ""]
    for title, section_head, names in GROUPS:
        out.append(section_head.rstrip("\n"))
        out.append("")
        for name in names:
            out.extend(render_prop(BY_NAME[name], is_challenge))
        out.append("end %s" % title)
        out.append("")
    out.append("end IspAudit3")
    out.append("")
    return "\n".join(out)


def main():
    missing = [n for _, _, names in GROUPS for n in names if n not in BY_NAME]
    if missing:
        raise SystemExit("missing propositions: %s" % missing)
    challenge = render_file(HEADER_CHALLENGE, True)
    solution = render_file(HEADER_SOLUTION, False)
    os.makedirs(os.path.join(HERE, "IspAudit3"), exist_ok=True)
    with open(os.path.join(HERE, "IspAudit3", "Challenge.lean"), "w", encoding="utf-8") as fh:
        fh.write(challenge)
    with open(os.path.join(HERE, "IspAudit3", "Solution.lean"), "w", encoding="utf-8") as fh:
        fh.write(solution)
    names = []
    for _, _, group in GROUPS:
        for name in group:
            names.append("IspAudit3.%s" % name)
    config = {
        "challenge_module": "IspAudit3.Challenge",
        "solution_module": "IspAudit3.Solution",
        "theorem_names": names,
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    with open(os.path.join(HERE, "comparator.json"), "w", encoding="utf-8") as fh:
        json.dump(config, fh, indent=2, ensure_ascii=False)
        fh.write("\n")
    print("wrote Challenge.lean (%d lines), Solution.lean (%d lines), %d theorems"
          % (challenge.count("\n"), solution.count("\n"), len(names)))


if __name__ == "__main__":
    main()
