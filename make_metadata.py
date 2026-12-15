#!/usr/bin/env python3
"""make_metadata.py — emit formalization.yaml for the third package."""

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from props_c import PROPS_C  # noqa: E402

NL = chr(10)
NAMES = [p[0] for p in PROPS_C]

ALIGNMENT = [
    ("paper section 4 and the artifact's Tower.pyth: the construction's own one-step square-sum estimate, applied level by level; the sign string is a composition of level families",
     "compose_square_sum"),
    ("paper section 4: the composed sign string, indexed by the pair of level indices",
     "compose_square_sum_prod"),
    ("paper section 4, the Fibers step: each level family preserves the inclusion of the level below it, so the composition does too",
     "compose_fixed_point"),
    ("paper section 4 against the second package's Fibers group: the global bound and the fixed-vector identity of the composed family, derived from the level-wise hypotheses instead of assumed",
     "fibers_input_derived"),
    ("paper section 4, the Fibers step: the mean-square estimate, on the derived input",
     "fibers_mean_sq_derived"),
    ("paper section 4, the Fibers step: the Chebyshev count, on the derived input",
     "fibers_chebyshev_derived"),
    ("paper section 3 against paper section 4: Lemma 3.2's block dimension q (d + 1), with the artifact's qual_reach hypothesis 2 * q <= d; the multipliers hypothesis supplies the bound the proof consumes",
     "reach_bound_from_multipliers"),
    ("paper section 4 against the second package's reach_announcement_permits_failure: under the construction's own multipliers hypothesis the failing case d = 2 cannot occur once the block dimension has reached three",
     "reach_failure_excluded"),
    ("paper section 4, the Limit step, against the artifact's proj_tendsto: the convergence of delta_N is derived from the tower's geometric envelope",
     "limit_convergence_from_tower"),
    ("paper section 4, the Limit step: the construction's lower bound for the same sequence contradicts the derived convergence",
     "limit_contradiction_from_tower"),
    ("paper section 1 against the artifact's Minimal/Limit.lean: under the interface estimate with its vanishing envelope, stage compatibility, the dense union of the levels and the paper's own convergence hypothesis, the paper's operator is the construction's limit operator",
     "transfer_equality_under_actual_hypotheses"),
]

HEAD = """# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json
version: "v0.4"

project:
  name: "Consequences for an audited invariant-subspace construction, derived from the construction's own hypotheses"
  description: >-
    Eleven propositions about the audited construction itself, each of which derives the input
    that the second package of this audit had assumed. The audit of a claimed counterexample to
    the invariant subspace problem on l2 (a Mathur-Gupta preprint, arXiv:2612.12033) and of the
    Lean 4 artifact that accompanies it (anthropics/formal-math, isp-hilbert-spaces) produced,
    in a first package, ten scalar certificates, and in a second package, seventeen propositions
    about the construction. The registry's editorial review of the second package held that
    "the checked estimates and implications leave unresolved the construction-specific questions
    that would warrant a serious research note". This package is the response to that reading.
    The Fibers step's global square-sum bound and its fixed-vector identity are derived from the
    construction's level-wise one-step hypotheses, and the step's mean-square estimate and
    Chebyshev count are then run on the derived input. The Reach step's bound is supplied by
    the construction's own multipliers hypothesis, which excludes the failing case the second
    package exhibited. The Limit step's convergence is derived from the tower's geometric
    envelope, and the construction's lower bound then contradicts it. Under the artifact's
    actual interface hypotheses and the paper's own convergence hypothesis, the paper's operator
    is the construction's limit operator. Every hypothesis of the audited construction that a
    proposition uses is written out in the statement itself, and each is attributed to its
    place in the audited paper and in the audited artifact in README.md. These are audit
    propositions. They neither assert nor deny the audited theorem, and they do not formalize
    it.
  authors:
    - "Paul Pajo"
  responsible_maintainers:
    - "Paul Pajo"
  license: "CC-BY-SA-4.0"

repository:
  role: "substantive-development"

sources:
  - title: "A bounded operator on l2 without non-trivial closed invariant subspaces (the audited paper)"
    authors:
      - "Mathur"
      - "Gupta"
    id: "arXiv:2612.12033"
    type: "article"
    location: "sections 1, 3 and 4"
    relationship: "background"
    note: >-
      The paper under audit. These propositions are consequences about the construction the
      paper sets up: its Fibers step, its dimension bookkeeping, its Limit step and the
      identity by which its operator is pinned. The paper's theorem itself is not formalized
      here and is neither asserted nor denied.
    author_endorsement: "not-contacted"
  - title: "anthropics/formal-math, isp-hilbert-spaces (the audited Lean 4 artifact)"
    id: "https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces"
    type: "other"
    location: "Minimal/Lemma2.lean, Minimal/Lemma2Reach.lean, Minimal/Limit.lean, Minimal/Tower.lean"
    relationship: "background"
    license: "Apache-2.0"
    note: >-
      The Lean 4 development under audit. It is referenced as the subject of the audit, not
      as a dependency: no file of it is imported here, and the audited artifact is not
      redistributed in this repository. Each hypothesis these propositions use is written out
      in the statement, and its correspondence with the artifact is recorded in README.md.
    author_endorsement: "not-contacted"
  - title: "The construction-level propositions of this package (IspAudit3)"
    authors:
      - "Paul Pajo"
    id: "PACKAGE_URL"
    type: "original-proof"
    relationship: "other"
    note: >-
      The eleven propositions and their proofs are first presented by this formalization: no
      earlier formalization states them. They are audit statements about the audited
      construction, not claims of new mathematics, and they neither assert nor deny the
      audited theorem. They re-derive, at the level of the construction's own objects, facts
      that the second package of this audit took as hypotheses, independently, without
      importing that package or the audited artifact.
    author_endorsement: "not-contacted"

related_formalizations:
  - id: "https://github.com/pageman/isp-audit-construction/tree/9488ea75bd112817be5f36e969bd4654bfa392b2"
    relationship: "builds-on"
    note: >-
      The second package of the same audit: seventeen propositions about the construction,
      submitted to this registry on 15 December 2026, verified by the registry's own run, then
      reviewed and not registered. It is not replaced and not retracted. This package does not
      import it -- the Challenge imports Mathlib only -- and it answers the four objections of
      that review by deriving the inputs that package's propositions assumed.
  - id: "https://github.com/pageman/isp-audit-palomar/tree/96aacc76a6d683534762c29065c3b1885152d540"
    relationship: "builds-on"
    note: >-
      The first package of the same audit: ten scalar certificates, submitted to this registry
      on 14 December 2026, verified by the registry's own run, then reviewed and not registered.
      It is not replaced and not retracted; the ten certificates remain a citable part of the
      audit. This package does not import it, and does not repeat its scalar certificates.

classification:
  arxiv:
    - "math.FA"
  msc2020:
    - "47A05"

automation:
  methods:
    - method: "agent"
      models:
        - "MiniMax (M3)"
        - "Google Gemini (Neon)"
      framework: "MCode (MiniMax Code)"
      tool_setup: >-
        A Lean 4 toolchain (leanprover/lean4:v4.37.0-rc2) with Mathlib pinned at
        bcc06535f883616dc5bbe0d6717b96c876d316f6, the Lean kernel and the Palomar
        Comparator (lake comparator) for the mechanical check, and GitHub Actions running
        Palomar's own reusable preflight workflow (PalomarRegistry/PalomarSubmission at
        e54accd4d2753bddebc7a485cad6f6ca73ec6df5).
      prompting_notes: >-
        The propositions were written against the audited paper and the audited artifact by
        an AI system under human supervision, transcribed into the Challenge/Solution pair,
        and then checked mechanically; every statement was read against the audited material
        by the human author.
      cost:
        wall_time: "not separately metered"
      notes: >-
        The AI systems named above produced the statements, the proofs and the first drafts of
        the prose. They are not contributors and they are not the author of the mathematics;
        the human author is responsible for every statement, proof and claim here.
  spend_usd: "not separately metered"
  notes: >-
    A static checker, check_package.py, accompanies the project and verifies the local
    invariants (statement identity between the two files, the absence of unresolved sorries
    in the proof development, the Challenge's import closure, the Comparator configuration,
    the module headers and the licence and manifest pins). It cannot replace the kernel check;
    that is Palomar's preflight.

status:
  scope: >-
    Eleven propositions about the audited construction, in the four groups the construction
    itself has: the Fibers step, the Reach step, the Limit step, and the transfer between the
    audited paper's operator and the audited construction's operator. In each group the input
    that the second package's propositions assumed is derived here from the construction's own
    one-step hypotheses. Their statements use Mathlib's vocabulary only, because the registry
    requires the Challenge to import nothing outside Lean core and the allow-listed canonical
    repositories; each hypothesis of the audited construction is therefore written out in the
    statement, and its correspondence with the audited material is recorded in README.md.
  sorry_count: 0
  sorry_in_definitions: 0
  axioms:
    - "propext"
    - "Quot.sound"
    - "Classical.choice"
  main_results:
"""

TAIL_FIDELITY = """
fidelity:
  divergences: >-
    Every hypothesis of the audited construction that a proposition uses is written out in the
    statement, because a Challenge that named the audited artifact's definitions could not be
    audited independently of that artifact. The propositions are therefore stated about the
    construction's operators, its dimension recursion and its limit sequence, and not about
    the artifact's data structures. The dimension of a block is taken as data, with the
    correspondence recorded in README.md: the artifact derives finrank K = q from IsBlock t q
    by its own lemma IsBlock.finrank_eq, and the new block's dimension q (d + 1) is the
    statement of Lemma 3.2. The transfer proposition assumes the paper's own convergence
    hypothesis, because the artifact's operator is a strong limit and does not discharge it;
    the counterexample that would show that hypothesis is not implied by the artifact's
    interface hypotheses is not part of this package, and this submission does not claim it.
  claims: >-
    The propositions are consequences of hypotheses that are stated in the audited material.
    What this submission adds is the certificate form: the hypotheses written out explicitly
    and the consequences checked mechanically, in a vocabulary in which they can be checked
    independently of the audited artifact. Where mathematical novelty remains is unknown, and
    this submission does not claim it.

review:
  status: "not-yet-reviewed"
  reviewers: []
  notes: >-
    Every statement was read against the audited paper and the audited artifact by the human
    author, and the whole pair is checked mechanically by the Lean kernel and by Palomar's
    Comparator. No human has reviewed the mathematics. This is a new submission; the registry's
    editorial reviews of 14 and 15 December 2026 were of the two earlier packages, which were
    not registered. This package answers the four objections of the second review by deriving
    the inputs that package's propositions assumed, and it does not presume the outcome of its
    own review.

alignment:
  namespace: "IspAudit3"
  statements:
"""

TAIL_END = """
acknowledgements: >-
  Built on Mathlib (Apache-2.0) and the Lean 4 toolchain. The audited paper and the audited
  artifact are the subject of the audit, not dependencies: neither is imported or
  redistributed here. The AI systems MiniMax (M3) and Google Gemini (Neon) produced the
  statements, the proofs and the first drafts under human supervision; they are not
  contributors.
"""


def main():
    url = sys.argv[1] if len(sys.argv) > 1 else "https://github.com/pageman/isp-audit-construction-2"
    out = [HEAD]
    for name in NAMES:
        out.append(NL.join([
            '    - declaration: "IspAudit3.%s"' % name,
            '      file: "IspAudit3/Solution.lean"',
            '      sorry_count: 0',
            '      axioms: ["propext", "Quot.sound", "Classical.choice"]',
            '      comparator_config: "comparator.json"',
            '',
        ]))
    out.append(TAIL_FIDELITY)
    for source, name in ALIGNMENT:
        out.append(NL.join([
            '    - source: "%s"' % source.replace('"', "'"),
            '      lean: "IspAudit3.%s"' % name,
            '      module: "IspAudit3.Solution"',
            '      status: "proved"',
            '',
        ]))
    out.append(TAIL_END)
    text = "".join(out).replace("PACKAGE_URL", url)
    with open(os.path.join(HERE, "formalization.yaml"), "w", encoding="utf-8") as fh:
        fh.write(text)
    print("wrote formalization.yaml (%d bytes, %d main results)" % (len(text), len(NAMES)))


if __name__ == "__main__":
    main()
