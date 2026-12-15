# isp-audit-construction-2

Eleven propositions about the audited construction itself, each of which **derives** the input
that the second package of this audit had assumed, stated in Mathlib's vocabulary, proved in
Lean 4, and offered to the [Palomar](https://palomar-registry.org) registry as a
Challenge/Solution pair.

This is the **third** package of the audit of a claimed counterexample to the invariant subspace
problem on l2. The second package, `pageman/isp-audit-construction`, submitted at commit
9488ea75bd112817be5f36e969bd4654bfa392b2, carried seventeen propositions about the
construction; the registry's editorial review of 15 December 2026 held that "the checked
estimates and implications leave unresolved the construction-specific questions that would
warrant a serious research note", and did not register it. This package is the response to
that reading: each proposition here starts from the audited construction's **own one-step
hypotheses** and derives what the second package had taken as an input.

## What is audited

* **The paper** — Mathur and Gupta, *A bounded operator on l2 without non-trivial closed
  invariant subspaces*, arXiv:2612.12033.
* **The artifact** — Anthropic's Lean 4 formalization anthropics/formal-math, directory
  isp-hilbert-spaces, at commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b (Apache-2.0).
* **The audit** — the formalization-audit-isp bundle, and the paper *Auditing AI-generated
  Lean 4 formalizations*, Zenodo record
  [10.5281/zenodo.25217583](https://doi.org/10.5281/zenodo.25217583).

## Why this package exists

The registry's editorial review of the second package (reviewer `codex:gpt-6.2-sol`, reviewed
2026-12-15T04:59:19Z) made four specific objections, one per construction group. Each is
answered here by deriving the input rather than assuming it.

| reviewer's comment | what it asked for | the propositions here |
|---|---|---|
| Fibers: "The Fibers declarations assume the averaged square-norm bound and the fixed-vector identities for an arbitrary family of operators. … The audit question is whether the particular compositions used in the construction satisfy those input estimates across the levels. A construction-level certificate would need to derive those estimates for the stated compositions from the cited one-step hypotheses …" | derive the composed family's bound and fixed-vector identity from the level-wise hypotheses | `compose_square_sum`, `compose_square_sum_prod`, `compose_fixed_point`, `fibers_input_derived`, `fibers_mean_sq_derived`, `fibers_chebyshev_derived` |
| Reach: "This leaves open the question that matters for the construction, namely whether Lemma 3.2 permits choosing blocks large enough for Reach at every level. A substantive audit result would establish that the stronger choice is available under the construction's hypotheses or exhibit a stage satisfying the relevant hypotheses where the required choice fails" | show the stronger choice is available, or exhibit a failing stage | `reach_bound_from_multipliers`, `reach_failure_excluded` |
| Limit: "The Limit declarations assume convergence of delta_N to zero and, in the contradiction statements, assume the respective lower bounds. … A substantive certificate of this step would derive those inputs from the relevant construction hypotheses" | derive the convergence from the tower's own estimates | `limit_convergence_from_tower`, `limit_contradiction_from_tower` |
| Transfer: "The README describes the artifact's limit as strong, and the checked implication leaves open whether the actual interface estimates identify that limit with the paper's operator. … To establish a consequence for the audited transfer, a certificate would need to derive equality under the actual interface and convergence hypotheses or demonstrate insufficiency with a counterexample satisfying those hypotheses" | derive equality under the actual interface and convergence hypotheses | `transfer_equality_under_actual_hypotheses` |

The fourth comment offered **two** alternatives: derive equality under the actual interface and
convergence hypotheses, **or** demonstrate insufficiency with a counterexample satisfying those
hypotheses. This package delivers the first. The second alternative — an explicit
infinite-dimensional counterexample showing that a strong limit is not a norm limit — is not
part of this package, and this README does not claim it.

## The propositions

The audited construction has four steps; so does this package.

| # | declaration | what it establishes, about the construction |
|---|---|---|
| 1 | IspAudit3.compose_square_sum | two level families, each with the construction's own one-step square-sum estimate, compose to a family with the product constant: the global bound is a consequence of the level-wise bounds, not an independent assumption |
| 2 | IspAudit3.compose_square_sum_prod | the same composition in the product-indexed form the construction's sign strings have |
| 3 | IspAudit3.compose_fixed_point | the composed family preserves the inclusion of the level below it: the fixed-vector identity survives composition |
| 4 | IspAudit3.fibers_input_derived | **the input the second package assumed**: the composed family's global square-sum bound and its fixed-vector identity, both derived from the two one-step hypotheses and the level-preservation hypotheses |
| 5 | IspAudit3.fibers_mean_sq_derived | the Fibers step's mean-square estimate, now resting on the derived input |
| 6 | IspAudit3.fibers_chebyshev_derived | the Fibers step's Chebyshev count, now resting on the derived input |
| 7 | IspAudit3.reach_bound_from_multipliers | the construction's multipliers hypothesis (`2 q <= d`, with the recursion `q (n+1) = q n * (d n + 1)` read as the block-dimension recursion) supplies exactly the bound the Reach argument consumes, at every level, and the dimensions grow at least like 3^n |
| 8 | IspAudit3.reach_failure_excluded | consequently the failure case the second package exhibited (`d = 2`) cannot occur in the construction: once the block dimension has reached three, the multipliers hypothesis forbids it |
| 9 | IspAudit3.limit_convergence_from_tower | the Limit step's convergence `delta_N -> 0` is derived from the tower's geometric envelope, not assumed |
| 10 | IspAudit3.limit_contradiction_from_tower | the construction's own lower bound for the same sequence contradicts the derived convergence: no such sequence exists |
| 11 | IspAudit3.transfer_equality_under_actual_hypotheses | under the artifact's actual interface hypotheses (the interface estimate with its vanishing envelope, stage compatibility, the dense union of the levels) and the paper's own convergence hypothesis, the paper's operator **is** the construction's limit operator |

## Why the statements use Mathlib's vocabulary only

Palomar decides what a Challenge may depend on **mechanically**, not by policy prose. Its
verifier computes the Challenge's transitive source closure and requires every file in it to be
Lean core, or a file of an allow-listed canonical repository — mathlib4, Tau Ceti, CSLib — at
the pinned revision, whose bytes the verifier checks itself. A file of the submitted project that
the Challenge imports is not in that set: the verifier refuses it with
challenge.untrusted_imports.

A Challenge whose statements named the audited artifact's definitions would therefore pull the
artifact's own code into the trust boundary of the statement. So every hypothesis of the
audited construction that a proposition uses is written out **in the statement itself**, and each
one is attributed below to the place it comes from. The Challenge and the Solution each carry
the whole of the development, and import Mathlib only.

## The fidelity disclosure: what each hypothesis is, and where it comes from

| hypothesis in the statements | the audited paper | the audited artifact |
|---|---|---|
| the level-wise square-sum bound `(sum t, ‖A t x‖ ^ 2) <= 2^m ‖x‖ ^ 2` | inequality (3), applied level by level | Tower.pyth |
| the sign string is a composition of level families | section 4 of the proof: `V^s = V_{n+1}^{s_{n+1}} ... V_N^{s_N}` | Tower.Vm_V, Tower.Vp_V, the tower's one-step lemma |
| the level family preserves the inclusion of the level below | the Fibers step, section 4 of the proof | Tower.Vm_V with the embedding's norm |
| the multipliers hypothesis `2 q <= d`, with `q (n+1) = q n (d n + 1)` | Lemma 3.2: the new block has dimension Q = q D, and the proof consumes 2q <= d | IspMinimal.qual_reach, whose hypothesis is 2 * q <= d; lemma2 for the recursion |
| the tower's envelope `delta_N <= eps_N <= (1/2)^N` | the Limit step, section 4 of the proof | IspMinimal.proj_tendsto with the deviation note in DEVIATIONS.md |
| the construction's lower bound `mu / 4 <= 2 delta_N` | the Limit step | the deviation note in DEVIATIONS.md |
| the interface estimate with the vanishing envelope on the embedded level | (4), the estimate on the interface | Tower.inter, Tower.aeval_le |
| stage compatibility: the paper's extension agrees with the compressed level operator on the level | the audited paper's own hypothesis for its operator | Minimal/Limit.lean: the extension and the limit operator |
| the dense union of the levels, with the approximating vector's level going to infinity | section 1: the levels are dense | Minimal/Limit.lean: the embedding of the levels |

Two consequences are worth spelling out.

* The dimension bookkeeping in propositions 7 and 8 is the *bookkeeping*: the audited artifact
  derives finrank K = q from IsBlock t q by its own lemma IsBlock.finrank_eq, and the audited
  construction's new block has dimension q (d + 1) by the statement of Lemma 3.2. Here the
  dimension is taken as data, with the correspondence stated above; the propositions are about
  the recursion, not about the artifact's proof of the recursion.
* Proposition 11 is about the *transfer* between the audited paper's operator and the audited
  construction's operator. The paper's operator is pinned by an exact identity on the dense
  union of the levels; the artifact's operator is the strong limit of the stages. Under the
  interface estimate with its vanishing envelope, stage compatibility and the paper's own
  norm-convergence hypothesis, the two are the same operator — which is what the paper needs and
  what the artifact does not itself discharge.

## What these propositions do not do

* They do not assert or deny the audited theorem. They are consequences *about the
  construction*, in the construction's own vocabulary, and the audited construction itself is
  neither imported nor formalized here.
* They are not claimed to be new mathematics. What they contribute is the certificate form:
  the construction's hypotheses written out explicitly, and the consequences checked
  mechanically, in a vocabulary in which they can be checked independently of the artifact.
* They do not repair the audited paper's gap. Proposition 8 records where the gap is and that
  the construction's own hypotheses exclude the failing case; it does not close the gap in the
  paper.
* They do not settle the transfer's independence question. Proposition 11 shows that the
  paper's convergence hypothesis suffices; it does not show that the hypothesis is implied by
  the artifact's interface hypotheses, and the infinite-dimensional counterexample that would
  show the opposite is not in this package.

## The relation to the first and second packages

* The first package, `pageman/isp-audit-palomar`, submitted at commit
  96aacc76a6d683534762c29065c3b1885152d540, carried ten scalar certificates; the registry's
  editorial review of 14 December 2026 held that those declarations "establish scalar bounds
  and generic counterexamples, but do not establish a consequence for the audited construction
  substantial enough for a serious research note", and did not register it.
* The second package, `pageman/isp-audit-construction`, submitted at commit
  9488ea75bd112817be5f36e969bd4654bfa392b2, carried seventeen propositions about the
  construction; the registry's review of 15 December 2026 held that "the checked estimates and
  implications leave unresolved the construction-specific questions that would warrant a
  serious research note", and did not register it.

Neither is replaced and neither is retracted: both stand, and both remain citable parts of the
audit. This package is the response to the second review's four objections, and it does not
repeat the first package's scalar certificates.

## What is in this repository

* IspAudit3/Challenge.lean — the eleven propositions, with the proofs replaced by sorry.
* IspAudit3/Solution.lean — the same eleven propositions, proved.
* comparator.json — the Comparator configuration Palomar judges against.
* formalization.yaml — the self-reporting metadata standard.
* generate.py, props_c.py — the script that emits both Lean files from one table of
  propositions, so that their statements and docstrings are identical by construction.
* extract_props.py — the script that extracted the proposition table from the two scratch files
  in which the statements and proofs were first compiled.
* check_package.py — the static checker for this project's local invariants.
* LICENSE, NOTICE — the licence of this material and these credits.

## Third-party material, and what is *not* here

* Mathlib (https://github.com/leanprover-community/mathlib4), Apache-2.0, is a dependency
  pinned in lakefile.toml and lake-manifest.json. It is not redistributed here.
* The Lean 4 toolchain (https://github.com/leanprover/lean4), Apache-2.0.
* The audited paper and the audited artifact are **not** included and **not** redistributed.
  They are the subject of the audit.

## AI systems

The propositions, their transcription into this project, the proofs and the first drafts of the
prose were produced with the assistance of the AI systems MiniMax (M3) and Google Gemini
(Neon), under human supervision. The AI systems are not contributors and are not the author of
the mathematics. The human author is responsible for every statement, proof and claim.
