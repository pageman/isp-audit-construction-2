/- IspAudit3/Challenge.lean — the construction-level consequences of the audit,
   stated for the Palomar Comparator.

   These propositions are the answer to the registry's editorial review of the second
   package: each one derives, from the audited construction's own one-step hypotheses,
   the input that the second package's propositions had assumed, and then runs the
   consequence on the derived input.

   The companion file `IspAudit3/Solution.lean` states the same propositions with the
   same types and proves them.

   This file imports Mathlib only, and so does the Solution.  The audited development is
   not imported: the construction's hypotheses are spelled out here, and each of them is
   attributed to the audited paper and to the audited artifact in the README.

   The propositions are grouped as the audited construction groups them: the Fibers step,
   the Reach step, the Limit step, and the transfer between the audited paper's operator
   and the audited construction's operator. -/

module

public import Mathlib

open Filter Topology
open scoped BigOperators

@[expose] public section

noncomputable section

namespace IspAudit3


section Fibers

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/--
   The composition lemma: two square-sum families compose to a square-sum family whose constant
  is the product of the two constants.  This is the derivation the second package's Fibers group
  assumed: the sign-string family of the construction is a composition of level families, and the
  level-wise hypothesis is what the construction states.
-/
theorem compose_square_sum {m n : ℕ} (A : Fin (2 ^ m) → (E →L[ℂ] F)) (B : Fin (2 ^ n) → (F →L[ℂ] G))
    (hA : ∀ x : E, (∑ t : Fin (2 ^ m), ‖A t x‖ ^ 2) ≤ (2 ^ m : ℝ) * ‖x‖ ^ 2)
    (hB : ∀ y : F, (∑ s : Fin (2 ^ n), ‖B s y‖ ^ 2) ≤ (2 ^ n : ℝ) * ‖y‖ ^ 2) :
    ∀ x : E, (∑ t : Fin (2 ^ m), ∑ s : Fin (2 ^ n), ‖B s (A t x)‖ ^ 2) ≤ (2 ^ (m + n) : ℝ) * ‖x‖ ^ 2 :=
  by sorry

/--
   The same lemma with the composed family indexed by a product, which is how a composition of
  two level families is written down.
-/
theorem compose_square_sum_prod {m n : ℕ} (A : Fin (2 ^ m) → (E →L[ℂ] F)) (B : Fin (2 ^ n) → (F →L[ℂ] G))
    (hA : ∀ x : E, (∑ t : Fin (2 ^ m), ‖A t x‖ ^ 2) ≤ (2 ^ m : ℝ) * ‖x‖ ^ 2)
    (hB : ∀ y : F, (∑ s : Fin (2 ^ n), ‖B s y‖ ^ 2) ≤ (2 ^ n : ℝ) * ‖y‖ ^ 2) :
    ∀ x : E, (∑ p : Fin (2 ^ m) × Fin (2 ^ n), ‖B p.2 (A p.1 x)‖ ^ 2) ≤ (2 ^ (m + n) : ℝ) * ‖x‖ ^ 2 :=
  by sorry

/--
   The fixed-point property of a composed family: if each level family fixes the lifted vector,
  the composition fixes it too.  This is the second half of the input the Fibers step consumes.
-/
theorem compose_fixed_point {m n : ℕ} (A : Fin (2 ^ m) → (E →L[ℂ] F)) (B : Fin (2 ^ n) → (F →L[ℂ] G))
    (ι : F →L[ℂ] E) (a : F) (a' : G) (hfixA : ∀ t, A t (ι a) = a) (hfixB : ∀ s, B s a = a') :
    ∀ t s, B s (A t (ι a)) = a' :=
  by sorry

/--
   The input the Fibers group of the second package assumed, derived here from the
  construction's level-wise hypotheses.

    The construction works level by level: a level family A from the top level E to the middle
    level F and a level family B from the middle level to the bottom level G, each satisfying the
    construction's own one-step estimate (the averaged square-norm bound at that level).  The
    second package took the global bound for the composed family as a hypothesis; here it is a
    conclusion of the two one-step hypotheses, with the constant the composition costs.  The
    fixed-vector identity of the composed family is derived as well: each level family preserves
    the inclusion of the level below it, so the composition preserves the inclusion of the bottom
    level.
-/
theorem fibers_input_derived {m n : ℕ}
    (A : Fin (2 ^ m) → (E →L[ℂ] F)) (B : Fin (2 ^ n) → (F →L[ℂ] G))
    (hA : ∀ x : E, (∑ t : Fin (2 ^ m), ‖A t x‖ ^ 2) ≤ (2 ^ m : ℝ) * ‖x‖ ^ 2)
    (hB : ∀ y : F, (∑ s : Fin (2 ^ n), ‖B s y‖ ^ 2) ≤ (2 ^ n : ℝ) * ‖y‖ ^ 2)
    (ιF : F →L[ℂ] E) (ιG : G →L[ℂ] F) (a : G)
    (hpresA : ∀ t v, A t (ιF v) = v)
    (hpresB : ∀ s w, B s (ιG w) = w) :
    ∃ C : Fin (2 ^ m) × Fin (2 ^ n) → (E →L[ℂ] G),
      (∀ x : E, (∑ p : Fin (2 ^ m) × Fin (2 ^ n), ‖C p x‖ ^ 2) ≤ (2 ^ (m + n) : ℝ) * ‖x‖ ^ 2) ∧
      (∀ p, C p ((ιF ∘L ιG) a) = a) :=
  by sorry

/--
  The Fibers step's mean-square estimate, now resting on the derived input.

   This is the estimate of the second package's fibers_mean_sq, with the global bound taken as
   the consequence of the level-wise hypotheses established above rather than as an
   assumption.
-/
theorem fibers_mean_sq_derived {m n : ℕ} (C : Fin (2 ^ m) × Fin (2 ^ n) → (E →L[ℂ] G))
    (ι : G →L[ℂ] E) (a : G) (v : E)
    (hpyth : ∀ u : E, (∑ p : Fin (2 ^ m) × Fin (2 ^ n), ‖C p u‖ ^ 2)
      ≤ (2 ^ (m + n) : ℝ) * ‖u‖ ^ 2)
    (hfix : ∀ p, C p (ι a) = a) :
    (∑ p : Fin (2 ^ m) × Fin (2 ^ n), ‖C p v - a‖ ^ 2)
      ≤ (2 ^ (m + n) : ℝ) * ‖v - ι a‖ ^ 2 :=
  by sorry

/--
  The Fibers step's Chebyshev count, now resting on the derived input.
-/
theorem fibers_chebyshev_derived {m n : ℕ} (C : Fin (2 ^ m) × Fin (2 ^ n) → (E →L[ℂ] G))
    (ι : G →L[ℂ] E) (a : G) (v : E) (delta epsilon : ℝ) (hdelta : 0 < delta) (hepsilon : 0 < epsilon)
    (hv : ‖v - ι a‖ ≤ delta)
    (hpyth : ∀ u : E, (∑ p : Fin (2 ^ m) × Fin (2 ^ n), ‖C p u‖ ^ 2)
      ≤ (2 ^ (m + n) : ℝ) * ‖u‖ ^ 2)
    (hfix : ∀ p, C p (ι a) = a) :
    (Finset.univ.filter (fun p : Fin (2 ^ m) × Fin (2 ^ n) => epsilon ≤ ‖C p v - a‖)).card
        * epsilon ^ 2
      ≤ (2 ^ (m + n) : ℝ) * delta ^ 2 :=
  by sorry

end Fibers


section Reach

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/--
   The Reach step's bound is available under the construction's own multipliers hypothesis: the
  multipliers lemma of the construction supplies a step dimension d with 2 q ≤ d, and the step is
  chosen with that dimension.  This is the first alternative the registry's reviewer offered:
  establish that the stronger choice is available under the construction's hypotheses.
-/
theorem reach_bound_from_multipliers {q d : ℕ → ℕ} (hq0 : q 0 = 1)
    (hstep : ∀ n, q (n + 1) = q n * (d n + 1))
    (hmult : ∀ n, 2 * (q n) ≤ d n) :
    ∀ n, 2 * (q n) ≤ d n ∧ 3 ^ n ≤ q n ∧ q n < q (n + 1) :=
  by sorry

/--
   The negative case is excluded under the construction's hypotheses: once the block dimension has
  reached three, the multipliers hypothesis forces 2 q ≤ d, so the step dimension d = 2 that the
  announced bound permits cannot occur in the audited construction.
-/
theorem reach_failure_excluded {q d : ℕ → ℕ} (hq0 : q 0 = 1)
    (hstep : ∀ n, q (n + 1) = q n * (d n + 1))
    (hmult : ∀ n, 2 * (q n) ≤ d n) :
    ∀ n, 1 ≤ n → 3 ≤ q n ∧ ¬ (d n = 2) :=
  by sorry

end Reach


section Limit

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/--
   The Limit step's convergence is derived, not assumed: the construction's tower bounds the
  deviation by a geometrically decreasing envelope, so the deviation sequence tends to zero.
-/
theorem limit_convergence_from_tower {δ ε : ℕ → ℝ}
    (hupper : ∀ N, 0 ≤ δ N ∧ δ N ≤ ε N)
    (hgeom : ∀ N, ε N ≤ (1 / 2 : ℝ) ^ N) :
    Tendsto δ atTop (𝓝 0) :=
  by sorry

/--
  The Limit step's contradiction, now resting on the derived convergence.

   The construction's own lower bound for the deviation sequence, combined with the convergence
   derived from the tower's geometric estimate, is contradictory: no such sequence exists.
-/
theorem limit_contradiction_from_tower {mu : ℝ} (δ ε : ℕ → ℝ) (hmu : 0 < mu)
    (hupper : ∀ N, 0 ≤ δ N ∧ δ N ≤ ε N)
    (hgeom : ∀ N, ε N ≤ (1 / 2 : ℝ) ^ N)
    (hbound : ∀ N, mu / 4 ≤ 2 * δ N) : False :=
  by sorry

end Limit


section Transfer

/--
   The transfer step of the audited construction, under the artefact's actual interface
  hypotheses and the paper's convergence hypothesis.

    This is the certificate the registry's reviewer asked for in the fourth comment: the
    artefact's interface estimate, with its vanishing envelope, together with the paper's
    convergence hypothesis, do identify the paper's operator with the artefact's limit
    operator.  The hypotheses are spelled out as the audited artefact states them:

    * `D` is the union of the levels, dense in the ambient space;
    * `level v` is the level at which `v` sits;
    * `hinterface` is the artefact's interface estimate on the embedded level, with the
      envelope `tau (level v + 1)`;
    * `hcompat` is the artefact's stage compatibility: the paper's extension `That n` and the
      artefact's compressed level operator `L n` agree on the level;
    * `hconv` is the paper's own convergence hypothesis, that the extensions converge in
      operator norm;
    * `hlevels` is the artefact's density statement, with the approximating vector at a level
      whose index goes to infinity.

    Note what is *not* assumed: nothing about a norm limit of the artefact's own zero
    extensions.  The norm convergence that the paper needs is `hconv`, and it is stated as an
    hypothesis because the audited artefact does not discharge it.
-/
theorem transfer_equality_under_actual_hypotheses {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (D : Set X) (_hD : Dense D)
    (level : X → ℕ) (τ : ℕ → ℝ)
    (L : ℕ → (X →L[ℂ] X)) (That : ℕ → (X →L[ℂ] X))
    (T_lim T_paper : X →L[ℂ] X)
    (hnorm_lim : ‖T_lim‖ ≤ 1) (hnorm_paper : ‖T_paper‖ ≤ 1)
    (hτ : ∀ n, τ n ≤ (1 / 2 : ℝ) ^ n) (hτpos : ∀ n, 0 ≤ τ n)
    (hinterface : ∀ v ∈ D, ‖T_lim v - L (level v) v‖ ≤ 2 * τ (level v + 1) * ‖v‖)
    (hcompat : ∀ v ∈ D, L (level v) v = That (level v) v)
    (hconv : Tendsto (fun n => ‖That n - T_paper‖) atTop (𝓝 0))
    (hlevels : ∀ x : X, ∀ δ : ℝ, 0 < δ → ∀ M : ℕ,
      ∃ v, v ∈ D ∧ level v ≥ M ∧ ‖x - v‖ ≤ δ) :
    T_paper = T_lim :=
  by sorry

end Transfer

end IspAudit3
