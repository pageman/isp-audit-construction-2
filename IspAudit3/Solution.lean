/- IspAudit3/Solution.lean — the construction-level consequences of the audit, proved.

   The statements and docstrings are byte-identical to those in `IspAudit3/Challenge.lean`;
   the proofs are ours.  The file imports Mathlib only, and so does the Challenge.

   Every proposition is a statement about the audited construction: its hypotheses are
   spelled out in the statement, so that the reader can check the consequence without
   taking the audited development on trust. -/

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
by
  intro x
  calc
    (∑ t : Fin (2 ^ m), ∑ s : Fin (2 ^ n), ‖B s (A t x)‖ ^ 2)
        ≤ ∑ t : Fin (2 ^ m), (2 ^ n : ℝ) * ‖A t x‖ ^ 2 :=
          Finset.sum_le_sum fun t _ => hB (A t x)
    _ = (2 ^ n : ℝ) * ∑ t : Fin (2 ^ m), ‖A t x‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (2 ^ n : ℝ) * ((2 ^ m : ℝ) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hA x) (by positivity)
    _ = (2 ^ (m + n) : ℝ) * ‖x‖ ^ 2 := by
          rw [pow_add]
          ring


/--
   The same lemma with the composed family indexed by a product, which is how a composition of
  two level families is written down.
-/
theorem compose_square_sum_prod {m n : ℕ} (A : Fin (2 ^ m) → (E →L[ℂ] F)) (B : Fin (2 ^ n) → (F →L[ℂ] G))
    (hA : ∀ x : E, (∑ t : Fin (2 ^ m), ‖A t x‖ ^ 2) ≤ (2 ^ m : ℝ) * ‖x‖ ^ 2)
    (hB : ∀ y : F, (∑ s : Fin (2 ^ n), ‖B s y‖ ^ 2) ≤ (2 ^ n : ℝ) * ‖y‖ ^ 2) :
    ∀ x : E, (∑ p : Fin (2 ^ m) × Fin (2 ^ n), ‖B p.2 (A p.1 x)‖ ^ 2) ≤ (2 ^ (m + n) : ℝ) * ‖x‖ ^ 2 :=
by
  intro x
  rw [Fintype.sum_prod_type]
  exact compose_square_sum A B hA hB x


/--
   The fixed-point property of a composed family: if each level family fixes the lifted vector,
  the composition fixes it too.  This is the second half of the input the Fibers step consumes.
-/
theorem compose_fixed_point {m n : ℕ} (A : Fin (2 ^ m) → (E →L[ℂ] F)) (B : Fin (2 ^ n) → (F →L[ℂ] G))
    (ι : F →L[ℂ] E) (a : F) (a' : G) (hfixA : ∀ t, A t (ι a) = a) (hfixB : ∀ s, B s a = a') :
    ∀ t s, B s (A t (ι a)) = a' :=
by
  intro t s
  rw [hfixA t, hfixB s]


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
by
  refine ⟨fun p => B p.2 ∘L A p.1, ?_, ?_⟩
  · intro x
    exact compose_square_sum_prod A B hA hB x
  · intro p
    have h1 : A p.1 (ιF (ιG a)) = ιG a := hpresA p.1 (ιG a)
    have h2 : B p.2 (ιG a) = a := hpresB p.2 a
    have hcg : (ιF ∘L ιG) a = ιF (ιG a) := rfl
    calc
      (B p.2 ∘L A p.1) ((ιF ∘L ιG) a) = B p.2 (A p.1 (ιF (ιG a))) := by
        rw [hcg, ContinuousLinearMap.comp_apply]
      _ = B p.2 (ιG a) := by rw [h1]
      _ = a := h2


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
by
  have hpoint : ∀ p : Fin (2 ^ m) × Fin (2 ^ n), ‖C p v - a‖ ^ 2 = ‖C p (v - ι a)‖ ^ 2 := by
    intro p
    have key : C p v - a = C p (v - ι a) := by
      calc C p v - a = C p v - C p (ι a) := by rw [hfix p]
        _ = C p (v - ι a) := (ContinuousLinearMap.map_sub (C p) v (ι a)).symm
    rw [key]
  have h1 : (∑ p : Fin (2 ^ m) × Fin (2 ^ n), ‖C p v - a‖ ^ 2)
      = ∑ p : Fin (2 ^ m) × Fin (2 ^ n), ‖C p (v - ι a)‖ ^ 2 :=
    Finset.sum_congr rfl (fun p _ => hpoint p)
  rw [h1]
  exact hpyth (v - ι a)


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
by
  have hpoint : ∀ p : Fin (2 ^ m) × Fin (2 ^ n), ‖C p v - a‖ ^ 2 = ‖C p (v - ι a)‖ ^ 2 := by
    intro p
    have key : C p v - a = C p (v - ι a) := by
      calc C p v - a = C p v - C p (ι a) := by rw [hfix p]
        _ = C p (v - ι a) := (ContinuousLinearMap.map_sub (C p) v (ι a)).symm
    rw [key]
  have htot : (∑ p : Fin (2 ^ m) × Fin (2 ^ n), ‖C p v - a‖ ^ 2)
      ≤ (2 ^ (m + n) : ℝ) * delta ^ 2 := by
    have h1 : (∑ p : Fin (2 ^ m) × Fin (2 ^ n), ‖C p v - a‖ ^ 2)
        = ∑ p : Fin (2 ^ m) × Fin (2 ^ n), ‖C p (v - ι a)‖ ^ 2 :=
      Finset.sum_congr rfl (fun p _ => hpoint p)
    rw [h1]
    have h2 := hpyth (v - ι a)
    have h3 : ‖v - ι a‖ ^ 2 ≤ delta ^ 2 := by
      have hdelta0 : 0 ≤ delta := le_of_lt hdelta
      have hx0 : 0 ≤ ‖v - ι a‖ := norm_nonneg _
      have hmul := mul_le_mul hv hv hx0 hdelta0
      nlinarith [hmul]
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have hbad : (Finset.univ.filter (fun p : Fin (2 ^ m) × Fin (2 ^ n) =>
      epsilon ≤ ‖C p v - a‖)).card * epsilon ^ 2
      ≤ ∑ p ∈ (Finset.univ.filter (fun p : Fin (2 ^ m) × Fin (2 ^ n) =>
          epsilon ≤ ‖C p v - a‖)), ‖C p v - a‖ ^ 2 := by
    have hle : ∀ p ∈ (Finset.univ.filter (fun p : Fin (2 ^ m) × Fin (2 ^ n) =>
        epsilon ≤ ‖C p v - a‖)), (epsilon : ℝ) ^ 2 ≤ ‖C p v - a‖ ^ 2 := by
      intro p hp
      have h : (epsilon : ℝ) ≤ ‖C p v - a‖ := (Finset.mem_filter.mp hp).2
      have hepsilon0 : 0 ≤ epsilon := le_of_lt hepsilon
      have hx0 : 0 ≤ ‖C p v - a‖ := le_trans hepsilon0 h
      have hmul := mul_le_mul h h hepsilon0 hx0
      nlinarith [hmul]
    calc
      (Finset.univ.filter (fun p : Fin (2 ^ m) × Fin (2 ^ n) =>
          epsilon ≤ ‖C p v - a‖)).card * epsilon ^ 2
          = ∑ p ∈ (Finset.univ.filter (fun p : Fin (2 ^ m) × Fin (2 ^ n) =>
              epsilon ≤ ‖C p v - a‖)), (epsilon : ℝ) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ (Finset.univ.filter (fun p : Fin (2 ^ m) × Fin (2 ^ n) =>
            epsilon ≤ ‖C p v - a‖)), ‖C p v - a‖ ^ 2 :=
              Finset.sum_le_sum (fun p hp => hle p hp)
  have hsub : (∑ p ∈ (Finset.univ.filter (fun p : Fin (2 ^ m) × Fin (2 ^ n) =>
      epsilon ≤ ‖C p v - a‖)), ‖C p v - a‖ ^ 2)
      ≤ ∑ p : Fin (2 ^ m) × Fin (2 ^ n), ‖C p v - a‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)
  exact hbad.trans (hsub.trans htot)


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
by
  intro n
  have h7 : ∀ m, 1 ≤ q m := by
    intro m
    induction m with
    | zero => simp [hq0]
    | succ m ih =>
        rw [hstep m]
        calc
          1 ≤ q m := ih
          _ = q m * 1 := by omega
          _ ≤ q m * (d m + 1) := by
            have h3 : 1 ≤ d m + 1 := by
              have h4 := hmult m
              omega
            exact Nat.mul_le_mul_left (q m) h3
  refine ⟨hmult n, ?_, ?_⟩
  · have hd2 : ∀ m, 2 ≤ d m := by
      intro m
      have h2 := hmult m
      have h3 := h7 m
      omega
    have hgrow : ∀ m, 3 ^ m ≤ q m := by
      intro m
      induction m with
      | zero => simp [hq0]
      | succ m ih =>
          have hstep' : q (m + 1) = q m * (d m + 1) := hstep m
          have hd'' := hd2 m
          have h3 : q m * 3 ≤ q m * (d m + 1) :=
            mul_le_mul_of_nonneg_left (show (3 : ℕ) ≤ d m + 1 by omega) (Nat.zero_le (q m))
          calc
            3 ^ (m + 1) = 3 ^ m * 3 := pow_succ 3 m
            _ ≤ q m * 3 := Nat.mul_le_mul_right 3 ih
            _ ≤ q m * (d m + 1) := h3
            _ = q (m + 1) := hstep'.symm
    exact hgrow n
  · rw [hstep n]
    have hq1 : 1 ≤ q n := h7 n
    have h5 : q n * 2 ≤ q n * (d n + 1) := by
      have h3 : 2 ≤ d n + 1 := by
        have hdn := hmult n
        omega
      exact Nat.mul_le_mul_left (q n) h3
    have h6 : q n < 2 * q n := by
      have h8 : 1 * q n < 2 * q n := Nat.mul_lt_mul_of_pos_right (show (1 : ℕ) < 2 by omega) (by omega)
      simpa using h8
    calc
      q n < 2 * q n := h6
      _ = q n * 2 := Nat.mul_comm _ _
      _ ≤ q n * (d n + 1) := h5


/--
   The negative case is excluded under the construction's hypotheses: once the block dimension has
  reached three, the multipliers hypothesis forces 2 q ≤ d, so the step dimension d = 2 that the
  announced bound permits cannot occur in the audited construction.
-/
theorem reach_failure_excluded {q d : ℕ → ℕ} (hq0 : q 0 = 1)
    (hstep : ∀ n, q (n + 1) = q n * (d n + 1))
    (hmult : ∀ n, 2 * (q n) ≤ d n) :
    ∀ n, 1 ≤ n → 3 ≤ q n ∧ ¬ (d n = 2) :=
by
  intro n hn
  have h1 : 3 ^ n ≤ q n :=
    (reach_bound_from_multipliers (q := q) (d := d) hq0 hstep hmult n).2.1
  have h3 : 3 ≤ 3 ^ n := by
    cases n with
    | zero => omega
    | succ m =>
        rw [pow_succ]
        have h4 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
        omega
  have h2 : 3 ≤ q n := by omega
  refine ⟨h2, ?_⟩
  intro h4
  have h5 := hmult n
  omega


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
by
  have hhalf : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  have hε0 : ∀ N, 0 ≤ ε N := fun N => (hupper N).1.trans (hupper N).2
  have hε : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero hε0 (fun N => hgeom N) hhalf
  exact squeeze_zero (fun N => (hupper N).1) (fun N => (hupper N).2) hε


/--
  The Limit step's contradiction, now resting on the derived convergence.

   The construction's own lower bound for the deviation sequence, combined with the convergence
   derived from the tower's geometric estimate, is contradictory: no such sequence exists.
-/
theorem limit_contradiction_from_tower {mu : ℝ} (δ ε : ℕ → ℝ) (hmu : 0 < mu)
    (hupper : ∀ N, 0 ≤ δ N ∧ δ N ≤ ε N)
    (hgeom : ∀ N, ε N ≤ (1 / 2 : ℝ) ^ N)
    (hbound : ∀ N, mu / 4 ≤ 2 * δ N) : False :=
by
  have htend : Tendsto δ atTop (𝓝 0) := limit_convergence_from_tower hupper hgeom
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend (mu / 8) (by positivity)
  have h1 : δ N < mu / 8 := by
    have hd := hN N le_rfl
    rw [dist_zero_right, Real.norm_eq_abs, abs_lt] at hd
    exact hd.2
  have h2 := hbound N
  linarith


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
by
  apply ContinuousLinearMap.ext
  intro x
  have hbound : ∀ ε : ℝ, 0 < ε → ‖T_paper x - T_lim x‖ < ε := by
    intro ε hε
    set δ := ε / 8 with hδ
    have hδpos : 0 < δ := by
      rw [hδ]
      positivity
    set C := ‖x‖ + δ + 1 with hC
    have hCpos : 0 < C := by
      rw [hC]
      positivity
    have hC0 : 0 ≤ C := le_of_lt hCpos
    have henv : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have henvC : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * C) atTop (𝓝 0) := by
      simpa using henv.mul_const C
    obtain ⟨M1, hM1⟩ := Metric.tendsto_atTop.1 henvC (ε / 12) (by positivity)
    have hconvC : Tendsto (fun n : ℕ => ‖That n - T_paper‖ * C) atTop (𝓝 0) := by
      simpa using hconv.mul_const C
    obtain ⟨M2, hM2⟩ := Metric.tendsto_atTop.1 hconvC (ε / 12) (by positivity)
    set M := max M1 M2 with hM
    obtain ⟨v, hvD, hlev, hxv⟩ := hlevels x δ hδpos M
    have henv' : (1 / 2 : ℝ) ^ (level v + 1) * C < ε / 12 := by
      have hd := hM1 (level v) (le_trans (le_max_left _ _) hlev)
      rw [dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (le_of_lt hCpos))] at hd
      exact hd
    have hconv' : ‖That (level v) - T_paper‖ * C < ε / 12 := by
      have hd := hM2 (level v) (le_trans (le_max_right _ _) hlev)
      rw [dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (le_of_lt hCpos))] at hd
      exact hd
    have hτlevel : τ (level v + 1) ≤ (1 / 2 : ℝ) ^ (level v + 1) := hτ (level v + 1)
    have hτv : 0 ≤ τ (level v + 1) := hτpos (level v + 1)
    have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
    have hvnorm : ‖v‖ ≤ ‖x‖ + δ := by
      have h1 : ‖v‖ = ‖x - (x - v)‖ := by rw [sub_sub_cancel]
      have h2 : ‖x - (x - v)‖ ≤ ‖x‖ + ‖x - v‖ := norm_sub_le _ _
      have h3 : ‖x‖ + ‖x - v‖ ≤ ‖x‖ + δ := by linarith
      linarith
    have hvC : ‖v‖ ≤ C := by
      rw [hC]
      linarith
    have hstage : ‖T_paper v - T_lim v‖ ≤ ‖That (level v) - T_paper‖ * C
        + 2 * (1 / 2 : ℝ) ^ (level v + 1) * C := by
      have hcompat' : L (level v) v = That (level v) v := hcompat v hvD
      have hnormeq : ‖T_paper - That (level v)‖ = ‖That (level v) - T_paper‖ := by
        have hneg : T_paper - That (level v) = -(That (level v) - T_paper) := by abel
        rw [hneg, norm_neg]
      have hmain : ‖T_paper v - T_lim v‖
          ≤ ‖T_paper v - That (level v) v‖ + ‖That (level v) v - T_lim v‖ := by
        have h := dist_triangle (T_paper v) (That (level v) v) (T_lim v)
        simpa only [dist_eq_norm] using h
      have h1 : ‖T_paper v - That (level v) v‖ ≤ ‖That (level v) - T_paper‖ * ‖v‖ := by
        have hx : T_paper v - That (level v) v = (T_paper - That (level v)) v := by
          exact (sub_apply (T_paper) (That (level v)) v).symm
        rw [hx]
        have hle : ‖(T_paper - That (level v)) v‖ ≤ ‖T_paper - That (level v)‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
        rw [hnormeq] at hle
        exact hle
      have h2 : ‖That (level v) v - T_lim v‖ ≤ 2 * τ (level v + 1) * ‖v‖ := by
        rw [← hcompat']
        simpa only [norm_sub_rev] using hinterface v hvD
      have hstep : τ (level v + 1) * C ≤ (1 / 2 : ℝ) ^ (level v + 1) * C := by
        nlinarith
      have h1' : ‖That (level v) - T_paper‖ * ‖v‖ ≤ ‖That (level v) - T_paper‖ * C := by
        have hn0 : 0 ≤ ‖That (level v) - T_paper‖ := norm_nonneg _
        nlinarith
      have h2' : 2 * τ (level v + 1) * ‖v‖ ≤ 2 * τ (level v + 1) * C := by
        nlinarith
      have h3' : 2 * τ (level v + 1) * C ≤ 2 * (1 / 2 : ℝ) ^ (level v + 1) * C := by
        nlinarith
      calc
        ‖T_paper v - T_lim v‖
            ≤ ‖T_paper v - That (level v) v‖ + ‖That (level v) v - T_lim v‖ := hmain
        _ ≤ ‖That (level v) - T_paper‖ * ‖v‖ + 2 * τ (level v + 1) * ‖v‖ := by
          exact add_le_add h1 h2
        _ ≤ ‖That (level v) - T_paper‖ * C + 2 * τ (level v + 1) * C := by
          exact add_le_add h1' h2'
        _ ≤ ‖That (level v) - T_paper‖ * C + 2 * (1 / 2 : ℝ) ^ (level v + 1) * C := by
          nlinarith
    have hdiff : ‖T_paper x - T_lim x‖
        ≤ ‖T_paper x - T_paper v‖ + (‖T_paper v - T_lim v‖ + ‖T_lim v - T_lim x‖) := by
      have h1 := dist_triangle (T_paper x) (T_paper v) (T_lim x)
      have h2 := dist_triangle (T_paper v) (T_lim v) (T_lim x)
      have h1' : ‖T_paper x - T_lim x‖ ≤ ‖T_paper x - T_paper v‖ + ‖T_paper v - T_lim x‖ := by
        simpa only [dist_eq_norm] using h1
      have h2' : ‖T_paper v - T_lim x‖ ≤ ‖T_paper v - T_lim v‖ + ‖T_lim v - T_lim x‖ := by
        simpa only [dist_eq_norm] using h2
      nlinarith
    have h1 : ‖T_paper x - T_paper v‖ ≤ δ := by
      have hx : T_paper x - T_paper v = T_paper (x - v) := (map_sub (T_paper) x v).symm
      calc
        ‖T_paper x - T_paper v‖ = ‖T_paper (x - v)‖ := by rw [hx]
        _ ≤ ‖T_paper‖ * ‖x - v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖x - v‖ := by
          have hn0 : 0 ≤ ‖x - v‖ := norm_nonneg _
          nlinarith
        _ ≤ 1 * δ := by gcongr
        _ = δ := by ring
    have h2 : ‖T_lim v - T_lim x‖ ≤ δ := by
      have hx : T_lim v - T_lim x = T_lim (v - x) := (map_sub (T_lim) v x).symm
      have hn : ‖v - x‖ = ‖x - v‖ := by rw [norm_sub_rev]
      calc
        ‖T_lim v - T_lim x‖ = ‖T_lim (v - x)‖ := by rw [hx]
        _ ≤ ‖T_lim‖ * ‖v - x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖v - x‖ := by
          have hn0 : 0 ≤ ‖v - x‖ := norm_nonneg _
          nlinarith
        _ = 1 * ‖x - v‖ := by rw [hn]
        _ ≤ 1 * δ := by gcongr
        _ = δ := by ring
    calc
      ‖T_paper x - T_lim x‖
          ≤ ‖T_paper x - T_paper v‖ + (‖T_paper v - T_lim v‖ + ‖T_lim v - T_lim x‖) := hdiff
      _ ≤ δ + ((‖That (level v) - T_paper‖ * C + 2 * (1 / 2 : ℝ) ^ (level v + 1) * C) + δ) := by
        nlinarith
      _ < ε := by
        have henvterm : 2 * (1 / 2 : ℝ) ^ (level v + 1) * C < ε / 6 := by
          nlinarith
        have hsum : ‖That (level v) - T_paper‖ * C
            + 2 * (1 / 2 : ℝ) ^ (level v + 1) * C < ε / 12 + ε / 6 := by
          linarith
        rw [hδ]
        linarith
  have hz : ‖T_paper x - T_lim x‖ ≤ 0 := by
    by_contra hcon
    have hpos : 0 < ‖T_paper x - T_lim x‖ := lt_of_not_ge hcon
    have hlt := hbound ‖T_paper x - T_lim x‖ hpos
    linarith
  have hz' : T_paper x = T_lim x := by
    have hzero : ‖T_paper x - T_lim x‖ = 0 := le_antisymm hz (norm_nonneg _)
    have hsub : T_paper x - T_lim x = 0 := norm_eq_zero.mp hzero
    exact sub_eq_zero.mp hsub
  exact hz'


end Transfer

end IspAudit3
