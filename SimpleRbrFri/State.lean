/-
# SimpleRbrFri.State - State Definitions and Canonical Bad Events

This file defines the core state tracking and canonical bad event definitions for FRI.

Lean version: leanprover/lean4:v4.24.0
Mathlib version: f897ebcf72cd16f89ab4577d0c826cd14afaafc7

## Dependencies
- Imports: SimpleRbrFri.Core
- Imported by: SimpleRbrFri.Agreement, SimpleRbrFri.FoldingSoundness, SimpleRbrFri.QuerySoundness

## Content Overview

### State Tracking
- `FRI_State` - State function using distance_star (canonical, with slack)
- State monotonicity lemmas

### Distance Bounds (Canonical)
- `FRI_distance_star` - Distance bound with slack matching paper's Theorem 5.2:
  δ* := min{ δ, 1 - B(ρ) - 1/|L₀| }

### Bad Events (Canonical Definitions)
- `FRI_Is_Large_Subset` - Large subset condition using distance_star
- `FRI_BadEvent` - Bad event using distance_star
- `FRI_BadEvent_Prob` - Probability calculations
- Equivalence lemmas: `FRI_BadEvent_eq_Folding_Bad_Event`, `FRI_BadEvent_eq_FoldingBadEvent`

### MCA Hypothesis
- `FRI_MCA_Hypothesis` - Mutual Correlated Agreement hypothesis for all FRI codes
- `MutualCorrelatedAgreement_map_equiv` - Helper lemma for MCA and domain equivalence

### Helper Lemmas
- Polynomial decomposition lemmas
- Domain equivalence and casting
- Lagrange interpolation helpers
- Domain size properties and divisibility lemmas

## Important Notes

### Relationship to SimpleRbrFri.Core
This file extends the base definitions with:
- State tracking for soundness analysis (FRI_State)
- Canonical distance_star with 1/|D_0| slack term matching paper
- Canonical BadEvent and Is_Large_Subset definitions

### Folding and Query Soundness
- Folding soundness moved to SimpleRbrFri.FoldingSoundness.lean
- Query soundness moved to SimpleRbrFri.QuerySoundness.lean
-/

import SimpleRbrFri.Core

variable {F : Type*} [Field F] [DecidableEq F]

/-
The distance bound delta* defined with additional slack.
This is the canonical distance bound matching Theorem 5.2 in the paper:
δ* := min{ δ, 1 - B(ρ) - 1/|L₀| }

The bound parameter B is generic - it can be instantiated with:
- PowersBound ρ = (1+ρ)/2 (proven bound, Lemma 3.3)
- √ρ (conjectured Johnson bound)
- ρ (conjectured capacity bound)
-/
/-- The distance bound δ* with slack term.

δ* := min{δ, 1 - B(ρ) - 1/|L₀|}

where δ = Δ(f₀, C₀) is the distance to the code and B(ρ) is the proximity bound.

**Reference:** Theorem 5.2 (pages 15-16).

The slack term -1/|L₀| ensures the strict inequality δ* < 1 - B(ρ) required for
mutual correlated agreement to be applicable. -/
noncomputable def FRI_distance_star (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) : ℝ :=
  let dist := relDistanceToSet f_0 (FRI_code P 0).carrier
  min dist (1 - bound - 1 / P.D_0.card)

/-
Defining the expected error functions for FRI round-by-round soundness.
-/
-- Note: FRI_expected_err_fold and FRI_expected_err_query removed
-- Use FRI_round_error_fold and FRI_round_error_query instead

/-- A set S is large enough if its image under the power map has size at least (1 - δ*) · |D_{i+1}|.

This is condition (a) in the bad event for folding rounds, ensuring that the folded
function agrees with a codeword on a large subset.

**Reference:** Theorem 5.2 (pages 15-16), condition (a) in state function definition. -/
def FRI_Is_Large_Subset (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (i : ℕ) (hi : i < P.num_foldings) (S : Finset F) : Prop :=
  S ⊆ FRI_domain P i ∧
  (pow_domain S (P.m ⟨i, hi⟩)).card ≥
    (1 - FRI_distance_star P f_0 bound) * (FRI_domain P (i + 1)).card

/-- The bad event for folding round i.

The bad event occurs when there exists a large set S ⊆ D_i such that:
(a) |S^{m_i}| ≥ (1 - δ*) · |D_{i+1}|  (large subset condition)
(b) Fold(f_{i-1}, m_i, α_i) agrees with some codeword u ∈ C_i on S^{m_i}
(c) f_{i-1} does not agree with any codeword on S

This is an instantiation of the MCA bad event (Definition 2.2) for FRI's folding rounds.

**Reference:** Theorem 5.2 (pages 15-16), state function definition. -/
def FRI_BadEvent (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (i : Fin P.num_foldings) (f_prev : FRI_domain P i → F) (alpha : F) : Prop :=
  ∃ (S : Finset F),
    FRI_Is_Large_Subset P f_0 bound i i.isLt S ∧
    let m := P.m i
    let D_next := FRI_domain P ((i : ℕ) + 1)
    let S_next := pow_domain S m
    (∃ (u : FRI_domain P ((i : ℕ) + 1) → F), u ∈ FRI_code P ((i : ℕ) + 1) ∧
      ∀ z, z ∈ S_next →
        Fold (FRI_domain P i) m (extend_by_zero (FRI_domain P i) f_prev) alpha z =
          extend_by_zero D_next u z) ∧
    (∀ (v : FRI_domain P i → F), v ∈ FRI_code P i →
      ¬ ∀ x, x ∈ S → extend_by_zero (FRI_domain P i) f_prev x = extend_by_zero (FRI_domain P i) v x)

open scoped Classical in
/-- The probability of the bad event for round i (using FRI_BadEvent) -/
noncomputable def FRI_BadEvent_Prob [Fintype F]
    (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (i : Fin P.num_foldings) (f_prev : FRI_domain P i → F) : ℝ :=
  let bad_set := Finset.univ.filter (fun alpha => FRI_BadEvent P f_0 bound i f_prev alpha)
  (bad_set.card : ℝ) / Fintype.card F

/-- Helper to get the oracle function at round i for use in FRI_State.
    Round 0 returns f_0, rounds 1..k return T.f (i-1). -/
def FRI_oracle_at_round (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P)
    (i : ℕ) (hi : i < P.num_foldings) : FRI_domain P i → F :=
  if h0 : i = 0 then
    fun x ↦ f_0 ⟨x.val, by simpa only [FRI_domain, h0] using x.property⟩
  else
    have hi' : i - 1 < P.num_foldings := by grind
    fun x ↦ T.f ⟨i - 1, hi'⟩ ⟨x.val, by grind⟩

/-- The state function for FRI round-by-round soundness (using distance star) -/
def FRI_State (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P) : ℕ → Prop
  | 0 => f_0 ∈ (FRI_code P 0).carrier
  | i + 1 =>
    if h : i < P.num_foldings then
      FRI_State P f_0 bound T i ∨
      FRI_BadEvent P f_0 bound ⟨i, h⟩ (FRI_oracle_at_round P f_0 T i h) (T.alpha ⟨i, h⟩)
    else if i = P.num_foldings then
      FRI_State P f_0 bound T i ∨ FRI_verifier_accepts P f_0 T
    else
      FRI_State P f_0 bound T i

lemma FRI_State_step (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (T : FRITranscript P) (i : ℕ) (h : i < P.num_foldings) :
    FRI_State P f_0 bound T (i + 1) ↔
    FRI_State P f_0 bound T i ∨
      FRI_BadEvent P f_0 bound ⟨i, h⟩ (FRI_oracle_at_round P f_0 T i h) (T.alpha ⟨i, h⟩) := by
  simp only [FRI_State, dif_pos h]

lemma FRI_State_monotone (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (T : FRITranscript P) (i j : ℕ) (h : i ≤ j) :
    FRI_State P f_0 bound T i → FRI_State P f_0 bound T j := by
  induction j with
  | zero => exact (Nat.le_zero.mp h) ▸ id
  | succ j ih =>
    cases h with
    | refl => exact id
    | step a =>
      intro h
      simp only [FRI_State]
      split_ifs
      · left; exact ih a h
      · left; exact ih a h
      · exact ih a h

-- Note: FRI_error_fn removed - use FRI_round_error_fold instead

/-
The FRI bad event definition is equivalent to the generic folding bad event definition
with the appropriate parameters.
-/
lemma FRI_BadEvent_eq_Folding_Bad_Event (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (i : Fin P.num_foldings) (f_prev : FRI_domain P i → F) (alpha : F) :
    FRI_BadEvent P f_0 bound i f_prev alpha ↔
    Folding_Bad_Event (FRI_domain P i) (P.m i) (FRI_degree P i)
      f_prev alpha (FRI_distance_star P f_0 bound) := by
  constructor
  · rintro ⟨S, hS₁, hS₂⟩
    refine ⟨S, hS₁.1, ?_, ?_⟩
    · convert hS₁.2 using 1
      rw [FRI_domain_succ_eq P i i.2]
    · convert hS₂ using 1
      simp only [FRI_code]
      rw [FRI_domain_succ_eq P i i.2]
      simp [FRI_degree]
  · rintro ⟨S, hS₁, hS₂, hS₃⟩
    refine ⟨S, ⟨hS₁, ?_⟩, ?_⟩
    · convert hS₂ using 1
      rw [FRI_domain_succ_eq P i i.2]
    · convert hS₃ using 1
      simp only [FRI_code]
      rw [FRI_domain_succ_eq P i i.2]
      simp [FRI_degree]

lemma relDistanceToSet_nonneg {D S : Type*} [Fintype D] [DecidableEq S]
    (f : D → S) (C : Set (D → S)) : 0 ≤ relDistanceToSet f C := by
  simp only [relDistanceToSet, relDistance]
  apply Real.sInf_nonneg
  rintro _ ⟨_, _, rfl⟩
  positivity

-- Note: Using pow_domain_subset from SimpleRbrFri.Core instead of defining subset_pow_domain here

/-
Polynomial decomposition into components modulo m.
-/
/-- The j-th component of the polynomial P in the decomposition P(X) = sum_j P_j(X^m) X^j -/
noncomputable def poly_component {F : Type*} [Semiring F]
    (P : Polynomial F) (m : ℕ) (j : Fin m) : Polynomial F :=
  ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff (k * m + j)) * Polynomial.X ^ k

/-- P(X) = sum_j P_j(X^m) X^j -/
lemma poly_decomposition {F : Type*} [Semiring F] (P : Polynomial F) (m : ℕ) (hm : m > 0) :
    P = ∑ j : Fin m, (poly_component P m j).comp (Polynomial.X ^ m) * Polynomial.X ^ (j : ℕ) := by
  ext n
  rw [← Nat.div_add_mod n m]
  simp only [poly_component, Polynomial.sum_comp, Polynomial.mul_X_pow_comp, Polynomial.C_comp,
      Finset.sum_mul, mul_assoc, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
  rw [Finset.sum_eq_single ⟨n % m, Nat.mod_lt _ hm⟩]
    <;> simp only [← pow_mul, mul_comm, Finset.mem_univ, not_true_eq_false, ne_eq, forall_const,
      Polynomial.coeff_mul_X_pow, Polynomial.coeff_X_pow, mul_eq_mul_left_iff, mul_ite, mul_one,
      mul_zero, IsEmpty.forall_iff]
  · rw [Finset.sum_eq_single (n / m)]
      <;> simp only [mul_comm m, true_or, ↓reduceIte, Finset.mem_range, ne_eq, ite_eq_right_iff,
        not_lt]
    · grind
    · exact fun h ↦ Polynomial.coeff_eq_zero_of_natDegree_lt <| by
        nlinarith [Nat.div_mul_le_self n m, Nat.zero_le (n % m)]
  · intro b hb
    rw [Finset.sum_eq_zero]
    intro _ _
    simp only [add_comm, ← pow_add, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      ite_eq_right_iff]
    intro h
    have := congr_arg (· % m) h
    simp [Nat.add_mod, Nat.mod_eq_of_lt b.2] at this
    exact absurd (Fin.ext this.symm) hb

/-
Uniqueness of Lagrange interpolation polynomial.
-/
lemma Lagrange.interpolate_eq_of_degree_lt {F : Type*} [Field F] [DecidableEq F]
  (S : Finset F) (f : F → F) (Q : Polynomial F)
  (h_deg : Q.degree < S.card)
  (h_agree : ∀ x ∈ S, Q.eval x = f x) :
  Lagrange.interpolate S id f = Q := by
  refine Polynomial.eq_of_degrees_lt_of_eval_finset_eq S ?_ h_deg ?_
  · exact Lagrange.degree_interpolate_lt f (Set.injOn_id _)
  · intro x hx
    conv_lhs => rw [show x = id x from rfl]
    rw [Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hx, ← h_agree x hx]

/-
Linear map induced by domain equivalence (precomposition).
-/
def domain_congr_map {F : Type*} [Field F] {A B : Type*} (e : A ≃ B) : (B → F) →ₗ[F] (A → F) where
  toFun f := f ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-
FRI_code_cast is equal to the Reed-Solomon code on the power domain.
-/
lemma FRI_code_cast_eq_reedSolomon {F : Type*} [Field F] [DecidableEq F]
    (P : FRIParameters F) (i : ℕ) (h : i < P.num_foldings) :
    FRI_code_cast P i h =
      reedSolomon (pow_domain (FRI_domain P i) (P.m ⟨i, h⟩)) (FRI_degree P (i + 1)) := by
  apply Submodule.ext
  intro f
  simp only [FRI_code_cast]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨fun x ↦ g.eval x, ⟨g, hg, rfl⟩, rfl⟩

-- Note: Green set lemmas moved to QuerySoundness.lean

/-
The initial domain D_0 is nonempty.
-/
lemma FRI_D0_nonempty (P : FRIParameters F) : P.D_0.Nonempty := by
  apply Finset.card_pos.1
  have := P.h_d0_le_D0
  have := P.h_d0_pos
  grind

/-
The cardinality of the initial domain D_0 is positive.
-/
lemma FRI_D0_card_pos {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) :
    0 < (FRI_domain P 0).card :=
  Finset.card_pos.mpr (FRI_D0_nonempty P)

/-
The FRI domain at round 0 is exactly D_0.
-/
lemma FRI_domain_zero_eq_D0 (P : FRIParameters F) : FRI_domain P 0 = P.D_0 := rfl

/-
MCA Hypothesis definitions, query phase analysis, and additional soundness theorems
-/

section FRI_MCA_And_Query_Analysis

/-
Defining FRI_MCA_Hypothesis (moved here from the duplicate in File 3).
-/
/-- Hypothesis that powersGenerator satisfies Mutual Correlated Agreement for all FRI codes -/
def FRI_MCA_Hypothesis [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (P : FRIParameters F)
    (bound : ℝ) (errorstar : ℕ → ℝ → ℝ) : Prop :=
  ∀ (i : Fin P.num_foldings),
    MutualCorrelatedAgreement powersGenerator
      (FRI_code P i.succ)
      bound errorstar

/-
Equivalence between FRI_BadEvent and FoldingBadEvent.
-/
lemma FRI_BadEvent_eq_FoldingBadEvent
    (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (i : Fin P.num_foldings) (f_prev : FRI_domain P i → F) (alpha : F) :
    FRI_BadEvent P f_0 bound i f_prev alpha ↔
    FoldingBadEvent (FRI_domain P i) (P.m i) (FRI_code P i) (FRI_code_cast P i i.isLt)
      (extend_by_zero (FRI_domain P i) f_prev) (FRI_distance_star P f_0 bound) alpha := by
  simp only [FRI_BadEvent, FoldingBadEvent, FRI_Is_Large_Subset, FRI_code_cast, Fin.eta,
    Fin.is_lt, FRI_domain_succ_eq, ge_iff_le, not_forall, Submodule.mem_map,
    LinearEquiv.funCongrLeft_apply, exists_exists_and_eq_and, LinearMap.funLeft_apply,
    Equiv.subtypeEquiv_apply, Equiv.refl_apply, extend_by_zero, exists_prop]
  simp only [eq_comm]
  exact ⟨fun ⟨S, hS₁, hS₂, hS₃⟩ ↦ ⟨S, hS₁.1, hS₁.2, hS₂, hS₃⟩,
    fun ⟨S, hS₁, hS₂, hS₃, hS₄⟩ ↦ ⟨S, ⟨hS₁, hS₂⟩, hS₃, hS₄⟩⟩

omit [DecidableEq F] in
/-
Mutual Correlated Agreement is preserved under domain equivalence.
-/
/-- Helper lemma: Mutual Correlated Agreement is preserved under domain equivalence -/
lemma MutualCorrelatedAgreement_map_equiv [Fintype F] [DecidableEq F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {L L' : Type*} [Fintype L] [Fintype L']
    (Gen : ProximityGenerator F)
    (C : Submodule F (L → F))
    (bound : ℝ) (errorstar : ℕ → ℝ → ℝ)
    (e : L' ≃ L)
    (h_mca : MutualCorrelatedAgreement Gen C bound errorstar) :
    MutualCorrelatedAgreement Gen (C.map (LinearEquiv.funCongrLeft F F e)) bound errorstar := by
  intro m f delta hδ_nonneg hδ_lt
  convert h_mca m (fun i ↦ f i ∘ e.symm) delta hδ_nonneg hδ_lt using 1
  congr with r
  simp only [BadEvent, ge_iff_le, Submodule.mem_map,
    LinearEquiv.funCongrLeft_apply, exists_exists_and_eq_and, LinearMap.funLeft_apply, ne_eq,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Function.comp_apply]
  classical
  constructor <;> rintro ⟨S, hS₁, hS₂, hS₃⟩
  · refine ⟨S.image e, ?_, ?_, ?_⟩
    · simpa [Finset.card_image_of_injective _ e.injective, Fintype.card_congr e] using hS₁
    · grind
    · obtain ⟨i, hi⟩ := hS₃
      refine ⟨i, fun u hu ↦ ?_⟩
      obtain ⟨x, hx₁, hx₂⟩ := hi u hu
      exact ⟨e x, Finset.mem_image_of_mem _ hx₁, by grind⟩
  · refine ⟨S.image e.symm, ?_, ?_, ?_⟩
    · simpa [Finset.card_image_of_injective _ e.symm.injective, Fintype.card_congr e.symm] using hS₁
    · simp_all
    · simp_all

omit [Field F] [DecidableEq F] in
/-
Helper lemma: The measure of a set under the uniform distribution is its cardinality divided by
the total cardinality.
-/
lemma uniform_measure_eq_card_div [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    [Nonempty F] (S : Set F) [DecidablePred (· ∈ S)] :
    (PMF.uniformOfFintype F).toMeasure S = (Finset.univ.filter (· ∈ S)).card / Fintype.card F := by
  simp [PMF.toMeasure_uniformOfFintype_apply S .of_discrete]

/-!
## Query Phase Definitions

Definitions needed for query phase soundness analysis.
These support the lemmas in QuerySoundness.lean.
-/

open scoped Classical in
/-- Bad query points: points in D_0 that pass all local checks -/
noncomputable def FRI_BadQuery_Points (P : FRIParameters F) (f_0 : P.D_0 → F)
    (T : FRITranscript P) : Finset {x // x ∈ P.D_0} :=
  P.D_0.attach.filter (fun s => ∀ i, FRI_local_check P f_0 T s i)

/-- W_i: The set of query points at round i.
    W_0 is the set of bad query points, and W_{i+1} = W_i^{m_i} -/
noncomputable def FRI_W (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) : ℕ → Finset F
  | 0 => (FRI_BadQuery_Points P f_0 T).image Subtype.val
  | i + 1 => if h : i < P.num_foldings then pow_domain (FRI_W P f_0 T i) (P.m ⟨i, h⟩) else ∅

/-- Property: The size of the domain decreases by a factor of m at each step -/
def FRI_Domain_Size_Property (P : FRIParameters F) : Prop :=
  ∀ i (h : i < P.num_foldings), (FRI_domain P i).card = P.m ⟨i, h⟩ * (FRI_domain P (i + 1)).card

/-- The domain size property follows from the foldability of FRI domains -/
lemma FRI_Domain_Size_Property_of_foldable (P : FRIParameters F) : FRI_Domain_Size_Property P := by
  intro i h
  rw [FRI_domain_succ_eq, foldable_pow_domain_card (FRI_domain P i) (P.m ⟨i, h⟩)
    (FRI_domain_foldable P ⟨i, h⟩)]

open scoped Classical in
/-- Query phase acceptance probability -/
noncomputable def FRI_query_prob [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P) : ENNReal :=
  if _ : Nonempty {x // x ∈ P.D_0} then
    have : Nonempty (Fin P.q_rep → {x // x ∈ P.D_0}) := instNonemptyForall
    (PMF.uniformOfFintype (Fin P.q_rep → {x // x ∈ P.D_0})).toMeasure {s |
      let T' := {T with s := s}
      FRI_State P f_0 bound T' (P.num_foldings + 1)}
  else 0

/-!
## Query Phase Helper Lemmas

Basic properties of W sets and related structures.
-/

lemma FRI_W_subset_D0 (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) :
    FRI_W P f_0 T 0 ⊆ P.D_0 := by grind [FRI_W]

lemma FRI_W_subset_domain (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (i : ℕ) :
    FRI_W P f_0 T i ⊆ FRI_domain P i := by
  induction i using Nat.strong_induction_on with | _ i ih => ?_
  rcases i with (_ | i)
  · intro x hx
    simp only [FRI_W, Finset.mem_image, Subtype.exists, exists_and_right, exists_eq_right] at hx
    exact hx.1
  · by_cases h : i < P.num_foldings <;> simp_all only [FRI_W, ↓reduceDIte, not_lt]
    · exact FRI_domain_succ_eq P i h ▸ Finset.image_subset_image (ih i (Nat.lt_succ_self i))
    · grind

lemma FRI_in_D0_of_in_W0_classical (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P)
    (x : F) (hx : x ∈ FRI_W P f_0 T 0) : x ∈ P.D_0 :=
  FRI_W_subset_D0 P f_0 T hx

lemma FRI_W_size_le (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P)
    (i : ℕ) (h : i < P.num_foldings) :
    (FRI_W P f_0 T i).card ≤ P.m ⟨i, h⟩ * (FRI_W P f_0 T (i + 1)).card := by
  have hWi_succ : FRI_W P f_0 T (i + 1) = pow_domain (FRI_W P f_0 T i) (P.m ⟨i, h⟩) :=
    dif_pos h
  have hWi_card : ∀ y ∈ FRI_W P f_0 T (i + 1),
      (Block (FRI_W P f_0 T i) (P.m ⟨i, h⟩) y).card ≤ P.m ⟨i, h⟩ :=
    fun _ _ ↦ card_block_le_m _ _ _ (P.h_m_pos _)
  have hWi_card_sum : (FRI_W P f_0 T i).card =
      ∑ y ∈ FRI_W P f_0 T (i + 1), (Block (FRI_W P f_0 T i) (P.m ⟨i, h⟩) y).card := by
    rw [hWi_succ, ← Finset.card_biUnion]
    · congr with x
      simp only [pow_domain, Finset.mem_biUnion, Finset.mem_image,
        Block, Finset.mem_filter, exists_eq_right_right', iff_and_self]
      exact fun hx ↦ ⟨x, hx, rfl⟩
    · intro x hx y hy hxy
      simp_all [Finset.disjoint_left, Block]
  calc (FRI_W P f_0 T i).card
      = ∑ y ∈ FRI_W P f_0 T (i + 1),
          (Block (FRI_W P f_0 T i) (P.m ⟨i, h⟩) y).card := hWi_card_sum
    _ ≤ ∑ y ∈ FRI_W P f_0 T (i + 1), P.m ⟨i, h⟩ := Finset.sum_le_sum hWi_card
    _ = P.m ⟨i, h⟩ * (FRI_W P f_0 T (i + 1)).card := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]

lemma FRI_W_ratio_le (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P)
    (h_domain_size : FRI_Domain_Size_Property P)
    (i : ℕ) (h : i < P.num_foldings) :
    ((FRI_W P f_0 T i).card : ℝ) / (FRI_domain P i).card ≤
      ((FRI_W P f_0 T (i + 1)).card : ℝ) / (FRI_domain P (i + 1)).card := by
  -- By definition of FRI_domain, |FRI_domain P i| = m_i * |FRI_domain P (i + 1)|.
  have h_domain_size_eq : (FRI_domain P i).card = P.m ⟨i, h⟩ * (FRI_domain P (i + 1)).card :=
    h_domain_size i h
  -- Upper bound on W set size.
  have h_ratio :
      ((FRI_W P f_0 T i).card : ℝ) ≤ P.m ⟨i, h⟩ * ((FRI_W P f_0 T (i + 1)).card : ℝ) :=
    mod_cast FRI_W_size_le P f_0 T i h
  simp only [h_domain_size_eq, Nat.cast_mul]
  by_cases hD : (FRI_domain P (i + 1)).card = 0
  · simp [hD]
  · have hm_pos : (0 : ℝ) < P.m ⟨i, h⟩ := Nat.cast_pos.mpr (P.h_m_pos _)
    rw [mul_comm (P.m ⟨i, h⟩ : ℝ), div_mul_eq_div_div, div_le_iff₀ hm_pos]
    calc ((FRI_W P f_0 T i).card : ℝ) / (FRI_domain P (i + 1)).card
        ≤ P.m ⟨i, h⟩ * (FRI_W P f_0 T (i + 1)).card / (FRI_domain P (i + 1)).card := by gcongr
        _ = (FRI_W P f_0 T (i + 1)).card / (FRI_domain P (i + 1)).card * P.m ⟨i, h⟩ := by ring

lemma FRI_W_eq_image (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P)
    (i : ℕ) (h : i ≤ P.num_foldings) :
    FRI_W P f_0 T i = (FRI_W P f_0 T 0).image (fun s ↦ folded_query P s i) := by
  induction i with
  | zero => simp [folded_query]
  | succ i ih =>
    simp only [FRI_W, dif_pos (by grind : i < P.num_foldings), pow_domain,
      ih (Nat.le_of_succ_le h), Finset.image_image, Finset.ext_iff, Finset.mem_image,
      Function.comp_apply, folded_query, forall_const]

lemma FRI_claim_queryphase_if_domain_small (P : FRIParameters F) (f_0 : P.D_0 → F)
    (T : FRITranscript P) (bound : ℝ)
    (h_domain_size : FRI_Domain_Size_Property P)
    (i_star : Fin (P.num_foldings + 1))
    (h_small : (FRI_W P f_0 T i_star).card <
      (1 - FRI_distance_star P f_0 bound) * (FRI_domain P i_star).card)
    (h_D_pos : ∀ i : Fin (P.num_foldings + 1), (FRI_domain P i).card > 0) :
    (FRI_W P f_0 T 0).card < (1 - FRI_distance_star P f_0 bound) * (FRI_domain P 0).card := by
  have h_trans : ∀ i j : Fin (P.num_foldings + 1), i ≤ j →
      ((FRI_W P f_0 T i).card : ℝ) / (FRI_domain P i).card ≤
      ((FRI_W P f_0 T j).card : ℝ) / (FRI_domain P j).card := by
    intro i j hij
    induction j using Fin.induction generalizing i with
    | zero => simp_all
    | succ j ih =>
      cases hij.eq_or_lt with
      | inl h => simp_all
      | inr h =>
        exact (ih _ <| Nat.le_of_lt_succ h).trans
          (FRI_W_ratio_le P f_0 T h_domain_size _ <| Fin.castSucc_lt_last _)
  have := h_trans 0 i_star (Nat.zero_le _)
  rw [div_le_div_iff₀] at this
  · norm_num at *
    nlinarith [show ((FRI_domain P 0).card : ℝ) > 0
      from Nat.cast_pos.mpr (Finset.card_pos.mpr (h_D_pos 0))]
  · exact Nat.cast_pos.mpr (h_D_pos 0)
  · exact Nat.cast_pos.mpr (h_D_pos i_star)

lemma FRI_green_set_pow_subset {F : Type*} [Field F] [DecidableEq F]
    (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P)
    (i : ℕ) (h : i < P.num_foldings) :
    pow_domain (FRI_green_set P f_0 T i) (P.m ⟨i, h⟩) ⊆ FRI_green_set P f_0 T (i + 1) := by
  rw [pow_domain, Finset.image_subset_iff]
  simp only [FRI_green_set, Finset.mem_filter, and_imp]
  intro x hx hgreen
  have hgreen_succ : FRI_is_green P f_0 T (i + 1) (x ^ (P.m ⟨i, h⟩)) := by
    unfold FRI_is_green at hgreen
    grind
  exact ⟨(FRI_domain_succ_eq P i h).symm ▸ Finset.mem_image_of_mem _ hx, hgreen_succ⟩

lemma FRI_W_is_large
    (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (bound : ℝ)
    (h_W_large : ∀ i : Fin (P.num_foldings + 1),
        (FRI_W P f_0 T i).card ≥ (1 - FRI_distance_star P f_0 bound) * (FRI_domain P i).card)
    (i : Fin P.num_foldings) :
    FRI_Is_Large_Subset P f_0 bound i i.isLt (FRI_W P f_0 T i) := by
  use FRI_W_subset_domain P f_0 T i
  convert h_W_large ⟨i + 1, Nat.succ_lt_succ i.isLt⟩ using 1
  simp only [FRI_W, Fin.eta, Fin.is_lt, ↓reduceDIte]

lemma FRI_fold_agreement_on_W
    (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (i : Fin P.num_foldings) :
    ∀ z ∈ FRI_W P f_0 T (i + 1),
      Fold (FRI_domain P i) (P.m i)
        (extend_by_zero (FRI_domain P i) (FRI_oracle_at_round P f_0 T i i.isLt)) (T.alpha i) z =
      extend_by_zero (FRI_domain P (i.val + 1)) (T.f i) z := by
  intro z hz
  -- Since z ∈ FRI_W P f_0 T (i + 1), there exists s ∈ FRI_BadQuery_Points P f_0 T
  -- such that z = folded_query P s (i + 1).
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ FRI_BadQuery_Points P f_0 T, z = folded_query P s (i + 1) := by
    have := FRI_W_eq_image P f_0 T (i + 1) (by grind)
    simp_all only [Finset.mem_image, Finset.ext_iff, Subtype.exists, exists_and_right]
    rcases hz with ⟨a, ha, rfl⟩
    exact ⟨a, by simpa [FRI_W] using ha, rfl⟩
  simp only [FRI_BadQuery_Points, Finset.mem_filter, Finset.mem_attach, true_and] at hs
  have hlocal := hs i
  simp only [FRI_local_check, Nat.succ_eq_add_one] at hlocal
  -- The folded query is in the domain since s ∈ D_0
  have h_z_in_domain : folded_query P (↑s) (↑i + 1) ∈ FRI_domain P (↑i + 1) :=
    folded_query_in_domain P (↑s) s.property (↑i + 1) (Nat.succ_le_of_lt i.isLt)
  simp only [extend_by_zero, h_z_in_domain, ↓reduceDIte]
  -- Show FRI_get_val at i.succ equals T.f i
  have h_get_val_succ : FRI_get_val P f_0 T i.succ (folded_query P (↑s) (↑i + 1)) =
                        T.f i ⟨folded_query P (↑s) (↑i + 1), h_z_in_domain⟩ := by
    simp [FRI_get_val, dif_pos h_z_in_domain]
  rw [← h_get_val_succ, ← hlocal]
  -- Show extend_by_zero(FRI_oracle_at_round) = FRI_get_val i.castSucc
  have h_castSucc_eq := Fin.coe_castSucc i
  -- Prove function extensionality
  congr 1 with y
  simp only [extend_by_zero, FRI_oracle_at_round, FRI_get_val]
  -- Case analysis: is y in the domain?
  by_cases hy : y ∈ FRI_domain P ↑i
  · -- y ∈ FRI_domain P ↑i
    simp only [hy, ↓reduceDIte]
    have h_domain_hy : y ∈ FRI_domain P i.castSucc := by grind
    by_cases h0 : (↑i : ℕ) = 0
    · -- i = 0: both return f_0
      have h_y_D0 : y ∈ P.D_0 := by simpa only [FRI_domain, h0] using hy
      simp only [h0, h_castSucc_eq, dif_pos h_y_D0]
      rfl
    · -- i ≠ 0: both return T.f
      have h0' : i.castSucc.val ≠ 0 := by grind
      simp only [h0, h0', ↓reduceDIte, dif_pos h_domain_hy]
      congr 1
  · -- y ∉ FRI_domain P ↑i: both return 0
    simp only [hy, ↓reduceDIte]
    have h_not_in : y ∉ FRI_domain P i.castSucc := by grind
    by_cases h0 : i.castSucc.val = 0
    · have h_i_zero : (↑i : ℕ) = 0 := by grind
      have h_D0 : y ∉ P.D_0 := by simpa only [FRI_domain, h_i_zero] using hy
      simp only [h0, dif_neg h_D0, dif_pos trivial]
    · simp only [h0, h_not_in, ↓reduceDIte]

lemma FRI_induction_step
    (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (bound : ℝ)
    (i : Fin P.num_foldings)
    (h_large : FRI_Is_Large_Subset P f_0 bound i i.isLt (FRI_W P f_0 T i))
    (u_next : FRI_domain P (i + 1) → F)
    (h_u_next_in_code : u_next ∈ FRI_code P (i + 1))
    (h_agree_next : ∀ z ∈ FRI_W P f_0 T (i + 1),
        Fold (FRI_domain P i) (P.m i)
          (extend_by_zero (FRI_domain P i) (FRI_oracle_at_round P f_0 T i i.isLt))
          (T.alpha i) z =
        extend_by_zero (FRI_domain P (i + 1)) u_next z)
    (h_no_bad : ¬ FRI_BadEvent P f_0 bound i (FRI_oracle_at_round P f_0 T i i.isLt) (T.alpha i)) :
    ∃ u_curr ∈ FRI_code P i, ∀ x ∈ FRI_W P f_0 T i,
        extend_by_zero (FRI_domain P i) (FRI_oracle_at_round P f_0 T i i.isLt) x =
        extend_by_zero (FRI_domain P i) u_curr x := by
  simp_all only [FRI_BadEvent, FRI_Is_Large_Subset, not_forall,
    not_exists, not_and, Decidable.not_not, forall_exists_index, and_imp]
  contrapose! h_no_bad
  refine ⟨FRI_W P f_0 T i, h_large.1, h_large.2, u_next, h_u_next_in_code, ?_, ?_⟩
  · simpa only [FRI_W, Fin.is_lt, ↓reduceDIte] using h_agree_next
  · exact h_no_bad

-- Note: Main theorems for query soundness moved to QuerySoundness.lean

end FRI_MCA_And_Query_Analysis

/-!
## Lemmas for Eliminating Assumptions from FRI_RBR_Soundness

These lemmas prove that the domain-related assumptions in the main theorem
can be derived from the FRI parameters, rather than being independent axioms.
-/

/-
All evaluation domains are non-empty at every round.
-/
lemma FRI_domain_card_pos (P : FRIParameters F) (i : Fin (P.num_foldings + 1)) :
    0 < (FRI_domain P i).card := by
  induction i using Fin.induction with
  | zero => exact FRI_D0_card_pos P
  | succ i ih =>
    have h_domain_eq := FRI_domain_succ_eq P i i.isLt
    simpa only [Fin.val_succ, h_domain_eq, Finset.card_pos] using
      (Finset.card_pos.mp ih).image (· ^ P.m ⟨i, i.isLt⟩)

/-
FRI_distance_star is non-negative.
Requires that the bound is small enough that 1 - bound - 1/|D₀| ≥ 0.
-/
lemma FRI_distance_star_nonneg (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (h_bound_valid : bound + 1 / P.D_0.card ≤ 1) :
    0 ≤ FRI_distance_star P f_0 bound := by
  simp only [FRI_distance_star]
  exact le_min (relDistanceToSet_nonneg f_0 (FRI_code P 0).carrier) (by grind)

/-
FRI_distance_star is at most 1.
-/
lemma FRI_distance_star_le_one (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) :
    FRI_distance_star P f_0 bound ≤ 1 := by
  unfold FRI_distance_star
  refine (min_le_left ..).trans ?_
  -- Show relDistanceToSet ≤ 1 since relDistance is hammingDist / card
  unfold relDistanceToSet
  have h_zero_in_code := Submodule.zero_mem (FRI_code P 0)
  refine csInf_le_of_le ⟨0, fun d ⟨g, _, hd⟩ ↦ hd ▸ by unfold relDistance; positivity⟩
    ⟨0, h_zero_in_code, rfl⟩ ?_
  unfold relDistance
  rw [div_le_one (by simp only [Fintype.card_coe]; exact Nat.cast_pos.mpr (FRI_D0_card_pos P))]
  exact_mod_cast hammingDist_le_card_fintype

/-
The product of remaining folding factors divides FRI_degree.
This is the key divisibility property derived from h_m_dvd_d.
-/
lemma prod_remaining_m_dvd_FRI_degree (P : FRIParameters F) (i : ℕ) (hi : i ≤ P.num_foldings) :
    (∏ j : Fin P.num_foldings with i ≤ j.val, P.m j) ∣ FRI_degree P i := by
  induction i with
  | zero =>
    simp only [Nat.zero_le, Finset.filter_true_of_mem, Finset.mem_univ, implies_true]
    exact P.h_m_dvd_d
  | succ i ih =>
    by_cases hi' : i < P.num_foldings
    · have := ih hi'.le
      rw [FRI_degree_succ_eq P i hi']
      refine Nat.dvd_div_of_mul_dvd ?_
      have h_mem : ⟨i, hi'⟩ ∈ Finset.filter (fun j : Fin P.num_foldings ↦ i ≤ (j : ℕ))
          Finset.univ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      rw [Finset.prod_eq_mul_prod_diff_singleton h_mem] at this
      convert this using 2
      refine Finset.prod_bij (fun j _ ↦ j) ?_ ?_ ?_ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_singleton]
        exact fun a ha ↦ ⟨Nat.le_of_succ_le ha, ne_of_gt (Nat.lt_of_succ_le ha)⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, imp_self, implies_true]
      · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, exists_prop, exists_eq_right, and_imp]
        exact fun j hj₁ hj₂ ↦ Nat.succ_le_of_lt (hj₁.lt_of_ne (Fin.val_injective.ne hj₂).symm)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, implies_true]
    · grind

/-
m_i divides FRI_degree at round i.
-/
lemma m_dvd_FRI_degree (P : FRIParameters F) (i : Fin P.num_foldings) :
    P.m i ∣ FRI_degree P i :=
  (Finset.dvd_prod_of_mem _ (by grind)).trans <| prod_remaining_m_dvd_FRI_degree P i.val i.isLt.le

/-
The FRI degree at any round is positive.
This follows from h_d0_pos and the divisibility structure.
-/
lemma FRI_degree_pos (P : FRIParameters F) (i : ℕ) (hi : i ≤ P.num_foldings) :
    0 < FRI_degree P i := by
  induction i with
  | zero => exact P.h_d0_pos
  | succ i ih =>
    have hi' := Nat.lt_of_succ_le hi
    exact (FRI_degree_succ_eq P i hi') ▸
      Nat.div_pos (Nat.le_of_dvd (ih hi'.le) (m_dvd_FRI_degree P ⟨i, hi'⟩)) (P.h_m_pos ⟨i, hi'⟩)

/-
The FRI degree at round i is at least m_i.
This follows from FRI_degree_pos and m_dvd_FRI_degree.
-/
lemma FRI_degree_ge_m (P : FRIParameters F) (i : Fin P.num_foldings) :
    FRI_degree P i ≥ P.m i :=
  Nat.le_of_dvd (FRI_degree_pos P i i.isLt.le) (m_dvd_FRI_degree P i)
