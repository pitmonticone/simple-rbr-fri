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

set_option linter.mathlibStandardSet false

open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise

set_option maxHeartbeats 0
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 20000
set_option synthInstance.maxSize 128

set_option relaxedAutoImplicit false
set_option autoImplicit false

noncomputable section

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
-- Note: FRI_expected_err_fold and FRI_expected_err_query removed - use FRI_round_error_fold and FRI_round_error_query instead

/-- A set S is large enough if its image under the power map has size at least (1 - δ*) · |D_{i+1}|.

This is condition (a) in the bad event for folding rounds, ensuring that the folded
function agrees with a codeword on a large subset.

**Reference:** Theorem 5.2 (pages 15-16), condition (a) in state function definition. -/
def FRI_Is_Large_Subset (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (i : ℕ) (hi : i < P.num_foldings) (S : Finset F) : Prop :=
  S ⊆ FRI_domain P i ∧
  (pow_domain S (P.m ⟨i, hi⟩)).card ≥ (1 - FRI_distance_star P f_0 bound) * (FRI_domain P (i + 1)).card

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

/-- The probability of the bad event for round i (using FRI_BadEvent) -/
noncomputable def FRI_BadEvent_Prob [Fintype F]
    (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (i : Fin P.num_foldings) (f_prev : FRI_domain P i → F) : ℝ :=
  let bad_set := Finset.univ.filter (fun alpha => FRI_BadEvent P f_0 bound i f_prev alpha)
  (bad_set.card : ℝ) / Fintype.card F

/-- Helper to get the oracle function at round i for use in FRI_State.
    Round 0 returns f_0, rounds 1..k return T.f (i-1). -/
def FRI_oracle_at_round (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P)
    (i : ℕ) (hi : i < P.num_foldings) : FRI_domain P i → F :=
  if h0 : i = 0 then
    fun x =>
      have hx_D0 : x.val ∈ P.D_0 := by
        have := x.property
        simp only [FRI_domain, h0] at this
        exact this
      f_0 ⟨x.val, hx_D0⟩
  else
    have hi' : i - 1 < P.num_foldings := by omega
    fun x =>
      have h_idx : i = (i - 1) + 1 := by omega
      have hx' : x.val ∈ FRI_domain P ((i - 1) + 1) := by rw [← h_idx]; exact x.property
      T.f ⟨i - 1, hi'⟩ ⟨x.val, hx'⟩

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

lemma FRI_State_step (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P) (i : ℕ) (h : i < P.num_foldings) :
    FRI_State P f_0 bound T (i + 1) ↔
    FRI_State P f_0 bound T i ∨ FRI_BadEvent P f_0 bound ⟨i, h⟩ (FRI_oracle_at_round P f_0 T i h) (T.alpha ⟨i, h⟩) := by
  rw [FRI_State]
  simp [h]

lemma FRI_State_monotone (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P) (i j : ℕ) (h : i ≤ j) :
    FRI_State P f_0 bound T i → FRI_State P f_0 bound T j := by
      induction' j with j ih generalizing i;
      · aesop;
      · cases h <;> simp_all +decide [ FRI_State ];
        bound

-- Note: FRI_error_fn removed - use FRI_round_error_fold instead

/-
The FRI bad event definition is equivalent to the generic folding bad event definition with the appropriate parameters.
-/
lemma FRI_BadEvent_eq_Folding_Bad_Event (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (i : Fin P.num_foldings) (f_prev : FRI_domain P i → F) (alpha : F) :
    FRI_BadEvent P f_0 bound i f_prev alpha ↔
    Folding_Bad_Event (FRI_domain P i) (P.m i) (FRI_degree P i) f_prev alpha (FRI_distance_star P f_0 bound) := by
      constructor;
      · rintro ⟨ S, hS₁, hS₂ ⟩;
        refine' ⟨ S, hS₁.1, _, _ ⟩;
        · convert hS₁.2 using 1;
          rw [ FRI_domain_succ_eq P i i.2 ];
        · convert hS₂ using 1;
          unfold FRI_code;
          rw [ show FRI_domain P ( i + 1 ) = pow_domain ( FRI_domain P i ) ( P.m i ) from FRI_domain_succ_eq P i i.2 ];
          rw [ show FRI_degree P ( i + 1 ) = FRI_degree P i / P.m i from ?_ ];
          exact dif_pos i.2;
      · rintro ⟨ S, hS₁, hS₂, hS₃ ⟩;
        refine' ⟨ S, ⟨ hS₁, _ ⟩, _ ⟩;
        · convert hS₂ using 1;
          rw [ FRI_domain_succ_eq P i i.2 ];
        · convert hS₃ using 1;
          simp +decide [ FRI_code ];
          rw [ FRI_domain_succ_eq P i i.is_lt ];
          simp +decide [ FRI_degree ]

lemma relDistanceToSet_nonneg {D S : Type*} [Fintype D] [DecidableEq S] (f : D → S) (C : Set (D → S)) :
    0 ≤ relDistanceToSet f C := by
  unfold relDistanceToSet
  apply Real.sInf_nonneg
  intro d hd
  obtain ⟨g, hg, rfl⟩ := hd
  unfold relDistance
  apply div_nonneg
  · norm_cast
    exact Nat.cast_nonneg _
  · norm_cast
    exact Nat.cast_nonneg _

-- Note: Using pow_domain_subset from SimpleRbrFri.Core instead of defining subset_pow_domain here

/-
Polynomial decomposition into components modulo m.
-/
/-- The j-th component of the polynomial P in the decomposition P(X) = sum_j P_j(X^m) X^j -/
def poly_component {F : Type*} [Semiring F] (P : Polynomial F) (m : ℕ) (j : Fin m) : Polynomial F :=
  ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff (k * m + j)) * Polynomial.X ^ k

/-- P(X) = sum_j P_j(X^m) X^j -/
lemma poly_decomposition {F : Type*} [Semiring F] (P : Polynomial F) (m : ℕ) (hm : m > 0) :
    P = ∑ j : Fin m, (poly_component P m j).comp (Polynomial.X ^ m) * Polynomial.X ^ (j : ℕ) := by
  unfold poly_component;
  ext n;
  rw [ ← Nat.div_add_mod n m ];
  simp +decide [ mul_assoc, Finset.sum_mul ];
  rw [ Finset.sum_eq_single ⟨ n % m, Nat.mod_lt _ hm ⟩ ] <;> simp +decide [ ← pow_mul, mul_comm ];
  · rw [ Finset.sum_eq_single ( n / m ) ] <;> simp +decide [ mul_comm m ];
    · aesop;
    · exact fun h => Polynomial.coeff_eq_zero_of_natDegree_lt <| by nlinarith [ Nat.div_mul_le_self n m, Nat.zero_le ( n % m ) ] ;
  · intro b hb; rw [ Finset.sum_eq_zero ] ; intros ; simp_all +decide [ ← pow_add, add_comm ] ;
    intro h; have := congr_arg ( · % m ) h; simp +decide [ Nat.add_mod, Nat.mod_eq_of_lt b.2 ] at this;
    exact False.elim ( hb ( Fin.ext this.symm ) )

/-
Uniqueness of Lagrange interpolation polynomial.
-/
lemma Lagrange.interpolate_eq_of_degree_lt {F : Type*} [Field F] [DecidableEq F]
  (S : Finset F) (f : F → F) (Q : Polynomial F)
  (h_deg : Q.degree < S.card)
  (h_agree : ∀ x ∈ S, Q.eval x = f x) :
  Lagrange.interpolate S id f = Q := by
  refine' Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq _ _ _;
  exact S;
  · refine' lt_of_le_of_lt ( Polynomial.degree_sub_le _ _ ) ( max_lt _ _ );
    · by_cases hS : S.Nonempty <;> simp_all +decide [ Lagrange.interpolate ];
      refine' lt_of_le_of_lt ( Polynomial.degree_sum_le _ _ ) ( Finset.sup_lt_iff _ |>.2 _ );
      · exact WithBot.bot_lt_coe _;
      · intro x hx
        have h_deg_basis : Polynomial.degree (Lagrange.basis S id x) < S.card := by
          rw [ Lagrange.degree_basis ] <;> aesop;
        by_cases h : f x = 0 <;> simp_all +decide;
        exact WithBot.bot_lt_coe _;
    · exact h_deg;
  · simp_all +decide [ Polynomial.eval_finset_sum ];
    intro x hx; rw [ Finset.sum_eq_single x ] <;> simp_all +decide [ Lagrange.basis ] ;
    · simp +decide [ Polynomial.eval_prod, Lagrange.basisDivisor ];
      rw [ Finset.prod_eq_one fun y hy => by rw [ inv_mul_cancel₀ ] ; exact sub_ne_zero_of_ne <| by aesop ] ; simp +decide;
    · exact fun y hy hyx => Or.inr ( by rw [ Polynomial.eval_prod ] ; exact Finset.prod_eq_zero ( Finset.mem_erase_of_ne_of_mem ( Ne.symm hyx ) hx ) ( by simp +decide [ Lagrange.basisDivisor ] ) )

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
lemma FRI_code_cast_eq_reedSolomon {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (i : ℕ) (h : i < P.num_foldings) :
    FRI_code_cast P i h = reedSolomon (pow_domain (FRI_domain P i) (P.m ⟨i, h⟩)) (FRI_degree P (i + 1)) := by
  apply Submodule.ext
  intro f
  simp [FRI_code_cast];
  constructor;
  · rintro ⟨ y, hy, rfl ⟩;
    obtain ⟨ p, hp, rfl ⟩ := hy;
    exact ⟨ p, hp, rfl ⟩;
  · rintro ⟨ g, hg, rfl ⟩;
    refine' ⟨ _, _, _ ⟩;
    exact fun x => g.eval x;
    · exact ⟨ g, hg, rfl ⟩;
    · rfl

-- Note: Green set lemmas moved to QuerySoundness.lean

/-
The initial domain D_0 is nonempty.
-/
lemma FRI_D0_nonempty (P : FRIParameters F) : P.D_0.Nonempty := by
  -- From h_d0_le_D0 : d_0 ≤ D_0.card / 2 and h_d0_pos : 0 < d_0
  -- we get D_0.card > 0
  have h_card_pos : 0 < P.D_0.card := by
    have : P.d_0 ≤ P.D_0.card / 2 := P.h_d0_le_D0
    have : 0 < P.d_0 := P.h_d0_pos
    omega
  exact Finset.card_pos.mp h_card_pos

/-
The cardinality of the initial domain D_0 is positive.
-/
lemma FRI_D0_card_pos {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) : 0 < (FRI_domain P 0).card := by
  rw [FRI_domain]
  exact Finset.card_pos.mpr (FRI_D0_nonempty P)

/-
The FRI domain at round 0 is exactly D_0.
-/
lemma FRI_domain_zero_eq_D0 (P : FRIParameters F) : FRI_domain P 0 = P.D_0 := by
  rfl

-- Note: Using FRI_degree_succ_eq from SimpleRbrFri.Core instead

/-
Definitions of error functions for FRI round-by-round soundness (from 20251226-3.lean).
-/
-- Note: FRI_round_error_fold and FRI_round_error_query are defined in Core.lean

/-
Definitions of probability measures for FRI folding and query rounds (from 20251226-3.lean).
-/
section FRI_Probabilities

open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
open ENNReal

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]

end FRI_Probabilities

/-
MCA Hypothesis definitions, query phase analysis, and additional soundness theorems
-/

section FRI_MCA_And_Query_Analysis

open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
open ENNReal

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
        unfold FRI_BadEvent FoldingBadEvent;
        unfold FRI_Is_Large_Subset FRI_code_cast; simp +decide [ FRI_domain_succ_eq ] ;
        simp +decide [ extend_by_zero ];
        simp +decide [ eq_comm, FRI_domain_succ_eq ];
        exact ⟨ fun ⟨ S, hS₁, hS₂, hS₃ ⟩ => ⟨ S, hS₁.1, hS₁.2, hS₂, hS₃ ⟩, fun ⟨ S, hS₁, hS₂, hS₃, hS₄ ⟩ => ⟨ S, ⟨ hS₁, hS₂ ⟩, hS₃, hS₄ ⟩ ⟩

omit [DecidableEq F] in
/-
Mutual Correlated Agreement is preserved under domain equivalence.
-/
/-- Helper lemma: Mutual Correlated Agreement is preserved under domain equivalence -/
lemma MutualCorrelatedAgreement_map_equiv [Fintype F] [DecidableEq F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {L L' : Type*} [Fintype L] [Fintype L']
    (Gen : ProximityGenerator F)
    (C : Submodule F (L → F))
    (bound : ℝ) (errorstar : ℕ → ℝ → ℝ)
    (e : L' ≃ L)
    (h_mca : MutualCorrelatedAgreement Gen C bound errorstar) :
    MutualCorrelatedAgreement Gen (C.map (LinearEquiv.funCongrLeft F F e)) bound errorstar := by
      intro m f delta hδ_nonneg hδ_lt;
      convert h_mca m ( fun i => f i ∘ e.symm ) delta hδ_nonneg hδ_lt using 1;
      congr with r ; simp +decide [ BadEvent ];
      constructor <;> rintro ⟨ S, hS₁, hS₂, hS₃ ⟩;
      · refine' ⟨ S.image e, _, _, _ ⟩;
        · rw [ Finset.card_image_of_injective _ e.injective ] ; simpa [ Fintype.card_congr e ] using hS₁;
        · grind;
        · obtain ⟨ i, hi ⟩ := hS₃;
          exact ⟨ i, fun u hu => by obtain ⟨ x, hx₁, hx₂ ⟩ := hi u hu; exact ⟨ e x, Finset.mem_image_of_mem _ hx₁, by simpa using hx₂ ⟩ ⟩;
      · refine' ⟨ S.image e.symm, _, _, _ ⟩ <;> simp_all +decide [ Finset.card_image_of_injective, Function.Injective ];
        simpa [ Fintype.card_congr e.symm ] using hS₁

omit [Field F] [DecidableEq F] in
/-
Helper lemma: The measure of a set under the uniform distribution is its cardinality divided by the total cardinality.
-/
lemma uniform_measure_eq_card_div [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F] [Nonempty F] (S : Set F) [DecidablePred (· ∈ S)] :
    (PMF.uniformOfFintype F).toMeasure S = (Finset.univ.filter (· ∈ S)).card / Fintype.card F := by
      simp +decide [div_eq_mul_inv];
      simp +decide [ Finset.sum_ite, Set.indicator ]

/-!
## Query Phase Definitions

Definitions needed for query phase soundness analysis.
These support the lemmas in QuerySoundness.lean.
-/

/-- Bad query points: points in D_0 that pass all local checks -/
def FRI_BadQuery_Points (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) : Finset {x // x ∈ P.D_0} :=
  P.D_0.attach.filter (fun s => ∀ i, FRI_local_check P f_0 T s i)

/-- W_i: The set of query points at round i.
    W_0 is the set of bad query points, and W_{i+1} = W_i^{m_i} -/
def FRI_W (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) : ℕ → Finset F
  | 0 => (FRI_BadQuery_Points P f_0 T).image Subtype.val
  | i + 1 => if h : i < P.num_foldings then pow_domain (FRI_W P f_0 T i) (P.m ⟨i, h⟩) else ∅

/-- Property: The size of the domain decreases by a factor of m at each step -/
def FRI_Domain_Size_Property (P : FRIParameters F) : Prop :=
  ∀ i (h : i < P.num_foldings), (FRI_domain P i).card = P.m ⟨i, h⟩ * (FRI_domain P (i + 1)).card

/-- The domain size property follows from the foldability of FRI domains -/
lemma FRI_Domain_Size_Property_of_foldable (P : FRIParameters F) : FRI_Domain_Size_Property P := by
  intro i h
  -- FRI_domain P (i + 1) is the pow_domain of FRI_domain P i
  have h_def : FRI_domain P (i + 1) = pow_domain (FRI_domain P i) (P.m ⟨i, h⟩) := by
    rw [FRI_domain]
    simp [h]
  rw [h_def]
  -- From foldability, we have |pow_domain D m| = |D| / m
  have h_foldable := FRI_domain_foldable P ⟨i, h⟩
  rw [foldable_pow_domain_card (FRI_domain P i) (P.m ⟨i, h⟩) h_foldable]

/-- Query phase acceptance probability -/
def FRI_query_prob [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P) : ENNReal :=
  if h : Nonempty { x // x ∈ P.D_0 } then
    have : Nonempty (Fin P.q_rep → { x // x ∈ P.D_0 }) := by
      inhabit { x // x ∈ P.D_0 }
      exact Nonempty.intro (fun _ => default)
    (PMF.uniformOfFintype (Fin P.q_rep → { x // x ∈ P.D_0 })).toMeasure { s |
      let T' := { T with s := s }
      FRI_State P f_0 bound T' (P.num_foldings + 1) }
  else 0

/-!
## Query Phase Helper Lemmas

Basic properties of W sets and related structures.
-/

lemma FRI_W_subset_D0 (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) :
    FRI_W P f_0 T 0 ⊆ P.D_0 := by
      rw [FRI_W]
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      exact y.2

lemma FRI_W_subset_domain (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (i : ℕ) :
    FRI_W P f_0 T i ⊆ FRI_domain P i := by
      induction' i using Nat.strong_induction_on with i ih;
      rcases i with ( _ | i );
      · intro x hx;
        unfold FRI_W at hx; simp at hx;
        obtain ⟨hx_D0, _⟩ := hx;
        exact hx_D0;
      · by_cases h : i < P.num_foldings <;> simp_all +decide [ FRI_W ];
        · -- By definition of $FRI_domain$, we know that $FRI_domain P (i + 1) = pow_domain (FRI_domain P i) (P.m ⟨i, h⟩)$.
          have h_domain_succ : FRI_domain P (i + 1) = pow_domain (FRI_domain P i) (P.m ⟨i, h⟩) := by
            exact FRI_domain_succ_eq P i h;
          exact h_domain_succ ▸ Finset.image_subset_image ( ih i ( Nat.lt_succ_self i ) );
        · grind

lemma FRI_in_D0_of_in_W0_classical (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (x : F) (hx : x ∈ FRI_W P f_0 T 0) : x ∈ P.D_0 := by
  have h := FRI_W_subset_domain P f_0 T 0 hx
  rw [FRI_domain_zero_eq_D0] at h
  exact h

lemma FRI_W_size_le (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (i : ℕ) (h : i < P.num_foldings) :
    (FRI_W P f_0 T i).card ≤ P.m ⟨i, h⟩ * (FRI_W P f_0 T (i + 1)).card := by
      have hWi_succ : FRI_W P f_0 T (i + 1) = pow_domain (FRI_W P f_0 T i) (P.m ⟨i, h⟩) := by
        exact dif_pos h;
      have hWi_card : ∀ y ∈ FRI_W P f_0 T (i + 1), (Block (FRI_W P f_0 T i) (P.m ⟨i, h⟩) y).card ≤ P.m ⟨i, h⟩ := by
        intro y hy
        apply card_block_le_m;
        exact P.h_m_pos _;
      have hWi_card_sum : (FRI_W P f_0 T i).card = ∑ y ∈ FRI_W P f_0 T (i + 1), (Block (FRI_W P f_0 T i) (P.m ⟨i, h⟩) y).card := by
        rw [ hWi_succ ];
        rw [ ← Finset.card_biUnion ];
        · congr with x ; simp +decide [ Block, pow_domain ];
          exact fun hx => ⟨ x, hx, rfl ⟩;
        · intro x hx y hy hxy; simp_all +decide [ Finset.disjoint_left, Block ] ;
      calc (FRI_W P f_0 T i).card
          = ∑ y ∈ FRI_W P f_0 T (i + 1), (Block (FRI_W P f_0 T i) (P.m ⟨i, h⟩) y).card := hWi_card_sum
        _ ≤ ∑ y ∈ FRI_W P f_0 T (i + 1), P.m ⟨i, h⟩ := Finset.sum_le_sum hWi_card
        _ = P.m ⟨i, h⟩ * (FRI_W P f_0 T (i + 1)).card := by rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]

lemma FRI_W_ratio_le (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P)
    (h_domain_size : FRI_Domain_Size_Property P)
    (i : ℕ) (h : i < P.num_foldings) :
    ((FRI_W P f_0 T i).card : ℝ) / (FRI_domain P i).card ≤ ((FRI_W P f_0 T (i + 1)).card : ℝ) / (FRI_domain P (i + 1)).card := by
      -- By definition of $FRI\_domain$, we know that $|FRI\_domain P i| = m_i * |FRI\_domain P (i + 1)|$.
      have h_domain_size_eq : (FRI_domain P i).card = P.m ⟨i, h⟩ * (FRI_domain P (i + 1)).card := by
        exact h_domain_size i h;
      -- Substitute the domain size property into the ratio.
      have h_ratio : ((FRI_W P f_0 T i).card : ℝ) ≤ P.m ⟨i, h⟩ * ((FRI_W P f_0 T (i + 1)).card : ℝ) := by
        exact_mod_cast FRI_W_size_le P f_0 T i h;
      by_cases h1 : FRI_domain P i = ∅ <;> by_cases h2 : FRI_domain P ( i + 1 ) = ∅ <;> simp_all +decide;
      · positivity;
      · rw [ div_le_div_iff₀ ] <;> nlinarith [ show 0 < ( P.m ⟨ i, h ⟩ : ℝ ) by exact Nat.cast_pos.mpr ( P.h_m_pos _ ), show 0 < ( FRI_domain P ( i + 1 ) |> Finset.card : ℝ ) by exact Nat.cast_pos.mpr ( Finset.card_pos.mpr ( Finset.nonempty_of_ne_empty h2 ) ) ]

lemma FRI_W_eq_image (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (i : ℕ) (h : i ≤ P.num_foldings) :
    FRI_W P f_0 T i = (FRI_W P f_0 T 0).image (fun s => folded_query P s i) := by
      induction' i with i ih;
      · simp +decide [ folded_query ];
      · have h_def : FRI_W P f_0 T (i + 1) = pow_domain (FRI_W P f_0 T i) (P.m ⟨i, by linarith⟩) := by
          simp +decide [ FRI_W ];
          grind;
        simp +decide [ h_def, ih ( Nat.le_of_succ_le h ), pow_domain ];
        ext; simp +decide [ folded_query ] ;
        split_ifs <;> simp_all +decide [ Nat.lt_of_succ_le ]

lemma FRI_claim_queryphase_if_domain_small (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (bound : ℝ)
    (h_domain_size : FRI_Domain_Size_Property P)
    (i_star : Fin (P.num_foldings + 1))
    (h_small : (FRI_W P f_0 T i_star).card < (1 - FRI_distance_star P f_0 bound) * (FRI_domain P i_star).card)
    (h_D_pos : ∀ i : Fin (P.num_foldings + 1), (FRI_domain P i).card > 0) :
    (FRI_W P f_0 T 0).card < (1 - FRI_distance_star P f_0 bound) * (FRI_domain P 0).card := by
      have h_trans : ∀ i j : Fin (P.num_foldings + 1), i ≤ j → ((FRI_W P f_0 T i).card : ℝ) / (FRI_domain P i).card ≤ ((FRI_W P f_0 T j).card : ℝ) / (FRI_domain P j).card := by
        intro i j hij
        induction' j using Fin.induction with j ih generalizing i;
        · aesop;
        · cases hij.eq_or_lt <;> [ aesop; exact le_trans ( ih _ <| Nat.le_of_lt_succ ‹_› ) ( FRI_W_ratio_le P f_0 T h_domain_size _ <| Fin.castSucc_lt_last _ ) ];
      have := h_trans 0 i_star ( Nat.zero_le _ );
      rw [ div_le_div_iff₀ ] at this <;> norm_num at *;
      · nlinarith [ show ( FRI_domain P 0 |> Finset.card : ℝ ) > 0 from Nat.cast_pos.mpr ( Finset.card_pos.mpr ( h_D_pos 0 ) ) ];
      · exact h_D_pos 0;
      · exact h_D_pos i_star

lemma FRI_green_set_pow_subset {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (i : ℕ) (h : i < P.num_foldings) :
    pow_domain (FRI_green_set P f_0 T i) (P.m ⟨i, h⟩) ⊆ FRI_green_set P f_0 T (i + 1) := by
      have h_green_image : ∀ x ∈ FRI_green_set P f_0 T i, x ^ (P.m ⟨i, h⟩) ∈ FRI_green_set P f_0 T (i + 1) := by
        simp +decide [ FRI_green_set ];
        intro x hx hgreen
        have hgreen_succ : FRI_is_green P f_0 T (i + 1) (x ^ (P.m ⟨i, h⟩)) := by
          unfold FRI_is_green at hgreen; aesop;
        exact ⟨ by rw [ FRI_domain_succ_eq P i h ] ; exact Finset.mem_image_of_mem _ hx, hgreen_succ ⟩;
      exact fun x hx => by rcases Finset.mem_image.mp hx with ⟨ y, hy, rfl ⟩ ; exact h_green_image y hy;

lemma FRI_W_is_large
    (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (bound : ℝ)
    (h_W_large : ∀ i : Fin (P.num_foldings + 1),
        (FRI_W P f_0 T i).card ≥ (1 - FRI_distance_star P f_0 bound) * (FRI_domain P i).card)
    (i : Fin P.num_foldings) :
    FRI_Is_Large_Subset P f_0 bound i i.isLt (FRI_W P f_0 T i) := by
      use FRI_W_subset_domain P f_0 T i;
      convert h_W_large ⟨ i + 1, Nat.succ_lt_succ i.isLt ⟩ using 1;
      unfold FRI_W; aesop;

lemma FRI_fold_agreement_on_W
    (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (i : Fin P.num_foldings) :
    ∀ z ∈ FRI_W P f_0 T (i + 1),
      Fold (FRI_domain P i) (P.m i) (extend_by_zero (FRI_domain P i) (FRI_oracle_at_round P f_0 T i i.isLt)) (T.alpha i) z =
      extend_by_zero (FRI_domain P (i.val + 1)) (T.f i) z := by
        intro z hz;
        -- Since $z \in FRI_W P f_0 T (i + 1)$, there exists $s \in FRI_BadQuery_Points P f_0 T$ such that $z = folded_query P s (i + 1)$.
        obtain ⟨s, hs, rfl⟩ : ∃ s ∈ FRI_BadQuery_Points P f_0 T, z = folded_query P s (i + 1) := by
          have := FRI_W_eq_image P f_0 T (i + 1) (by linarith [Fin.is_lt i]);
          simp_all +decide [ Finset.ext_iff ];
          rcases hz with ⟨ a, ha, rfl ⟩ ; exact ⟨ a, by simpa [ FRI_W ] using ha, rfl ⟩ ;
        unfold FRI_BadQuery_Points at hs
        simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hs
        -- hs : ∀ (i : Fin P.num_foldings), FRI_local_check P f_0 T (↑s) i
        have hlocal := hs i
        -- hlocal : FRI_local_check P f_0 T (↑s) i
        unfold FRI_local_check at hlocal
        -- hlocal : Fold ... (fun x => FRI_get_val P f_0 T i.castSucc x) ... = FRI_get_val P f_0 T i.succ ...
        -- Goal: Fold ... (extend_by_zero ... (FRI_oracle_at_round ...)) ... = extend_by_zero ... (T.f i) ...
        -- First, show (↑i).succ = ↑i + 1
        have h_succ_eq : (↑i : ℕ).succ = ↑i + 1 := rfl
        simp only [h_succ_eq] at hlocal
        -- Now we need to show the functions are extensionally equal
        -- Key: folded_query P (↑s) (↑i + 1) ∈ FRI_domain P (↑i + 1) because s ∈ D_0 and z follows the path
        have h_z_in_domain : folded_query P (↑s) (↑i + 1) ∈ FRI_domain P (↑i + 1) := by
          have h_s_in_D0 : (↑s : F) ∈ P.D_0 := s.property
          have h_le : (↑i : ℕ) + 1 ≤ P.num_foldings := Nat.succ_le_of_lt i.isLt
          exact folded_query_in_domain P (↑s) h_s_in_D0 (↑i + 1) h_le
        -- RHS: extend_by_zero (FRI_domain P (↑i + 1)) (T.f i) z = T.f i ⟨z, h_z_in_domain⟩
        simp only [extend_by_zero, h_z_in_domain, ↓reduceDIte]
        -- Goal is now: Fold ... (extend_by_zero ... (FRI_oracle_at_round ...)) ... z = T.f i ⟨z, _⟩
        -- hlocal: Fold ... (fun x => FRI_get_val P f_0 T i.castSucc x) ... z = FRI_get_val P f_0 T i.succ z
        -- First show: FRI_get_val P f_0 T i.succ z = T.f i ⟨z, _⟩
        have h_get_val_succ : FRI_get_val P f_0 T i.succ (folded_query P (↑s) (↑i + 1)) =
                              T.f i ⟨folded_query P (↑s) (↑i + 1), h_z_in_domain⟩ := by
          unfold FRI_get_val
          have h_succ_ne_zero : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
          simp only [Fin.val_succ, Nat.add_one_ne_zero, ↓reduceDIte]
          have h_z_in_domain' : folded_query P (↑s) (↑i + 1) ∈ FRI_domain P (↑i + 1) := h_z_in_domain
          rw [dif_pos h_z_in_domain']
          congr 1
        rw [← h_get_val_succ, ← hlocal]
        -- Now show: extend_by_zero (FRI_domain P ↑i) (FRI_oracle_at_round ...) = fun x => FRI_get_val ... i.castSucc x
        congr 1
        -- Key facts about indices
        have h_castSucc_eq : i.castSucc.val = i.val := Fin.coe_castSucc i
        have h_domain_eq : FRI_domain P i.castSucc = FRI_domain P i.val := by rfl
        -- Prove function extensionality
        ext y
        simp only [extend_by_zero]
        unfold FRI_oracle_at_round FRI_get_val
        -- Case analysis: is y in the domain?
        by_cases hy : y ∈ FRI_domain P ↑i
        · -- y ∈ FRI_domain P ↑i
          simp only [hy, ↓reduceDIte]
          have h_domain_hy : y ∈ FRI_domain P i.castSucc := by rw [h_castSucc_eq]; exact hy
          -- Now case analysis on whether ↑i = 0
          by_cases h0 : (↑i : ℕ) = 0
          · -- i = 0: both return f_0
            -- When i = 0, FRI_domain P ↑i = P.D_0, so y ∈ P.D_0
            have h_y_D0 : y ∈ P.D_0 := by simp only [FRI_domain, h0] at hy; exact hy
            simp only [h0, h_castSucc_eq, dif_pos h_y_D0]
            rfl
          · -- i ≠ 0: both return T.f
            have h0' : i.castSucc.val ≠ 0 := by rw [h_castSucc_eq]; exact h0
            simp only [h0, h0', ↓reduceDIte]
            rw [dif_pos h_domain_hy]
            congr 1
        · -- y ∉ FRI_domain P ↑i: both return 0
          simp only [hy, ↓reduceDIte]
          have h_not_in : y ∉ FRI_domain P i.castSucc := by rw [h_castSucc_eq]; exact hy
          by_cases h0 : i.castSucc.val = 0
          · -- i.castSucc.val = 0, so domain is D_0
            have h_i_zero : (↑i : ℕ) = 0 := by rw [← h_castSucc_eq]; exact h0
            have h_D0 : y ∉ P.D_0 := by
              have : FRI_domain P ↑i = P.D_0 := by simp only [FRI_domain, h_i_zero]
              rw [this] at hy; exact hy
            simp only [h0, dif_neg h_D0, dif_pos trivial]
          · -- i.castSucc.val ≠ 0
            simp only [h0, h_not_in, ↓reduceDIte]

lemma FRI_induction_step
    (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (bound : ℝ)
    (i : Fin P.num_foldings)
    (h_large : FRI_Is_Large_Subset P f_0 bound i i.isLt (FRI_W P f_0 T i))
    (u_next : FRI_domain P (i + 1) → F)
    (h_u_next_in_code : u_next ∈ FRI_code P (i + 1))
    (h_agree_next : ∀ z ∈ FRI_W P f_0 T (i + 1),
        Fold (FRI_domain P i) (P.m i) (extend_by_zero (FRI_domain P i) (FRI_oracle_at_round P f_0 T i i.isLt)) (T.alpha i) z =
        extend_by_zero (FRI_domain P (i + 1)) u_next z)
    (h_no_bad : ¬ FRI_BadEvent P f_0 bound i (FRI_oracle_at_round P f_0 T i i.isLt) (T.alpha i)) :
    ∃ u_curr ∈ FRI_code P i, ∀ x ∈ FRI_W P f_0 T i,
        extend_by_zero (FRI_domain P i) (FRI_oracle_at_round P f_0 T i i.isLt) x = extend_by_zero (FRI_domain P i) u_curr x := by
          unfold FRI_BadEvent at h_no_bad;
          simp_all +decide [ FRI_Is_Large_Subset ];
          contrapose! h_no_bad;
          refine' ⟨ FRI_W P f_0 T i, h_large.1, h_large.2, u_next, h_u_next_in_code, _, _ ⟩;
          · simp_all +decide [ pow_domain, FRI_W ];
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
  induction' i using Fin.induction with i ih
  · exact FRI_D0_card_pos P
  · -- Case i + 1: Induction step
    have h_prev := ih
    have h_pos : 0 < P.m ⟨i, i.isLt⟩ := P.h_m_pos ⟨i, i.isLt⟩
    -- FRI_domain P (i + 1) = pow_domain (FRI_domain P i) (P.m ⟨i, ...⟩)
    have h_domain_eq : FRI_domain P (↑i + 1) = pow_domain (FRI_domain P ↑i) (P.m ⟨i, i.isLt⟩) := by
      exact FRI_domain_succ_eq P i i.isLt
    -- pow_domain of a nonempty set with m > 0 is nonempty
    have h_nonempty : (FRI_domain P ↑i).Nonempty := Finset.card_pos.mp h_prev
    have h_pow_nonempty : (pow_domain (FRI_domain P ↑i) (P.m ⟨i, i.isLt⟩)).Nonempty := by
      obtain ⟨x, hx⟩ := h_nonempty
      exact ⟨x ^ P.m ⟨i, i.isLt⟩, Finset.mem_image_of_mem _ hx⟩
    have : (↑i + 1 : ℕ) = ↑i.succ := rfl
    rw [← this, h_domain_eq]
    exact Finset.card_pos.mpr h_pow_nonempty

/-
FRI_distance_star is non-negative.
Requires that the bound is small enough that 1 - bound - 1/|D₀| ≥ 0.
-/
lemma FRI_distance_star_nonneg (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (h_bound_valid : bound + 1 / P.D_0.card ≤ 1) :
    0 ≤ FRI_distance_star P f_0 bound := by
  unfold FRI_distance_star
  simp only
  apply le_min
  · exact relDistanceToSet_nonneg f_0 (FRI_code P 0).carrier
  · linarith

/-
FRI_distance_star is at most 1.
-/
lemma FRI_distance_star_le_one (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) :
    FRI_distance_star P f_0 bound ≤ 1 := by
  unfold FRI_distance_star
  -- min of two values is ≤ 1 if first is ≤ 1
  apply le_trans (min_le_left _ _)
  -- relDistanceToSet is at most 1 since relDistance is a fraction (hamming / total)
  unfold relDistanceToSet
  have h_relDist_le_one : ∀ g ∈ (FRI_code P 0).carrier, relDistance f_0 g ≤ 1 := by
    intro g _
    unfold relDistance
    have h_card_pos : 0 < Fintype.card { x // x ∈ P.D_0 } := by
      rw [Fintype.card_coe]
      exact Finset.card_pos.mpr (FRI_D0_nonempty P)
    rw [div_le_one (Nat.cast_pos.mpr h_card_pos)]
    exact Nat.cast_le.mpr hammingDist_le_card_fintype
  have h_zero_in_code : (0 : FRI_domain P 0 → F) ∈ (FRI_code P 0).carrier := Submodule.zero_mem _
  -- sInf s ≤ relDistance f_0 0 ≤ 1
  calc sInf (relDistance f_0 '' (FRI_code P 0).carrier)
      ≤ relDistance f_0 0 := by
        apply csInf_le
        · use 0
          intro d hd
          obtain ⟨g, _, rfl⟩ := hd
          unfold relDistance
          positivity
        · exact ⟨0, h_zero_in_code, rfl⟩
    _ ≤ 1 := h_relDist_le_one 0 h_zero_in_code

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
    · have := ih (Nat.le_of_lt hi')
      rw [show FRI_degree P (i + 1) = FRI_degree P i / P.m ⟨i, hi'⟩ from FRI_degree_succ_eq P i hi']
      refine Nat.dvd_div_of_mul_dvd ?_
      rw [Finset.prod_eq_mul_prod_diff_singleton (show ⟨i, hi'⟩ ∈ Finset.filter (fun j : Fin P.num_foldings => i ≤ (j : ℕ)) Finset.univ from Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)] at this
      convert this using 2
      refine Finset.prod_bij (fun j _ => j) ?_ ?_ ?_ ?_ <;> simp +decide
      · exact fun a ha => ⟨Nat.le_of_succ_le ha, ne_of_gt (Nat.lt_of_succ_le ha)⟩
      · exact fun j hj₁ hj₂ => Nat.succ_le_of_lt (lt_of_le_of_ne hj₁ (Ne.symm <| by simpa [Fin.ext_iff] using hj₂))
    · -- This case is impossible: hi says i + 1 ≤ P.num_foldings (so i < P.num_foldings)
      -- but hi' says ¬ i < P.num_foldings
      omega

/-
m_i divides FRI_degree at round i.
-/
lemma m_dvd_FRI_degree (P : FRIParameters F) (i : Fin P.num_foldings) :
    P.m i ∣ FRI_degree P i := by
  have h := prod_remaining_m_dvd_FRI_degree P i.val (Nat.le_of_lt i.isLt)
  exact dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)) h

/-
The FRI degree at any round is positive.
This follows from h_d0_pos and the divisibility structure.
-/
lemma FRI_degree_pos (P : FRIParameters F) (i : ℕ) (hi : i ≤ P.num_foldings) :
    0 < FRI_degree P i := by
  induction i with
  | zero => exact P.h_d0_pos
  | succ i ih =>
    have hi' : i < P.num_foldings := Nat.lt_of_succ_le hi
    have h_deg_succ : FRI_degree P (i + 1) = FRI_degree P i / P.m ⟨i, hi'⟩ := FRI_degree_succ_eq P i hi'
    rw [h_deg_succ]
    have h_m_dvd : P.m ⟨i, hi'⟩ ∣ FRI_degree P i :=
      dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩))
        (prod_remaining_m_dvd_FRI_degree P i (Nat.le_of_lt hi'))
    exact Nat.div_pos (Nat.le_of_dvd (ih (Nat.le_of_lt hi')) h_m_dvd) (P.h_m_pos ⟨i, hi'⟩)

/-
The FRI degree at round i is at least m_i.
This follows from FRI_degree_pos and m_dvd_FRI_degree.
-/
lemma FRI_degree_ge_m (P : FRIParameters F) (i : Fin P.num_foldings) :
    FRI_degree P i ≥ P.m i := by
  have h_pos : 0 < FRI_degree P i := FRI_degree_pos P i (Nat.le_of_lt i.isLt)
  have h_dvd : P.m i ∣ FRI_degree P i := m_dvd_FRI_degree P i
  exact Nat.le_of_dvd h_pos h_dvd

end
