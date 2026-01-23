/-
# SimpleRbrFri.Soundness - Main FRI Round-by-Round Soundness Theorem

## THIS IS THE MAIN FILE TO READ FOR THE SOUNDNESS PROOF!

**Main Theorem:** `FRI_RBR_Soundness` - Theorem 5.2 from the paper

FRI has round-by-round soundness with state function σ and error functions:
- **Folding rounds:** ε^fold_i(δ) = err*(C_i, m_i, δ*)
- **Query round:** ε^query(δ) = (1 - δ*)^t

where δ* := min{δ, 1 - B(ρ) - 1/|L₀|}

This establishes that the FRI verifier correctly rejects functions far from
Reed-Solomon codes with high probability, following a round-by-round analysis
where each verifier message either keeps the state at 0 (good) or flips it to 1
(bad) with probability bounded by the error functions.

**Reference:** Theorem 5.2 (pages 15-16) - Main round-by-round soundness result

## Reading Guide

To understand the full proof:
1. **Start here** to see the main statement
2. Read `FoldingSoundness.lean` for folding phase analysis (Lemma 5.1)
3. Read `QuerySoundness.lean` for query phase analysis (Claim 5.3)
4. Compare with `Completeness.lean` for the completeness direction

Lean version: leanprover/lean4:v4.24.0
Mathlib version: f897ebcf72cd16f89ab4577d0c826cd14afaafc7

## Dependencies
- Imports: SimpleRbrFri.QuerySoundness (which imports FoldingSoundness, State, and Core)
- Imported by: SimpleRbrFri.Completeness

## Content Overview

### State Transition Properties
- `FRI_State_false_implies_no_bad_event` - State 0 at round k implies no bad events
- `FRI_agreement_at_round_zero` - Agreement at round 0 under no bad events
- `FRI_verifier_accepts_iff_s_in_W0` - Verifier acceptance characterization
- `FRI_State_independent_of_s` - State independence from query points
- `FRI_State_succ_iff_verifier_accepts` - State at k+1 iff verifier accepts

### Query Probability Analysis
- `FRI_card_bad_query_sequences` - Cardinality of accepting sequences
- `FRI_query_prob_eq_card_div` - Query probability as cardinality ratio
- `FRI_query_prob_zero_of_final_check_fail` - Zero probability if final check fails
- `FRI_accepting_set_eq_bad_query_sequences` - Accepting set characterization

### State Transition Definitions
- `FRI_State_empty_transcript` - Initial state at round 0
- `FRI_State_fold_transition` - Folding round state transition
- `FRI_State_query_transition` - Query round state transition
- `FRI_State_Transition_Prob_Fold` - Folding transition probability
- `FRI_State_Transition_Prob_Query` - Query transition probability

### Main Theorem
- **`FRI_RBR_Soundness`** - Theorem 5.2: Round-by-round soundness

Reference: Theorem 5.2 proof (pages 15-17)
-/

import SimpleRbrFri.QuerySoundness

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

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]

/-!
## State Transition Definitions

These definitions formalize the state transitions used in the round-by-round soundness framework.
-/

omit [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F] in
/-- Empty transcript property: State at round 0 equals 1 iff f_0 ∈ C_0 -/
lemma FRI_State_empty_transcript (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P) :
    FRI_State P f_0 bound T 0 ↔ f_0 ∈ (FRI_code P 0).carrier := by
  rfl

omit [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F] in
/-- Folding round transition: State at round i+1 equals State at round i OR bad event at round i -/
lemma FRI_State_fold_transition (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P)
    (i : Fin P.num_foldings) :
    FRI_State P f_0 bound T (i + 1) ↔
    FRI_State P f_0 bound T i ∨ FRI_BadEvent P f_0 bound i (FRI_oracle_at_round P f_0 T i i.isLt) (T.alpha i) := by
  have h := FRI_State_step P f_0 bound T i i.isLt
  convert h using 3

omit [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F] in
/-- Query round transition: State at round k+1 equals State at round k OR verifier accepts -/
lemma FRI_State_query_transition (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P) :
    FRI_State P f_0 bound T (P.num_foldings + 1) ↔
    FRI_State P f_0 bound T P.num_foldings ∨ FRI_verifier_accepts P f_0 T := by
  rw [FRI_State]
  simp

omit [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F] in
/-- State 0 → 1 transition at folding round i: probability is bounded by bad event probability -/
lemma FRI_State_fold_transition_prob (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (T : FRITranscript P) (i : Fin P.num_foldings)
    (h_state_0 : ¬ FRI_State P f_0 bound T i) :
    FRI_State P f_0 bound T (i + 1) ↔ FRI_BadEvent P f_0 bound i (FRI_oracle_at_round P f_0 T i i.isLt) (T.alpha i) := by
  rw [FRI_State_fold_transition]
  simp [h_state_0]

omit [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F] in
/-- State 0 → 1 transition at query round: probability equals verifier acceptance probability -/
lemma FRI_State_query_transition_prob (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (T : FRITranscript P)
    (h_state_0 : ¬ FRI_State P f_0 bound T P.num_foldings) :
    FRI_State P f_0 bound T (P.num_foldings + 1) ↔ FRI_verifier_accepts P f_0 T := by
  rw [FRI_State_query_transition]
  simp [h_state_0]

/-!
### State Transition Probabilities

These definitions capture the probability of state transitions matching the paper's formulation:
- `Pr[State(tr) = 0 ∧ State(tr || α_i) = 1]` for folding rounds
- `Pr[State(tr) = 0 ∧ State(tr || s) = 1]` for query round
-/

/--
Probability of state transition at folding round i:
`Pr_α[State(T, i) = 0 ∧ State(T with α_i := α, i+1) = 1]`

This is the probability over random verifier challenge α that the state changes from 0 to 1.
When State(i) = 0, this equals the probability of the bad event occurring.
-/
noncomputable def FRI_State_Transition_Prob_Fold [Fintype F]
    (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P) (i : Fin P.num_foldings) : ℝ :=
  if FRI_State P f_0 bound T i then 0
  else FRI_BadEvent_Prob P f_0 bound i (FRI_oracle_at_round P f_0 T i i.isLt)

/--
Probability of state transition at query round:
`Pr_s[State(T, k) = 0 ∧ State(T with s := s, k+1) = 1]`

This is the probability over random query points s that the state changes from 0 to 1.
When State(k) = 0, this equals the probability that all query points pass local checks.
-/
noncomputable def FRI_State_Transition_Prob_Query [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P) : ENNReal :=
  if FRI_State P f_0 bound T P.num_foldings then 0
  else FRI_query_prob P f_0 bound T

omit [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F] in
/-- When State(i) = 0, the fold transition probability equals the bad event probability -/
lemma FRI_State_Transition_Prob_Fold_eq [Fintype F]
    (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P) (i : Fin P.num_foldings)
    (h_state_0 : ¬ FRI_State P f_0 bound T i) :
    FRI_State_Transition_Prob_Fold P f_0 bound T i = FRI_BadEvent_Prob P f_0 bound i (FRI_oracle_at_round P f_0 T i i.isLt) := by
  simp [FRI_State_Transition_Prob_Fold, h_state_0]

omit [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F] in
/-- When State(k) = 0, the query transition probability equals the query probability -/
lemma FRI_State_Transition_Prob_Query_eq [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P)
    (h_state_0 : ¬ FRI_State P f_0 bound T P.num_foldings) :
    FRI_State_Transition_Prob_Query P f_0 bound T = FRI_query_prob P f_0 bound T := by
  simp [FRI_State_Transition_Prob_Query, h_state_0]

/-!
## Main Theorem: FRI Round-by-Round Soundness (Theorem 5.2)
-/

/--
**Theorem 5.2: FRI Round-by-Round Soundness**

FRI has round-by-round soundness with a State function `FRI_State` and error functions
`ε^fold_i` and `ε^query` as described below.

**State Function** (defined as `FRI_State` in SimpleRbrFri.State):

**Main FRI Round-by-Round Soundness Theorem.**

This establishes that the FRI protocol has round-by-round soundness with state function σ
and error functions:
- **Folding rounds:** ε^fold_i(δ) = err*(C_i, m_i, δ*)
- **Query round:** ε^query(δ) = (1 - δ*)^t

**State Function σ:**

- **(Round 0) Empty transcript:** σ(f₀, ∅) = 1 iff f₀ ∈ C₀

- **(Rounds 1 to k) Folding rounds:** For round i ∈ [k], given transcript
  tr = (α₁, f₁, ..., α_{i-1}, f_{i-1}) and verifier message α_i,
  we set σ(f₀, tr || α_i) = 0 if there exists a set S ⊆ L_{i-1} such that:
  (a) |S^{m_i}| ≥ (1 - δ*) · |L_i|  (large subset condition)
  (b) Fold(f_{i-1}, m_i, α_i) agrees with some u' ∈ C_i on S^{m_i}
  (c) f_{i-1} does NOT agree with any u ∈ C_{i-1} on S

- **(Round k+1) Query round:** σ(f₀, tr || s) = 1 iff:
  1. The final prover message f_k ∈ C_k, and
  2. For all query repetitions j and all rounds i, the local fold checks pass

**Error Bounds:**

- **Folding rounds:** Pr[σ(tr) = 0 ∧ σ(tr || α_i) = 1] ≤ ε^fold_i(δ) = err*(C_i, m_i, δ*)
- **Query round:** Pr[σ(tr) = 0 ∧ σ(tr || s) = 1] ≤ ε^query(δ) = (1 - δ*)^t

where:
- δ := Δ(f₀, C₀) is the relative distance from f₀ to code C₀
- δ* := min{δ, 1 - B(ρ) - 1/|L₀|} is the effective distance bound
- B(ρ) is the proximity bound for the powers generator
- err* is the error function from mutual correlated agreement
- t is the number of query repetitions

**Reference:** Theorem 5.2 (pages 15-16) - Main round-by-round soundness result.
-/
theorem FRI_RBR_Soundness
    (P : FRIParameters F)
    (bound : ℝ) (errorstar : ℕ → ℝ → ℝ)
    (h_mca : FRI_MCA_Hypothesis P bound errorstar)
    (h_bound_valid : bound + 1 / P.D_0.card ≤ 1)
    (f_0 : P.D_0 → F) :
    -- Part 0: Initial State (Round 0)
    -- State(f_0, ∅) = 1 iff f_0 ∈ C_0
    (∀ T : FRITranscript P, FRI_State P f_0 bound T 0 ↔ f_0 ∈ (FRI_code P 0).carrier)
    ∧
    -- Part 1: Folding rounds (Rounds 1 to k)
    -- Pr[State(T, i) = 0 ∧ State(T || α, i+1) = 1] ≤ ε^fold_i(δ*)
    -- Note: IsFoldable and FRI_degree ≥ m are derived from FRIParameters
    (∀ T : FRITranscript P,
      ∀ i : Fin P.num_foldings,
      FRI_distance_star P f_0 bound < 1 - bound →
      0 ≤ FRI_error_fold P bound errorstar i (FRI_distance_star P f_0 bound) →
      FRI_State_Transition_Prob_Fold P f_0 bound T i ≤ FRI_error_fold P bound errorstar i (FRI_distance_star P f_0 bound))
    ∧
    -- Part 2: Query round (Round k+1)
    -- Pr[State(T, k) = 0 ∧ State(T || s, k+1) = 1] ≤ (1 - δ*)^t
    -- Note: f_0 is now a separate parameter, not part of the transcript
    (∀ T : FRITranscript P,
      FRI_State_Transition_Prob_Query P f_0 bound T ≤ ENNReal.ofReal ((1 - FRI_distance_star P f_0 bound) ^ P.q_rep)) := by
  -- Derive the properties from the FRI parameters
  have h_domain_size : FRI_Domain_Size_Property P := FRI_Domain_Size_Property_of_foldable P
  have h_D_pos : ∀ i : Fin (P.num_foldings + 1), (FRI_domain P i).card > 0 :=
    fun i => FRI_domain_card_pos P i
  have h_delta_star_nonneg : 0 ≤ FRI_distance_star P f_0 bound := FRI_distance_star_nonneg P f_0 bound h_bound_valid
  have h_delta_star_le_one : FRI_distance_star P f_0 bound ≤ 1 := FRI_distance_star_le_one P f_0 bound
  and_intros
  -- Part 0: Initial State
  · intro T
    exact FRI_State_empty_transcript P f_0 bound T
  -- Part 1: Folding soundness (using State transition probability)
  · intro T i h_delta_lt h_error_nonneg
    -- Case split on whether State(i) = 1 or State(i) = 0
    by_cases h_state : FRI_State P f_0 bound T i
    · -- If State(i) = 1, the transition probability is 0
      simp [FRI_State_Transition_Prob_Fold, h_state, h_error_nonneg]
    · -- If State(i) = 0, use the folding soundness lemma
      rw [FRI_State_Transition_Prob_Fold_eq P f_0 bound T i h_state]
      -- IsFoldable and FRI_degree ≥ m are derived from FRIParameters
      have h_foldable : IsFoldable (FRI_domain P i) (P.m i) := FRI_domain_foldable P i
      have h_deg : FRI_degree P i ≥ P.m i := FRI_degree_ge_m P i
      exact FRI_folding_soundness P bound errorstar h_mca f_0 i (FRI_oracle_at_round P f_0 T i i.isLt) h_deg h_foldable h_delta_star_nonneg h_delta_lt h_error_nonneg
  -- Part 2: Query soundness (using State transition probability)
  · intro T
    -- Case split on whether State(k) = 1 or State(k) = 0
    by_cases h_state : FRI_State P f_0 bound T P.num_foldings
    · -- If State(k) = 1, the transition probability is 0
      simp [FRI_State_Transition_Prob_Query, h_state]
    · -- If State(k) = 0, use the query soundness lemma
      rw [FRI_State_Transition_Prob_Query_eq P f_0 bound T h_state]
      exact FRI_query_soundness P f_0 bound T h_state h_domain_size h_D_pos h_delta_star_le_one

end
