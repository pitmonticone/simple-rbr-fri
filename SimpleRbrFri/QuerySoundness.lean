/-
# SimpleRbrFri.QuerySoundness - Query Phase Analysis

Main results:
- Claim 5.3: Agreement propagation through query phase
- Query soundness: Pr[Query acceptance] ≤ (1 - δ*)^t

This file proves that if no bad events occur during folding and the W sets
remain large, then the initial function f₀ must agree with a codeword on W₀.
The query phase then has bounded acceptance probability.

Lean version: leanprover/lean4:v4.24.0
Mathlib version: f897ebcf72cd16f89ab4577d0c826cd14afaafc7

## Dependencies
- Imports: SimpleRbrFri.FoldingSoundness (which imports SimpleRbrFri.State and SimpleRbrFri.Core)
- Imported by: SimpleRbrFri.Agreement

## Content Overview

### Query Phase Analysis
- `FRI_W_large_propagation` - Propagation of largeness through rounds
- `FRI_claim_queryphase_if_domain_large_induction` - Inductive agreement proof
- `FRI_claim_queryphase_if_domain_large` - Main query phase claim (Claim 5.3)
  Shows that if W_i are large and no bad events occur, then f_0 agrees with a codeword on W_0

### Green Set Properties
- `FRI_local_check_implies_green` - Local checks imply greenness
- `FRI_W_subset_green_set` - W_i is subset of green set at layer i
- `FRI_green_set_subset_domain` - Green sets are subsets of domains

### Agreement at Rounds
- `FRI_agreement_at_round` - Definition of agreement with codewords at round i
- `FRI_agreement_propagation` - KEY LEMMA: Agreement propagates backwards if no bad event
- `FRI_agreement_next_implies_fold_agreement` - Fold agreement from next round
- `FRI_agreement_at_round_base_case` - Base case: final round has agreement
- `FRI_agreement_at_round_zero` - Agreement at round 0 under appropriate conditions

### State and Verification
- `FRI_State_false_implies_no_bad_event` - State 0 implies no bad events
- `FRI_verifier_accepts_iff_s_in_W0` - Verifier accepts iff query points in W_0
- `FRI_State_independent_of_s` - State independence from query choices
- `FRI_State_succ_iff_verifier_accepts` - State at k+1 iff verifier accepts

### Query Probability
- `FRI_card_bad_query_sequences` - Cardinality of bad query sequences
- `FRI_query_prob_eq_card_div` - Query probability as cardinality ratio
- `FRI_query_prob_zero_of_final_check_fail` - Zero probability if final check fails
- `FRI_accepting_set_eq_bad_query_sequences` - Characterization of accepting set

### Query Soundness Auxiliary Lemmas
- `FRI_distance_star_le_relDistanceToSet` - δ* is at most the distance to the code
- `FRI_W0_ratio_le_case_some_small` - Case 2: When some W_i is small
- `FRI_W0_ratio_le_case_all_large` - Case 1: When all W_i are large
- `FRI_W0_ratio_le_one_minus_delta_star` - KEY: |W_0| / |D_0| ≤ 1 - δ*
- `FRI_query_prob_le_W0_ratio_pow` - Query probability bound
- `FRI_query_soundness` - Main query soundness theorem

Reference: Query phase analysis in Theorem 5.2 proof (pages 15-17)
-/

import SimpleRbrFri.FoldingSoundness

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

/-- If two functions agree on a subset W, then their relative distance is bounded by 1 - |W|/|D|.

This follows because the functions can only differ on D \ W, so the Hamming distance is at most
|D| - |W|, giving relDistance ≤ (|D| - |W|) / |D| = 1 - |W| / |D|. -/
lemma relDistance_le_of_agree_on_subset {D S : Type*} [Fintype D] [DecidableEq S]
    (f g : D → S) (W : Finset D) (h : ∀ z ∈ W, f z = g z) :
    relDistance f g ≤ 1 - (W.card : ℝ) / Fintype.card D := by
  unfold relDistance
  by_cases h_empty : Fintype.card D = 0
  · simp [h_empty]
  have h_card_pos : (0 : ℝ) < Fintype.card D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h_empty)
  -- The Hamming distance is at most the number of points where they can differ
  have h_hamming : hammingDist f g ≤ Fintype.card D - W.card := by
    -- hammingDist counts the number of points where f ≠ g
    -- Since f = g on W, they can only differ on D \ W
    unfold hammingDist
    have h_subset : (Finset.univ.filter fun x => f x ≠ g x) ⊆ (Finset.univ \ W) := by
      intro x hx
      simp at hx ⊢
      intro hx_in_W
      have := h x hx_in_W
      exact hx this
    have h_sdiff_card : (Finset.univ \ W).card = Finset.univ.card - (W ∩ Finset.univ).card := Finset.card_sdiff
    rw [Finset.inter_comm, Finset.univ_inter] at h_sdiff_card
    calc (Finset.univ.filter fun x => f x ≠ g x).card
        ≤ (Finset.univ \ W).card := Finset.card_le_card h_subset
      _ = Finset.univ.card - W.card := h_sdiff_card
      _ = Fintype.card D - W.card := by rw [Finset.card_univ]
  calc (hammingDist f g : ℝ) / Fintype.card D
      ≤ ((Fintype.card D - W.card : ℕ) : ℝ) / Fintype.card D := by
        apply div_le_div_of_nonneg_right
        · exact Nat.cast_le.mpr h_hamming
        · exact le_of_lt h_card_pos
    _ = (Fintype.card D - W.card : ℝ) / Fintype.card D := by
        simp only [Nat.cast_sub (Finset.card_le_univ W)]
    _ = Fintype.card D / Fintype.card D - W.card / Fintype.card D := by
        rw [sub_div]
    _ = 1 - W.card / Fintype.card D := by
        rw [div_self (ne_of_gt h_card_pos)]

/-
If W_0 is large, then W_i is large for all i.
This propagates the largeness property through the folding rounds.
-/
lemma FRI_W_large_propagation {F : Type*} [Field F] (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (bound : ℝ)
    (h_domain_size : FRI_Domain_Size_Property P)
    (h_large_0 : (FRI_W P f_0 T 0).card ≥ (1 - FRI_distance_star P f_0 bound) * (FRI_domain P 0).card) :
    ∀ i : Fin (P.num_foldings + 1), (FRI_W P f_0 T i).card ≥ (1 - FRI_distance_star P f_0 bound) * (FRI_domain P i).card := by
  intro i
  induction' i using Fin.induction with i ih
  · exact h_large_0
  · have h_ratio := FRI_W_ratio_le P f_0 T h_domain_size i i.isLt
    have h_prev := ih
    rw [ge_iff_le] at *
    -- We have |W_i| / |D_i| <= |W_{i+1}| / |D_{i+1}|
    -- And |W_i| >= (1 - delta) * |D_i|  => |W_i| / |D_i| >= 1 - delta
    -- So |W_{i+1}| / |D_{i+1}| >= 1 - delta
    -- So |W_{i+1}| >= (1 - delta) * |D_{i+1}|
    -- Need to handle division by zero or empty domains, but FRI parameters usually imply non-empty domains.
    -- Assuming domains are non-empty (which they are by FRI_D0_card_pos and structure).
    contrapose! h_ratio;
    rw [ div_lt_div_iff₀ ];
    · refine' lt_of_lt_of_le ( mul_lt_mul_of_pos_right h_ratio ( Nat.cast_pos.mpr ( Finset.card_pos.mpr ⟨ _, Classical.choose_spec ( Finset.card_pos.mp ( Nat.pos_of_ne_zero _ ) ) ⟩ ) ) ) _;
      · intro h; simp_all +decide [ FRI_domain ] ;
        exact h_ratio.not_ge ( Nat.cast_nonneg _ );
      · convert mul_le_mul_of_nonneg_right h_prev ( Nat.cast_nonneg ( FRI_domain P ( i + 1 ) |> Finset.card ) ) using 1 ; ring!;
    · simp +zetaDelta at *;
      exact Finset.card_pos.mp ( Nat.pos_of_ne_zero ( by rintro h; norm_num [ h ] at h_ratio; linarith ) );
    · refine' Nat.cast_pos.mpr _;
      refine' Nat.pos_of_ne_zero _;
      intro h;
      simp_all +decide [ FRI_domain ];
      exact h_ratio.not_ge ( Nat.cast_nonneg _ )

/-
Lemma: For all i, f_i agrees with some codeword u_i on W_i.
Note: The final oracle is accessed via FRI_final_oracle.
-/
lemma FRI_claim_queryphase_if_domain_large_induction
    {F : Type*} [Field F] [DecidableEq F]
    (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (bound : ℝ)
    (h_f_final : FRI_final_oracle P f_0 T ∈ FRI_code P P.num_foldings)
    (h_W_large : ∀ i : Fin (P.num_foldings + 1),
        (FRI_W P f_0 T i).card ≥ (1 - FRI_distance_star P f_0 bound) * (FRI_domain P i).card)
    (h_no_bad : ∀ i : Fin P.num_foldings, ¬ FRI_BadEvent P f_0 bound i (FRI_oracle_at_round P f_0 T i i.isLt) (T.alpha i)) :
    ∀ i : Fin (P.num_foldings + 1), ∃ u ∈ FRI_code P i, ∀ x ∈ FRI_W P f_0 T i,
      extend_by_zero (FRI_domain P i) (FRI_f P f_0 T i) x = extend_by_zero (FRI_domain P i) u x := by
        intro i;
        induction' i using Fin.reverseInduction with i ih;
        · use FRI_final_oracle P f_0 T;
          constructor;
          · exact h_f_final;
          · intro x hx;
            simp [FRI_f, FRI_final_oracle];
        · obtain ⟨ u, hu₁, hu₂ ⟩ := ih;
          have := FRI_induction_step P f_0 T bound i ?_ u hu₁ ?_ ( h_no_bad i );
          · exact this;
          · exact FRI_W_is_large P f_0 T bound h_W_large i;
          · -- Show that FRI_fold_agreement_on_W gives us what we need
            -- hu₂ says FRI_f agrees with u on W, and FRI_f at round i.succ equals T.f i
            intro z hz
            have h_fold := FRI_fold_agreement_on_W P f_0 T i z hz
            -- Key: ↑i.succ = ↑i + 1 as natural numbers
            have h_succ_eq : (↑i.succ : ℕ) = ↑i + 1 := Fin.val_succ i
            -- Convert hz to the right type
            have hz' : z ∈ FRI_W P f_0 T ↑i.succ := by simp only [h_succ_eq]; exact hz
            have h_u_agrees := hu₂ z hz'
            -- z is in the domain
            have h_z_in_domain : z ∈ FRI_domain P (↑i + 1) := FRI_W_subset_domain P f_0 T (↑i + 1) hz
            have h_z_in_domain' : z ∈ FRI_domain P ↑i.succ := by simp only [h_succ_eq]; exact h_z_in_domain
            -- FRI_f P f_0 T i.succ equals T.f i on domain elements
            have h_FRI_f_eq : FRI_f P f_0 T i.succ ⟨z, h_z_in_domain'⟩ = T.f i ⟨z, h_z_in_domain⟩ := by
              unfold FRI_f
              simp only [Fin.val_succ, Nat.add_one_ne_zero, ↓reduceDIte]
              congr 1
            -- Now conclude using h_u_agrees and h_FRI_f_eq
            rw [h_fold]
            rw [extend_by_zero, extend_by_zero] at h_u_agrees ⊢
            simp only [h_z_in_domain, h_z_in_domain', ↓reduceDIte] at h_u_agrees ⊢
            rw [← h_FRI_f_eq, h_u_agrees]

/-
Claim 5.3: If W_i are large and no bad event, then f_0 agrees with a codeword on W_0.

This is the main theorem for the query phase analysis. It shows that if:
1. The final function is in the code
2. All query sets W_i are large enough
3. No bad events occur during folding

Then there exists a codeword u_0 that agrees with f_0 on the bad query point set W_0.
Note: f_0 is now a separate parameter, not part of the transcript.
-/
lemma FRI_claim_queryphase_if_domain_large
    {F : Type*} [Field F] [DecidableEq F]
    (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (bound : ℝ)
    (h_f_final : FRI_final_oracle P f_0 T ∈ FRI_code P P.num_foldings)
    (h_W_large : ∀ i : Fin (P.num_foldings + 1),
        (FRI_W P f_0 T i).card ≥ (1 - FRI_distance_star P f_0 bound) * (FRI_domain P i).card)
    (h_no_bad : ∀ i : Fin P.num_foldings, ¬ FRI_BadEvent P f_0 bound i (FRI_oracle_at_round P f_0 T i i.isLt) (T.alpha i)) :
    ∃ u_0 ∈ FRI_code P 0, ∀ x (hx : x ∈ FRI_W P f_0 T 0),
      u_0 ⟨x, FRI_W_subset_domain P f_0 T 0 hx⟩ =
      f_0 ⟨x, (FRI_domain_zero_eq_D0 P) ▸ (FRI_W_subset_domain P f_0 T 0 hx)⟩ := by
  -- Use the induction lemma
  have h_induction := FRI_claim_queryphase_if_domain_large_induction P f_0 T bound h_f_final h_W_large h_no_bad
  specialize h_induction 0
  obtain ⟨u_i, hu_i₁, hu_i₂⟩ := h_induction
  refine ⟨u_i, hu_i₁, fun x hx => ?_⟩
  specialize hu_i₂ x hx
  unfold extend_by_zero at hu_i₂
  split_ifs at hu_i₂ <;> simp_all +decide [ FRI_f ]
  have h_in : x ∈ FRI_domain P 0 := FRI_in_D0_of_in_W0_classical P f_0 T x hx
  exact False.elim (‹¬x ∈ FRI_domain P 0› h_in)

variable {F : Type*} [Field F] [DecidableEq F]

/-!
## Green Set Properties and Agreement Lemmas

Additional lemmas for FRI soundness analysis including:
- Green set properties and relationships
- Agreement at round definitions and propagation
- Query probability calculations
- State independence lemmas
-/

/-
If a point passes all local checks, it is green.
-/
lemma FRI_local_check_implies_green (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (s : F)
    (h_local : ∀ i : Fin P.num_foldings, FRI_local_check P f_0 T s i) :
    FRI_is_green P f_0 T 0 s := by
      have h_induction : ∀ i : ℕ, i ≤ P.num_foldings → FRI_is_green P f_0 T i (folded_query P s i) := by
        intro i hi;
        induction' h : P.num_foldings - i with k ih generalizing i;
        · rw [ Nat.sub_eq_iff_eq_add ] at h;
          · unfold FRI_is_green; aesop;
          · exact hi;
        · rw [ FRI_is_green ];
          split_ifs with h;
          · have h_fold_check : FRI_fold_check P f_0 T ⟨i, h⟩ (folded_query P s (i + 1)) := by
              convert h_local ⟨ i, h ⟩ using 1;
            have h_fold_check : folded_query P s (i + 1) = (folded_query P s i) ^ (P.m ⟨i, h⟩) := by
              rw [ folded_query ];
              grind;
            grind;
          · rfl;
      simpa using h_induction 0 bot_le

/-
W_i is a subset of GreenSet_i
-/
lemma FRI_W_subset_green_set (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (i : ℕ) (h : i ≤ P.num_foldings) :
    FRI_W P f_0 T i ⊆ FRI_green_set P f_0 T i := by
      induction' i with i ih generalizing T;
      · intro x;
        simp [FRI_W];
        simp [FRI_BadQuery_Points, FRI_green_set];
        exact fun hx hlocal => ⟨ hx, FRI_local_check_implies_green P f_0 T x hlocal ⟩;
      · rw [ FRI_W ];
        split_ifs ; simp_all +decide [ FRI_green_set ];
        · intro x hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          have hy_green : FRI_is_green P f_0 T i y := by
            exact Finset.mem_filter.mp ( ih T ( Nat.le_of_succ_le h ) hy ) |>.2
          have hx_green : FRI_is_green P f_0 T (i + 1) (y ^ (P.m ⟨i, by linarith⟩)) := by
            unfold FRI_is_green at hy_green; aesop;
          exact (by
          rw [ FRI_domain ];
          simp +decide [ *, pow_domain ];
          grind);
        · exact Finset.empty_subset _

/-
Green set is a subset of the domain.
-/
lemma FRI_green_set_subset_domain (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (i : ℕ) :
    FRI_green_set P f_0 T i ⊆ FRI_domain P i := by
  intro x hx
  rw [FRI_green_set, Finset.mem_filter] at hx
  exact hx.1

/-
Property: Agreement with a codeword on the Green set at round i.
-/
def FRI_agreement_at_round (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (i : Fin (P.num_foldings + 1)) : Prop :=
  ∃ u ∈ FRI_code P i, ∀ x (hx : x ∈ FRI_green_set P f_0 T i),
    let hx_domain : x ∈ FRI_domain P i := FRI_green_set_subset_domain P f_0 T i hx
    u ⟨x, hx_domain⟩ = FRI_get_val P f_0 T i x

/-
Agreement at next round implies folded function agrees with codeword on power of green set.
-/
lemma FRI_agreement_next_implies_fold_agreement (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (i : Fin P.num_foldings)
    (h_agree_next : FRI_agreement_at_round P f_0 T i.succ) :
    ∃ u' ∈ FRI_code P i.succ, ∀ z (hz : z ∈ pow_domain (FRI_green_set P f_0 T i) (P.m i)),
      let f_prev := extend_by_zero (FRI_domain P i) (fun x => FRI_get_val P f_0 T i.castSucc x)
      Fold (FRI_domain P i) (P.m i) f_prev (T.alpha i) z = u' ⟨z, FRI_green_set_subset_domain P f_0 T i.succ (FRI_green_set_pow_subset P f_0 T i i.isLt hz)⟩ := by
  -- Extract the codeword from the agreement at round i.succ
  obtain ⟨u', hu'_code, hu'_agree⟩ := h_agree_next
  use u', hu'_code
  intro z hz
  -- z ∈ pow_domain (green_set at i) ⊆ green_set at i+1
  have hz_green : z ∈ FRI_green_set P f_0 T i.succ := FRI_green_set_pow_subset P f_0 T i i.isLt hz
  -- From hz, there exists x in green_set at i such that z = x^m
  rw [pow_domain, Finset.mem_image] at hz
  obtain ⟨x, hx_green, rfl⟩ := hz
  -- x is green at round i, so the fold check passes at y = x^m
  have hx_in_domain : x ∈ FRI_domain P i := FRI_green_set_subset_domain P f_0 T i hx_green
  have hx_green' : FRI_is_green P f_0 T i x := by
    rw [FRI_green_set, Finset.mem_filter] at hx_green
    exact hx_green.2
  -- Get the fold check from being green
  have h_fold_check : FRI_fold_check P f_0 T i (x ^ P.m i) := by
    unfold FRI_is_green at hx_green'
    simp only [i.isLt, ↓reduceDIte] at hx_green'
    exact hx_green'.2
  -- The fold check says: Fold ... = FRI_get_val ... i.succ (x^m)
  unfold FRI_fold_check at h_fold_check
  simp only []
  -- Show that Fold with extend_by_zero equals Fold without it
  have h_fold_eq : Fold (FRI_domain P i) (P.m i) (fun x => FRI_get_val P f_0 T i.castSucc x) (T.alpha i) (x ^ P.m i) =
                   Fold (FRI_domain P i) (P.m i) (extend_by_zero (FRI_domain P i) (fun x => FRI_get_val P f_0 T i.castSucc x)) (T.alpha i) (x ^ P.m i) := by
    unfold Fold
    have h_interp_eq : (Lagrange.interpolate (Block (FRI_domain P i) (P.m i) (x ^ P.m i)) id) (fun y => FRI_get_val P f_0 T i.castSucc y) =
                       (Lagrange.interpolate (Block (FRI_domain P i) (P.m i) (x ^ P.m i)) id) (extend_by_zero (FRI_domain P i) (fun y => FRI_get_val P f_0 T i.castSucc y)) := by
      apply Lagrange.interpolate_eq_of_values_eq_on
      intro y hy
      rw [Block, Finset.mem_filter] at hy
      simp only [extend_by_zero, hy.1, ↓reduceDIte]
    simp only [h_interp_eq]
  rw [← h_fold_eq, h_fold_check]
  have hz_domain : x ^ P.m i ∈ FRI_domain P i.succ := FRI_green_set_subset_domain P f_0 T i.succ hz_green
  have h_agree := hu'_agree (x ^ P.m i) hz_green
  exact h_agree.symm

/-
If BadEvent did not happen and next round has agreement, then current round has agreement.
-/
lemma FRI_agreement_propagation (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P)
    (i : Fin P.num_foldings)
    (h_not_bad : ¬ FRI_BadEvent P f_0 bound i (FRI_oracle_at_round P f_0 T i i.isLt) (T.alpha i))
    (h_large : FRI_Is_Large_Subset P f_0 bound i i.isLt (FRI_green_set P f_0 T i.castSucc))
    (h_agree_next : FRI_agreement_at_round P f_0 T i.succ) :
    FRI_agreement_at_round P f_0 T i.castSucc := by
  -- The proof uses the contrapositive of FRI_BadEvent:
  -- If the bad event didn't happen, and the fold agrees with a codeword at i+1 on S^m,
  -- then the oracle agrees with some codeword at i on S.
  unfold FRI_agreement_at_round at h_agree_next ⊢
  -- From h_agree_next, extract the codeword at round i.succ
  obtain ⟨u', hu'_code, hu'_agree⟩ := h_agree_next
  -- Use the contrapositive of FRI_BadEvent
  -- h_not_bad: ∀ S, ¬(large S ∧ fold agrees on S^m ∧ no u agrees on S)
  -- Equivalently: large S ∧ fold agrees on S^m → ∃ u agrees on S
  -- Apply this with S = green_set at i
  -- The green set at i.castSucc = green_set at i (since castSucc.val = i.val)
  have h_castSucc_eq : i.castSucc.val = i.val := Fin.coe_castSucc i
  have h_green_eq : FRI_green_set P f_0 T i.castSucc = FRI_green_set P f_0 T i := by rfl
  -- Show the fold agrees with u' on pow_domain(green_set at i)
  have h_fold_agree : ∃ (u : FRI_domain P (i + 1) → F), u ∈ FRI_code P (i + 1) ∧
      ∀ z, z ∈ pow_domain (FRI_green_set P f_0 T i) (P.m i) →
        Fold (FRI_domain P i) (P.m i) (extend_by_zero (FRI_domain P i) (FRI_oracle_at_round P f_0 T i i.isLt)) (T.alpha i) z =
          extend_by_zero (FRI_domain P (i + 1)) u z := by
    -- Reconstruct the agreement hypothesis
    have h_agree_next_reformed : FRI_agreement_at_round P f_0 T i.succ := ⟨u', hu'_code, hu'_agree⟩
    have h_fold := FRI_agreement_next_implies_fold_agreement P f_0 T i h_agree_next_reformed
    obtain ⟨u'', hu''_code, hu''_agree⟩ := h_fold
    use u'', hu''_code
    intro z hz
    have h_z_in_domain : z ∈ FRI_domain P (i + 1) := by
      have h_subset := FRI_green_set_pow_subset P f_0 T i i.isLt hz
      exact FRI_green_set_subset_domain P f_0 T i.succ h_subset
    simp only [extend_by_zero, h_z_in_domain, ↓reduceDIte]
    have h_agree_at_z := hu''_agree z hz
    simp only at h_agree_at_z
    rw [← h_agree_at_z]
    -- Show the two Fold expressions are equal
    unfold Fold
    congr 2
    -- Function equality via pointwise equality
    funext y
    simp only [extend_by_zero]
    by_cases hy : y ∈ FRI_domain P i
    · simp only [hy, ↓reduceDIte]
      unfold FRI_oracle_at_round FRI_get_val
      simp only [Fin.coe_castSucc]
      by_cases h0 : (↑i : ℕ) = 0
      · simp only [h0, ↓reduceDIte]
        have h_y_D0 : y ∈ P.D_0 := by simp only [FRI_domain, h0] at hy; exact hy
        simp only [h_y_D0, ↓reduceDIte]
      · simp only [h0, ↓reduceDIte]
        rw [dif_pos hy]
    · simp only [hy, ↓reduceDIte]
  -- Now use the contrapositive of FRI_BadEvent
  -- ¬FRI_BadEvent means: for all S, if large S and fold agrees on S^m, then ∃ v agrees on S
  by_contra h_no_agree
  push_neg at h_no_agree
  -- h_no_agree: ∀ u ∈ code_i, ¬ (u agrees with oracle on green_set at i)
  apply h_not_bad
  unfold FRI_BadEvent
  use FRI_green_set P f_0 T i
  constructor
  · -- Show green_set at i is large
    rw [← h_green_eq]
    exact h_large
  constructor
  · -- Show fold agrees with some codeword on pow_domain(green_set)
    exact h_fold_agree
  · -- Show no codeword agrees on green_set
    intro v hv
    have h_no := h_no_agree v hv
    -- h_no is already: ∃ x, ∃ (hx : x ∈ FRI_green_set ...), ¬ v ⟨x, _⟩ = FRI_get_val ...
    -- Goal is: ¬∀ x ∈ FRI_green_set ..., extend_by_zero oracle = extend_by_zero v
    push_neg
    obtain ⟨x, hx_green, hx_neq⟩ := h_no
    -- hx_green : x ∈ FRI_green_set P f_0 T ↑i.castSucc
    -- Goal needs: x ∈ FRI_green_set P f_0 T ↑i
    -- These are equal since FRI_green_set P f_0 T ↑i.castSucc = FRI_green_set P f_0 T ↑i
    have hx_green' : x ∈ FRI_green_set P f_0 T i := by rw [← h_green_eq]; exact hx_green
    use x, hx_green'
    have hx_domain : x ∈ FRI_domain P i := FRI_green_set_subset_domain P f_0 T i hx_green'
    simp only [extend_by_zero, hx_domain, ↓reduceDIte]
    -- Show FRI_oracle_at_round equals FRI_get_val on domain elements
    have h_oracle_eq_get_val : FRI_oracle_at_round P f_0 T ↑i i.isLt ⟨x, hx_domain⟩ = FRI_get_val P f_0 T i.castSucc x := by
      unfold FRI_oracle_at_round FRI_get_val
      simp only [Fin.coe_castSucc]
      by_cases h0 : (↑i : ℕ) = 0
      · simp only [h0, ↓reduceDIte]
        have h_x_D0 : x ∈ P.D_0 := by simp only [FRI_domain, h0] at hx_domain; exact hx_domain
        simp only [h_x_D0, ↓reduceDIte]
      · simp only [h0, ↓reduceDIte]
        rw [dif_pos hx_domain]
    rw [h_oracle_eq_get_val]
    -- hx_neq : ¬v ⟨x, _⟩ = FRI_get_val P f_0 T i.castSucc x
    -- Goal: FRI_get_val P f_0 T i.castSucc x ≠ v ⟨x, _⟩
    intro heq
    apply hx_neq
    exact heq.symm

/-
Base case: Agreement holds at the last round.
-/
lemma FRI_agreement_at_round_base_case (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P)
    (h_final : FRI_final_oracle P f_0 T ∈ FRI_code P P.num_foldings) :
    FRI_agreement_at_round P f_0 T (Fin.last P.num_foldings) := by
  -- FRI_final_oracle is the oracle at round P.num_foldings, and FRI_get_val at last round equals this
  unfold FRI_agreement_at_round
  use FRI_final_oracle P f_0 T
  constructor
  · -- Show FRI_final_oracle ∈ FRI_code P P.num_foldings
    convert h_final using 1
  · -- Show FRI_final_oracle agrees with FRI_get_val on the green set
    intro x hx
    have hx_domain : x ∈ FRI_domain P (Fin.last P.num_foldings) := FRI_green_set_subset_domain P f_0 T (Fin.last P.num_foldings) hx
    -- FRI_final_oracle P f_0 T and FRI_get_val P f_0 T (Fin.last P.num_foldings) should agree on domain elements
    unfold FRI_final_oracle FRI_get_val
    have h_last_val : (Fin.last P.num_foldings).val = P.num_foldings := rfl
    by_cases h0 : P.num_foldings = 0
    · -- Case: P.num_foldings = 0
      simp only [h0, h_last_val, ↓reduceDIte]
      have hx_D0 : x ∈ P.D_0 := by
        simp only [Fin.last, h0] at hx_domain
        simp only [FRI_domain] at hx_domain
        exact hx_domain
      simp only [hx_D0, ↓reduceDIte]
    · -- Case: P.num_foldings ≠ 0
      simp only [h0, h_last_val, ↓reduceDIte]
      have hx_domain' : x ∈ FRI_domain P P.num_foldings := by
        simp only [Fin.last] at hx_domain
        exact hx_domain
      simp only [hx_domain', ↓reduceDIte]
      congr 1

/-
If the state is 0 at the end, then no bad event occurred.
-/
lemma FRI_State_false_implies_no_bad_event (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P)
    (h_state : ¬ FRI_State P f_0 bound T P.num_foldings) :
    ∀ i : Fin P.num_foldings, ¬ FRI_BadEvent P f_0 bound i (FRI_oracle_at_round P f_0 T i i.isLt) (T.alpha i) := by
      intro i hi;
      have h_state_true : ∀ i : Fin P.num_foldings, FRI_BadEvent P f_0 bound i (FRI_oracle_at_round P f_0 T i i.isLt) (T.alpha i) → FRI_State P f_0 bound T (i + 1) := by
        intro i hi
        simp [FRI_State] at *;
        exact Or.inr hi;
      contrapose! h_state;
      have := h_state_true i hi;
      exact FRI_State_monotone P f_0 bound T _ _ ( Nat.succ_le_of_lt i.2 ) this

/-
If no bad event occurred and all Green sets are large, then agreement holds at round 0.
-/
lemma FRI_agreement_at_round_zero (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P)
    (h_state : ¬ FRI_State P f_0 bound T P.num_foldings)
    (h_final : FRI_final_oracle P f_0 T ∈ FRI_code P P.num_foldings)
    (h_large : ∀ i (h : i < P.num_foldings), FRI_Is_Large_Subset P f_0 bound i h (FRI_green_set P f_0 T i)) :
    FRI_agreement_at_round P f_0 T 0 := by
      have h_agree_all : ∀ i : Fin (P.num_foldings + 1), FRI_agreement_at_round P f_0 T i := by
        intro i;
        induction' i using Fin.reverseInduction with i ih;
        · exact FRI_agreement_at_round_base_case P f_0 T h_final;
        · apply FRI_agreement_propagation P f_0 bound T i;
          · exact FRI_State_false_implies_no_bad_event P f_0 bound T h_state i;
          · exact h_large _ i.2;
          · exact ih;
      exact h_agree_all 0

/-
Verifier accepts iff all query points are in W_0 (assuming final check passes).
-/
lemma FRI_verifier_accepts_iff_s_in_W0 (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P)
    (h_final : FRI_final_oracle P f_0 T ∈ FRI_code P P.num_foldings) :
    FRI_verifier_accepts P f_0 T ↔ ∀ j : Fin P.q_rep, (T.s j).val ∈ FRI_W P f_0 T 0 := by
      unfold FRI_verifier_accepts;
      simp [h_final];
      constructor;
      · intro h j;
        unfold FRI_W FRI_BadQuery_Points;
        simp;
        exact h j;
      · intro h j i;
        unfold FRI_W FRI_BadQuery_Points at h;
        simp at h;
        exact h j i

/-
Cardinality of bad query sequences.
Note: This lemma has an incomplete proof (from the original Aristotle output).
-/
lemma FRI_card_bad_query_sequences (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) :
    (Finset.univ.filter (fun s : Fin P.q_rep → { x // x ∈ P.D_0 } => ∀ j : Fin P.q_rep, (s j).val ∈ FRI_W P f_0 T 0)).card = (FRI_W P f_0 T 0).card ^ P.q_rep := by
      simp +decide [ FRI_W ];
      -- The set of sequences s where each element is in W0 is equivalent to the set of functions from Fin P.q_rep to W0.
      have h_equiv : {s : Fin P.q_rep → {x : F // x ∈ P.D_0} | ∀ j, s j ∈ FRI_BadQuery_Points P f_0 T} ≃ (Fin P.q_rep → FRI_BadQuery_Points P f_0 T) := by
        exact ⟨ fun s => fun j => ⟨ s.1 j, s.2 j ⟩, fun s => ⟨ fun j => s j |>.1, fun j => s j |>.2 ⟩, fun s => rfl, fun s => rfl ⟩;
      rw [ Finset.card_image_of_injective _ Subtype.coe_injective ]
      convert Fintype.card_congr h_equiv;
      · rw [← Fintype.subtype_card]
      · simp +decide [ Fintype.card_pi ]

/-
FRI_query_prob is equal to the cardinality of the accepting set divided by the total cardinality.
-/
lemma FRI_query_prob_eq_card_div [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P)
    (h_nonempty : Nonempty { x // x ∈ P.D_0 }) :
    FRI_query_prob P f_0 bound T =
    (Finset.univ.filter (fun s : Fin P.q_rep → { x // x ∈ P.D_0 } =>
      let T' := { T with s := s }
      FRI_State P f_0 bound T' (P.num_foldings + 1))).card / (Fintype.card (Fin P.q_rep → { x // x ∈ P.D_0 }) : ENNReal) := by
        unfold FRI_query_prob; simp +decide ;
        split_ifs <;> simp_all +decide [ Set.indicator ];
        rw [ Finset.sum_ite ] ; aesop

/-
FRI_State up to num_foldings is independent of s.
-/
lemma FRI_State_independent_of_s (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (f : (i : Fin P.num_foldings) → FRI_domain P (i.val + 1) → F)
    (alpha : Fin P.num_foldings → F)
    (s1 s2 : Fin P.q_rep → P.D_0)
    (i : ℕ) (h : i ≤ P.num_foldings) :
    FRI_State P f_0 bound { f := f, alpha := alpha, s := s1 } i ↔ FRI_State P f_0 bound { f := f, alpha := alpha, s := s2 } i := by
  induction' i with i ih
  · rfl
  · rw [FRI_State, FRI_State]
    split_ifs with h_lt
    · apply or_congr
      · exact ih (Nat.le_of_succ_le h)
      · rfl
    · have : i = P.num_foldings := by linarith
      subst this
      exfalso
      linarith
    · exact ih (Nat.le_of_succ_le h)

/-
State at k+1 is equivalent to VerifierAccepts if State at k is false.
-/
lemma FRI_State_succ_iff_verifier_accepts (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P)
    (h_state : ¬ FRI_State P f_0 bound T P.num_foldings) :
    FRI_State P f_0 bound T (P.num_foldings + 1) ↔ FRI_verifier_accepts P f_0 T := by
      rw [FRI_State];
      aesop

/-
Query probability is 0 if final check fails.
-/
lemma FRI_query_prob_zero_of_final_check_fail [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (bound : ℝ)
    (h_state : ¬ FRI_State P f_0 bound T P.num_foldings)
    (h_fail : FRI_final_oracle P f_0 T ∉ FRI_code P P.num_foldings) :
    FRI_query_prob P f_0 bound T = 0 := by
      unfold FRI_query_prob;
      split_ifs <;> simp_all +decide;
      intro s hs;
      rw [ FRI_State_succ_iff_verifier_accepts P f_0 bound ] at hs;
      · exact h_fail ( hs.1 );
      · convert h_state using 1;
        convert FRI_State_independent_of_s P f_0 bound T.f T.alpha s T.s P.num_foldings ( Nat.le_refl _ )

/-
The set of accepting query sequences is the set of sequences where all points are in W_0.
-/
lemma FRI_accepting_set_eq_bad_query_sequences (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P)
    (h_state : ¬ FRI_State P f_0 bound T P.num_foldings)
    (h_pass : FRI_final_oracle P f_0 T ∈ FRI_code P P.num_foldings) :
    {s : Fin P.q_rep → { x // x ∈ P.D_0 } |
      let T' := { T with s := s }
      FRI_State P f_0 bound T' (P.num_foldings + 1)} =
    {s : Fin P.q_rep → { x // x ∈ P.D_0 } | ∀ j : Fin P.q_rep, (s j).val ∈ FRI_W P f_0 T 0} := by
      have h_state_false : ∀ s : Fin P.q_rep → { x // x ∈ P.D_0 }, ¬FRI_State P f_0 bound { f := T.f, alpha := T.alpha, s := s } P.num_foldings := by
        intro s;
        convert h_state using 1;
        apply FRI_State_independent_of_s P f_0 bound T.f T.alpha s T.s P.num_foldings (Nat.le_refl P.num_foldings);
      ext s
      specialize h_state_false s
      simp only [Set.mem_setOf_eq]
      constructor
      · intro h j
        have h_equiv : FRI_State P f_0 bound { f := T.f, alpha := T.alpha, s := s } (P.num_foldings + 1) ↔
            FRI_verifier_accepts P f_0 { f := T.f, alpha := T.alpha, s := s } := by
          exact FRI_State_succ_iff_verifier_accepts P f_0 bound { f := T.f, alpha := T.alpha, s := s } h_state_false
        have h_verifier : FRI_verifier_accepts P f_0 { T with s := s } := h_equiv.mp h
        unfold FRI_W FRI_BadQuery_Points
        simp
        exact h_verifier.2 j
      · intro h
        have h_equiv : FRI_State P f_0 bound { f := T.f, alpha := T.alpha, s := s } (P.num_foldings + 1) ↔
            FRI_verifier_accepts P f_0 { f := T.f, alpha := T.alpha, s := s } := by
          exact FRI_State_succ_iff_verifier_accepts P f_0 bound { f := T.f, alpha := T.alpha, s := s } h_state_false
        rw [h_equiv]
        unfold FRI_verifier_accepts
        -- FRI_final_oracle depends only on T.f, not on s, so this is the same as h_pass
        have h_final_eq : FRI_final_oracle P f_0 { f := T.f, alpha := T.alpha, s := s } = FRI_final_oracle P f_0 T := rfl
        rw [h_final_eq]
        constructor
        · exact h_pass
        · intro j i
          unfold FRI_W FRI_BadQuery_Points at h
          simp at h
          exact h j i

/-!
## Query Phase Soundness Auxiliary Lemmas

These lemmas establish the probability bound for the query phase.
-/

/-!
### Helper lemmas for W0 ratio bound

These lemmas factor out the key steps in proving |W_0|/|D_0| ≤ 1 - δ*.
-/

/-- δ* is at most the distance to the code. -/
lemma FRI_distance_star_le_relDistanceToSet
    (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) :
    FRI_distance_star P f_0 bound ≤ relDistanceToSet f_0 (FRI_code P 0).carrier := by
  unfold FRI_distance_star
  exact min_le_left _ _

/-- Case 2: When some W_i is small, |W_0|/|D_0| ≤ 1 - δ*. -/
lemma FRI_W0_ratio_le_case_some_small
    (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (bound : ℝ)
    (h_domain_size : FRI_Domain_Size_Property P)
    (h_D_pos : ∀ i : Fin (P.num_foldings + 1), (FRI_domain P i).card > 0)
    (i_star : Fin (P.num_foldings + 1))
    (h_small : (FRI_W P f_0 T i_star).card < (1 - FRI_distance_star P f_0 bound) * (FRI_domain P i_star).card) :
    ((FRI_W P f_0 T 0).card : ℝ) / (FRI_domain P 0).card ≤ 1 - FRI_distance_star P f_0 bound := by
  have h_W0_small := FRI_claim_queryphase_if_domain_small P f_0 T bound h_domain_size i_star h_small h_D_pos
  have h_D0_pos : (0 : ℝ) < (FRI_domain P 0).card := Nat.cast_pos.mpr (h_D_pos 0)
  rw [div_le_iff₀ h_D0_pos]
  linarith

/-- Case 1: When all W_i are large, |W_0|/|D_0| ≤ 1 - δ*. -/
lemma FRI_W0_ratio_le_case_all_large
    (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (bound : ℝ)
    (h_pass : FRI_final_oracle P f_0 T ∈ FRI_code P P.num_foldings)
    (h_all_large : ∀ i : Fin (P.num_foldings + 1),
        (FRI_W P f_0 T i).card ≥ (1 - FRI_distance_star P f_0 bound) * (FRI_domain P i).card)
    (h_no_bad : ∀ i : Fin P.num_foldings, ¬ FRI_BadEvent P f_0 bound i (FRI_oracle_at_round P f_0 T i i.isLt) (T.alpha i)) :
    ((FRI_W P f_0 T 0).card : ℝ) / (FRI_domain P 0).card ≤ 1 - FRI_distance_star P f_0 bound := by
  -- By FRI_claim_queryphase_if_domain_large, f_0 agrees with a codeword u_0 on W_0
  obtain ⟨u_0, hu_0_in_code, hu_0_agree⟩ :=
    FRI_claim_queryphase_if_domain_large P f_0 T bound h_pass h_all_large h_no_bad
  -- Note: FRI_domain P 0 = P.D_0 definitionally
  -- Define u_0' on P.D_0 by casting
  let u_0' : P.D_0 → F := fun x => u_0 ⟨x.val, x.property⟩
  -- Step 1: f_0 agrees with u_0' on W_0, so relDistance f_0 u_0' ≤ 1 - |W_0|/|D_0|
  -- Build the agreement set as a Finset of P.D_0 elements
  let W0_as_D0 : Finset P.D_0 := (FRI_W P f_0 T 0).attach.image
    (fun x => ⟨x.val, FRI_W_subset_domain P f_0 T 0 x.property⟩)
  have h_card_eq : W0_as_D0.card = (FRI_W P f_0 T 0).card := by
    simp only [W0_as_D0]
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro a b hab
      simp only [Subtype.mk.injEq] at hab
      exact Subtype.ext hab
  have h_agree_on_W0 : ∀ x ∈ W0_as_D0, f_0 x = u_0' x := by
    intro ⟨xv, hxv⟩ hx
    simp only [W0_as_D0, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Subtype.mk.injEq] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    simp only [u_0']
    exact (hu_0_agree z hz).symm
  have h_dist_le : relDistance f_0 u_0' ≤ 1 - (W0_as_D0.card : ℝ) / Fintype.card P.D_0 :=
    relDistance_le_of_agree_on_subset f_0 u_0' W0_as_D0 h_agree_on_W0
  -- Rewrite using h_card_eq and the fact that Fintype.card P.D_0 = P.D_0.card = (FRI_domain P 0).card
  have h_fintype_card : Fintype.card P.D_0 = (FRI_domain P 0).card := by
    simp only [Fintype.card_coe, FRI_domain]
  rw [h_card_eq, h_fintype_card] at h_dist_le
  -- Step 2: Bound relDistanceToSet by relDistance to u_0'
  have h_dist_to_set : relDistanceToSet f_0 (FRI_code P 0).carrier ≤ relDistance f_0 u_0' := by
    apply csInf_le
    · use 0
      intro d hd
      obtain ⟨g, _, rfl⟩ := hd
      unfold relDistance
      apply div_nonneg <;> simp
    · refine ⟨u_0', ?_, rfl⟩
      simp only [Submodule.mem_carrier]
      -- u_0' is in (FRI_code P 0).carrier since u_0 ∈ FRI_code P 0
      exact hu_0_in_code
  -- Combine the bounds
  have h_delta_star_le := FRI_distance_star_le_relDistanceToSet P f_0 bound
  linarith

/-
The key bound: |W_0| / |D_0| ≤ 1 - δ*

This is the central inequality for query soundness. It follows from two cases:
1. If some W_i is small, then W_0 is small (by FRI_claim_queryphase_if_domain_small)
2. If all W_i are large and state is 0, then f_0 agrees with a codeword on W_0,
   so |W_0| / |D_0| ≤ 1 - Δ(f_0, C_0) ≤ 1 - δ*
-/
lemma FRI_W0_ratio_le_one_minus_delta_star
    (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (bound : ℝ)
    (h_state : ¬ FRI_State P f_0 bound T P.num_foldings)
    (h_pass : FRI_final_oracle P f_0 T ∈ FRI_code P P.num_foldings)
    (h_domain_size : FRI_Domain_Size_Property P)
    (h_D_pos : ∀ i : Fin (P.num_foldings + 1), (FRI_domain P i).card > 0) :
    ((FRI_W P f_0 T 0).card : ℝ) / (FRI_domain P 0).card ≤ 1 - FRI_distance_star P f_0 bound := by
  -- Case analysis on whether all W_i are large
  by_cases h_all_large : ∀ i : Fin (P.num_foldings + 1),
      (FRI_W P f_0 T i).card ≥ (1 - FRI_distance_star P f_0 bound) * (FRI_domain P i).card
  -- Case 1: All W_i are large
  · have h_no_bad := FRI_State_false_implies_no_bad_event P f_0 bound T h_state
    exact FRI_W0_ratio_le_case_all_large P f_0 T bound h_pass h_all_large h_no_bad
  -- Case 2: Some W_i is small
  · push_neg at h_all_large
    obtain ⟨i_star, h_small⟩ := h_all_large
    exact FRI_W0_ratio_le_case_some_small P f_0 T bound h_domain_size h_D_pos i_star h_small

/-
The probability of query acceptance is at most (|W_0|/|D_0|)^t when final check passes.

This follows from:
1. The accepting set is exactly the set of sequences where all points are in W_0
   (by FRI_accepting_set_eq_bad_query_sequences)
2. The cardinality of such sequences is |W_0|^t (by FRI_card_bad_query_sequences)
3. The total number of sequences is |D_0|^t
-/
lemma FRI_query_prob_le_W0_ratio_pow [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P)
    (h_state : ¬ FRI_State P f_0 bound T P.num_foldings)
    (h_pass : FRI_final_oracle P f_0 T ∈ FRI_code P P.num_foldings)
    (h_nonempty : Nonempty { x // x ∈ P.D_0 }) :
    FRI_query_prob P f_0 bound T ≤
    ENNReal.ofReal ((((FRI_W P f_0 T 0).card : ℝ) / (P.D_0.card : ℝ)) ^ P.q_rep) := by
  -- First, express FRI_query_prob as a cardinality ratio
  rw [FRI_query_prob_eq_card_div P f_0 bound T h_nonempty]
  -- The accepting set is exactly the set of sequences where all points are in W_0
  have h_eq := FRI_accepting_set_eq_bad_query_sequences P f_0 bound T h_state h_pass
  -- Convert the set equality to a filter equality
  have h_filter_eq : (Finset.univ.filter (fun s : Fin P.q_rep → { x // x ∈ P.D_0 } =>
      let T' := { T with s := s }
      FRI_State P f_0 bound T' (P.num_foldings + 1))) =
    (Finset.univ.filter (fun s : Fin P.q_rep → { x // x ∈ P.D_0 } =>
      ∀ j : Fin P.q_rep, (s j).val ∈ FRI_W P f_0 T 0)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h j
      have : s ∈ {s : Fin P.q_rep → { x // x ∈ P.D_0 } |
          let T' := { T with s := s }
          FRI_State P f_0 bound T' (P.num_foldings + 1)} := h
      rw [h_eq] at this
      exact this j
    · intro h
      have : s ∈ {s : Fin P.q_rep → { x // x ∈ P.D_0 } | ∀ j : Fin P.q_rep, (s j).val ∈ FRI_W P f_0 T 0} := h
      rw [← h_eq] at this
      exact this
  rw [h_filter_eq]
  -- The cardinality of sequences where each element is in W_0 is |W_0|^t
  have h_card := FRI_card_bad_query_sequences P f_0 T
  -- The ratio is |W_0|^t / |D_0|^t = (|W_0|/|D_0|)^t
  simp only [Fintype.card_fun, Fintype.card_coe]
  rw [h_card]
  -- Technical ENNReal manipulation: |W_0|^t / |D_0|^t ≤ (|W_0|/|D_0|)^t
  -- This follows from basic properties of ENNReal division and powers
  have h_D0_pos : (0 : ℝ) < P.D_0.card := by
    have := FRI_D0_nonempty P
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr this)
  have h_nonneg : 0 ≤ ((FRI_W P f_0 T 0).card : ℝ) / (P.D_0.card : ℝ) := by
    apply div_nonneg <;> exact Nat.cast_nonneg _
  -- The key equality: |W_0|^t / |D_0|^t = (|W_0|/|D_0|)^t (as real numbers)
  have h_div_pow : ((FRI_W P f_0 T 0).card : ℝ) ^ P.q_rep / (P.D_0.card : ℝ) ^ P.q_rep =
      (((FRI_W P f_0 T 0).card : ℝ) / (P.D_0.card : ℝ)) ^ P.q_rep := by
    rw [div_pow]
  -- Note: Fintype.card (Fin P.q_rep) = P.q_rep
  have h_fin_card : Fintype.card (Fin P.q_rep) = P.q_rep := Fintype.card_fin P.q_rep
  rw [h_fin_card]
  -- The LHS is ↑(|W_0|^t) / ↑(|D_0|^t) in ENNReal
  have h_W0_pow_nonneg : (0 : ℝ) ≤ ((FRI_W P f_0 T 0).card : ℝ) ^ P.q_rep := pow_nonneg (Nat.cast_nonneg _) _
  have h_D0_pow_pos : (0 : ℝ) < ((P.D_0.card : ℝ) ^ P.q_rep) := pow_pos h_D0_pos _
  -- Convert to reals
  have h_eq_real : (((FRI_W P f_0 T 0).card ^ P.q_rep : ℕ) : ℝ) / ((P.D_0.card ^ P.q_rep : ℕ) : ℝ) =
      (((FRI_W P f_0 T 0).card : ℝ) / (P.D_0.card : ℝ)) ^ P.q_rep := by
    rw [Nat.cast_pow, Nat.cast_pow, h_div_pow]
  -- Show the ENNReal inequality using the real equality
  -- This is a technical manipulation of ENNReal division
  rw [ENNReal.le_ofReal_iff_toReal_le]
  · rw [ENNReal.toReal_div]
    rw [ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    rw [h_eq_real]
  · apply ENNReal.div_ne_top
    · exact ENNReal.natCast_ne_top _
    · simp only [ne_eq, Nat.cast_eq_zero, pow_eq_zero_iff']
      intro ⟨h, _⟩
      exact (FRI_D0_nonempty P).ne_empty (Finset.card_eq_zero.mp h)
  · exact pow_nonneg h_nonneg _

/-
Query soundness: FRI_query_prob ≤ (1 - δ*)^t
-/
lemma FRI_query_soundness [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P)
    (h_state : ¬ FRI_State P f_0 bound T P.num_foldings)
    (h_domain_size : FRI_Domain_Size_Property P)
    (h_D_pos : ∀ i : Fin (P.num_foldings + 1), (FRI_domain P i).card > 0)
    (h_delta_star_le_one : FRI_distance_star P f_0 bound ≤ 1) :
    FRI_query_prob P f_0 bound T ≤ ENNReal.ofReal ((1 - FRI_distance_star P f_0 bound) ^ P.q_rep) := by
  -- Case split on whether the final function is in the code
  by_cases h_pass : FRI_final_oracle P f_0 T ∈ FRI_code P P.num_foldings
  · -- Final check passes
    have h_nonempty : Nonempty { x // x ∈ P.D_0 } := by
      obtain ⟨x, hx⟩ := FRI_D0_nonempty P
      exact ⟨⟨x, hx⟩⟩
    -- First bound: FRI_query_prob ≤ (|W_0|/|D_0|)^t
    have h_step1 := FRI_query_prob_le_W0_ratio_pow P f_0 bound T h_state h_pass h_nonempty
    -- Second bound: |W_0|/|D_0| ≤ 1 - δ*
    have h_ratio := FRI_W0_ratio_le_one_minus_delta_star P f_0 T bound h_state h_pass h_domain_size h_D_pos
    have h_D0_eq : FRI_domain P 0 = P.D_0 := FRI_domain_zero_eq_D0 P
    rw [h_D0_eq] at h_ratio
    -- (|W_0|/|D_0|)^t ≤ (1 - δ*)^t
    have h_base_nonneg : 0 ≤ ((FRI_W P f_0 T 0).card : ℝ) / (P.D_0.card : ℝ) := by
      apply div_nonneg <;> exact Nat.cast_nonneg _
    have h_target_nonneg : 0 ≤ 1 - FRI_distance_star P f_0 bound := by linarith
    have h_pow_le : (((FRI_W P f_0 T 0).card : ℝ) / (P.D_0.card : ℝ)) ^ P.q_rep ≤
        (1 - FRI_distance_star P f_0 bound) ^ P.q_rep := by
      exact pow_le_pow_left₀ h_base_nonneg h_ratio P.q_rep
    -- Combine the bounds
    calc FRI_query_prob P f_0 bound T
        ≤ ENNReal.ofReal ((((FRI_W P f_0 T 0).card : ℝ) / (P.D_0.card : ℝ)) ^ P.q_rep) := h_step1
      _ ≤ ENNReal.ofReal ((1 - FRI_distance_star P f_0 bound) ^ P.q_rep) := by
          apply ENNReal.ofReal_le_ofReal h_pow_le
  · -- Final check fails, probability is 0
    rw [FRI_query_prob_zero_of_final_check_fail P f_0 T bound h_state h_pass]
    exact zero_le _

end
