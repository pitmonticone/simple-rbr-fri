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
    classical
    -- hammingDist counts the number of points where f ≠ g
    -- Since f = g on W, they can only differ on D \ W
    have h_subset : (Finset.univ.filter fun x ↦ f x ≠ g x) ⊆ (Finset.univ \ W) := by
      intro x hx
      simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hx ⊢
      exact fun hx_in_W ↦ hx (h x hx_in_W)
    calc (Finset.univ.filter fun x ↦ f x ≠ g x).card
        ≤ (Finset.univ \ W).card := Finset.card_le_card h_subset
      _ = Fintype.card D - W.card := by simp [Finset.card_sdiff_of_subset (Finset.subset_univ W)]
  calc (hammingDist f g : ℝ) / Fintype.card D
      ≤ ((Fintype.card D - W.card : ℕ) : ℝ) / Fintype.card D :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr h_hamming) h_card_pos.le
    _ = 1 - W.card / Fintype.card D := by
      simp only [Nat.cast_sub (Finset.card_le_univ W)]
      grind

/-
If W_0 is large, then W_i is large for all i.
This propagates the largeness property through the folding rounds.
-/
lemma FRI_W_large_propagation {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F)
    (f_0 : P.D_0 → F) (T : FRITranscript P) (bound : ℝ)
    (h_domain_size : FRI_Domain_Size_Property P)
    (h_large_0 : (FRI_W P f_0 T 0).card ≥
      (1 - FRI_distance_star P f_0 bound) * (FRI_domain P 0).card) :
    ∀ i : Fin (P.num_foldings + 1), (FRI_W P f_0 T i).card ≥
      (1 - FRI_distance_star P f_0 bound) * (FRI_domain P i).card := by
  intro i
  induction i using Fin.induction with
  | zero => exact h_large_0
  | succ i ih =>
    have h_ratio := FRI_W_ratio_le P f_0 T h_domain_size i i.isLt
    -- h_ratio: |W_i|/|D_i| ≤ |W_{i+1}|/|D_{i+1}|, and ih: (1-δ)|D_i| ≤ |W_i|.
    -- By transitivity: (1-δ) ≤ |W_i|/|D_i| ≤ |W_{i+1}|/|D_{i+1}|, so (1-δ)|D_{i+1}| ≤ |W_{i+1}|.
    simp only [ge_iff_le, Fin.coe_castSucc, Fin.val_succ] at *
    have hD_i_pos : (0:ℝ) < (FRI_domain P ↑i).card :=
      Nat.cast_pos.mpr <| FRI_domain_card_pos P ⟨i, Nat.lt_succ_of_lt i.isLt⟩
    have hD_succ_pos : (0:ℝ) < (FRI_domain P (↑i + 1)).card :=
      Nat.cast_pos.mpr <| FRI_domain_card_pos P i.succ
    calc (1 - FRI_distance_star P f_0 bound) * (FRI_domain P (↑i + 1)).card
      _ ≤ (FRI_W P f_0 T ↑i).card / (FRI_domain P ↑i).card * (FRI_domain P (↑i + 1)).card := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rwa [le_div_iff₀ hD_i_pos]
      _ ≤ (FRI_W P f_0 T (↑i + 1)).card / (FRI_domain P (↑i + 1)).card *
          (FRI_domain P (↑i + 1)).card := by
          apply mul_le_mul_of_nonneg_right h_ratio (by positivity)
      _ = (FRI_W P f_0 T (↑i + 1)).card := by field_simp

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
    (h_no_bad : ∀ i : Fin P.num_foldings,
        ¬ FRI_BadEvent P f_0 bound i (FRI_oracle_at_round P f_0 T i i.isLt) (T.alpha i)) :
    ∀ i : Fin (P.num_foldings + 1), ∃ u ∈ FRI_code P i, ∀ x ∈ FRI_W P f_0 T i,
      extend_by_zero (FRI_domain P i) (FRI_f P f_0 T i) x =
        extend_by_zero (FRI_domain P i) u x := by
  intro i
  induction i using Fin.reverseInduction with
  | last => exact ⟨FRI_final_oracle P f_0 T, h_f_final, fun _ _ ↦ by simp [FRI_f, FRI_final_oracle]⟩
  | cast i ih =>
    obtain ⟨u, hu₁, hu₂⟩ := ih
    refine FRI_induction_step P f_0 T bound i ?_ u hu₁ ?_ (h_no_bad i)
    · exact FRI_W_is_large P f_0 T bound h_W_large i
    · intro z hz
      have h_fold := FRI_fold_agreement_on_W P f_0 T i z hz
      simp_rw [Fin.val_succ] at hu₂
      have h_z_in_domain := FRI_W_subset_domain P f_0 T (↑i + 1) hz
      simp only [h_fold, extend_by_zero, h_z_in_domain, ↓reduceDIte]
      simpa [extend_by_zero, FRI_f, h_z_in_domain] using hu₂ z hz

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
    (h_no_bad : ∀ i : Fin P.num_foldings,
        ¬ FRI_BadEvent P f_0 bound i (FRI_oracle_at_round P f_0 T i i.isLt) (T.alpha i)) :
    ∃ u_0 ∈ FRI_code P 0, ∀ x (hx : x ∈ FRI_W P f_0 T 0),
      u_0 ⟨x, FRI_W_subset_domain P f_0 T 0 hx⟩ =
      f_0 ⟨x, FRI_domain_zero_eq_D0 P ▸ FRI_W_subset_domain P f_0 T 0 hx⟩ := by
  obtain ⟨u_i, hu_i₁, hu_i₂⟩ :=
    FRI_claim_queryphase_if_domain_large_induction P f_0 T bound h_f_final h_W_large h_no_bad 0
  refine ⟨u_i, hu_i₁, fun x hx ↦ ?_⟩
  specialize hu_i₂ x hx
  unfold extend_by_zero at hu_i₂
  split_ifs at hu_i₂ <;> simp_all only [ge_iff_le, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      FRI_f, ↓reduceDIte]
  exact absurd (FRI_in_D0_of_in_W0_classical P f_0 T x hx) ‹¬x ∈ FRI_domain P 0›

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
lemma FRI_local_check_implies_green (P : FRIParameters F) (f_0 : P.D_0 → F)
    (T : FRITranscript P) (s : F)
    (h_local : ∀ i : Fin P.num_foldings, FRI_local_check P f_0 T s i) :
    FRI_is_green P f_0 T 0 s := by
  have h_induction : ∀ i : ℕ, i ≤ P.num_foldings →
      FRI_is_green P f_0 T i (folded_query P s i) := by
    intro i hi
    induction h : P.num_foldings - i generalizing i with
    | zero => grind [FRI_is_green]
    | succ k ih =>
      have h_lt : i < P.num_foldings := by omega
      have h_fold_check : FRI_fold_check P f_0 T ⟨i, h_lt⟩ (folded_query P s (i + 1)) :=
        h_local ⟨i, h_lt⟩
      grind [FRI_is_green, folded_query]
  exact h_induction 0 bot_le

/-
W_i is a subset of GreenSet_i
-/
lemma FRI_W_subset_green_set (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P)
    (i : ℕ) (h : i ≤ P.num_foldings) :
    FRI_W P f_0 T i ⊆ FRI_green_set P f_0 T i := by
  induction i generalizing T with
  | zero =>
    intro x
    simp only [FRI_W, Finset.mem_image, Subtype.exists, exists_and_right, exists_eq_right,
      forall_exists_index, FRI_BadQuery_Points, Finset.mem_filter, Finset.mem_attach, true_and,
      FRI_green_set]
    exact fun hx hlocal ↦ ⟨hx, FRI_local_check_implies_green P f_0 T x hlocal⟩
  | succ i ih =>
    have h' : i < P.num_foldings := Nat.lt_of_succ_le h
    simp only [FRI_W, h', ↓reduceDIte, FRI_green_set]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    classical
    have hy_green := (Finset.mem_filter.mp (ih T (Nat.le_of_succ_le h) hy)).2
    have hx_green : FRI_is_green P f_0 T (i + 1) (y ^ (P.m ⟨i, h'⟩)) := by
      unfold FRI_is_green at hy_green
      grind
    simp only [FRI_domain, h', ↓reduceDIte, Finset.mem_filter, pow_domain, Finset.mem_image]
    exact ⟨⟨y, FRI_W_subset_domain P f_0 T i hy, rfl⟩, hx_green⟩

/-
Green set is a subset of the domain.
-/
lemma FRI_green_set_subset_domain (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P)
    (i : ℕ) :
    FRI_green_set P f_0 T i ⊆ FRI_domain P i := by
  classical exact Finset.filter_subset _ _

/-
Property: Agreement with a codeword on the Green set at round i.
-/
def FRI_agreement_at_round (P : FRIParameters F) (f_0 : P.D_0 → F)
    (T : FRITranscript P) (i : Fin (P.num_foldings + 1)) : Prop :=
  ∃ u ∈ FRI_code P i, ∀ x (hx : x ∈ FRI_green_set P f_0 T i),
    let hx_domain : x ∈ FRI_domain P i := FRI_green_set_subset_domain P f_0 T i hx
    u ⟨x, hx_domain⟩ = FRI_get_val P f_0 T i x

/-
Agreement at next round implies folded function agrees with codeword on power of green set.
-/
lemma FRI_agreement_next_implies_fold_agreement (P : FRIParameters F) (f_0 : P.D_0 → F)
    (T : FRITranscript P) (i : Fin P.num_foldings)
    (h_agree_next : FRI_agreement_at_round P f_0 T i.succ) :
    ∃ u' ∈ FRI_code P i.succ, ∀ z (hz : z ∈ pow_domain (FRI_green_set P f_0 T i) (P.m i)),
      let f_prev := extend_by_zero (FRI_domain P i) (fun x ↦ FRI_get_val P f_0 T i.castSucc x)
      Fold (FRI_domain P i) (P.m i) f_prev (T.alpha i) z =
        u' ⟨z, FRI_green_set_subset_domain P f_0 T i.succ
          (FRI_green_set_pow_subset P f_0 T i i.isLt hz)⟩ := by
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
  have h_fold_check : FRI_fold_check P f_0 T i (x ^ P.m i) := by
    classical
    have hx_green' : FRI_is_green P f_0 T i x := (Finset.mem_filter.mp hx_green).2
    unfold FRI_is_green at hx_green'
    simp only [i.isLt, ↓reduceDIte] at hx_green'
    exact hx_green'.2
  -- The fold check says: Fold ... = FRI_get_val ... i.succ (x^m)
  unfold FRI_fold_check at h_fold_check
  simp only []
  -- Show that Fold with extend_by_zero equals Fold without it
  have h_fold_eq :
      Fold (FRI_domain P i) (P.m i) (fun x ↦ FRI_get_val P f_0 T i.castSucc x)
        (T.alpha i) (x ^ P.m i) =
      Fold (FRI_domain P i) (P.m i)
        (extend_by_zero (FRI_domain P i) (fun x ↦ FRI_get_val P f_0 T i.castSucc x))
        (T.alpha i) (x ^ P.m i) := by
    unfold Fold
    congr 1
    apply Lagrange.interpolate_eq_of_values_eq_on
    intro y hy
    simp only [Block, Finset.mem_filter, extend_by_zero] at hy ⊢
    simp only [hy.1, ↓reduceDIte]
  rw [← h_fold_eq, h_fold_check]
  exact (hu'_agree (x ^ P.m i) hz_green).symm

/-
If BadEvent did not happen and next round has agreement, then current round has agreement.
-/
lemma FRI_agreement_propagation (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (T : FRITranscript P) (i : Fin P.num_foldings)
    (h_not_bad : ¬ FRI_BadEvent P f_0 bound i (FRI_oracle_at_round P f_0 T i i.isLt) (T.alpha i))
    (h_large : FRI_Is_Large_Subset P f_0 bound i i.isLt (FRI_green_set P f_0 T i.castSucc))
    (h_agree_next : FRI_agreement_at_round P f_0 T i.succ) :
    FRI_agreement_at_round P f_0 T i.castSucc := by
  -- Proof by contradiction: assume no codeword agrees at round i, derive BadEvent
  unfold FRI_agreement_at_round at ⊢
  -- Show the fold agrees with some codeword on pow_domain(green_set at i)
  have h_fold_agree : ∃ (u : FRI_domain P (i + 1) → F), u ∈ FRI_code P (i + 1) ∧
      ∀ z, z ∈ pow_domain (FRI_green_set P f_0 T i) (P.m i) →
        Fold (FRI_domain P i) (P.m i)
          (extend_by_zero (FRI_domain P i) (FRI_oracle_at_round P f_0 T i i.isLt)) (T.alpha i) z =
          extend_by_zero (FRI_domain P (i + 1)) u z := by
    obtain ⟨u'', hu''_code, hu''_agree⟩ :=
      FRI_agreement_next_implies_fold_agreement P f_0 T i h_agree_next
    use u'', hu''_code
    intro z hz
    have h_z_in_domain : z ∈ FRI_domain P (i + 1) := FRI_green_set_subset_domain P f_0 T i.succ
      (FRI_green_set_pow_subset P f_0 T i i.isLt hz)
    simp only [extend_by_zero, h_z_in_domain, ↓reduceDIte]
    have h_agree_at_z := hu''_agree z hz
    simp only at h_agree_at_z
    rw [← h_agree_at_z]
    -- Show the two Fold expressions are equal via function extensionality
    unfold Fold
    congr 2
    funext y
    simp only [extend_by_zero]
    by_cases hy : y ∈ FRI_domain P i
    · simp only [hy, ↓reduceDIte, FRI_oracle_at_round, FRI_get_val, Fin.coe_castSucc]
      by_cases h0 : (↑i : ℕ) = 0
      · simp only [h0, ↓reduceDIte]
        have h_y_D0 : y ∈ P.D_0 := by simp only [FRI_domain, h0] at hy; exact hy
        simp only [h_y_D0, ↓reduceDIte]
      · simp only [h0, ↓reduceDIte]
    · simp only [hy, ↓reduceDIte]
  -- Proof by contradiction: derive BadEvent from lack of agreement
  by_contra h_no_agree
  push_neg at h_no_agree
  apply h_not_bad
  unfold FRI_BadEvent
  refine ⟨FRI_green_set P f_0 T i, h_large, h_fold_agree, ?_⟩
  intro v hv
  push_neg
  obtain ⟨x, hx_green, hx_neq⟩ := h_no_agree v hv
  use x, hx_green
  have hx_domain := FRI_green_set_subset_domain P f_0 T i hx_green
  simp only [extend_by_zero, hx_domain, ↓reduceDIte]
  suffices h_oracle_eq_get_val :
      FRI_oracle_at_round P f_0 T ↑i i.isLt ⟨x, hx_domain⟩ =
        FRI_get_val P f_0 T i.castSucc x by rw [h_oracle_eq_get_val, ne_eq, eq_comm]; exact hx_neq
  simp only [FRI_oracle_at_round, FRI_get_val, Fin.coe_castSucc]
  by_cases h0 : (↑i : ℕ) = 0
  · simp only [h0, ↓reduceDIte]
    have h_x_D0 : x ∈ P.D_0 := by simp only [FRI_domain, h0] at hx_domain; exact hx_domain
    simp only [h_x_D0, ↓reduceDIte]
  · simp only [h0, ↓reduceDIte, dif_pos hx_domain]

/-
Base case: Agreement holds at the last round.
-/
lemma FRI_agreement_at_round_base_case (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P)
    (h_final : FRI_final_oracle P f_0 T ∈ FRI_code P P.num_foldings) :
    FRI_agreement_at_round P f_0 T (Fin.last P.num_foldings) := by
  -- Show FRI_final_oracle equals FRI_get_val at the last round
  unfold FRI_agreement_at_round
  refine ⟨FRI_final_oracle P f_0 T, ?_, ?_⟩
  · -- Show FRI_final_oracle ∈ FRI_code P P.num_foldings
    exact h_final
  · -- Show FRI_final_oracle agrees with FRI_get_val on the green set
    intro x hx
    have hx_domain : x ∈ FRI_domain P (Fin.last P.num_foldings) :=
      FRI_green_set_subset_domain P f_0 T (Fin.last P.num_foldings) hx
    -- Show FRI_final_oracle agrees with FRI_get_val on domain elements
    unfold FRI_final_oracle FRI_get_val
    by_cases h0 : P.num_foldings = 0 <;> simp only [h0, Fin.last, ↓reduceDIte]
    · -- Case: P.num_foldings = 0
      simp_all only [Fin.last, FRI_domain, ↓reduceDIte]
    · -- Case: P.num_foldings ≠ 0
      simp_all only [Fin.last, ↓reduceDIte]

/-
If the state is 0 at the end, then no bad event occurred.
-/
lemma FRI_State_false_implies_no_bad_event (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (T : FRITranscript P) (h_state : ¬ FRI_State P f_0 bound T P.num_foldings) :
    ∀ i : Fin P.num_foldings,
      ¬ FRI_BadEvent P f_0 bound i (FRI_oracle_at_round P f_0 T i i.isLt) (T.alpha i) := by
  intro i hi
  refine h_state (FRI_State_monotone P f_0 bound T _ _ (Nat.succ_le_of_lt i.2) ?_)
  simpa only [FRI_State, Fin.is_lt, ↓reduceDIte, Fin.eta] using .inr hi

/-
If no bad event occurred and all Green sets are large, then agreement holds at round 0.
-/
lemma FRI_agreement_at_round_zero (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (T : FRITranscript P)
    (h_state : ¬ FRI_State P f_0 bound T P.num_foldings)
    (h_final : FRI_final_oracle P f_0 T ∈ FRI_code P P.num_foldings)
    (h_large : ∀ i (h : i < P.num_foldings),
        FRI_Is_Large_Subset P f_0 bound i h (FRI_green_set P f_0 T i)) :
    FRI_agreement_at_round P f_0 T 0 := by
  suffices h_agree_all : ∀ i : Fin (P.num_foldings + 1), FRI_agreement_at_round P f_0 T i from
    h_agree_all 0
  intro i
  induction i using Fin.reverseInduction with
  | last => exact FRI_agreement_at_round_base_case P f_0 T h_final
  | cast i ih =>
    exact FRI_agreement_propagation P f_0 bound T i
      (FRI_State_false_implies_no_bad_event P f_0 bound T h_state i) (h_large _ i.2) ih

/-
Verifier accepts iff all query points are in W_0 (assuming final check passes).
-/
lemma FRI_verifier_accepts_iff_s_in_W0 (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P)
    (h_final : FRI_final_oracle P f_0 T ∈ FRI_code P P.num_foldings) :
    FRI_verifier_accepts P f_0 T ↔ ∀ j : Fin P.q_rep, (T.s j).val ∈ FRI_W P f_0 T 0 := by
  simp only [FRI_verifier_accepts, h_final, true_and, FRI_W, FRI_BadQuery_Points]
  grind

/-- Cardinality of bad query sequences. -/
lemma FRI_card_bad_query_sequences (P : FRIParameters F) (f_0 : P.D_0 → F)
    (T : FRITranscript P) :
    (Finset.univ.filter (fun s : Fin P.q_rep → { x // x ∈ P.D_0 } ↦
      ∀ j : Fin P.q_rep, (s j).val ∈ FRI_W P f_0 T 0)).card =
    (FRI_W P f_0 T 0).card ^ P.q_rep := by
  simp only [FRI_W, Finset.mem_image, Subtype.exists, exists_and_right, exists_eq_right,
    Subtype.coe_eta, Finset.coe_mem, exists_const]
  -- The set of sequences s where each element is in W0 is equivalent to the set of functions
  -- from Fin P.q_rep to W0.
  have h_equiv : {s : Fin P.q_rep → {x : F // x ∈ P.D_0} | ∀ j, s j ∈ FRI_BadQuery_Points P f_0 T}
      ≃ (Fin P.q_rep → FRI_BadQuery_Points P f_0 T) :=
    ⟨fun s j ↦ ⟨s.1 j, s.2 j⟩,
      fun s ↦ ⟨fun j ↦ (s j).1, fun j ↦ (s j).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Finset.card_image_of_injective _ Subtype.coe_injective]
  convert Fintype.card_congr h_equiv
  · rw [← Fintype.subtype_card]
  · simp only [Fintype.card_pi_const, Fintype.card_coe]

open scoped Classical in
/-
FRI_query_prob is equal to the cardinality of the accepting set divided by the total cardinality.
-/
lemma FRI_query_prob_eq_card_div [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P)
    (h_nonempty : Nonempty { x // x ∈ P.D_0 }) :
    FRI_query_prob P f_0 bound T =
    (Finset.univ.filter (fun s ↦
      let T' := { T with s := s }
      FRI_State P f_0 bound T' (P.num_foldings + 1))).card /
        (Fintype.card (Fin P.q_rep → { x // x ∈ P.D_0 }) : ENNReal) := by
  simp only [FRI_query_prob, nonempty_subtype, PMF.toMeasure_apply_fintype, Fintype.card_pi,
    Fintype.card_coe, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  split_ifs with h
  · simp_all only [nonempty_subtype, Set.indicator, Set.mem_setOf_eq,
      PMF.uniformOfFintype_apply, Fintype.card_pi, Fintype.card_coe, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
    rw [Finset.sum_ite]
    simp_all
    rfl
  · simp_all only [nonempty_subtype]

/-
FRI_State up to num_foldings is independent of s.
-/
lemma FRI_State_independent_of_s (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (f : (i : Fin P.num_foldings) → FRI_domain P i.val.succ → F)
    (alpha : Fin P.num_foldings → F)
    (s1 s2 : Fin P.q_rep → P.D_0)
    (i : ℕ) (h : i ≤ P.num_foldings) :
    FRI_State P f_0 bound { f := f, alpha := alpha, s := s1 } i ↔
    FRI_State P f_0 bound { f := f, alpha := alpha, s := s2 } i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [FRI_State]
    split_ifs with h_lt
    · exact (ih (Nat.le_of_succ_le h)).or Iff.rfl
    · grind
    · grind

/-
State at k+1 is equivalent to VerifierAccepts if State at k is false.
-/
lemma FRI_State_succ_iff_verifier_accepts (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (T : FRITranscript P)
    (h_state : ¬ FRI_State P f_0 bound T P.num_foldings) :
    FRI_State P f_0 bound T (P.num_foldings + 1) ↔ FRI_verifier_accepts P f_0 T := by
  rw [FRI_State]
  grind

/-
Query probability is 0 if final check fails.
-/
lemma FRI_query_prob_zero_of_final_check_fail [Fintype F] [MeasurableSpace F]
    [DiscreteMeasurableSpace F]
    (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (bound : ℝ)
    (h_state : ¬ FRI_State P f_0 bound T P.num_foldings)
    (h_fail : FRI_final_oracle P f_0 T ∉ FRI_code P P.num_foldings) :
    FRI_query_prob P f_0 bound T = 0 := by
  simp only [FRI_query_prob]
  split_ifs <;> simp_all only [PMF.toMeasure_apply_fintype, Finset.sum_eq_zero_iff,
    Finset.mem_univ, Set.indicator_apply_eq_zero, Set.mem_setOf_eq, PMF.uniformOfFintype_apply,
    Fintype.card_pi, Fintype.card_coe, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.inv_eq_zero, ENNReal.natCast_ne_top, imp_false, forall_const, nonempty_subtype,
    not_exists]
  intro s hs
  rw [FRI_State_succ_iff_verifier_accepts P f_0 bound] at hs
  · exact h_fail hs.1
  · exact mt (FRI_State_independent_of_s P f_0 bound T.f T.alpha s T.s P.num_foldings
      (le_refl _)).mp h_state

/-
The set of accepting query sequences is the set of sequences where all points are in W_0.
-/
lemma FRI_accepting_set_eq_bad_query_sequences (P : FRIParameters F) (f_0 : P.D_0 → F)
    (bound : ℝ) (T : FRITranscript P)
    (h_state : ¬ FRI_State P f_0 bound T P.num_foldings)
    (h_pass : FRI_final_oracle P f_0 T ∈ FRI_code P P.num_foldings) :
    {s : Fin P.q_rep → { x // x ∈ P.D_0 } |
      let T' := { T with s := s }
      FRI_State P f_0 bound T' (P.num_foldings + 1)} =
    {s : Fin P.q_rep → { x // x ∈ P.D_0 } | ∀ j : Fin P.q_rep, (s j).val ∈ FRI_W P f_0 T 0} := by
  ext s
  simp only [Set.mem_setOf_eq]
  have h_state_s :=
    (FRI_State_independent_of_s P f_0 bound T.f T.alpha s T.s P.num_foldings
      (Nat.le_refl P.num_foldings)).not.mpr h_state
  exact (FRI_State_succ_iff_verifier_accepts P f_0 bound
    { f := T.f, alpha := T.alpha, s := s } h_state_s).trans
    (FRI_verifier_accepts_iff_s_in_W0 P f_0 { f := T.f, alpha := T.alpha, s := s } h_pass)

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
    FRI_distance_star P f_0 bound ≤ relDistanceToSet f_0 (FRI_code P 0).carrier :=
  min_le_left ..

/-- Case 2: When some W_i is small, |W_0|/|D_0| ≤ 1 - δ*. -/
lemma FRI_W0_ratio_le_case_some_small
    (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (bound : ℝ)
    (h_domain_size : FRI_Domain_Size_Property P)
    (h_D_pos : ∀ i : Fin (P.num_foldings + 1), (FRI_domain P i).card > 0)
    (i_star : Fin (P.num_foldings + 1))
    (h_small : (FRI_W P f_0 T i_star).card <
      (1 - FRI_distance_star P f_0 bound) * (FRI_domain P i_star).card) :
    ((FRI_W P f_0 T 0).card : ℝ) / (FRI_domain P 0).card ≤ 1 - FRI_distance_star P f_0 bound := by
  have := FRI_claim_queryphase_if_domain_small P f_0 T bound h_domain_size i_star h_small h_D_pos
  rw [div_le_iff₀ (Nat.cast_pos.mpr (h_D_pos 0))]
  grind

/-- Case 1: When all W_i are large, |W_0|/|D_0| ≤ 1 - δ*. -/
lemma FRI_W0_ratio_le_case_all_large
    (P : FRIParameters F) (f_0 : P.D_0 → F) (T : FRITranscript P) (bound : ℝ)
    (h_pass : FRI_final_oracle P f_0 T ∈ FRI_code P P.num_foldings)
    (h_all_large : ∀ i : Fin (P.num_foldings + 1),
        (FRI_W P f_0 T i).card ≥ (1 - FRI_distance_star P f_0 bound) * (FRI_domain P i).card)
    (h_no_bad : ∀ i : Fin P.num_foldings,
      ¬ FRI_BadEvent P f_0 bound i (FRI_oracle_at_round P f_0 T i i.isLt) (T.alpha i)) :
    ((FRI_W P f_0 T 0).card : ℝ) / (FRI_domain P 0).card ≤ 1 - FRI_distance_star P f_0 bound := by
  -- By FRI_claim_queryphase_if_domain_large, f_0 agrees with a codeword u_0 on W_0
  obtain ⟨u_0, hu_0_in_code, hu_0_agree⟩ :=
    FRI_claim_queryphase_if_domain_large P f_0 T bound h_pass h_all_large h_no_bad
  -- Note: FRI_domain P 0 = P.D_0 definitionally
  -- Define u_0' on P.D_0 by casting
  let u_0' : P.D_0 → F := fun x ↦ u_0 ⟨x.val, x.property⟩
  -- Step 1: f_0 agrees with u_0' on W_0, so relDistance f_0 u_0' ≤ 1 - |W_0|/|D_0|
  -- Build the agreement set as a Finset of P.D_0 elements
  let W0_as_D0 : Finset P.D_0 := (FRI_W P f_0 T 0).attach.image
    (fun x ↦ ⟨x.val, FRI_W_subset_domain P f_0 T 0 x.property⟩)
  have h_card_eq : W0_as_D0.card = (FRI_W P f_0 T 0).card := by
    simp only [W0_as_D0]
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · exact fun a b hab ↦ Subtype.ext <| Subtype.mk.injEq .. ▸ hab
  have h_agree_on_W0 : ∀ x ∈ W0_as_D0, f_0 x = u_0' x := by
    intro ⟨xv, hxv⟩ hx
    simp only [W0_as_D0, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Subtype.mk.injEq] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact (hu_0_agree z hz).symm
  have h_dist_le : relDistance f_0 u_0' ≤ 1 - (W0_as_D0.card : ℝ) / Fintype.card P.D_0 :=
    relDistance_le_of_agree_on_subset f_0 u_0' W0_as_D0 h_agree_on_W0
  rw [h_card_eq, show (Fintype.card P.D_0 : ℝ) = (FRI_domain P 0).card by simp [FRI_domain]]
    at h_dist_le
  -- Step 2: Bound relDistanceToSet by relDistance to u_0'
  have h_dist_to_set : relDistanceToSet f_0 (FRI_code P 0).carrier ≤ relDistance f_0 u_0' :=
    csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ by unfold relDistance; positivity⟩ ⟨u_0', hu_0_in_code, rfl⟩
  -- Combine the bounds
  have h_delta_star_le := FRI_distance_star_le_relDistanceToSet P f_0 bound
  grind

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
  · exact FRI_W0_ratio_le_case_all_large P f_0 T bound h_pass h_all_large
      (FRI_State_false_implies_no_bad_event P f_0 bound T h_state)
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
  rw [FRI_query_prob_eq_card_div P f_0 bound T h_nonempty]
  have h_eq := FRI_accepting_set_eq_bad_query_sequences P f_0 bound T h_state h_pass
  classical
  have h_filter_eq : (Finset.univ.filter (fun s : Fin P.q_rep → { x // x ∈ P.D_0 } ↦
      let T' := { T with s := s }
      FRI_State P f_0 bound T' (P.num_foldings + 1))) =
    (Finset.univ.filter (fun s : Fin P.q_rep → { x // x ∈ P.D_0 } ↦
      ∀ j : Fin P.q_rep, (s j).val ∈ FRI_W P f_0 T 0)) :=
    Finset.filter_congr fun s _ ↦ Set.ext_iff.mp h_eq s
  rw [h_filter_eq]
  simp only [Fintype.card_fun, Fintype.card_coe, FRI_card_bad_query_sequences, Fintype.card_fin]
  have h_eq_real : (((FRI_W P f_0 T 0).card ^ P.q_rep : ℕ) : ℝ) / ((P.D_0.card ^ P.q_rep : ℕ) : ℝ) =
      (((FRI_W P f_0 T 0).card : ℝ) / (P.D_0.card : ℝ)) ^ P.q_rep := by
    rw [Nat.cast_pow, Nat.cast_pow, (div_pow ..).symm]
  rw [ENNReal.le_ofReal_iff_toReal_le]
  · rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, h_eq_real]
  · apply ENNReal.div_ne_top
    · exact ENNReal.natCast_ne_top _
    · simp only [ne_eq, Nat.cast_eq_zero, pow_eq_zero_iff']
      intro ⟨h, _⟩
      exact (FRI_D0_nonempty P).ne_empty (Finset.card_eq_zero.mp h)
  · positivity

/-
Query soundness: FRI_query_prob ≤ (1 - δ*)^t
-/
lemma FRI_query_soundness [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (T : FRITranscript P)
    (h_state : ¬ FRI_State P f_0 bound T P.num_foldings)
    (h_domain_size : FRI_Domain_Size_Property P)
    (h_D_pos : ∀ i : Fin (P.num_foldings + 1), (FRI_domain P i).card > 0) :
    FRI_query_prob P f_0 bound T ≤
      ENNReal.ofReal ((1 - FRI_distance_star P f_0 bound) ^ P.q_rep) := by
  -- Case split on whether the final function is in the code
  by_cases h_pass : FRI_final_oracle P f_0 T ∈ FRI_code P P.num_foldings
  · -- Final check passes
    -- |W_0|/|D_0| ≤ 1 - δ*
    have h_ratio :=
      FRI_W0_ratio_le_one_minus_delta_star P f_0 T bound h_state h_pass h_domain_size h_D_pos
    rw [FRI_domain_zero_eq_D0 P] at h_ratio
    -- Combine: FRI_query_prob ≤ (|W_0|/|D_0|)^t ≤ (1 - δ*)^t
    calc FRI_query_prob P f_0 bound T
        ≤ ENNReal.ofReal ((((FRI_W P f_0 T 0).card : ℝ) / (P.D_0.card : ℝ)) ^ P.q_rep) :=
          FRI_query_prob_le_W0_ratio_pow P f_0 bound T h_state h_pass (FRI_D0_nonempty P).to_subtype
      _ ≤ ENNReal.ofReal ((1 - FRI_distance_star P f_0 bound) ^ P.q_rep) :=
          ENNReal.ofReal_le_ofReal (by gcongr)
  · -- Final check fails, probability is 0
    exact FRI_query_prob_zero_of_final_check_fail P f_0 T bound h_state h_pass ▸ zero_le _
