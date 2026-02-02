/-
# SimpleRbrFri.FoldingSoundness - Folding Soundness Analysis

Main theorem: Pr[BadEvent at round i] ≤ err*(C_i, m_i, δ*)

This file proves that the folding phase of FRI has bounded error probability.
Each folding round i has error bounded by the MCA error function for the
powers proximity generator.

Reference: Lemma 5.1 (page 13) - "Folding preserves agreement sets"

Lean version: leanprover/lean4:v4.24.0
Mathlib version: f897ebcf72cd16f89ab4577d0c826cd14afaafc7

## Dependencies
- Imports: SimpleRbrFri.State
- Imported by: SimpleRbrFri.QuerySoundness

## Content Overview

### Folding Event Lemmas
- `folding_event_implies_bad_event` - FoldingBadEvent implies BadEvent
- `folding_bad_implies_bad_event` - Folding_Bad_Event implies BadEvent
- `folding_preserves_agreement` - KEY LEMMA 4.9: Folding preserves agreement sets
- `pow_domain_subset` - Power domain subset property

### Component Closeness
- `Components_Close_Implies_Function_Close` - Component closeness implies function closeness
- `Folding_implies_BadEvent` - Alternative bad event characterization
- `FRI_BadEvent_implies_MCA_BadEvent` - FRI bad event implies MCA bad event

### Helper Lemmas
- `powersGenerator_prob_eq` - Powers generator probability measure
- `FRI_D0_nonempty` - D_0 nonempty
- `FRI_distance_star_lt_one_sub_bound` - Distance bound properties
- `agreement_implies_component_agreement` - Agreement propagation to components

### Polynomial Decomposition
- `poly_component` - Component definition for polynomial decomposition
- `poly_decomposition` - P(X) = sum_j P_j(X^m) X^j

### Folding Error Definitions
- `FRI_round_error_fold` - Round error for folding
- `FRI_fold_prob` - Folding bad event probability

### Main Theorem
- `FRI_folding_soundness` - Main folding soundness theorem (Lemma 5.1)
-/

import SimpleRbrFri.State

/-
## Folding Event Lemmas

This section establishes the connection between folding preserves agreement events
and the mutual correlated agreement bad events.
-/

variable {F : Type*} [Field F] [DecidableEq F]

/-
FoldingBadEvent implies BadEvent for the powers vector.
-/
lemma folding_event_implies_bad_event
    (D : Finset F) (m : ℕ) (d : ℕ) (hm : m > 0) (hd : d ≥ m)
    (f : F → F) (delta : ℝ) (r : F)
    (h_event : FoldingBadEvent D m (reedSolomon D d)
      (reedSolomon (pow_domain D m) (d / m)) f delta r) :
    BadEvent (reedSolomon (pow_domain D m) (d / m)) m (folding_components D m f) delta
      (fun i ↦ r ^ (i : ℕ)) := by
  obtain ⟨S, hS, h⟩ := h_event
  refine ⟨Finset.univ.filter fun x ↦ x.val ∈ pow_domain S m, ?_, ?_, ?_⟩
  · simp only [Finset.univ_eq_attach, Fintype.card_coe, ge_iff_le]
    convert h.1.le
    refine Finset.card_bij (fun x _ ↦ x) ?_ ?_ ?_ <;>
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, Subtype.forall,
        Subtype.mk.injEq, imp_self, implies_true, exists_prop, Subtype.exists,
        exists_eq_right_right]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact ⟨Finset.mem_image.mpr ⟨y, hS hy, rfl⟩, hx⟩
  · obtain ⟨u', hu', hu''⟩ := h.2.1
    refine ⟨u', hu', fun x hx ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have h_eq := hu'' x.val hx
    simp only [dif_pos x.2] at h_eq
    exact h_eq.symm ▸ fold_eq_sum_components D m hm f r x.val
  · contrapose! h
    choose u hu using h
    have := folding_components_in_code_implies_f_in_code D m d hm f S hS u
      (fun i ↦ hu i |>.1) (fun i z hz ↦ ?_)
    · grind
    · split_ifs <;> simp_all only [gt_iff_lt, ge_iff_le, pow_domain, Finset.mem_image,
        Finset.univ_eq_attach, Finset.mem_filter, Finset.mem_attach, true_and, forall_exists_index,
        and_imp, Subtype.forall, forall_and_index, not_exists, not_and]
      · obtain ⟨a, ha, rfl⟩ := hz
        exact (hu i |>.2 _ _ (hS ha) rfl _ ha rfl).symm
      · exact absurd hz.choose_spec.2 (‹∀ x ∈ D, ¬x ^ m = z› _ (hS hz.choose_spec.1))

/-
If the folding bad event occurs, then the mutual correlated agreement bad event occurs.
-/
lemma folding_bad_implies_bad_event [Fintype F]
  (D : Finset F) (m : ℕ) (d : ℕ) (hm : m > 0) (f : D → F) (alpha : F) (delta : ℝ)
  (h_bad : Folding_Bad_Event D m d f alpha delta) :
  BadEvent (reedSolomon (pow_domain D m) (d / m)) m
      (folding_components D m (extend_by_zero D f)) delta (fun i ↦ alpha ^ (i : ℕ)) := by
  contrapose! h_bad with h
  intro h_bad_event
  obtain ⟨S, hS₁, hS₂, hS₃, hS₄⟩ := h_bad_event
  refine h ⟨?_, ?_, ?_, ?_⟩
  · exact Finset.filter (fun x ↦ x.val ∈ pow_domain S m)
      (Finset.univ : Finset ({x : F // x ∈ pow_domain D m}))
  · rw [Fintype.card_coe]
    convert hS₂ using 2
    refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_ <;>
      simp only [pow_domain, Finset.mem_image, Finset.univ_eq_attach, Finset.mem_filter,
        Finset.mem_attach, true_and, imp_self, implies_true, forall_exists_index, and_imp,
        Subtype.forall, forall_and_index, Subtype.mk.injEq, exists_prop, Subtype.exists,
        exists_eq_right_right, forall_apply_eq_imp_iff₂]
    exact fun x hx ↦ ⟨⟨x, hS₁ hx, rfl⟩, ⟨x, hx, rfl⟩⟩
  · obtain ⟨u, hu₁, hu₂⟩ := hS₃
    refine ⟨u, hu₁, fun x hx ↦ ?_⟩
    convert (hu₂ x (Finset.mem_filter.mp hx).2).symm using 1
    · unfold extend_by_zero; grind
    · exact (fold_eq_sum_components D m hm (extend_by_zero D f) alpha ↑x).symm
  · by_contra! h_contra
    choose u hu using h_contra
    have h_reconstruct : (D : Set F).restrict (reconstruct_func m
        (fun i z ↦ if h : z ∈ pow_domain D m then u i ⟨z, h⟩ else 0))
        ∈ reedSolomon D d := by
      apply_rules [reconstruct_func_in_code]
      intro i
      convert hu i |>.1 using 1
      grind
    refine hS₄ _ h_reconstruct ?_
    intro x hx
    simp only [extend_by_zero, Set.restrict_apply, reconstruct_func, dite_mul, zero_mul,
        Finset.sum_dite_irrel, Finset.sum_const_zero]
    split_ifs <;> simp_all only [gt_iff_lt, pow_domain, ge_iff_le, Finset.mem_image,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, not_forall,
        Finset.univ_eq_attach, Finset.mem_filter, Finset.mem_attach, true_and, Subtype.forall,
        forall_and_index, Finset.coe_sort_coe, not_exists, not_and]
    · convert reconstruction_from_components D m hm (extend_by_zero D f) x ‹_› using 1
      · unfold extend_by_zero; grind
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [hu i |>.2 _ _ ‹_› rfl _ hx rfl]; rfl
    · exact False.elim (‹∀ x_1 ∈ D, ¬x_1 ^ m = x ^ m› x ‹_› rfl)

omit [Field F] in
/-
If $S \subseteq T$, then $S^m \subseteq T^m$.
-/
lemma pow_domain_subset [CommMonoid F] {S T : Finset F} {m : ℕ} (h : S ⊆ T) :
  pow_domain S m ⊆ pow_domain T m := Finset.image_subset_image h

/-
Lemma 4.9: Folding preserves agreement set.
If powersGenerator has MCA, then the probability that the folded function is close to C1 while
the original function is far from C0 is bounded by errorstar.
-/
lemma folding_preserves_agreement [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (D : Finset F) (m : ℕ) (d : ℕ)
    (hm : m > 0) (hd : d ≥ m)
    (h_foldable : IsFoldable D m)
    (bound : ℝ) (errorstar : ℕ → ℝ → ℝ)
    (h_mca : MutualCorrelatedAgreement powersGenerator
      (reedSolomon (pow_domain D m) (d / m)) bound errorstar)
    (f : F → F) (delta : ℝ)
    (h_delta_nonneg : 0 ≤ delta) (h_delta_lt : delta < 1 - bound) :
    (PMF.uniformOfFintype F).toMeasure
      {r | FoldingBadEvent D m (reedSolomon D d)
        (reedSolomon (pow_domain D m) (d / m)) f delta r} ≤
      ENNReal.ofReal (errorstar m delta) := by
      have h_folding_event_subset :
          {r : F | FoldingBadEvent D m (reedSolomon D d)
            (reedSolomon (pow_domain D m) (d / m)) f delta r} ⊆
          {r : F | BadEvent (reedSolomon (pow_domain D m) (d / m)) m
            (folding_components D m f) delta (fun i ↦ r ^ (i : ℕ))} := by
        exact fun r hr ↦ by simpa using folding_event_implies_bad_event D m d hm hd f delta r hr
      refine (MeasureTheory.measure_mono h_folding_event_subset).trans ?_
      convert h_mca m (folding_components D m f) delta h_delta_nonneg h_delta_lt using 1
      rw [show (powersGenerator m) = (PMF.uniformOfFintype F).map
        (fun r ↦ fun i : Fin m ↦ r ^ (i : ℕ)) from rfl]
      simp only [PMF.toMeasure_apply_fintype, Set.indicator, Set.mem_setOf_eq,
        PMF.uniformOfFintype_apply, PMF.map_apply]
      rw [← Finset.sum_subset <|
        Finset.subset_univ <|
          Finset.image (fun x ↦ fun i : Fin m ↦ x ^ (i : ℕ)) Finset.univ]
      · rw [Finset.sum_image']
        intro i hi
        split_ifs with h_bad
        · simp_all only [Finset.sum_ite]
          rw [tsum_eq_sum]
          any_goals exact Finset.univ.filter fun j ↦
            (fun i_1 : Fin m ↦ j ^ (i_1 : ℕ)) = fun i_1 : Fin m ↦ i ^ (i_1 : ℕ)
          · simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
            congr! 2
            congr! 1
            grind
          · grind
        · simp_all [Finset.sum_ite]
      · intro x _ hx
        split_ifs with h
        · simp_all only [gt_iff_lt, ge_iff_le, Set.setOf_subset_setOf, Finset.mem_univ,
            Finset.mem_image, funext_iff, true_and, not_exists, not_forall, ENNReal.tsum_eq_zero,
            ite_eq_right_iff, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top, imp_false]
          exact fun i ↦ by obtain ⟨j, hj⟩ := hx i; exact ⟨j, Ne.symm hj⟩
        · simp_all only [gt_iff_lt, ge_iff_le, Set.setOf_subset_setOf, Finset.mem_univ,
            Finset.mem_image, funext_iff, true_and, not_exists, not_forall]

/-
## Component Closeness and Reconstruction

This section shows that if the folding components are close to codewords,
then the original function is also close to a codeword.
-/

/-
If the components of f are close to codewords on S^m, then f is close to a codeword on S.
-/
lemma Components_Close_Implies_Function_Close
    (D : Finset F) (m : ℕ) (d : ℕ) (hm : m > 0)
    (f : F → F) (S : Finset F) (hS : S ⊆ D)
    (f_i : Fin m → (pow_domain D m → F))
    (h_fi_def : ∀ i, ∀ z : pow_domain D m, f_i i z = folding_component D m f i (z : F))
    (h_close : ∀ i : Fin m, ∃ u_i ∈ reedSolomon (pow_domain D m) (d / m),
      ∀ z : pow_domain S m,
        u_i ⟨z.val, pow_domain_subset hS z.2⟩ = f_i i ⟨z.val, pow_domain_subset hS z.2⟩) :
    ∃ u ∈ reedSolomon D d, ∀ x : S, u ⟨x.val, hS x.2⟩ = f x := by
  choose u hu hu' using h_close
  -- Extend each $u_i$ by zero to the entire field $F$.
  let u_ext : Fin m → F → F := fun i x ↦ if h : x ∈ pow_domain D m then u i ⟨x, h⟩ else 0
  -- Show that the reconstruction of $u_ext$ is in the code of $D$.
  have hu_reconstruct : (D : Set F).restrict (reconstruct_func m u_ext) ∈ reedSolomon D d := by
    apply reconstruct_func_in_code
    intro i
    convert hu i
    grind
  -- Show that the reconstruction of $u_ext$ agrees with $f$ on $S$.
  have hu_agree : ∀ x ∈ S, f x = reconstruct_func m u_ext x := by
    intro x hx
    simp only [reconstruct_func, u_ext]
    split_ifs with h
    · simp_all [pow_domain]
      simp only [hu' _ _ _ hx rfl, h_fi_def _ _ _ (hS hx) rfl,
        reconstruction_from_components D m hm f x (hS hx)]
    · grind [pow_domain]
  exact ⟨_, hu_reconstruct, fun x ↦ (hu_agree _ x.2).symm⟩

/-
Folding implies the BadEvent condition for Mutual Correlated Agreement (alternative version).
-/
lemma Folding_implies_BadEvent {F : Type*} [Field F] [DecidableEq F]
    (D : Finset F) (m : ℕ) (d : ℕ) (hm : m > 0) (hd : d ≥ m)
    (f : F → F) (delta : ℝ) (r : F)
    (h_event : FoldingBadEvent D m (reedSolomon D d)
      (reedSolomon (pow_domain D m) (d / m)) f delta r) :
    let L := pow_domain D m
    let C1 := reedSolomon L (d / m)
    let f_i := folding_components D m f
    let vec_r := fun i : Fin m ↦ r ^ (i : ℕ)
    BadEvent C1 m f_i delta vec_r :=
  folding_event_implies_bad_event _ _ _ hm hd _ _ _ h_event

/-- Cast folding components to the next domain type -/
noncomputable def cast_folding_components {F : Type*} [Field F] [DecidableEq F]
    (P : FRIParameters F) (i : Fin P.num_foldings) (f_prev : FRI_domain P i → F) :
    Fin (P.m i) → (FRI_domain P (i.succ) → F) :=
  let components := folding_components (FRI_domain P i) (P.m i)
    (extend_by_zero (FRI_domain P i) f_prev)
  let h_eq := FRI_domain_succ_eq P i i.isLt
  fun j x => components j ⟨x.1, h_eq ▸ x.2⟩

/-
If the FRI bad event occurs for alpha, then the MCA bad event occurs for the vector of
powers of alpha.
-/
lemma FRI_BadEvent_implies_MCA_BadEvent {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (i : Fin P.num_foldings) (f_prev : FRI_domain P i → F) (alpha : F) :
    FRI_BadEvent P f_0 bound i f_prev alpha →
    BadEvent (FRI_code P (i.succ)) (P.m i) (cast_folding_components P i f_prev)
      (FRI_distance_star P f_0 bound) (fun j ↦ alpha ^ (j : ℕ)) := by
  intro h
  have h_mca : BadEvent
      (reedSolomon (pow_domain (FRI_domain P i) (P.m i)) (FRI_degree P i / P.m i)) (P.m i)
      (folding_components (FRI_domain P i) (P.m i) (extend_by_zero (FRI_domain P i) f_prev))
      (FRI_distance_star P f_0 bound) (fun j ↦ alpha ^ (j : ℕ)) := by
    convert folding_bad_implies_bad_event ..
    · infer_instance
    · exact P.h_m_pos i
    · exact (FRI_BadEvent_eq_Folding_Bad_Event P f_0 bound i f_prev alpha).mp h
  convert h_mca using 1
  · congr! 1 with x
    simp [FRI_domain_succ_eq]
  · -- FRI_domain P (i.succ) = pow_domain (FRI_domain P i) (P.m i)
    have h_domain : FRI_domain P (i.succ) = pow_domain (FRI_domain P i) (P.m i) :=
      FRI_domain_succ_eq ..
    simp only [Fin.val_succ, FRI_code, FRI_degree, Fin.is_lt, ↓reduceDIte, Fin.eta]
    rw [← h_domain]
    rfl
  · unfold cast_folding_components folding_components
    simp only [Fin.val_succ] at *
    congr! 4 with x
    simp [FRI_domain_succ_eq]

/-
## Helper Lemmas

Various helper lemmas for probability calculations and domain properties.
-/

open scoped Classical in
lemma powersGenerator_prob_eq {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F] (m : ℕ) (S : Set (Fin m → F)) :
    (@powersGenerator F _ _ (by infer_instance) _ m).toMeasure S =
    (Finset.univ.filter (fun r ↦ (fun i : Fin m ↦ r ^ (i : ℕ)) ∈ S)).card /
      Fintype.card F := by
  -- The measure of S under the powersGenerator is the sum of the measures of the
  -- individual points in S.
  have h_measure : ((powersGenerator m).toMeasure S) =
      ∑ r ∈ Finset.filter (fun r ↦ (fun i : Fin m ↦ r ^ (i : ℕ)) ∈ S)
        Finset.univ, (1 / (Fintype.card F : ENNReal)) := by
    have h_inner : ((powersGenerator m).toMeasure S) = ∑ r ∈ Finset.univ,
        (if (fun i : Fin m ↦ r ^ (i : ℕ)) ∈ S
          then (1 / (Fintype.card F : ENNReal)) else 0) := by
      rw [PMF.toMeasure_apply]
      · simp only [powersGenerator]
        rw [tsum_eq_sum]
        any_goals
          exact Finset.image (fun r ↦ fun i : Fin m ↦ r ^ (i : ℕ)) Finset.univ
        · rw [Finset.sum_image']
          intro r hr
          by_cases hr' : (fun i : Fin m ↦ r ^ (i : ℕ)) ∈ S
          · simp only [hr', Set.indicator_of_mem, PMF.map_apply,
              PMF.uniformOfFintype_apply, one_div]
            rw [tsum_eq_sum]
            congr! 1
            · grind
            · grind
          · simp only [hr', not_false_eq_true, Set.indicator_of_notMem, one_div]
            rw [Finset.sum_eq_zero]
            grind
        · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists,
            Set.indicator_apply_eq_zero, PMF.map_apply, PMF.uniformOfFintype_apply,
            ENNReal.tsum_eq_zero, ite_eq_right_iff, ENNReal.inv_eq_zero,
            ENNReal.natCast_ne_top, imp_false]
          exact fun b hb₁ hb₂ i hi ↦ hb₁ i hi.symm
      · exact DiscreteMeasurableSpace.forall_measurableSet S
    rw [h_inner, Finset.sum_filter]
  simp_all [div_eq_mul_inv]

/-
The distance star parameter is less than 1 minus the proximity bound
(the slack term ensures strict inequality for MCA).
-/
lemma FRI_distance_star_lt_one_sub_bound {F : Type*} [Field F] [DecidableEq F]
    (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) :
    FRI_distance_star P f_0 bound < 1 - bound := by
  unfold FRI_distance_star
  have h_eps : 1 / (P.D_0.card : ℝ) > 0 :=
    one_div_pos.mpr (Nat.cast_pos.mpr (FRI_D0_card_pos P))
  grind

/-
Agreement on a set implies agreement of folding components if the set is a union of blocks.
-/
lemma agreement_implies_component_agreement {F : Type*} [Field F] [DecidableEq F]
  (D : Finset F) (m : ℕ) (f g : F → F) (S : Finset F) (_hS : S ⊆ D)
  (h_blocks : ∀ z ∈ pow_domain S m, Block D m z ⊆ S) :
  (∀ x ∈ S, f x = g x) →
  ∀ i : Fin m, ∀ z ∈ pow_domain S m,
    folding_component D m f i z = folding_component D m g i z := by
  intro h i z hz
  simp only [folding_component, Lagrange.interpolate, LinearMap.coe_mk, AddHom.coe_mk,
    Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
  exact Finset.sum_congr rfl fun x hx ↦ h x (h_blocks z hz hx) ▸ rfl

/-
## FRI Folding Error Functions and Probabilities
-/

section FRI_Error_Functions

def FRI_round_error_fold (P : FRIParameters F) (bound : ℝ) (errorstar : ℕ → ℝ → ℝ)
    (i : Fin P.num_foldings) (delta : ℝ) : ℝ :=
  let delta_star := FRI_delta_star bound delta
  errorstar (P.m i) delta_star

end FRI_Error_Functions

/-
Definitions of probability measures for FRI folding rounds.
-/
section FRI_Probabilities

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]
  [MeasurableSpace F] [DiscreteMeasurableSpace F]

noncomputable def FRI_fold_prob (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (i : Fin P.num_foldings) (f_prev : FRI_domain P i → F) : ENNReal :=
  (PMF.uniformOfFintype F).toMeasure { alpha | FRI_BadEvent P f_0 bound i f_prev alpha }

end FRI_Probabilities

/-
## Main Folding Soundness Theorem

This theorem establishes that the probability of the bad event in a folding round
is bounded by the MCA error function.
-/

section FRI_Folding_Soundness

/-- FRI folding soundness theorem.

The probability of the bad event in a folding round i is bounded by the error function
err*(C_i, m_i, δ*). This establishes that folding preserves proximity with high probability.

The theorem is generic in the bound parameter B and works for any bound satisfying MCA:
- B = (1+ρ)/2 (proven bound from prior work, not formalized here)
- B = √ρ (conjectured Johnson bound)
- B = ρ (conjectured capacity bound)

**Reference:** Lemma 5.1 (page 13) - "Folding preserves agreement sets". -/
theorem FRI_folding_soundness [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (P : FRIParameters F)
    (bound : ℝ) (errorstar : ℕ → ℝ → ℝ)
    (h_mca : FRI_MCA_Hypothesis P bound errorstar)
    (f_0 : P.D_0 → F)
    (i : Fin P.num_foldings)
    (f_prev : FRI_domain P i → F)
    (h_deg : FRI_degree P i ≥ P.m i)
    (h_foldable : IsFoldable (FRI_domain P i) (P.m i))
    (h_delta_nonneg : 0 ≤ FRI_distance_star P f_0 bound)
    (h_delta_lt : FRI_distance_star P f_0 bound < 1 - bound)
    (h_error_nonneg : 0 ≤ FRI_error_fold P bound errorstar i (FRI_distance_star P f_0 bound)) :
    FRI_BadEvent_Prob P f_0 bound i f_prev ≤
      FRI_error_fold P bound errorstar i (FRI_distance_star P f_0 bound) := by
  unfold FRI_BadEvent_Prob FRI_error_fold at *
  have := @folding_preserves_agreement
  convert this (FRI_domain P i) (P.m i) (FRI_degree P i) ?_ ?_ h_foldable bound errorstar ?_
    (extend_by_zero (FRI_domain P i) f_prev) (FRI_distance_star P f_0 bound)
    h_delta_nonneg h_delta_lt using 1
  · classical
    rw [uniform_measure_eq_card_div, ENNReal.le_ofReal_iff_toReal_le] <;> norm_num
    · congr! 2
      · congr! 2
        ext; simp only [FRI_BadEvent_eq_FoldingBadEvent, Finset.mem_filter, Finset.mem_univ,
          true_and]
        congr! 2
        ext; simp only [Fin.eta, FRI_code_cast, Submodule.mem_map,
          LinearEquiv.funCongrLeft_apply, FRI_code, Fin.is_lt, FRI_degree_succ_eq]
        simp_all only [reedSolomon, ge_iff_le, gt_iff_lt, PMF.toMeasure_apply_fintype,
          Submodule.mem_map, exists_exists_and_eq_and]
        rfl
      · simp_all only [FRI_delta_star, FRI_distance_star, ge_iff_le, gt_iff_lt,
          PMF.toMeasure_apply_fintype, Submodule.carrier_eq_coe, one_div, inf_le_iff,
          tsub_le_iff_right, le_add_iff_nonneg_right, inv_nonneg, Nat.cast_nonneg, or_true,
          inf_of_le_left]
    · simp [ENNReal.div_eq_top]
    · convert h_error_nonneg using 1
      simp_all only [FRI_delta_star, FRI_distance_star, ge_iff_le, gt_iff_lt,
        PMF.toMeasure_apply_fintype, Submodule.carrier_eq_coe, one_div, inf_le_iff,
        tsub_le_iff_right, le_add_iff_nonneg_right, inv_nonneg, Nat.cast_nonneg, or_true,
        inf_of_le_left]
  · exact P.h_m_pos i
  · exact h_deg
  · convert h_mca ⟨i, i.isLt⟩ using 1
    · simp [FRI_domain_succ_eq, pow_domain]
    · simp only [pow_domain, Fin.eta, Fin.val_succ, FRI_code,
        FRI_degree_succ_eq P i (Fin.is_lt i)]
      rw [FRI_domain_succ_eq P i (Fin.is_lt i)]
      rfl

end FRI_Folding_Soundness
