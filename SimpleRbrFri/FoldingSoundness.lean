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
    (h_event : FoldingBadEvent D m (reedSolomon D d) (reedSolomon (pow_domain D m) (d / m)) f delta r) :
    BadEvent (reedSolomon (pow_domain D m) (d / m)) m (folding_components D m f) delta (fun i => r ^ (i : ℕ)) := by
      obtain ⟨ S, hS, h ⟩ := h_event;
      refine' ⟨ Finset.univ.filter fun x => x.val ∈ pow_domain S m, _, _, _ ⟩;
      · simp +decide;
        convert h.1.le;
        refine' Finset.card_bij ( fun x hx => x ) _ _ _ <;> simp +decide;
        exact fun x hx => ⟨ hx, by rcases Finset.mem_image.mp hx with ⟨ y, hy, rfl ⟩ ; exact Finset.mem_image.mpr ⟨ y, hS hy, rfl ⟩ ⟩;
      · obtain ⟨ u', hu', hu'' ⟩ := h.2.1;
        refine' ⟨ u', hu', fun x hx => _ ⟩;
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx;
        have h_eq := hu'' x.val hx;
        simp only [dif_pos x.2] at h_eq;
        rw [←h_eq];
        exact fold_eq_sum_components D m hm f r x.val;
      · contrapose! h;
        choose u hu using h;
        have := folding_components_in_code_implies_f_in_code D m d hm hd f S hS u ( fun i => hu i |>.1 ) ( fun i z hz => ?_ );
        · grind;
        · split_ifs <;> simp_all +decide [ pow_domain ];
          · obtain ⟨ a, ha, rfl ⟩ := hz; exact Eq.symm ( hu i |>.2 _ _ ( hS ha ) rfl _ ha rfl ) ;
          · exact False.elim ( ‹∀ x ∈ D, ¬x ^ m = z› _ ( hS hz.choose_spec.1 ) hz.choose_spec.2 )

/-
If the folding bad event occurs, then the mutual correlated agreement bad event occurs.
-/
lemma folding_bad_implies_bad_event [Fintype F]
  (D : Finset F) (m : ℕ) (d : ℕ) (hm : m > 0) (f : D → F) (alpha : F) (delta : ℝ)
  (h_bad : Folding_Bad_Event D m d f alpha delta) :
  BadEvent (reedSolomon (pow_domain D m) (d / m)) m (folding_components D m (extend_by_zero D f)) delta (fun i => alpha ^ (i : ℕ)) := by
    contrapose! h_bad with h
    generalize_proofs at *;
    intro h_bad_event
    obtain ⟨S, hS₁, hS₂, hS₃, hS₄⟩ := h_bad_event;
    refine' h _;
    refine' ⟨ _, _, _, _ ⟩;
    exact Finset.filter ( fun x => x.val ∈ pow_domain S m ) ( Finset.univ : Finset ( { x : F // x ∈ pow_domain D m } ) );
    · rw [ Fintype.card_coe ];
      convert hS₂ using 2;
      refine' Finset.card_bij ( fun x hx => x.val ) _ _ _ <;> simp +decide [ pow_domain ];
      exact fun x hx => ⟨ ⟨ x, hx, rfl ⟩, ⟨ x, hS₁ hx, rfl ⟩ ⟩;
    · obtain ⟨ u, hu₁, hu₂ ⟩ := hS₃;
      refine' ⟨ u, hu₁, fun x hx => _ ⟩;
      convert hu₂ x ( Finset.mem_filter.mp hx |>.2 ) |> Eq.symm using 1;
      · unfold extend_by_zero; aesop;
      · exact Eq.symm (fold_eq_sum_components D m hm (extend_by_zero D f) alpha ↑x);
    · by_contra! h_contra;
      choose u hu using h_contra;
      have h_reconstruct : (D : Set F).restrict (reconstruct_func m (fun i => fun z => if h : z ∈ pow_domain D m then u i ⟨z, h⟩ else 0)) ∈ reedSolomon D d := by
        apply_rules [ reconstruct_func_in_code ];
        intro i;
        convert hu i |>.1 using 1;
        grind;
      refine' hS₄ _ h_reconstruct _;
      intro x hx
      simp [extend_by_zero, reconstruct_func];
      split_ifs <;> simp_all +decide [ pow_domain ];
      · convert reconstruction_from_components D m hm ( extend_by_zero D f ) x ‹_› using 1;
        · unfold extend_by_zero; aesop;
        · exact Finset.sum_congr rfl fun i _ => by rw [ hu i |>.2 _ _ ‹_› rfl _ hx rfl ] ; rfl;
      · exact False.elim ( ‹∀ x_1 ∈ D, ¬x_1 ^ m = x ^ m› x ‹_› rfl )

omit [Field F] in
/-
If $S \subseteq T$, then $S^m \subseteq T^m$.
-/
lemma pow_domain_subset [CommMonoid F] {S T : Finset F} {m : ℕ} (h : S ⊆ T) :
  pow_domain S m ⊆ pow_domain T m := by
    exact fun x hx => by obtain ⟨ y, hy, rfl ⟩ := Finset.mem_image.mp hx; exact Finset.mem_image.mpr ⟨ y, h hy, rfl ⟩ ;

/-
Lemma 4.9: Folding preserves agreement set.
If powersGenerator has MCA, then the probability that the folded function is close to C1 while the original function is far from C0 is bounded by errorstar.
-/
lemma folding_preserves_agreement [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (D : Finset F) (m : ℕ) (d : ℕ)
    (hm : m > 0) (hd : d ≥ m)
    (h_foldable : IsFoldable D m)
    (bound : ℝ) (errorstar : ℕ → ℝ → ℝ)
    (h_mca : MutualCorrelatedAgreement powersGenerator (reedSolomon (pow_domain D m) (d / m)) bound errorstar)
    (f : F → F) (delta : ℝ)
    (h_delta_nonneg : 0 ≤ delta) (h_delta_lt : delta < 1 - bound) :
    (PMF.uniformOfFintype F).toMeasure {r | FoldingBadEvent D m (reedSolomon D d) (reedSolomon (pow_domain D m) (d / m)) f delta r} ≤ ENNReal.ofReal (errorstar m delta) := by
      have h_folding_event_subset : {r : F | FoldingBadEvent D m (reedSolomon D d) (reedSolomon (pow_domain D m) (d / m)) f delta r} ⊆ {r : F | BadEvent (reedSolomon (pow_domain D m) (d / m)) m (folding_components D m f) delta (fun i => r ^ (i : ℕ))} := by
        exact fun r hr => by simpa using folding_event_implies_bad_event D m d hm hd f delta r hr;
      refine' le_trans ( MeasureTheory.measure_mono h_folding_event_subset ) _;
      convert h_mca m ( folding_components D m f ) delta h_delta_nonneg h_delta_lt using 1;
      rw [ show ( powersGenerator m ) = ( PMF.uniformOfFintype F ).map ( fun r : F => fun i : Fin m => r ^ ( i : ℕ ) ) from rfl ] ; simp +decide;
      simp +decide [ Set.indicator, PMF.map_apply ];
      rw [ ← Finset.sum_subset ( Finset.subset_univ ( Finset.image ( fun x : F => fun i : Fin m => x ^ ( i : ℕ ) ) Finset.univ ) ) ];
      · rw [ Finset.sum_image' ];
        intro i hi; split_ifs <;> simp +decide [ *, Finset.sum_ite ] ;
        · rw [ tsum_eq_sum ];
          any_goals exact Finset.univ.filter fun j => ( fun i_1 : Fin m => j ^ ( i_1 : ℕ ) ) = fun i_1 : Fin m => i ^ ( i_1 : ℕ );
          · simp +decide [ Finset.sum_ite ];
            congr! 2;
            congr! 1;
            grind;
          · grind;
        · intro x hx; simp_all +decide [ funext_iff ] ;
      · intro x _ hx; split_ifs <;> simp_all +decide [ funext_iff ] ;
        exact fun i => by obtain ⟨ j, hj ⟩ := hx i; exact ⟨ j, Ne.symm hj ⟩ ;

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
      ∀ z : pow_domain S m, u_i ⟨z.val, pow_domain_subset hS z.2⟩ = f_i i ⟨z.val, pow_domain_subset hS z.2⟩) :
    ∃ u ∈ reedSolomon D d, ∀ x : S, u ⟨x.val, hS x.2⟩ = f x := by
      choose u hu hu' using h_close;
      -- Extend each $u_i$ by zero to the entire field $F$.
      set u_ext : Fin m → F → F := fun i x => if h : x ∈ pow_domain D m then u i ⟨x, h⟩ else 0;
      -- Show that the reconstruction of $u_ext$ is in the code of $D$.
      have hu_reconstruct : (D : Set F).restrict (reconstruct_func m u_ext) ∈ reedSolomon D d := by
        apply reconstruct_func_in_code;
        intro i;
        convert hu i;
        aesop;
      -- Show that the reconstruction of $u_ext$ agrees with $f$ on $S$.
      have hu_agree : ∀ x ∈ S, f x = reconstruct_func m u_ext x := by
        intro x hx
        simp [reconstruct_func, u_ext];
        split_ifs <;> simp_all +decide [ pow_domain ];
        · convert reconstruction_from_components D m hm f x ( hS hx ) using 1;
          exact Finset.sum_congr rfl fun i _ => by rw [ hu' i _ _ hx rfl, h_fi_def i _ _ ( hS hx ) rfl ] ;
        · exact False.elim ( ‹∀ x_1 ∈ D, ¬x_1 ^ m = x ^ m› x ( hS hx ) rfl );
      exact ⟨ _, hu_reconstruct, fun x => Eq.symm ( hu_agree _ x.2 ) ⟩

/-
Folding implies the BadEvent condition for Mutual Correlated Agreement (alternative version).
-/
lemma Folding_implies_BadEvent {F : Type*} [Field F] [DecidableEq F]
    (D : Finset F) (m : ℕ) (d : ℕ) (hm : m > 0) (hd : d ≥ m)
    (f : F → F) (delta : ℝ) (r : F)
    (h_event : FoldingBadEvent D m (reedSolomon D d) (reedSolomon (pow_domain D m) (d / m)) f delta r) :
    let L := pow_domain D m
    let C1 := reedSolomon L (d / m)
    let f_i := folding_components D m f
    let vec_r := fun i : Fin m => r ^ (i : ℕ)
    BadEvent C1 m f_i delta vec_r := by
      apply folding_event_implies_bad_event D m d hm hd f delta r h_event

/-- Cast folding components to the next domain type -/
def cast_folding_components {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (i : Fin P.num_foldings) (f_prev : FRI_domain P i → F) :
    Fin (P.m i) → (FRI_domain P (i.succ) → F) :=
  let components := folding_components (FRI_domain P i) (P.m i) (extend_by_zero (FRI_domain P i) f_prev)
  let h_eq := FRI_domain_succ_eq P i i.isLt
  fun j x => components j ⟨x.1, h_eq ▸ x.2⟩

/-
If the FRI bad event occurs for alpha, then the MCA bad event occurs for the vector of powers of alpha.
-/
lemma FRI_BadEvent_implies_MCA_BadEvent {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (i : Fin P.num_foldings) (f_prev : FRI_domain P i → F) (alpha : F) :
    FRI_BadEvent P f_0 bound i f_prev alpha →
    BadEvent (FRI_code P (i.succ)) (P.m i) (cast_folding_components P i f_prev) (FRI_distance_star P f_0 bound) (fun j => alpha ^ (j : ℕ)) := by
      intro h;
      -- Apply the equivalence between FRI_BadEvent and Folding_Bad_Event.
      have h_folding : Folding_Bad_Event (FRI_domain P i) (P.m i) (FRI_degree P i) f_prev alpha (FRI_distance_star P f_0 bound) := by
        exact (FRI_BadEvent_eq_Folding_Bad_Event P f_0 bound i f_prev alpha).mp h;
      have h_mca : BadEvent (reedSolomon (pow_domain (FRI_domain P i) (P.m i)) (FRI_degree P i / P.m i)) (P.m i) (folding_components (FRI_domain P i) (P.m i) (extend_by_zero (FRI_domain P i) f_prev)) (FRI_distance_star P f_0 bound) (fun j => alpha ^ (j : ℕ)) := by
        convert folding_bad_implies_bad_event _ _ _ _ _ _ _ _;
        · infer_instance;
        · exact P.h_m_pos i;
        · exact h_folding;
      convert h_mca using 1;
      · congr! 1;
        ext; simp +decide [ FRI_domain_succ_eq P i i.isLt ];
      · -- By definition of FRI_domain, we know that FRI_domain P (i.succ) = pow_domain (FRI_domain P i) (P.m i).
        have h_domain : FRI_domain P (i.succ) = pow_domain (FRI_domain P i) (P.m i) := by
          exact FRI_domain_succ_eq P i i.2;
        -- By definition of FRI_domain and FRI_degree, we can rewrite the left-hand side using h_domain and h_degree.
        simp [FRI_code, FRI_degree];
        rw [ ← h_domain ];
        rfl;
      · unfold cast_folding_components;
        unfold folding_components;
        simp +zetaDelta at *;
        congr! 1;
        congr! 1;
        congr! 1;
        congr! 1;
        ext; simp [FRI_domain_succ_eq]

/-
## Helper Lemmas

Various helper lemmas for probability calculations and domain properties.
-/

lemma powersGenerator_prob_eq {F : Type*} [Field F] [DecidableEq F] [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (m : ℕ) (S : Set (Fin m → F)) :
    (@powersGenerator F _ _ (by infer_instance) _ m).toMeasure S =
    (Finset.univ.filter (fun r : F => (fun i : Fin m => r ^ (i : ℕ)) ∈ S)).card / Fintype.card F := by
      -- The measure of S under the powersGenerator is the sum of the measures of the individual points in S.
      have h_measure : ((powersGenerator m).toMeasure S) = ∑ r ∈ Finset.filter (fun r => (fun i : Fin m => r ^ (i : ℕ)) ∈ S) (Finset.univ : Finset F), (1 / (Fintype.card F : ENNReal)) := by
        have h_measure : ((powersGenerator m).toMeasure S) = ∑ r ∈ Finset.univ, (if (fun i : Fin m => r ^ (i : ℕ)) ∈ S then (1 / (Fintype.card F : ENNReal)) else 0) := by
          rw [ PMF.toMeasure_apply ];
          · unfold powersGenerator;
            rw [ tsum_eq_sum ];
            any_goals exact Finset.image ( fun r : F => fun i : Fin m => r ^ ( i : ℕ ) ) Finset.univ;
            · rw [ Finset.sum_image' ];
              intro r hr; by_cases hr' : ( fun i : Fin m => r ^ ( i : ℕ ) ) ∈ S <;> simp +decide [ hr' ] ;
              · rw [ tsum_eq_sum ];
                congr! 1;
                · aesop;
                · aesop;
              · rw [ Finset.sum_eq_zero ] ; aesop;
            · simp +contextual [ PMF.map_apply ];
              exact fun b hb₁ hb₂ i hi => hb₁ i hi.symm;
          · exact DiscreteMeasurableSpace.forall_measurableSet S;
        rw [ h_measure, Finset.sum_filter ];
      simp_all +decide [ div_eq_mul_inv ]

/-
The distance star parameter is less than 1 minus the proximity bound (the slack term ensures strict inequality for MCA).
-/
lemma FRI_distance_star_lt_one_sub_bound {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) :
    FRI_distance_star P f_0 bound < 1 - bound := by
  unfold FRI_distance_star
  have h_eps : 1 / (P.D_0.card : ℝ) > 0 := by
    apply one_div_pos.mpr
    -- D_0 has card > 0 because D_0 is nonempty
    have : 0 < P.D_0.card := by
      exact Finset.card_pos.mpr (FRI_D0_nonempty P)
    exact Nat.cast_pos.mpr this
  linarith [min_le_right (relDistanceToSet f_0 (FRI_code P 0).carrier) (1 - bound - 1 / P.D_0.card)]

/-
Agreement on a set implies agreement of folding components if the set is a union of blocks.
-/
lemma agreement_implies_component_agreement {F : Type*} [Field F] [DecidableEq F]
  (D : Finset F) (m : ℕ) (f g : F → F) (S : Finset F) (_hS : S ⊆ D)
  (h_blocks : ∀ z ∈ pow_domain S m, Block D m z ⊆ S) :
  (∀ x ∈ S, f x = g x) →
  ∀ i : Fin m, ∀ z ∈ pow_domain S m,
    folding_component D m f i z = folding_component D m g i z := by
      unfold folding_component;
      intro h i z hz
      simp [Lagrange.interpolate];
      exact Finset.sum_congr rfl fun x hx => by rw [ h x ( h_blocks z hz hx ) ] ;

/-
## FRI Folding Error Functions and Probabilities
-/

section FRI_Error_Functions

open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
open ENNReal

def FRI_round_error_fold (P : FRIParameters F) (bound : ℝ) (errorstar : ℕ → ℝ → ℝ) (i : Fin P.num_foldings) (delta : ℝ) : ℝ :=
  let delta_star := FRI_delta_star bound delta
  errorstar (P.m i) delta_star

end FRI_Error_Functions

/-
Definitions of probability measures for FRI folding rounds.
-/
section FRI_Probabilities

open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
open ENNReal

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]

def FRI_fold_prob (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ) (i : Fin P.num_foldings) (f_prev : FRI_domain P i → F) : ENNReal :=
  (PMF.uniformOfFintype F).toMeasure { alpha | FRI_BadEvent P f_0 bound i f_prev alpha }

end FRI_Probabilities

/-
## Main Folding Soundness Theorem

This theorem establishes that the probability of the bad event in a folding round
is bounded by the MCA error function.
-/

section FRI_Folding_Soundness

open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
open ENNReal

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
    FRI_BadEvent_Prob P f_0 bound i f_prev ≤ FRI_error_fold P bound errorstar i (FRI_distance_star P f_0 bound) := by
      unfold FRI_BadEvent_Prob FRI_error_fold at *;
      have := @folding_preserves_agreement;
      convert this ( FRI_domain P i ) ( P.m i ) ( FRI_degree P i ) ?_ ?_ h_foldable bound errorstar ?_ ( extend_by_zero ( FRI_domain P i ) f_prev ) ( FRI_distance_star P f_0 bound ) h_delta_nonneg h_delta_lt using 1;
      · rw [ uniform_measure_eq_card_div ];
        rw [ ENNReal.le_ofReal_iff_toReal_le ] <;> norm_num;
        · congr! 2;
          · congr! 2;
            ext; simp [FRI_BadEvent_eq_FoldingBadEvent];
            congr! 2;
            ext; simp [FRI_code_cast];
            simp +decide [ FRI_degree_succ_eq, FRI_code ];
            unfold reedSolomon; aesop;
          · unfold FRI_delta_star FRI_distance_star; aesop;
        · simp +decide [ ENNReal.div_eq_top ];
        · convert h_error_nonneg using 1;
          unfold FRI_delta_star FRI_distance_star; aesop;
      · exact P.h_m_pos i;
      · exact h_deg;
      · convert h_mca ⟨ i, by linarith [ Fin.is_lt i ] ⟩ using 1;
        · simp +decide [ FRI_domain_succ_eq, pow_domain ];
        · simp +decide [ FRI_code, FRI_degree_succ_eq P i ( Fin.is_lt i ), pow_domain ];
          rw [ FRI_domain_succ_eq P i ( Fin.is_lt i ) ];
          rfl

end FRI_Folding_Soundness

end
