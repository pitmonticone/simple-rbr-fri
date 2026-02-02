/-
# SimpleRbrFri.Completeness - Completeness Properties

This file contains the formalization of FRI completeness properties.

Lean version: leanprover/lean4:v4.24.0
Mathlib version: f897ebcf72cd16f89ab4577d0c826cd14afaafc7

## Note on Completeness vs Soundness

The paper (combined.tex) focuses primarily on **soundness** analysis - proving that
the FRI verifier catches invalid proofs with high probability. The paper *assumes*
"perfect completeness" as a standard property (see Definition on line 411-428):

> For every (instance, instanceoracle, witness) ∈ R, the verifier accepts with probability 1.

However, the paper does not provide a formal proof of this property. This is common
in cryptographic papers, where completeness is often considered "obvious by construction"
and left as an implicit property of the honest prover algorithm.

**This file formalizes completeness rigorously**, which was not done in the paper.
The completeness statements and proofs here are largely **invented during formalization**
to make explicit the properties that cryptographers typically take for granted:

1. **Honest prover definition**: We define what it means for a prover to follow the protocol
2. **Fold preserves codewords**: Honest folding maps RS codes to RS codes
3. **Local checks pass**: Honest transcripts satisfy all verifier checks
4. **Perfect completeness**: Honest provers always convince the verifier

These formalizations are necessary for a complete verification of the FRI protocol,
even though they are not the focus of the original paper's contribution.

## Dependencies
- Imports: SimpleRbrFri.Agreement (which transitively imports 1 and 2)
- This is the top-level file in the hierarchy

## Content Overview

### Honest Prover Algorithm
- `FRI_honest_fold` - Honest folding operation
- `FRI_honest_transcript` - Complete honest prover transcript

### Completeness Lemmas
- `honest_fold_preserves_code` - Folding preserves RS code membership
- `honest_fold_satisfies_fold_check` - Honest folds satisfy verifier checks
- `honest_transcript_all_in_code` - All honest messages are codewords
- `honest_transcript_local_checks` - All local checks pass

### Main Completeness Theorem
- `FRI_Perfect_Completeness` - Main completeness theorem (Theorem 5.1)
  States that for f_0 ∈ C_0, the honest prover convinces the verifier with probability 1

-/

import SimpleRbrFri.Soundness

variable {F : Type*} [Field F] [DecidableEq F]

/-!
## Honest Prover Algorithm

The honest prover follows the FRI protocol specification exactly:
- Given f_i and challenge α_i, compute f_{i+1} by folding
- The folding operation evaluates the interpolated polynomial at α_i
-/

/--
Honest folding operation: Given a function f on D_i and a challenge α,
compute the folded function on D_{i+1} by evaluating the interpolated
polynomials at α.

Honest folding: applies Fold(f_{i-1}, m_i, α_i) to get f_i.

The honest prover computes the folded function at round i by applying the Fold
operation honestly to the previous function.

**Reference:** Construction 4.4 (page 9), honest prover algorithm.
-/
noncomputable def FRI_honest_fold (P : FRIParameters F) (i : Fin P.num_foldings)
    (f_prev : FRI_domain P i → F) (alpha : F) : FRI_domain P (i + 1) → F :=
  fun z => Fold (FRI_domain P i) (P.m i) (extend_by_zero (FRI_domain P i) f_prev) alpha z.val

/--
Generate all honest prover messages.

Given f₀ and challenges α₁, ..., α_k, the honest prover generates messages
f₁, ..., f_k by repeatedly applying honest folding.

**Reference:** Construction 4.4 (page 9), honest prover algorithm.
-/
noncomputable def FRI_honest_messages (P : FRIParameters F) (f_0 : P.D_0 → F)
    (alpha : Fin P.num_foldings → F) :
    (i : Fin (P.num_foldings + 1)) → FRI_domain P i → F
  | 0 => fun x => f_0 ⟨x.val, (FRI_domain_zero_eq_D0 P) ▸ x.property⟩
  | ⟨i + 1, hi⟩ =>
    if h : i < P.num_foldings then
      have : i < P.num_foldings + 1 := Nat.lt_trans h (Nat.lt_succ_self _)
      FRI_honest_fold P ⟨i, h⟩ (FRI_honest_messages P f_0 alpha ⟨i, this⟩) (alpha ⟨i, h⟩)
    else
      fun _ => 0

-- dummy value for impossible case (i + 1 ≤ num_foldings but i ≥ num_foldings)

/--
Complete honest prover transcript.

The full interaction between honest prover and verifier, including:
- Prover messages f₁, ..., f_k (generated via honest folding)
- Verifier challenges α₁, ..., α_k
- Query points s₁, ..., s_t

**Reference:** Construction 4.4 (page 9), complete honest execution.
-/
noncomputable def FRI_honest_transcript (P : FRIParameters F) (f_0 : P.D_0 → F)
    (challenges : FRIVerifierChallenges P) : FRITranscript P :=
  { f := fun i => FRI_honest_messages P f_0 challenges.alpha i.succ,
    alpha := challenges.alpha,
    s := challenges.s }

/-!
## Key Properties of Honest Folding

We now prove that honest folding preserves the key properties needed for completeness.
-/

/--
Lemma: Honest fold satisfies the fold check by definition.

This is essentially a definitional equality, but we state it explicitly
for clarity in later proofs.
-/
lemma honest_fold_eq_fold (P : FRIParameters F) (i : Fin P.num_foldings)
    (f : FRI_domain P i → F) (alpha : F) (z : F)
    (hz : z ∈ FRI_domain P (i + 1)) :
    Fold (FRI_domain P i) (P.m i) (extend_by_zero (FRI_domain P i) f) alpha z =
    FRI_honest_fold P i f alpha ⟨z, hz⟩ := rfl

/-!
### Polynomial Decomposition for Folding

To prove that folding preserves RS codes, we need several helper lemmas about
polynomial decomposition. The key idea is:

Given a polynomial p(X) of degree < d, we can write it uniquely as:
  p(X) = Σᵢ pᵢ(X^m) · X^i  for i ∈ {0, ..., m-1}

where each pᵢ has degree < d/m. Then:
  Fold(eval_p, m, α)(z) = (Σᵢ pᵢ(z) · αⁱ)

This shows the folded function is the evaluation of a degree < d/m polynomial.
-/

/--
Decompose a polynomial p into components pᵢ such that p(X) = Σᵢ pᵢ(X^m) · X^i.

The i-th component extracts coefficients at positions i, m+i, 2m+i, etc.
This is the polynomial decomposition used in Remark 4.3 to show that honest
folding preserves Reed-Solomon code membership.

**Reference:** Remark 4.3 (page 8), polynomial decomposition.
-/
noncomputable def poly_decompose (m : ℕ) (p : Polynomial F) (i : Fin m) : Polynomial F :=
  ∑ j ∈ Finset.range ((p.natDegree + 1) / m + 1),
    Polynomial.C (p.coeff (j * m + i)) * Polynomial.X ^ j

omit [DecidableEq F] in
/--
The degree of each component pᵢ is at most (deg p) / m.
-/
lemma poly_decompose_degree_le (m : ℕ) (hm : m > 0) (p : Polynomial F) (i : Fin m) :
    (poly_decompose m p i).natDegree ≤ p.natDegree / m := by
  rw [Polynomial.natDegree_le_iff_degree_le, Polynomial.degree_le_iff_coeff_zero]
  simp only [poly_decompose, Nat.cast_lt, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range,
    ite_eq_right_iff]
  intro k hk₁ hk₂
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
  nlinarith [Nat.div_add_mod p.natDegree m, Nat.mod_lt p.natDegree hm, Fin.is_lt i]

omit [DecidableEq F] in
/--
The reconstruction: p(X) = Σᵢ (poly_decompose m p i)(X^m) · X^i
-/
lemma poly_decompose_reconstruct (m : ℕ) (hm : m > 0) (p : Polynomial F) :
    p = ∑ i : Fin m, (poly_decompose m p i).comp (Polynomial.X ^ m) * Polynomial.X ^ (i : ℕ) := by
  ext x
  rw [Finset.sum_congr rfl fun i _ ↦ by erw [Polynomial.comp, Polynomial.eval₂_eq_sum_range]]
  simp only [← pow_mul, Finset.sum_mul .., Polynomial.finset_sum_coeff]
  rw [Finset.sum_eq_single ⟨x % m, Nat.mod_lt _ hm⟩]
  · simp only [mul_assoc, ← pow_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (x / m)]
    · rw [if_pos (by rw [Nat.div_add_mod])]
      by_cases hx : x / m < (p.natDegree + 1) / m + 1
      · simp_all only [poly_decompose, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_range, ↓reduceIte, Nat.div_add_mod']
      · simp_all only [poly_decompose, not_lt, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_range]
        have : p.natDegree < x := by
          nlinarith [Nat.div_mul_le_self x m, Nat.div_add_mod x m, Nat.mod_lt x hm,
            Nat.div_add_mod (p.natDegree + 1) m, Nat.mod_lt (p.natDegree + 1) hm]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt this, if_neg hx.not_gt]
    · exact fun b hb hb' ↦ if_neg fun h ↦ hb' <| by nlinarith [Nat.mod_add_div x m, Nat.mod_lt x hm]
    · intro hx
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt] <;> grind
  · intro b _ hb
    rw [Finset.sum_eq_zero]
    · intro _
      simp_all only [Finset.mem_univ, ne_eq, Finset.mem_range, mul_assoc, ← pow_add,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
          ite_eq_right_iff]
      intro hx
      contrapose! hb
      ext
      simp_all only [ne_eq, Nat.mul_add_mod_self_left, Fin.is_lt, Nat.mod_eq_of_lt]
  · exact fun h ↦ (h <| Finset.mem_univ _).elim

omit [DecidableEq F] in
/--
Evaluation of the reconstructed polynomial at any point y.
-/
lemma poly_decompose_eval (m : ℕ) (hm : m > 0) (p : Polynomial F) (y : F) :
    p.eval y = ∑ i : Fin m, (poly_decompose m p i).eval (y ^ m) * y ^ (i : ℕ) := by
  conv_lhs => rw [poly_decompose_reconstruct m hm p]
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_pow, Polynomial.eval_X]

/--
The folded polynomial: given components pᵢ and challenge α, form q(Y) = Σᵢ pᵢ(Y) · αⁱ.
The folded polynomial whose evaluation gives the folded function.

This captures the key property that Fold(eval_p, m, α) = eval_{p_folded} where
p_folded is a polynomial of degree < d/m.

**Reference:** Remark 4.3 (page 8), showing folding preserves RS codes.
-/
noncomputable def folded_poly (m : ℕ) (p : Polynomial F) (alpha : F) : Polynomial F :=
  ∑ i : Fin m, Polynomial.C (alpha ^ (i : ℕ)) * poly_decompose m p i

omit [DecidableEq F] in
/--
The degree of the folded polynomial is at most (deg p) / m.
-/
lemma folded_poly_degree_le (m : ℕ) (hm : m > 0) (p : Polynomial F) (alpha : F) :
    (folded_poly m p alpha).natDegree ≤ p.natDegree / m :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (Polynomial.natDegree_C_mul_le ..).trans (poly_decompose_degree_le m hm p i)

/--
Helper lemma: For an m-foldable domain D, every block (fiber of the power map) has size exactly m.
-/
lemma card_block_eq_m_of_foldable (D : Finset F) (m : ℕ) (hm : m > 0) (z : F)
    (hz : z ∈ pow_domain D m) (h_foldable : IsFoldable D m) :
    (Block D m z).card = m := by
  have h_card_eq := foldable_pow_domain_card D m h_foldable
  have h_sum_eq : ∑ z' ∈ pow_domain D m, (Block D m z').card = D.card := by
    rw [← Finset.card_biUnion]
    · congr with x; simp only [pow_domain, Block, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_filter, and_iff_right_iff_imp, exists_eq_right_right']
      exact fun hx ↦ ⟨x, hx, rfl⟩
    · intro x hx y hy hxy; grind [Finset.disjoint_left, Block]
  have h_card_le : ∀ z' ∈ pow_domain D m, (Block D m z').card ≤ m :=
    fun z' _ ↦ card_block_le_m D m z' hm
  contrapose! h_card_eq
  exact h_sum_eq ▸
    (Finset.sum_lt_sum h_card_le
      ⟨z, hz, (h_card_le z hz).lt_of_ne h_card_eq⟩).trans_le (by simp [mul_comm]) |>.ne

/--
Key lemma: For a polynomial p and any z, the Fold operation on the evaluation
of p equals the evaluation of the folded polynomial at z.

More precisely, if f = p evaluated on D, and z ∈ D^m, then:
  Fold(D, m, f, α)(z) = (folded_poly m p α).eval z

This is the core algebraic fact connecting polynomial folding to the Fold operation.
-/
lemma fold_eq_folded_poly_eval (D : Finset F) (m : ℕ) (hm : m > 0)
    (p : Polynomial F) (alpha : F) (z : F) (hz : z ∈ pow_domain D m)
    (h_foldable : IsFoldable D m) :
    Fold D m (fun x ↦ p.eval x) alpha z = (folded_poly m p alpha).eval z := by
  have h_interpolate : Lagrange.interpolate (Block D m z) id (fun x ↦ Polynomial.eval x p) =
      ∑ i : Fin m, Polynomial.C ((poly_decompose m p i).eval z) * Polynomial.X ^ (i : ℕ) := by
    apply Lagrange.interpolate_eq_of_degree_lt
    · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_le (a := ↑(m - 1)) ?_).trans_lt ?_
      · exact fun i _ ↦ (Polynomial.degree_C_mul_X_pow_le _ _).trans
          (WithBot.coe_le_coe.mpr (Nat.le_pred_of_lt i.2))
      · simp only [card_block_eq_m_of_foldable D m hm z hz h_foldable, hm, Nat.cast_lt,
          tsub_lt_self_iff, zero_lt_one, and_self]
    · intro x hx
      simp [Polynomial.eval_finset_sum, (Finset.mem_filter.mp hx).2, poly_decompose_eval m hm p x]
  simp only [Fold, folded_poly, h_interpolate, Polynomial.eval_finset_sum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_pow, mul_comm]

/--
If f is a Reed-Solomon codeword, then its honest fold is also a codeword.

This is the key property ensuring perfect completeness: if f_{i-1} ∈ RS[F, D_{i-1}, d_{i-1}],
then Fold(f_{i-1}, m_i, α_i) ∈ RS[F, D_i, d_i] for all α_i.

**Reference:** Remark 4.3 (page 8) - folding preserves RS code membership.
-/
lemma honest_fold_preserves_code (P : FRIParameters F) (i : Fin P.num_foldings)
    (f : FRI_domain P i → F) (h_f_in_code : f ∈ FRI_code P i)
    (alpha : F) :
    FRI_honest_fold P i f alpha ∈ FRI_code P (i + 1) := by
  -- Unfold definitions and extract polynomial
  unfold FRI_honest_fold
  simp only [FRI_code, reedSolomon, Submodule.mem_map] at h_f_in_code ⊢
  obtain ⟨p, hp_deg, hp_eval⟩ := h_f_in_code

  -- The folded polynomial will witness membership in the next code
  refine ⟨folded_poly (P.m i) p alpha, ?_, ?_⟩
  · -- Show degree bound: deg(folded_poly) < d_{i+1} = d_i / m_i
    rw [Polynomial.mem_degreeLT, FRI_degree_succ_eq P i i.isLt]
    have hp_deg' := Polynomial.mem_degreeLT.mp hp_deg
    by_cases hp_zero' : p = 0
    · -- When p = 0, folded_poly is also 0
      have h_folded_zero : folded_poly (P.m i) p alpha = 0 := by
        simp only [hp_zero', folded_poly, poly_decompose, Polynomial.coeff_zero,
                   Polynomial.natDegree_zero, Nat.zero_add, mul_zero, Polynomial.C_0, zero_mul,
                   Finset.sum_const_zero]
      simpa only [h_folded_zero, Polynomial.degree_zero] using WithBot.bot_lt_coe _
    · -- For non-zero p
      have hp_natdeg : p.natDegree < FRI_degree P i := by
        rwa [Polynomial.degree_eq_natDegree hp_zero', Nat.cast_lt] at hp_deg'
      calc (folded_poly (P.m i) p alpha).degree
          ≤ (folded_poly (P.m i) p alpha).natDegree := Polynomial.degree_le_natDegree
        _ ≤ p.natDegree / P.m i := by
          exact_mod_cast folded_poly_degree_le (P.m i) (P.h_m_pos i) p alpha
        _ ≤ (FRI_degree P i - 1) / P.m i := by
          exact_mod_cast Nat.div_le_div_right (Nat.le_sub_one_iff_lt
            (Nat.zero_lt_of_lt hp_natdeg) |>.mpr hp_natdeg)
        _ < FRI_degree P i / P.m i := by
          -- (d-1)/m < d/m follows from m ∣ d
          exact_mod_cast Nat.div_lt_div_of_lt_of_dvd (m_dvd_FRI_degree P i)
            (Nat.sub_one_lt ((Nat.zero_le _).trans_lt hp_natdeg).ne')

  · -- Show evaluation equality
    ext ⟨z, hz⟩
    simp only [evalOn]

    -- Key fact: Fold of p.eval equals the folded polynomial's evaluation
    have h_fold_eq : Fold (FRI_domain P i) (P.m i) (fun x ↦ p.eval x) alpha z =
        (folded_poly (P.m i) p alpha).eval z :=
      fold_eq_folded_poly_eval (FRI_domain P i) (P.m i) (P.h_m_pos i) p alpha z
        ((FRI_domain_succ_eq P i i.isLt).symm ▸ hz) (FRI_domain_foldable P i)

    -- extend_by_zero f agrees with p.eval on the domain
    have h_f_eq_p : ∀ x ∈ FRI_domain P i, extend_by_zero (FRI_domain P i) f x = p.eval x := by
      intro x hx
      simp only [extend_by_zero, hx, dite_true]
      simpa only [evalOn] using (congr_fun hp_eval ⟨x, hx⟩).symm

    -- Fold only depends on values in Block(z) ⊆ D_i, so Fold(extend_by_zero f) = Fold(p.eval)
    change (folded_poly (P.m i) p alpha).eval z =
      Fold (FRI_domain P i) (P.m i) (extend_by_zero (FRI_domain P i) f) alpha z
    rw [← h_fold_eq, Fold]
    congr 1
    apply Lagrange.interpolate_eq_of_values_eq_on
    intro x hx
    exact (h_f_eq_p x (Finset.mem_filter.mp hx).1).symm

/--
Lemma: Honest fold satisfies the local fold check.

This states that if we compute f_{i+1} honestly from f_i, then the
fold check Fold(f_i, m_i, α_i)(z) = f_{i+1}(z) is satisfied.

**Proof**: This is true essentially by definition - the honest fold
*is* the result of applying the Fold operation.
-/
lemma honest_fold_satisfies_fold_check (P : FRIParameters F) (i : Fin P.num_foldings)
    (f : FRI_domain P i → F) (alpha : F) (z : F)
    (hz : z ∈ FRI_domain P (i + 1)) :
    Fold (FRI_domain P i) (P.m i) (extend_by_zero (FRI_domain P i) f) alpha z =
    extend_by_zero (FRI_domain P (i + 1)) (FRI_honest_fold P i f alpha) z := by
  simp only [extend_by_zero, hz, ↓reduceDIte, honest_fold_eq_fold]

/-!
## Properties of Honest Transcripts

We now prove that honest transcripts satisfy all the verifier's checks.
-/

/--
Lemma: All messages in an honest transcript are codewords.

**Proof sketch**: By induction on i:
- Base case (i = 0): f_0 is a codeword by assumption
- Inductive case: f_{i+1} = honest_fold(f_i, α_i), and we proved
  that honest folding preserves codeword property

The inductive step uses `honest_fold_preserves_code`.
-/
lemma honest_transcript_all_in_code (P : FRIParameters F) (f_0 : P.D_0 → F)
    (h_f0_in_code : f_0 ∈ (FRI_code P 0).carrier)
    (challenges : FRIVerifierChallenges P) :
    ∀ i : Fin (P.num_foldings + 1),
    FRI_honest_messages P f_0 challenges.alpha i ∈ FRI_code P i := by
  intro i
  induction i using Fin.induction with
  | zero =>
    -- Base case: f_0 ∈ FRI_code P 0
    unfold FRI_honest_messages
    exact h_f0_in_code
  | succ i ih =>
    -- Inductive: honest_fold_preserves_code shows folding preserves membership
    have h_fold := honest_fold_preserves_code P ⟨i.val, i.isLt⟩
      (FRI_honest_messages P f_0 challenges.alpha i.castSucc) ih (challenges.alpha ⟨i.val, i.isLt⟩)
    convert h_fold using 1
    funext x
    simp only [FRI_honest_messages, Fin.succ, Fin.castSucc]
    split <;> first | rfl | grind

/--
Lemma: An honest transcript satisfies the local fold check at any query point.

**Proof sketch**: For any query point s_j and round i:
1. Let z = s_j^(i) be the query point at round i
2. By definition of honest transcript, f_{i+1}(z) = honest_fold(f_i, α_i)(z)
3. By `honest_fold_satisfies_fold_check`, this equals Fold(f_i, m_i, α_i)(z)
4. This is exactly what the local fold check requires

The proof is straightforward from our earlier lemmas.
-/
lemma honest_transcript_satisfies_local_check (P : FRIParameters F) (f_0 : P.D_0 → F)
    (challenges : FRIVerifierChallenges P)
    (T : FRITranscript P)
    (h_T : T = FRI_honest_transcript P f_0 challenges)
    (j : Fin P.q_rep) (i : Fin P.num_foldings) :
    FRI_local_check P f_0 T (T.s j) i := by
  subst h_T
  let z := folded_query P (challenges.s j).val (i : ℕ).succ
  have hz_in_domain : z ∈ FRI_domain P (↑i + 1) :=
    folded_query_in_domain P _ (challenges.s j).property _ (Nat.succ_le_of_lt i.isLt)
  unfold FRI_local_check FRI_honest_transcript
  -- Show LHS = RHS via intermediate form using honest_fold_satisfies_fold_check
  have h_lhs : Fold (FRI_domain P ↑i) (P.m i)
      (fun x ↦ FRI_get_val P f_0 (FRI_honest_transcript P f_0 challenges) i.castSucc x)
      ((FRI_honest_transcript P f_0 challenges).alpha i) z =
      Fold (FRI_domain P ↑i) (P.m i)
        (extend_by_zero (FRI_domain P ↑i) (FRI_honest_messages P f_0 challenges.alpha i.castSucc))
        (challenges.alpha i) z := by
    congr 2
    · ext x
      simp only [FRI_honest_transcript, FRI_get_val, extend_by_zero, Fin.coe_castSucc]
      split_ifs with h0 hx_D0 hx_dom hx_dom'
      · -- i = 0, x ∈ D_0, x ∈ FRI_domain P i: unfold FRI_honest_messages at 0
        obtain ⟨i_val, i_lt⟩ := i
        simp only at h0
        subst h0
        unfold FRI_honest_messages
        simp only [Fin.castSucc]
        rfl
      · -- i = 0, x ∈ D_0, x ∉ FRI_domain P i: contradiction via FRI_domain P 0 = D_0
        simp only [h0, FRI_domain_zero_eq_D0 P] at hx_dom
        exact absurd hx_D0 hx_dom
      · -- i = 0, x ∉ D_0, x ∈ FRI_domain P i: contradiction
        simp only [h0, FRI_domain_zero_eq_D0 P] at hx_dom'
        exact absurd hx_dom' hx_D0
      · rfl  -- i = 0, x ∉ D_0, x ∉ FRI_domain P i
      · -- i ≠ 0, x ∈ FRI_domain P i: prove indices equal
        have h_sub_add : ↑i - 1 + 1 = (↑i : ℕ) := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)
        congr 1
        · ext; simp only [Fin.val_succ, Fin.coe_castSucc]; omega
        · exact (Subtype.heq_iff_coe_eq (fun y ↦ by simp only [h_sub_add])).mpr rfl
      · rfl  -- i ≠ 0, x ∉ FRI_domain P i

  have h_rhs : FRI_get_val P f_0 (FRI_honest_transcript P f_0 challenges) i.succ z =
      extend_by_zero (FRI_domain P (↑i + 1))
        (FRI_honest_fold P i (FRI_honest_messages P f_0 challenges.alpha i.castSucc)
          (challenges.alpha i)) z := by
    simp only [FRI_honest_transcript, FRI_get_val, extend_by_zero, Fin.val_succ]
    split_ifs with h0 hx_D0 hx_dom <;> first | grind | skip
    -- Main case: z ∈ FRI_domain P (↑i + 1)
    unfold FRI_honest_messages
    simp only [Fin.succ, Nat.add_sub_cancel]
    split_ifs with hi
    · -- i.val < num_foldings: handle dependent type mismatches
      have h_idx_nat := Nat.add_sub_cancel (↑i) 1
      convert rfl using 5
      all_goals first | rfl | exact Fin.ext h_idx_nat | ext
      conv_rhs => unfold FRI_honest_messages
      have h_eq : i.castSucc = (⟨↑i, by omega⟩ : Fin (P.num_foldings + 1)) :=
        Fin.ext (by simp [Fin.coe_castSucc])
      cases h_eq
      rfl
    · exact absurd i.isLt hi
  have h_fold := honest_fold_satisfies_fold_check P i
    (FRI_honest_messages P f_0 challenges.alpha i.castSucc)
    (challenges.alpha i) z hz_in_domain

  calc Fold (FRI_domain P ↑i) (P.m i)
         (fun x ↦ FRI_get_val P f_0 (FRI_honest_transcript P f_0 challenges) i.castSucc x)
         ((FRI_honest_transcript P f_0 challenges).alpha i) z
      = Fold (FRI_domain P ↑i) (P.m i)
          (extend_by_zero (FRI_domain P ↑i) (FRI_honest_messages P f_0 challenges.alpha i.castSucc))
          (challenges.alpha i) z := h_lhs
    _ = extend_by_zero (FRI_domain P (↑i + 1))
          (FRI_honest_fold P i (FRI_honest_messages P f_0 challenges.alpha i.castSucc)
            (challenges.alpha i)) z := h_fold
    _ = FRI_get_val P f_0 (FRI_honest_transcript P f_0 challenges) i.succ z := h_rhs.symm

/--
Lemma: All local fold checks pass for an honest transcript.

This is just a wrapper that applies `honest_transcript_satisfies_local_check`
to all query points and all rounds.
-/
lemma honest_transcript_local_checks (P : FRIParameters F) (f_0 : P.D_0 → F)
    (challenges : FRIVerifierChallenges P)
    (T : FRITranscript P)
    (h_T : T = FRI_honest_transcript P f_0 challenges) :
    ∀ (j : Fin P.q_rep) (i : Fin P.num_foldings), FRI_local_check P f_0 T (T.s j) i :=
  fun j i ↦ honest_transcript_satisfies_local_check P f_0 challenges T h_T j i

/-!
## Main Completeness Theorem

We now state and prove the main completeness result: an honest prover
always convinces the verifier to accept.
-/

/-- **FRI Perfect Completeness Theorem.**

For every initial codeword f₀ ∈ C₀, the honest prover is accepted by the verifier
with probability 1, regardless of the verifier's random challenges.

**Statement**: For all f₀ ∈ RS[F, D₀, d₀] and for all possible challenge
values α₁, ..., α_k and query points s₁, ..., s_t, if the prover computes
its messages honestly by folding, then:
1. The final function check passes: f_k ∈ C_k
2. All local fold checks pass

Therefore, FRI_verifier_accepts returns true.

This shows that FRI has perfect completeness: honest provers for valid statements
always succeed.

**Reference:** Perfect completeness property (Definition 3.4, page 6) applied to FRI.
The honest prover strategy is described in Construction 4.4 (page 9).
-/
theorem FRI_Perfect_Completeness
    (P : FRIParameters F)
    (f_0 : P.D_0 → F)
    (h_f0_in_code : f_0 ∈ (FRI_code P 0).carrier) :
    ∀ (challenges : FRIVerifierChallenges P),
      let T := FRI_honest_transcript P f_0 challenges
      FRI_verifier_accepts P f_0 T := by
  refine fun c ↦ ⟨?_, honest_transcript_local_checks P f_0 c _ rfl⟩
  simp only [FRI_final_oracle]
  split_ifs with h <;>
    simp_all only [Submodule.carrier_eq_coe, SetLike.mem_coe, FRI_honest_transcript, Fin.succ_mk]
  · cases P; simp only at h ⊢; subst h; exact h_f0_in_code
  · convert honest_transcript_all_in_code P f_0 h_f0_in_code c ⟨P.num_foldings, _⟩
    all_goals omega

/-!
## Corollaries and Additional Properties

We state some immediate consequences of perfect completeness.
-/

/--
Corollary: For codewords, the honest prover produces accepting transcripts
regardless of the specific query points chosen.

This shows that completeness holds uniformly over all possible verifier
randomness, not just in expectation.
-/
lemma honest_transcript_accepts_all_queries
    (P : FRIParameters F)
    (f_0 : P.D_0 → F)
    (h_f0_in_code : f_0 ∈ (FRI_code P 0).carrier)
    (alpha : Fin P.num_foldings → F)
    (s : Fin P.q_rep → P.D_0) :
    let challenges := {alpha := alpha, s := s}
    let T := FRI_honest_transcript P f_0 challenges
    FRI_verifier_accepts P f_0 T :=
  FRI_Perfect_Completeness P f_0 h_f0_in_code _

/--
Corollary: The honest prover never triggers a bad event.

This connects completeness to the soundness analysis: the bad events
defined for soundness (like FRI_BadEvent) never occur when the
prover is honest and starts with a valid codeword.

**Proof sketch**: Bad events characterize when a non-codeword is close
to a codeword after folding. But honest folding preserves codewords,
so bad events cannot occur.
-/
lemma honest_transcript_no_bad_events
    (P : FRIParameters F)
    (f_0 : P.D_0 → F)
    (bound : ℝ)
    (h_f0_in_code : f_0 ∈ (FRI_code P 0).carrier)
    (challenges : FRIVerifierChallenges P)
    (T : FRITranscript P)
    (h_T : T = FRI_honest_transcript P f_0 challenges)
    (i : Fin P.num_foldings) :
    ¬ FRI_BadEvent P f_0 bound i (FRI_oracle_at_round P f_0 T i i.isLt) (T.alpha i) := by
  subst h_T
  intro ⟨S, _, ⟨_, _, _⟩, hu₃⟩
  refine hu₃ (FRI_oracle_at_round P f_0 (FRI_honest_transcript P f_0 challenges) i i.isLt) ?_ ?_
  · rcases i with ⟨_ | i, hi⟩ <;> simp_all +decide only [FRI_oracle_at_round, FRI_domain,
        Submodule.carrier_eq_coe, SetLike.mem_coe, Nat.reduceAdd, ↓reduceDIte, Subtype.coe_eta,
        Nat.add_eq_zero, and_false, Nat.add_one_sub_one]
    exact honest_transcript_all_in_code P f_0 h_f0_in_code challenges ⟨i + 1, by grind⟩
  · exact fun _ _ ↦ rfl

/-!
## Remark: Completeness and Soundness are Complementary

- **Completeness** (this file): Valid proofs are always accepted
- **Soundness** (SimpleRbrFri.State/Agreement): Invalid proofs are rejected with high probability

Together, these establish that FRI is a secure proof system:
- True statements can be proven (completeness)
- False statements cannot be proven (soundness)

The soundness proof in SimpleRbrFri.Agreement shows that for f_0 far from
any codeword, the probability of acceptance is at most ε(δ), where δ is
the distance to the code and ε is a small error function.

The completeness proof here shows that for f_0 that *is* a codeword (δ = 0),
the probability of acceptance is exactly 1.

These properties together mean FRI correctly distinguishes between valid
and invalid inputs, which is the fundamental requirement for a proof system.
-/
