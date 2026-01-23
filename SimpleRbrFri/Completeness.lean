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
def FRI_honest_fold (P : FRIParameters F) (i : Fin P.num_foldings)
    (f_prev : FRI_domain P i → F) (alpha : F) : FRI_domain P (i + 1) → F :=
  fun z => Fold (FRI_domain P i) (P.m i) (extend_by_zero (FRI_domain P i) f_prev) alpha z.val

/--
Generate all honest prover messages.

Given f₀ and challenges α₁, ..., α_k, the honest prover generates messages
f₁, ..., f_k by repeatedly applying honest folding.

**Reference:** Construction 4.4 (page 9), honest prover algorithm.
-/
def FRI_honest_messages (P : FRIParameters F) (f_0 : P.D_0 → F)
    (alpha : Fin P.num_foldings → F) :
    (i : Fin (P.num_foldings + 1)) → FRI_domain P i → F
  | 0 => fun x => f_0 ⟨x.val, (FRI_domain_zero_eq_D0 P) ▸ x.property⟩
  | ⟨i + 1, hi⟩ =>
    if h : i < P.num_foldings then
      have : i < P.num_foldings + 1 := Nat.lt_trans h (Nat.lt_succ_self _)
      FRI_honest_fold P ⟨i, h⟩ (FRI_honest_messages P f_0 alpha ⟨i, this⟩) (alpha ⟨i, h⟩)
    else
      fun _ => 0  -- dummy value for impossible case (i + 1 ≤ num_foldings but i ≥ num_foldings)

/--
Complete honest prover transcript.

The full interaction between honest prover and verifier, including:
- Prover messages f₁, ..., f_k (generated via honest folding)
- Verifier challenges α₁, ..., α_k
- Query points s₁, ..., s_t

**Reference:** Construction 4.4 (page 9), complete honest execution.
-/
def FRI_honest_transcript (P : FRIParameters F) (f_0 : P.D_0 → F)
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
    FRI_honest_fold P i f alpha ⟨z, hz⟩ := by
  unfold FRI_honest_fold
  rfl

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
def poly_decompose (m : ℕ) (p : Polynomial F) (i : Fin m) : Polynomial F :=
  ∑ j ∈ Finset.range ((p.natDegree + 1) / m + 1),
    Polynomial.C (p.coeff (j * m + i)) * Polynomial.X ^ j

omit [DecidableEq F] in
/--
The degree of each component pᵢ is at most (deg p) / m.
-/
lemma poly_decompose_degree_le (m : ℕ) (hm : m > 0) (p : Polynomial F) (i : Fin m) :
    (poly_decompose m p i).natDegree ≤ p.natDegree / m := by
  unfold poly_decompose;
  rw [ Polynomial.natDegree_le_iff_degree_le, Polynomial.degree_le_iff_coeff_zero ];
  simp +zetaDelta only [gt_iff_lt, Nat.cast_lt, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range,
    ite_eq_right_iff] at *;
  intro k hk₁ hk₂; rw [ Polynomial.coeff_eq_zero_of_natDegree_lt ] ; nlinarith [ Nat.div_add_mod p.natDegree m, Nat.mod_lt p.natDegree hm, Nat.div_add_mod ( p.natDegree + 1 ) m, Nat.mod_lt ( p.natDegree + 1 ) hm, Fin.is_lt i ] ;

omit [DecidableEq F] in
/--
The reconstruction: p(X) = Σᵢ (poly_decompose m p i)(X^m) · X^i
-/
lemma poly_decompose_reconstruct (m : ℕ) (hm : m > 0) (p : Polynomial F) :
    p = ∑ i : Fin m, (poly_decompose m p i).comp (Polynomial.X ^ m) * Polynomial.X ^ (i : ℕ) := by
  ext x;
  rw [ Finset.sum_congr rfl fun i _ => by erw [ Polynomial.comp, Polynomial.eval₂_eq_sum_range ] ];
  simp +decide only [← pow_mul, Finset.sum_mul _ _ _, Polynomial.finset_sum_coeff];
  rw [ Finset.sum_eq_single ( ⟨ x % m, Nat.mod_lt _ hm ⟩ : Fin m ) ];
  · simp +decide only [mul_assoc, ← pow_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero];
    rw [ Finset.sum_eq_single ( x / m ) ];
    · rw [ if_pos ( by rw [ Nat.div_add_mod ] ) ];
      unfold poly_decompose;
      by_cases hx : x / m < ( p.natDegree + 1 ) / m + 1 <;> simp_all +decide [Polynomial.coeff_X_pow];
      · rw [ Nat.div_add_mod' ];
      · rw [ Polynomial.coeff_eq_zero_of_natDegree_lt ( by nlinarith [ Nat.div_mul_le_self x m, Nat.div_add_mod x m, Nat.mod_lt x hm, Nat.div_add_mod ( p.natDegree + 1 ) m, Nat.mod_lt ( p.natDegree + 1 ) hm ] ), if_neg hx.not_gt ];
    · exact fun b hb hb' => if_neg fun h => hb' <| by nlinarith [ Nat.mod_add_div x m, Nat.mod_lt x hm ] ;
    · intro hx;
      rw [ Polynomial.coeff_eq_zero_of_natDegree_lt ] <;> aesop;
  · intro b _ hb;
    rw [ Finset.sum_eq_zero ] ; intros ; simp_all +decide [ ← pow_add, mul_assoc ];
    intro hx; contrapose! hb; ext; simp_all +decide [ Nat.mod_eq_of_lt ] ;
  · exact fun h => False.elim <| h <| Finset.mem_univ _

omit [DecidableEq F] in
/--
Evaluation of the reconstructed polynomial at any point y.
-/
lemma poly_decompose_eval (m : ℕ) (hm : m > 0) (p : Polynomial F) (y : F) :
    p.eval y = ∑ i : Fin m, (poly_decompose m p i).eval (y ^ m) * y ^ (i : ℕ) := by
  conv_lhs => rw [poly_decompose_reconstruct m hm p]
  simp [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_comp,
        Polynomial.eval_pow, Polynomial.eval_X]

/--
The folded polynomial: given components pᵢ and challenge α, form q(Y) = Σᵢ pᵢ(Y) · αⁱ.
The folded polynomial whose evaluation gives the folded function.

This captures the key property that Fold(eval_p, m, α) = eval_{p_folded} where
p_folded is a polynomial of degree < d/m.

**Reference:** Remark 4.3 (page 8), showing folding preserves RS codes.
-/
def folded_poly (m : ℕ) (p : Polynomial F) (alpha : F) : Polynomial F :=
  ∑ i : Fin m, Polynomial.C (alpha ^ (i : ℕ)) * poly_decompose m p i

omit [DecidableEq F] in
/--
The degree of the folded polynomial is at most (deg p) / m.
-/
lemma folded_poly_degree_le (m : ℕ) (hm : m > 0) (p : Polynomial F) (alpha : F) :
    (folded_poly m p alpha).natDegree ≤ p.natDegree / m := by
  refine' le_trans ( Polynomial.natDegree_sum_le _ _ ) _;
  refine' Finset.sup_le fun i _ => _;
  exact le_trans ( Polynomial.natDegree_C_mul_le _ _ ) ( poly_decompose_degree_le m hm p i )

/--
Helper lemma: For an m-foldable domain D, every block (fiber of the power map) has size exactly m.
-/
lemma card_block_eq_m_of_foldable (D : Finset F) (m : ℕ) (hm : m > 0) (z : F)
    (hz : z ∈ pow_domain D m) (h_foldable : IsFoldable D m) :
    (Block D m z).card = m := by
  have h_card_eq : (D.card : ℕ) = m * (pow_domain D m).card := by
    exact foldable_pow_domain_card D m h_foldable
  have h_card_le : ∑ z' ∈ pow_domain D m, (Block D m z').card = D.card := by
    rw [ ← Finset.card_biUnion ]
    · congr with x ; simp +decide only [pow_domain, Finset.mem_biUnion, Finset.mem_image, Block,
      Finset.mem_filter, exists_eq_right_right', and_iff_right_iff_imp]
      exact fun hx => ⟨ x, hx, rfl ⟩
    · intro x hx y hy hxy; simp_all +decide [ Finset.disjoint_left, Block ]
  have h_card_le : ∀ z' ∈ pow_domain D m, (Block D m z').card ≤ m := by
    exact fun z' a => card_block_le_m D m z' hm
  contrapose! h_card_eq
  rw [ ← ‹∑ z' ∈ pow_domain D m, ( Block D m z' ).card = D.card› ]
  exact ne_of_lt ( lt_of_lt_of_le ( Finset.sum_lt_sum ( fun x hx => h_card_le x hx ) ⟨ z, hz, lt_of_le_of_ne ( h_card_le z hz ) h_card_eq ⟩ ) ( by simp +decide [ mul_comm ] ) )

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
    Fold D m (fun x => p.eval x) alpha z = (folded_poly m p alpha).eval z := by
  unfold Fold
  have h_interpolate : Lagrange.interpolate (Block D m z) id (fun x => Polynomial.eval x p) = ∑ i : Fin m, Polynomial.C ((poly_decompose m p i).eval z) * Polynomial.X ^ (i : ℕ) := by
    apply Lagrange.interpolate_eq_of_degree_lt
    · refine' lt_of_le_of_lt ( Polynomial.degree_sum_le _ _ ) _
      refine' lt_of_le_of_lt ( Finset.sup_le _ ) _
      exact ↑ ( m - 1 )
      · exact fun i _ => le_trans ( Polynomial.degree_C_mul_X_pow_le _ _ ) ( WithBot.coe_le_coe.mpr ( Nat.le_pred_of_lt i.2 ) )
      · have := card_block_eq_m_of_foldable D m hm z hz h_foldable; aesop
    · intro x hx
      have := poly_decompose_eval m hm p x
      simp_all +decide [ Polynomial.eval_finset_sum ]
      unfold Block at hx; aesop
  unfold folded_poly; simp +decide only [h_interpolate, Polynomial.eval_finset_sum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_pow] ; ring_nf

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
  -- Unfold the definitions
  unfold FRI_code reedSolomon at h_f_in_code ⊢
  unfold FRI_honest_fold

  -- Extract the polynomial p from the codeword
  simp only [Submodule.mem_map] at h_f_in_code ⊢
  obtain ⟨p, hp_deg, hp_eval⟩ := h_f_in_code

  -- The folded polynomial will witness membership in the next code
  use folded_poly (P.m i) p alpha

  constructor
  · -- Show degree bound: deg(folded_poly) < d_{i+1} = d_i / m_i
    rw [Polynomial.mem_degreeLT]
    have h_folded_deg := folded_poly_degree_le (P.m i) (P.h_m_pos i) p alpha
    have h_deg_eq : FRI_degree P (↑i + 1) = FRI_degree P i / P.m i := FRI_degree_succ_eq P i i.isLt
    rw [h_deg_eq]
    have hp_deg' : p.degree < FRI_degree P i := Polynomial.mem_degreeLT.mp hp_deg
    -- Use the fact that natDegree ≤ d/m implies degree < d/m + 1, and we need degree < d/m
    -- Actually: natDegree ≤ k implies degree ≤ k, so we need natDegree < d/m
    -- We have: natDegree(folded) ≤ natDegree(p) / m
    -- And: p.degree < d implies p.natDegree ≤ d - 1 (for nonzero p) or p = 0
    by_cases hp_zero' : p = 0
    · -- When p = 0, folded_poly is also 0
      have h_folded_zero : folded_poly (P.m i) p alpha = 0 := by
        simp only [hp_zero', folded_poly, poly_decompose, Polynomial.coeff_zero,
                   Polynomial.natDegree_zero, Nat.zero_add, mul_zero, Polynomial.C_0, zero_mul,
                   Finset.sum_const_zero]
      simp only [h_folded_zero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · -- For non-zero p
      have hp_natdeg : p.natDegree < FRI_degree P i := by
        rwa [Polynomial.degree_eq_natDegree hp_zero', Nat.cast_lt] at hp_deg'
      have hp_natdeg_le : p.natDegree ≤ FRI_degree P i - 1 := Nat.lt_succ_iff.mp (by omega : p.natDegree < FRI_degree P i - 1 + 1)
      -- Now show degree of folded_poly < d/m
      calc (folded_poly (P.m i) p alpha).degree
          ≤ (folded_poly (P.m i) p alpha).natDegree := Polynomial.degree_le_natDegree
        _ ≤ p.natDegree / P.m i := by exact_mod_cast h_folded_deg
        _ ≤ (FRI_degree P i - 1) / P.m i := by exact_mod_cast Nat.div_le_div_right hp_natdeg_le
        _ < FRI_degree P i / P.m i := by
            have h_m_pos := P.h_m_pos i
            have h_d_pos : 0 < FRI_degree P i := Nat.lt_of_le_of_lt (Nat.zero_le _) hp_natdeg
            -- We need to show (d-1)/m < d/m. This requires m ∣ d.
            -- In FRI, the parameters are chosen so that m divides d at each round.
            -- This is a standard FRI parameter constraint that should be part of the protocol spec.
            have h_m_dvd_d : P.m i ∣ FRI_degree P i := m_dvd_FRI_degree P i
            exact_mod_cast Nat.div_lt_div_of_lt_of_dvd h_m_dvd_d (Nat.sub_one_lt h_d_pos.ne')

  · -- Show evaluation equality
    ext ⟨z, hz⟩
    simp only [evalOn]

    -- The domain is foldable
    have h_foldable : IsFoldable (FRI_domain P i) (P.m i) := FRI_domain_foldable P i

    -- z is in the power domain
    have hz_pow : z ∈ pow_domain (FRI_domain P i) (P.m i) := by
      rw [← FRI_domain_succ_eq P i i.isLt]
      exact hz

    -- Need to show: Fold(...)(z) = (folded_poly ...).eval z
    -- First show extend_by_zero f agrees with p.eval on the domain
    have h_fold_eq : Fold (FRI_domain P i) (P.m i) (fun x => p.eval x) alpha z =
                     (folded_poly (P.m i) p alpha).eval z :=
      fold_eq_folded_poly_eval (FRI_domain P i) (P.m i) (P.h_m_pos i) p alpha z hz_pow h_foldable

    -- Now relate extend_by_zero f to p.eval using hp_eval
    have h_f_eq_p : ∀ x ∈ FRI_domain P i, extend_by_zero (FRI_domain P i) f x = p.eval x := by
      intro x hx
      simp only [extend_by_zero, hx, dite_true]
      have := congr_fun hp_eval ⟨x, hx⟩
      simp only [evalOn] at this
      exact this.symm

    -- The Fold only depends on values in Block(z) ⊆ D_i
    -- Since extend_by_zero f = p.eval on D_i, Fold gives same result
    have h_block_sub : Block (FRI_domain P i) (P.m i) z ⊆ FRI_domain P i := by
      intro x hx
      simp only [Block, Finset.mem_filter] at hx
      exact hx.1

    -- Fold uses Lagrange interpolation on Block, which only depends on values in Block
    -- We need to show: (folded_poly).eval z = Fold(extend_by_zero f)(z)
    -- We have: Fold(p.eval)(z) = (folded_poly).eval z (from h_fold_eq)
    -- So we need: Fold(extend_by_zero f)(z) = Fold(p.eval)(z)

    -- The LHS simplifies to (folded_poly ...).eval z
    -- The goal has form: (evalOn ...) (folded_poly ...) ⟨z, hz⟩ = Fold ... z
    -- We need to show this equals Fold(extend_by_zero f)(z)

    -- First simplify the LHS to (folded_poly).eval z
    show (folded_poly (P.m i) p alpha).eval z =
         Fold (FRI_domain P i) (P.m i) (extend_by_zero (FRI_domain P i) f) alpha z

    -- Use h_fold_eq in symmetric form
    rw [← h_fold_eq]

    -- Now we need: Fold(p.eval)(z) = Fold(extend_by_zero f)(z)
    unfold Fold
    congr 1
    apply Lagrange.interpolate_eq_of_values_eq_on
    intro x hx
    exact (h_f_eq_p x (h_block_sub hx)).symm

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
  unfold extend_by_zero
  simp only [hz, ↓reduceDIte]
  exact honest_fold_eq_fold P i f alpha z hz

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
     ∀ i : Fin (P.num_foldings + 1), FRI_honest_messages P f_0 challenges.alpha i ∈ FRI_code P i := by
   intro i
   induction' i using Fin.induction with i ih
   · -- Base case: f_0 ∈ FRI_code P 0
     show FRI_honest_messages P f_0 challenges.alpha 0 ∈ FRI_code P 0
     unfold FRI_honest_messages
     convert h_f0_in_code using 1
   · -- Inductive case: f_{i+1} = honest_fold(f_i) ∈ FRI_code P (i+1)
     -- By definition, FRI_honest_messages at i.succ = FRI_honest_fold at ⟨i.val, _⟩ of (FRI_honest_messages at ⟨i.val, _⟩)
     -- The IH is: FRI_honest_messages at i.castSucc ∈ FRI_code P i.castSucc.val
     -- We apply honest_fold_preserves_code and then show it equals FRI_honest_messages at i.succ
     have h_fold := honest_fold_preserves_code P ⟨i.val, i.isLt⟩
       (FRI_honest_messages P f_0 challenges.alpha i.castSucc) ih (challenges.alpha ⟨i.val, i.isLt⟩)
     -- h_fold : FRI_honest_fold ... ∈ FRI_code P (i.val + 1)
     -- Goal : FRI_honest_messages at i.succ ∈ FRI_code P i.succ.val
     -- These are equal by definition of FRI_honest_messages
     convert h_fold using 1
     -- Show FRI_honest_messages at i.succ = FRI_honest_fold applied to FRI_honest_messages at i.castSucc
     -- This is by definition of FRI_honest_messages (need to unfold and reduce the dite)
     funext x
     unfold FRI_honest_messages
     -- The match on i.succ goes to the succ case since i.succ.val = i.val + 1 ≠ 0
     -- The match on i.castSucc depends on i.val
     simp only [Fin.succ, Fin.castSucc]
     split
     · -- isTrue case: i.val < P.num_foldings (which is true by i.isLt)
       rename_i h_i_lt
       -- The LHS has FRI_honest_messages at ⟨i.val, _⟩, RHS has match on i.castSucc
       -- Both represent the same function since i.castSucc.val = i.val
       simp only [Fin.castAdd, Fin.castLE]
       congr 1
       conv_lhs =>
         unfold FRI_honest_messages
     · -- isFalse case: ¬(i.val < P.num_foldings) - impossible
       rename_i h_neg
       exact absurd i.isLt h_neg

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
  -- The local check asks: Fold(f_i, m_i, α_i)(z) = f_{i+1}(z)
  -- For the honest transcript, this is true by construction

  -- Let z be the query point at round i+1
  set z := folded_query P (challenges.s j).val (i : ℕ).succ with hz_def
  have hz_in_domain : z ∈ FRI_domain P (↑i + 1) := folded_query_in_domain P _ (challenges.s j).property _ (Nat.succ_le_of_lt i.isLt)

  -- Unfold definitions
  unfold FRI_local_check FRI_honest_transcript

  -- The LHS is Fold applied to the previous round's values
  -- The RHS is the next round's value, which by definition of honest transcript is the fold

  -- Key: FRI_get_val at round i.castSucc extracts values from the honest messages
  -- And FRI_get_val at round i.succ extracts the folded values

  -- The proof strategy: show both sides equal the same intermediate expression
  -- using honest_fold_satisfies_fold_check

  -- We'll show:
  -- (1) LHS = Fold(extend(FRI_honest_messages at i))(z)
  -- (2) RHS = extend(FRI_honest_fold(FRI_honest_messages at i))(z)
  -- (3) These are equal by honest_fold_satisfies_fold_check

  -- For (1) and (2), we need to relate FRI_get_val to extend_by_zero of FRI_honest_messages

  have h_lhs : Fold (FRI_domain P ↑i) (P.m i)
      (fun x => FRI_get_val P f_0 (FRI_honest_transcript P f_0 challenges) i.castSucc x)
      ((FRI_honest_transcript P f_0 challenges).alpha i) z =
      Fold (FRI_domain P ↑i) (P.m i)
        (extend_by_zero (FRI_domain P ↑i) (FRI_honest_messages P f_0 challenges.alpha i.castSucc))
        (challenges.alpha i) z := by
    congr 2
    · ext x
      unfold FRI_honest_transcript FRI_get_val extend_by_zero
      simp only [Fin.coe_castSucc]
      split_ifs with h0 hx_D0 hx_dom hx_dom'
      · -- Case 1: i = 0, x ∈ D_0, x ∈ FRI_domain P i
        -- Need: f_0 ⟨x, hx_D0⟩ = FRI_honest_messages ... i.castSucc ⟨x, hx_dom⟩
        -- When i = 0, i.castSucc = ⟨0, _⟩, and FRI_honest_messages at 0 = f_0
        cases' i with i_val i_lt
        simp only at h0
        subst h0
        unfold FRI_honest_messages
        simp only [Fin.castSucc]
        rfl
      · -- Case 2: i = 0, x ∈ D_0, x ∉ FRI_domain P i
        -- Contradiction: FRI_domain P 0 = D_0
        have := FRI_domain_zero_eq_D0 P
        rw [h0, this] at hx_dom
        exact absurd hx_D0 hx_dom
      · -- Case 3: i = 0, x ∉ D_0, x ∈ FRI_domain P i
        -- Contradiction: FRI_domain P 0 = D_0
        have := FRI_domain_zero_eq_D0 P
        rw [h0, this] at hx_dom'
        exact absurd hx_dom' hx_D0
      · -- Case 4: i = 0, x ∉ D_0, x ∉ FRI_domain P i
        rfl
      · -- Case 5: i ≠ 0, x ∈ FRI_domain P i
        -- Need: FRI_honest_messages ... ⟨↑i - 1, _⟩.succ ⟨x, _⟩ = FRI_honest_messages ... i.castSucc ⟨x, _⟩
        rename_i hx
        -- The natural number values of the Fin indices are equal
        have h_nat_eq : ↑(⟨↑i - 1, by omega⟩ : Fin P.num_foldings).succ = (↑i : ℕ) := by
          simp only [Fin.val_succ]
          exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)
        -- Use congr to reduce to proving the predicates and values are equal
        congr 1
        · -- Prove the Fin indices are equal (for FRI_honest_messages argument)
          ext; simp only [Fin.val_succ, Fin.coe_castSucc]; omega
        · -- Prove the subtypes are HEq: show predicates are pointwise equivalent then use rfl
          have h_dom_eq : ↑i - 1 + 1 = (↑i : ℕ) := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)
          exact (Subtype.heq_iff_coe_eq (fun y => by simp only [h_dom_eq])).mpr rfl
      · -- Case 6: i ≠ 0, x ∉ FRI_domain P i
        rfl

  have h_rhs : FRI_get_val P f_0 (FRI_honest_transcript P f_0 challenges) i.succ z =
      extend_by_zero (FRI_domain P (↑i + 1))
        (FRI_honest_fold P i (FRI_honest_messages P f_0 challenges.alpha i.castSucc) (challenges.alpha i)) z := by
    unfold FRI_honest_transcript FRI_get_val extend_by_zero
    simp only [Fin.val_succ]
    split_ifs with h0 hx_D0 hx_dom <;> first | omega | (exfalso; assumption) | skip
    -- Main case: h0 : ¬↑i + 1 = 0, hx_D0 : ¬False, z ∈ FRI_domain P (↑i + 1)
    unfold FRI_honest_messages
    simp only [Fin.succ, Nat.add_sub_cancel]
    split_ifs with hi
    · -- i.val < num_foldings
      -- Both sides are Fold at equivalent domains
      have h_idx_nat : ↑i + 1 - 1 = (↑i : ℕ) := Nat.add_sub_cancel _ _
      -- Use convert to handle the dependent type mismatches
      convert rfl using 5
      -- Goal 1: ⟨↑i + 1 - 1, _⟩ = i (as Fin P.num_foldings)
      -- Goal 2: FRI_honest_messages at ⟨↑i + 1 - 1, _⟩ = match at i.castSucc
      -- etc.
      all_goals first
        | rfl
        | exact Fin.ext h_idx_nat
        | ext
      -- Remaining goal: match at i.castSucc = FRI_honest_messages at ⟨↑i, _⟩
      -- Unfold RHS to get the same match structure
      conv_rhs => unfold FRI_honest_messages
      -- Now both sides are matches - show they match on equal indices
      have h_eq : i.castSucc = (⟨↑i, by omega⟩ : Fin (P.num_foldings + 1)) :=
        Fin.ext (by simp [Fin.coe_castSucc])
      -- Use cases on h_eq to substitute
      cases h_eq
      rfl
    · exact absurd i.isLt hi

  -- Now use honest_fold_satisfies_fold_check
  have h_fold := honest_fold_satisfies_fold_check P i
    (FRI_honest_messages P f_0 challenges.alpha i.castSucc)
    (challenges.alpha i) z hz_in_domain

  calc Fold (FRI_domain P ↑i) (P.m i)
         (fun x => FRI_get_val P f_0 (FRI_honest_transcript P f_0 challenges) i.castSucc x)
         ((FRI_honest_transcript P f_0 challenges).alpha i) z
      = Fold (FRI_domain P ↑i) (P.m i)
          (extend_by_zero (FRI_domain P ↑i) (FRI_honest_messages P f_0 challenges.alpha i.castSucc))
          (challenges.alpha i) z := h_lhs
    _ = extend_by_zero (FRI_domain P (↑i + 1))
          (FRI_honest_fold P i (FRI_honest_messages P f_0 challenges.alpha i.castSucc) (challenges.alpha i)) z :=
        h_fold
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
    ∀ (j : Fin P.q_rep) (i : Fin P.num_foldings),
      FRI_local_check P f_0 T (T.s j) i := by
  intro j i
  exact honest_transcript_satisfies_local_check P f_0 challenges T h_T j i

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
  -- By definition of honest transcript, all local fold checks pass.
  have h_local_checks : ∀ (challenges : FRIVerifierChallenges P),
    ∀ (j : Fin P.q_rep) (i : Fin P.num_foldings),
      FRI_local_check P f_0 (FRI_honest_transcript P f_0 challenges) (challenges.s j) i := by
        intro challenges
        apply honest_transcript_local_checks;
        exact rfl;
  -- By definition of honest transcript, the final function check passes.
  have h_final_check : ∀ (challenges : FRIVerifierChallenges P),
    FRI_final_oracle P f_0 (FRI_honest_transcript P f_0 challenges) ∈ FRI_code P P.num_foldings := by
      intro challenges
      apply FRI_honest_messages P f_0 challenges.alpha (Fin.last P.num_foldings) |> fun f => by
        simp +decide [ FRI_final_oracle ];
        split_ifs with h <;> simp_all +decide [ FRI_honest_transcript ];
        · cases P with | mk D_0 d_0 num_foldings m q_rep h_D0_foldable h_d0_le_D0 h_m_pos h_m_dvd_d h_d0_pos =>
          simp only at h ⊢
          subst h
          convert h_f0_in_code using 1
        · convert honest_transcript_all_in_code P f_0 h_f0_in_code challenges ⟨ P.num_foldings, _ ⟩;
          all_goals omega;
  unfold FRI_verifier_accepts; aesop;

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
    let challenges : FRIVerifierChallenges P := { alpha := alpha, s := s }
    let T := FRI_honest_transcript P f_0 challenges
    FRI_verifier_accepts P f_0 T := by
  intro challenges T
  exact FRI_Perfect_Completeness P f_0 h_f0_in_code challenges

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
  rw [ h_T ];
  contrapose! h_f0_in_code;
  obtain ⟨ S, hS₁, ⟨ u, hu₁, hu₂ ⟩, hu₃ ⟩ := h_f0_in_code;
  contrapose! hu₃;
  refine' ⟨ _, _, _ ⟩;
  exact fun x => FRI_oracle_at_round P f_0 ( FRI_honest_transcript P f_0 challenges ) i i.isLt x;
  · unfold FRI_oracle_at_round;
    rcases i with ⟨ _ | i, hi ⟩ <;> simp_all +decide [ FRI_domain ];
    convert honest_transcript_all_in_code P f_0 hu₃ challenges ⟨ i + 1, by linarith ⟩;
  · exact fun x a => rfl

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

end
