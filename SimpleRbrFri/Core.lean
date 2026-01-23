/-
# SimpleRbrFri.Core - Core FRI Definitions and Basic Properties

This file contains the foundational definitions for the FRI protocol following
the simplified round-by-round soundness proof.

Lean version: leanprover/lean4:v4.24.0
Mathlib version: f897ebcf72cd16f89ab4577d0c826cd14afaafc7

## Module Structure and Dependencies

This is the **base module** in the SimpleRbrFri library:
- SimpleRbrFri.Core (this file) - Core definitions
- SimpleRbrFri.State - State definitions and soundness analysis
- SimpleRbrFri.Agreement - Query phase and agreement lemmas
- SimpleRbrFri.Completeness - Honest prover and completeness proof

## Content Overview

This file contains the foundational definitions for the FRI protocol:

### Basic Definitions
- `relDistance`, `relDistanceToSet` - Distance metrics
- `IsFoldable`, `pow_domain`, `Block` - Domain properties
- `reedSolomon` - Reed-Solomon code definition
- `Fold` - Folding operation

### FRI Protocol Structure
- `FRIParameters` - Protocol parameters
- `FRITranscript` - Protocol execution trace
- `FRI_domain`, `FRI_degree`, `FRI_code` - Sequence of domains, degrees, and codes
- `folded_query` - Power sequence notation (Note: Also used in `FRI_local_check`, `FRI_fold_check`, and `folded_query_in_domain`)

### Verification
- `FRI_local_check`, `FRI_fold_check` - Local verification predicates
- `FRI_is_green`, `FRI_green_set` - Greenness check for soundness analysis
- `FRI_verifier_accepts` - Verifier decision predicate

### Bad Events and Soundness
- `PowersBound`, `PowersError` - Proximity bound and error for powers generator
- `FRI_delta_star`, `FRI_error_fold`, `FRI_error_query` - Generic error helpers with parameters
- `Folding_Bad_Event` - Generic folding bad event (parameterized by delta)
- `BadEvent`, `MutualCorrelatedAgreement` - MCA framework definitions
- `powersGenerator` - Powers proximity generator

Note: The canonical FRI-specific bad event definitions (`FRI_BadEvent`, `FRI_Is_Large_Subset`,
`FRI_distance_star`) are in File 2, matching the paper's Theorem 5.2 with the slack term -1/|L₀|.

### Key Lemmas
- Folding preserves agreement (`folding_preserves_agreement`)
- Component decomposition and reconstruction lemmas
- Domain subset and power domain properties

-/

import Mathlib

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

open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise

open Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

/-- Fractional Hamming distance between two functions.

For functions f, g: D → S, this computes the fraction of points in D where f and g differ.
Corresponds to the distance metric Δ(f, g) used throughout the paper.

See Section 2 (Preliminaries) for the definition and properties. -/
def relDistance {D S : Type*} [Fintype D] [DecidableEq S] (f g : D → S) : ℝ :=
  (hammingDist f g : ℝ) / Fintype.card D

/-- Distance from a function to a set of functions.

For a set C ⊆ (D → S), Δ(f, C) := min{Δ(f, h) : h ∈ C}.
This measures the minimum fractional Hamming distance from f to any function in C.

See Section 2 (Preliminaries) for the definition. -/
def relDistanceToSet {D S : Type*} [Fintype D] [DecidableEq S] (f : D → S) (C : Set (D → S)) : ℝ :=
  sInf (relDistance f '' C)

/-
For a function $f\colon \evaldomain \rightarrow \alphabet$ and a set $S \subseteq \evaldomain$, we write $\restrictedfun{f}{S}$ to denote the restriction of $f$ to the set $S$. In particular, for two such functions $f,g$, we have $$ \restrictedfun{f}{S} = \restrictedfun{g}{S}~ \Longleftrightarrow~\forall s\in S:~ f(s) = g(s). $$
-/
theorem restrict_eq_iff_eqOn {D S : Type*} (f g : D → S) (s : Set D) :
    s.restrict f = s.restrict g ↔ Set.EqOn f g s :=
  Set.restrict_eq_restrict_iff

/-- A set D is m-foldable (m-smooth) if it is a multiplicative coset of F* whose order is divisible by m.

This captures the notion of "smooth domains" used in the FRI protocol, where the domain
structure allows efficient folding operations.

See Section 2.1 for the informal definition of smooth domains. -/
def IsFoldable {F : Type*} [Field F] [DecidableEq F] (D : Finset F) (m : ℕ) : Prop :=
  ∃ (H : Subgroup Fˣ) (a : Fˣ),
    (D : Set F) = (a • (H : Set Fˣ)).image (fun (x : Fˣ) => (x : F)) ∧
    m ∣ D.card

/-- For a set D and integer m, D^m is the set of m-th powers of elements in D.

This notation D^m := {x^m : x ∈ D} is used throughout the FRI protocol to describe
how evaluation domains shrink during folding rounds.

See Section 4 for usage in the FRI construction. -/
def pow_domain {F : Type*} [CommMonoid F] [DecidableEq F] (D : Finset F) (m : ℕ) : Finset F :=
  D.image (fun x => x ^ m)

/-!
### Helper lemmas for foldable domain power map cardinality

The following helper lemmas are used to prove that for m-foldable domains,
the power map x ↦ x^m is exactly m-to-1.
-/

/-- The ncard of zpowers equals the orderOf the generator. -/
lemma ncard_zpowers_eq_orderOf {G : Type*} [Group G] (g : G) :
    (Subgroup.zpowers g : Set G).ncard = orderOf g := by
  simp only [Set.ncard, ← Nat.card_zpowers]
  rfl

/-- The ncard of the image of zpowers under x ↦ x^m equals orderOf (g^m). -/
lemma ncard_zpowers_pow_image {G : Type*} [Group G] (g : G) (m : ℕ) :
    (Set.image (fun x : G => x ^ m) (Subgroup.zpowers g : Set G)).ncard =
    (Subgroup.zpowers (g ^ m) : Set G).ncard := by
  congr 1 with x
  simp only [Set.mem_image, SetLike.mem_coe, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, by group⟩
  · rintro ⟨k, rfl⟩
    exact ⟨g ^ k, ⟨k, rfl⟩, by group⟩

/-- For a finite cyclic subgroup H = ⟨g⟩, the power image has ncard = ncard H / gcd (ncard H) m. -/
lemma ncard_pow_image_cyclic {G : Type*} [Group G] (H : Subgroup G) (g : G)
    (hg : H = Subgroup.zpowers g) (m : ℕ) (hH_finite : Set.Finite (H : Set G)) :
    (Set.image (fun x : G => x ^ m) (H : Set G)).ncard =
    (H : Set G).ncard / Nat.gcd (H : Set G).ncard m := by
  subst hg
  rw [ncard_zpowers_pow_image, ncard_zpowers_eq_orderOf, ncard_zpowers_eq_orderOf]
  rcases eq_or_ne m 0 with rfl | hm
  · -- m = 0 case: g^0 = 1, orderOf 1 = 1, gcd n 0 = n, so n/n = 1
    simp only [pow_zero, orderOf_one, Nat.gcd_zero_right]
    have h_fin_order : IsOfFinOrder g := finite_zpowers.mp hH_finite
    exact (Nat.div_self h_fin_order.orderOf_pos).symm
  · exact orderOf_pow' g hm

/-- The power image of a left multiplication coset has the same ncard as the power image of the subgroup.
    Note: requires CommGroup since (a * h)^m = a^m * h^m only holds in commutative groups. -/
lemma ncard_pow_image_mul_coset {G : Type*} [CommGroup G] (H : Subgroup G) (a : G) (m : ℕ) :
    (Set.image (fun x : G => x ^ m) (Set.image (fun x => a * x) (H : Set G))).ncard =
    (Set.image (fun x : G => x ^ m) (H : Set G)).ncard := by
  have h_eq : Set.image (fun x : G => x ^ m) (Set.image (fun x => a * x) (H : Set G)) =
              Set.image (fun y => a ^ m * y) (Set.image (fun x : G => x ^ m) (H : Set G)) := by
    ext z
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨x, ⟨h, hh, rfl⟩, rfl⟩
      refine ⟨h ^ m, ⟨h, hh, rfl⟩, ?_⟩
      rw [mul_pow]
    · rintro ⟨y, ⟨h, hh, rfl⟩, rfl⟩
      refine ⟨a * h, ⟨h, hh, rfl⟩, ?_⟩
      rw [mul_pow]
  rw [h_eq, Set.ncard_image_of_injective]
  exact mul_right_injective (a ^ m)

/-- If the image of a coset a • H under Units.val is finite, then H is finite. -/
lemma subgroup_finite_of_coset_image_finite {F : Type*} [Field F]
    (H : Subgroup Fˣ) (a : Fˣ) (h_finite : Set.Finite (Set.image (fun x : Fˣ => (x : F)) (a • (H : Set Fˣ)))) :
    Set.Finite (H : Set Fˣ) := by
  have h_smul_finite : Set.Finite (a • (H : Set Fˣ)) :=
    Set.Finite.of_finite_image h_finite Units.val_injective.injOn
  exact Set.finite_smul_set.mp h_smul_finite

/-- The ncard of a smul coset image under Units.val equals the ncard of the subgroup. -/
lemma ncard_coset_image_eq_ncard_subgroup {F : Type*} [Field F]
    (H : Subgroup Fˣ) (a : Fˣ) :
    (Set.image (fun x : Fˣ => (x : F)) (a • (H : Set Fˣ))).ncard = (H : Set Fˣ).ncard := by
  rw [Set.ncard_image_of_injective _ Units.val_injective, Set.ncard_smul_set]

/-- A finite subgroup of a group equals the zpowers of any of its generators. -/
lemma finite_subgroup_eq_zpowers_of_generator {G : Type*} [Group G] (H : Subgroup G)
    [Finite H] (g : H) (hg : ∀ x : H, x ∈ Subgroup.zpowers g) :
    H = Subgroup.zpowers (g : G) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr g.2)
  intro x hx
  obtain ⟨n, hn⟩ := hg ⟨x, hx⟩
  exact ⟨n, by simpa [Subtype.ext_iff] using hn⟩

/-- For Fˣ, the scalar action a • x equals multiplication a * x. -/
lemma units_smul_eq_mul {F : Type*} [Field F] (a x : Fˣ) : a • x = a * x := by
  ext; simp

/-- The smul set a • H equals the left multiplication image for Fˣ. -/
lemma units_smul_set_eq_mul_image {F : Type*} [Field F] (H : Subgroup Fˣ) (a : Fˣ) :
    a • (H : Set Fˣ) = Set.image (fun x => a * x) (H : Set Fˣ) := by
  ext x
  simp only [Set.mem_smul_set, SetLike.mem_coe, Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, (units_smul_eq_mul a y).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, units_smul_eq_mul a y⟩

/-- The cardinality of pow_domain D m equals the ncard of the power image of the coset. -/
lemma pow_domain_card_eq_ncard_pow_image {F : Type*} [Field F] [DecidableEq F]
    (D : Finset F) (H : Subgroup Fˣ) (a : Fˣ) (m : ℕ)
    (hD : (D : Set F) = (a • (H : Set Fˣ)).image (fun x : Fˣ => (x : F))) :
    (pow_domain D m).card = (Set.image (fun x : Fˣ => x ^ m) (a • (H : Set Fˣ))).ncard := by
  have h_image_eq : (pow_domain D m : Set F) =
      (Set.image (fun x : Fˣ => x ^ m) (a • (H : Set Fˣ))).image (fun x : Fˣ => (x : F)) := by
    ext z; simp only [pow_domain, Finset.coe_image, Set.mem_image, hD]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hy
      exact ⟨u ^ m, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, ⟨u, hu, rfl⟩, rfl⟩
  rw [← Set.ncard_coe_finset, h_image_eq, Set.ncard_image_of_injective _ Units.val_injective]

/-- The ncard of a subgroup H equals the card of a finset D if D is the image of a coset of H. -/
lemma subgroup_ncard_eq_finset_card {F : Type*} [Field F] [DecidableEq F]
    (D : Finset F) (H : Subgroup Fˣ) (a : Fˣ)
    (hD : (D : Set F) = (a • (H : Set Fˣ)).image (fun x : Fˣ => (x : F))) :
    (H : Set Fˣ).ncard = D.card := by
  rw [← ncard_coset_image_eq_ncard_subgroup H a, ← Set.ncard_coe_finset]
  congr 1
  exact hD.symm

/-- The ncard of the power image of a smul coset equals the ncard of the power image of the subgroup. -/
lemma ncard_pow_image_smul_coset {F : Type*} [Field F] (H : Subgroup Fˣ) (a : Fˣ) (m : ℕ) :
    (Set.image (fun x : Fˣ => x ^ m) (a • (H : Set Fˣ))).ncard =
    (Set.image (fun x : Fˣ => x ^ m) (H : Set Fˣ)).ncard := by
  rw [units_smul_set_eq_mul_image]
  exact ncard_pow_image_mul_coset H a m

/-- gcd(m^(k+1), m) = m for any m and k. -/
lemma gcd_pow_succ_self (m k : ℕ) : Nat.gcd (m ^ (k + 1)) m = m :=
  Nat.gcd_eq_right (dvd_pow_self _ (Nat.succ_ne_zero _))

/-- The pow_domain of a singleton finset is a singleton. -/
lemma pow_domain_singleton_card {F : Type*} [CommMonoid F] [DecidableEq F] (x : F) (m : ℕ) :
    (pow_domain {x} m).card = 1 := by
  simp only [pow_domain, Finset.image_singleton, Finset.card_singleton]

/-- For a foldable domain D with |D| = m^k, the pow_domain has cardinality m^(k-1). -/
lemma pow_domain_card_of_foldable {F : Type*} [Field F] [DecidableEq F]
    (D : Finset F) (H : Subgroup Fˣ) (a : Fˣ) (m k : ℕ) (hm : m > 0)
    (hD : (D : Set F) = (a • (H : Set Fˣ)).image (fun (x : Fˣ) => (x : F)))
    (hk : D.card = m ^ k) :
    (pow_domain D m).card = m ^ (k - 1) := by
  -- Prove that H is finite
  have h_finite : Set.Finite (H : Set Fˣ) := by
    apply subgroup_finite_of_coset_image_finite H a
    exact hD ▸ D.finite_toSet
  haveI : Finite H := Set.Finite.to_subtype h_finite
  -- Get a generator for the cyclic subgroup
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  let g' : Fˣ := g.val
  have hH_eq : H = Subgroup.zpowers g' := finite_subgroup_eq_zpowers_of_generator H g hg
  -- Case split on k
  rcases k with (_ | k)
  · -- k = 0: D is a singleton
    simp only [pow_zero, Nat.zero_sub] at hk ⊢
    rw [Finset.card_eq_one] at hk
    obtain ⟨x, hx⟩ := hk
    rw [hx, pow_domain_singleton_card]
  · -- k > 0: Use the cyclic group formula
    simp only [Nat.succ_sub_one]
    have h_pow_eq : (pow_domain D m).card =
        (Set.image (fun x : Fˣ => x ^ m) (a • (H : Set Fˣ))).ncard :=
      pow_domain_card_eq_ncard_pow_image D H a m hD
    have h_smul_eq : (Set.image (fun x : Fˣ => x ^ m) (a • (H : Set Fˣ))).ncard =
        (Set.image (fun x : Fˣ => x ^ m) (H : Set Fˣ)).ncard :=
      ncard_pow_image_smul_coset H a m
    have h_cyclic_formula : (Set.image (fun x : Fˣ => x ^ m) (H : Set Fˣ)).ncard =
        (H : Set Fˣ).ncard / Nat.gcd (H : Set Fˣ).ncard m :=
      ncard_pow_image_cyclic H g' hH_eq m h_finite
    have h_card_H : (H : Set Fˣ).ncard = m ^ (k + 1) := by
      rw [subgroup_ncard_eq_finset_card D H a hD, hk]
    have h_gcd : Nat.gcd (m ^ (k + 1)) m = m := gcd_pow_succ_self m k
    rw [h_pow_eq, h_smul_eq, h_cyclic_formula, h_card_H, h_gcd]
    exact Nat.div_eq_of_eq_mul_left hm (by ring)

/-!
### Lemma: Power map on foldable domains is m-to-1

For m-foldable domains (cosets of cyclic subgroups with order divisible by m), the power map x ↦ x^m
is exactly m-to-1. This follows from:

1. **Kernel structure**: For cyclic group G with |G| divisible by m, the kernel of the m-th power
   homomorphism has size gcd(|G|, m) = m (by `IsCyclic.card_powMonoidHom_ker`)

2. **Fiber uniformity**: The power map on cosets behaves like the power map on the underlying
   subgroup - each fiber has exactly m elements

3. **Size relationship**: Hence |D^m| = |D|/m, i.e., |D| = m * |D^m|

This is a standard result from finite group theory. A complete formal proof would require
connecting `IsFoldable` to cyclic group theory and proving fiber uniformity for cosets.
-/
lemma foldable_pow_domain_card {F : Type*} [Field F] [DecidableEq F]
    (D : Finset F) (m : ℕ) (h_foldable : IsFoldable D m) :
    D.card = m * (pow_domain D m).card := by
  -- Extract the subgroup H and coset element a from the foldable domain definition
  obtain ⟨H, a, hD, hdiv⟩ := h_foldable
  -- Prove that H is finite
  have h_finite : Set.Finite (H : Set Fˣ) := by
    apply subgroup_finite_of_coset_image_finite H a
    exact hD ▸ D.finite_toSet
  haveI : Finite H := Set.Finite.to_subtype h_finite
  -- Get a generator for the cyclic subgroup
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  let g' : Fˣ := g.val
  have hH_eq : H = Subgroup.zpowers g' := finite_subgroup_eq_zpowers_of_generator H g hg
  -- Express D.card in terms of H
  have h_card_H : (H : Set Fˣ).ncard = D.card := by
    rw [subgroup_ncard_eq_finset_card D H a hD]
  -- Key: gcd(|H|, m) = m since m | |H|
  have h_gcd : Nat.gcd (H : Set Fˣ).ncard m = m := by
    rw [h_card_H]
    exact Nat.gcd_eq_right hdiv
  -- Use the fact that |D^m| = |H| / gcd(|H|, m)
  have h_pow_card : (pow_domain D m).card = (H : Set Fˣ).ncard / m := by
    rw [pow_domain_card_eq_ncard_pow_image D H a m hD]
    rw [ncard_pow_image_smul_coset]
    rw [ncard_pow_image_cyclic H g' hH_eq m h_finite]
    rw [h_gcd]
  -- Now conclude
  rw [h_pow_card, h_card_H]
  exact Nat.eq_mul_of_div_eq_right hdiv rfl

-- In the context of FRI and Reed-Solomon codes, it is more convenient to interpret a codeword $f \in \code$ as the evaluations of a univariate polynomial $\poly{f} \in \FF^{<d}[X]$ over a fixed domain of size $n$.

/-- Evaluation of polynomials on a domain D (subset of F) as a linear map. -/
def evalOn {F : Type*} [Field F] (D : Finset F) : Polynomial F →ₗ[F] (D → F) where
  toFun p := fun x => p.eval x
  map_add' p q := by ext x; simp
  map_smul' a p := by ext x; simp

/-- The Reed-Solomon code over field F, evaluation domain D, and degree d.

RS[F, D, d] := {f: D → F : ∃ p ∈ F^{<d}[X], ∀ x ∈ D, f(x) = p(x)}

This is the set of evaluations over D of univariate polynomials of degree less than d.
The rate is ρ := d/|D| and the minimum distance is 1 - ρ.

**Reference:** Definition 2.1 in Section 2 of the paper. -/
def reedSolomon {F : Type*} [Field F] [DecidableEq F] (D : Finset F) (d : ℕ) : Submodule F (D → F) :=
  (Polynomial.degreeLT F d).map (evalOn D)

/-- For each z in D^m, Block(D, m, z) is the set of y in D such that y^m = z.

For an m-smooth domain D and z ∈ D^m:
Block(D, m, z) := {y ∈ D : y^m = z} ⊆ D

This partitions D into "blocks" of size m that map to the same point under x ↦ x^m.

**Reference:** Definition 4.1 (page 8). -/
def Block {F : Type*} [CommMonoid F] [DecidableEq F] (D : Finset F) (m : ℕ) (z : F) : Finset F :=
  D.filter (fun y => y ^ m = z)

/-- Folding operation for FRI protocol.

For an m-foldable domain D, function f: D → F, and challenge α ∈ F,
Fold(f, m, α): D^m → F is defined by:
- For each z ∈ D^m, let Block(z) = {y ∈ D : y^m = z}
- Interpolate unique polynomial p_{f,z} of degree < m with p_{f,z}(y) = f(y) for y ∈ Block(z)
- Fold(f, m, α)(z) := p_{f,z}(α)

**Key Property (Remark 4.3):** If f ∈ RS[F, D, d] then Fold(f, m, α) ∈ RS[F, D^m, d/m] for all α ∈ F.
This property ensures that honest folding preserves Reed-Solomon code membership.

**Reference:** Definition 4.2 (page 8). -/
def Fold {F : Type*} [Field F] [DecidableEq F] (D : Finset F) (m : ℕ) (f : F → F) (alpha : F) (z : F) : F :=
  (Lagrange.interpolate (Block D m z) id f).eval alpha

/-
\begin{itemize}[noitemsep, topsep=0pt]
    \item Initial setting:
    \begin{itemize}[noitemsep]
        \item a field $\FF$;
        \item an evaluation domain $\evaldomain_0 \subseteq \FF$ that is a multiplicative coset of $\FF^*$;
        \item an initial degree bound $\degree_0 \in \NN$ such that $\degree_0 \leq |\evaldomain_0|/2$;
        \item an initial code $\code_0 := \RS[\FF, \evaldomain_0, \degree_0]$ with rate $\rate := \degree_0/|\evaldomain_0|$;
    \end{itemize}
    \item Protocol parameters:
    \begin{itemize}[noitemsep]
        \item a number of folding rounds $\NumberFRIFoldings \in \NN$ and a total number of rounds $\numberofrounds := \NumberFRIFoldings + 1$;
        \item a sequence of folding parameters $\numberoffunctions_1, \dots, \numberoffunctions_\NumberFRIFoldings \in \NN$ such that the order of $\evaldomain_0$ is divisible by $\prod_{i=1}^{\NumberFRIFoldings} \numberoffunctions_i$;
        \item a query repetition parameter $\NumberFRIRepetitions \in \NN$.
    \end{itemize}
\end{itemize}
-/
structure FRIParameters (F : Type*) [Field F] [DecidableEq F] where
  D_0 : Finset F
  d_0 : ℕ
  num_foldings : ℕ
  m : Fin num_foldings → ℕ
  q_rep : ℕ
  h_D0_foldable : IsFoldable D_0 (∏ i, m i)
  h_d0_le_D0 : d_0 ≤ D_0.card / 2
  h_m_pos : ∀ i, m i > 0
  h_m_dvd_d : (∏ i, m i) ∣ d_0
  h_d0_pos : 0 < d_0

/-
\noindent For convenience, we define for every $i \in [\NumberFRIFoldings]$:
\begin{itemize}[noitemsep]
    \item the $i$-th degree bound $d_i := d_{i-1}/m_i$;
    \item the $i$-th evaluation domain $\evaldomain_{i} := \evaldomain_{i-1}^{\numberoffunctions_i} = \{x^{\numberoffunctions_i}: x \in \evaldomain_{i-1}\}$ of order $|\evaldomain_i| = |\evaldomain_{i-1}|/\numberoffunctions_i$;
    \item the $i$-th Reed-Solomon code $\code_i := \RS[\FF, \evaldomain_i, \degree_i]$.
\end{itemize}
-/
/-- The i-th evaluation domain D_i -/
def FRI_domain {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) : ℕ → Finset F
  | 0 => P.D_0
  | i + 1 => if h : i < P.num_foldings then pow_domain (FRI_domain P i) (P.m ⟨i, h⟩) else ∅

/-!
### Helper lemmas for foldability of FRI domains

The key insight is that D_i should be foldable with respect to the product of remaining m's:
∏ j ∈ {i, i+1, ..., num_foldings-1}, m j

We call this `FRI_prod_tail`. Then D_i being foldable with m_i follows since m_i divides the product.
-/

/-- Product of m_j for indices j ≥ i -/
def FRI_prod_tail {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (i : ℕ) : ℕ :=
  ∏ j ∈ (Finset.univ : Finset (Fin P.num_foldings)).filter (fun j : Fin P.num_foldings => i ≤ (j : ℕ)), P.m j

/-- FRI_prod_tail 0 equals the full product -/
lemma FRI_prod_tail_zero {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) :
    FRI_prod_tail P 0 = ∏ j, P.m j := by
  simp only [FRI_prod_tail, Nat.zero_le, Finset.filter_true_of_mem, Finset.mem_univ, implies_true]

/-- FRI_prod_tail for i ≥ num_foldings equals 1 -/
lemma FRI_prod_tail_ge {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (i : ℕ) (hi : P.num_foldings ≤ i) :
    FRI_prod_tail P i = 1 := by
  simp only [FRI_prod_tail]
  rw [Finset.filter_eq_empty_iff.mpr, Finset.prod_empty]
  intro j _
  simp
  omega

/-- FRI_prod_tail splits as m_i * FRI_prod_tail (i+1) -/
lemma FRI_prod_tail_split {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (i : ℕ) (hi : i < P.num_foldings) :
    FRI_prod_tail P i = P.m ⟨i, hi⟩ * FRI_prod_tail P (i + 1) := by
  simp only [FRI_prod_tail]
  have h_mem : (⟨i, hi⟩ : Fin P.num_foldings) ∈ Finset.univ.filter (fun j : Fin P.num_foldings => i ≤ (j : ℕ)) := by
    simp
  conv_lhs => rw [← Finset.insert_erase h_mem, Finset.prod_insert (Finset.notMem_erase _ _)]
  congr 1
  apply Finset.prod_congr
  · ext j
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hne, hle⟩
      have : (j : ℕ) ≠ i := fun h => hne (by ext; exact h)
      omega
    · intro h
      constructor
      · intro heq; simp only [Fin.ext_iff] at heq; omega
      · omega
  · intros; rfl

/-- The power image of a foldable set is a coset -/
lemma pow_domain_is_coset {F : Type*} [Field F] [DecidableEq F] {D : Finset F} {m : ℕ} (h : IsFoldable D m) :
    ∃ (H' : Subgroup Fˣ) (a' : Fˣ),
      (pow_domain D m : Set F) = (a' • (H' : Set Fˣ)).image (fun (x : Fˣ) => (x : F)) := by
  obtain ⟨H, a, hD, hdiv⟩ := h
  use H.map (zpowGroupHom m), a ^ m
  ext z
  simp only [pow_domain, Finset.coe_image, Set.mem_image, hD]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hy
    simp only [Set.mem_smul_set, SetLike.mem_coe] at hu
    obtain ⟨h', hH, rfl⟩ := hu
    simp only [Set.mem_smul_set, SetLike.mem_coe, Subgroup.mem_map, zpowGroupHom_apply]
    refine ⟨(a * h') ^ m, ?_, rfl⟩
    refine ⟨h' ^ m, ⟨h', hH, ?_⟩, ?_⟩
    · simp
    · ext; simp [mul_pow]
  · rintro ⟨w, hw, hwz⟩
    simp only [Set.mem_smul_set, SetLike.mem_coe, Subgroup.mem_map, zpowGroupHom_apply] at hw
    obtain ⟨y', ⟨h', hH, hy'⟩, hw'⟩ := hw
    simp only [zpow_natCast] at hy'
    have hw'' : (a : F) ^ m * (y' : F) = (w : F) := by
      have : a ^ m * y' = w := by
        ext
        simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hw' ⊢
        exact congrArg Units.val hw'
      simp only [← Units.val_mul, ← Units.val_pow_eq_pow_val, this]
    refine ⟨(a * h' : F), ⟨a * h', ?_, rfl⟩, ?_⟩
    · simp only [Set.mem_smul_set, SetLike.mem_coe]
      exact ⟨h', hH, by ext; simp⟩
    · rw [← hwz, ← hw'', ← hy']
      simp [mul_pow]

/-- Foldability is inherited by divisors -/
lemma IsFoldable.of_dvd' {F : Type*} [Field F] [DecidableEq F] {D : Finset F} {m n : ℕ}
    (h : IsFoldable D m) (hd : n ∣ m) : IsFoldable D n := by
  obtain ⟨H, a, hD, hdiv⟩ := h
  exact ⟨H, a, hD, Nat.dvd_trans hd hdiv⟩

/-- Key lemma: pow_domain of (m*n)-foldable set is n-foldable -/
lemma IsFoldable_pow_domain {F : Type*} [Field F] [DecidableEq F] {D : Finset F} {m n : ℕ}
    (hfold : IsFoldable D (m * n)) (hm : m > 0) :
    IsFoldable (pow_domain D m) n := by
  obtain ⟨H', a', hD'⟩ := pow_domain_is_coset (hfold.of_dvd' (dvd_mul_right m n))
  refine ⟨H', a', hD', ?_⟩
  obtain ⟨H, a, hD, hdiv⟩ := hfold
  have hcard : D.card = m * (pow_domain D m).card :=
    foldable_pow_domain_card D m ⟨H, a, hD, Nat.dvd_trans (dvd_mul_right m n) hdiv⟩
  rw [hcard] at hdiv
  exact (Nat.mul_dvd_mul_iff_left hm).mp hdiv

/-- Strengthened foldability: FRI_domain P i is foldable with prod_tail -/
lemma FRI_domain_foldable_strong {F : Type*} [Field F] [DecidableEq F]
    (P : FRIParameters F) (i : ℕ) (hi : i ≤ P.num_foldings) :
    IsFoldable (FRI_domain P i) (FRI_prod_tail P i) := by
  induction i with
  | zero =>
    rw [FRI_domain, FRI_prod_tail_zero]
    exact P.h_D0_foldable
  | succ i ih =>
    by_cases h : i < P.num_foldings
    · -- i < num_foldings, so D_{i+1} = pow_domain D_i m_i
      have hi' : i ≤ P.num_foldings := Nat.le_of_lt h
      specialize ih hi'
      rw [FRI_domain]
      simp only [h, ↓reduceDIte]
      -- ih says: IsFoldable (FRI_domain P i) (FRI_prod_tail P i)
      -- We have FRI_prod_tail P i = P.m ⟨i, h⟩ * FRI_prod_tail P (i+1)
      rw [FRI_prod_tail_split P i h] at ih
      -- Now apply IsFoldable_pow_domain
      exact IsFoldable_pow_domain ih (P.h_m_pos ⟨i, h⟩)
    · -- i ≥ num_foldings contradicts hi : i + 1 ≤ num_foldings
      push_neg at h
      omega

/-!
### Lemma: Each FRI domain is foldable

For valid FRI parameters where D_0 is foldable with respect to ∏ m_i, each intermediate
domain D_i is foldable with respect to the corresponding folding parameter m_i.

This follows from `FRI_domain_foldable_strong` since m_i divides FRI_prod_tail P i.
-/
lemma FRI_domain_foldable {F : Type*} [Field F] [DecidableEq F]
    (P : FRIParameters F) (i : Fin P.num_foldings) :
    IsFoldable (FRI_domain P i) (P.m i) := by
  have hstrong := FRI_domain_foldable_strong P i (Nat.le_of_lt i.isLt)
  apply hstrong.of_dvd'
  rw [FRI_prod_tail_split P i i.isLt]
  exact dvd_mul_right (P.m i) _

/-- The i-th degree bound d_i -/
def FRI_degree {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) : ℕ → ℕ
  | 0 => P.d_0
  | i + 1 => if h : i < P.num_foldings then FRI_degree P i / (P.m ⟨i, h⟩) else 0

/-- The i-th Reed-Solomon code C_i -/
def FRI_code {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (i : ℕ) : Submodule F (FRI_domain P i → F) :=
  reedSolomon (FRI_domain P i) (FRI_degree P i)

/-
Finally, given an entry $z \in \evaldomain_0$ and round number $i \in \{0, \dots, \NumberFRIFoldings\}$, we define the following shorthand notation consistent with the definitions of the ``local fold check'' below:
\begin{equation}\label{eq:def-power-with-parenthesis}
    z^{(i)} := \begin{cases}
        z, & i=0, \\
        \left( {z^{(i-1)}} \right)^{\numberoffunctions_i}, & i \geq 1.
    \end{cases}
\end{equation}
-/
/-- The shorthand z^(i) - query point after i folding rounds -/
def folded_query {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (z : F) : ℕ → F
  | 0 => z
  | i + 1 => if h : i < P.num_foldings then (folded_query P z i) ^ (P.m ⟨i, h⟩) else 0

/-- z^(i) is in D_i if z is in D_0 -/
lemma folded_query_in_domain {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (z : F) (hz : z ∈ P.D_0) (i : ℕ) :
    i ≤ P.num_foldings → folded_query P z i ∈ FRI_domain P i := by
      induction' i with i ih generalizing z <;> simp_all +decide [ FRI_domain, folded_query ];
      split_ifs <;> simp_all +decide [ pow_domain ];
      · exact fun _ => ⟨ _, ih z hz ( Nat.le_of_succ_le ‹_› ), rfl ⟩;
      · linarith

/-
\begin{itemize}[leftmargin=10pt]
    \item \textbf{Initial function.} Let $f_0\colon \evaldomain_0 \to \FF$ be an initial function.
    \item \textbf{Folding phase.} For every round $i = 1, \dots, \NumberFRIFoldings$:
    \begin{enumerate}
        \item \textbf{Folding challenge.} The verifier sends a challenges $\verifiermessage_{i} \gets \FF$.
        \item \textbf{Send folded function.} The prover sends a function $f_i\colon \evaldomain_i \to \FF$.
    \end{enumerate}
    \item \textbf{Query phase.} For every repetition $j = 1, \dots, \NumberFRIRepetitions$, the verifier samples $s_j \gets \evaldomain_0$.
\end{itemize}
-/
/--
The FRI transcript containing the prover's folded functions, verifier challenges, and query points.

**Indexing convention (Lean vs Paper):**
- In the paper: the transcript is (α₁, f₁, ..., αₖ, fₖ, s) where f₀ is the initial function (separate)
- In Lean: `T.f i` represents f_{i+1} from the paper (0-indexed), so:
  - `T.f 0` = f₁ (first folded function)
  - `T.f i` = f_{i+1}
  - `T.f (k-1)` = fₖ (final function)

The initial function f₀ is passed as a separate parameter, matching the paper's formulation
where f₀ is the prover's initial oracle commitment, not part of the transcript.
-/
structure FRITranscript {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) where
  /-- Prover's folded functions. `f i` is the function at round i+1, defined on domain L_{i+1}. -/
  f : (i : Fin P.num_foldings) → FRI_domain P (i.val + 1) → F
  /-- Verifier's folding challenges α₁, ..., αₖ (0-indexed: `alpha i` = α_{i+1}) -/
  alpha : Fin P.num_foldings → F
  /-- Query points s₁, ..., sₜ -/
  s : Fin P.q_rep → P.D_0

/-- The FRI verifier challenges -/
structure FRIVerifierChallenges {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) where
  alpha : Fin P.num_foldings → F
  s : Fin P.q_rep → P.D_0

/-
Helper function to access the oracle value at a field element, combining f_0 with the transcript.
Round 0 uses f_0, rounds 1..k use T.f. Returns 0 if x is not in the domain.
-/
/-- Get the value of the oracle at round i evaluated at field element x.
    Returns 0 if x is not in FRI_domain P i. -/
def FRI_get_val {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (f_0 : P.D_0 → F)
    (T : FRITranscript P) (i : Fin (P.num_foldings + 1)) (x : F) : F :=
  if h0 : i.val = 0 then
    if hx : x ∈ P.D_0 then f_0 ⟨x, hx⟩ else 0
  else
    have hi : i.val - 1 < P.num_foldings := by omega
    -- The domain at round i is FRI_domain P (i-1+1), which equals FRI_domain P i
    -- T.f ⟨i-1, hi⟩ expects an element of FRI_domain P ((i-1)+1) = FRI_domain P i
    if hx : x ∈ FRI_domain P i then
      -- Convert hx to the right type using the fact that i = (i-1) + 1
      have h_idx : i.val = (i.val - 1) + 1 := by omega
      have hx' : x ∈ FRI_domain P ((i.val - 1) + 1) := by rw [← h_idx]; exact hx
      T.f ⟨i.val - 1, hi⟩ ⟨x, hx'⟩
    else 0

/-- Local fold check for FRI verification.

For a query point s ∈ D_0 and folding round i:
- Set s^(i) := (s^(i-1))^{m_i}
- Query Fold(f_{i-1}, m_i, α_i)(s^(i))
- Assert that Fold(f_{i-1}, m_i, α_i)(s^(i)) = f_i(s^(i))

This verifies that the prover correctly folded the function at the query point.

**Reference:** Construction 4.4 (FRI protocol, page 9). -/
def FRI_local_check {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (f_0 : P.D_0 → F)
    (T : FRITranscript P) (s : F) (i : Fin P.num_foldings) : Prop :=
  let f_prev := fun x => FRI_get_val P f_0 T i.castSucc x
  let f_next := fun x => FRI_get_val P f_0 T i.succ x
  let m := P.m i
  let alpha := T.alpha i
  let z := folded_query P s (i : ℕ).succ
  Fold (FRI_domain P i) m f_prev alpha z = f_next z

/-- Fold check at a specific point y in D_{i+1}.

Verifies that Fold(f_{i-1}, m_i, α_i)(y) = f_i(y) for a given point y.

**Reference:** Construction 4.4 (FRI protocol, page 9). -/
def FRI_fold_check {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (f_0 : P.D_0 → F)
    (T : FRITranscript P) (i : Fin P.num_foldings) (y : F) : Prop :=
  let f_prev := fun x => FRI_get_val P f_0 T i.castSucc x
  let f_next := fun x => FRI_get_val P f_0 T i.succ x
  let m := P.m i
  let alpha := T.alpha i
  Fold (FRI_domain P i) m f_prev alpha y = f_next y

/-- Green coloring function for soundness analysis.

A node x in D_i is Green if:
- Its parent x^{m_i} in D_{i+1} is Green, AND
- The fold check passes at x^{m_i}

The bottom layer D_k is always Green. This coloring reflects whether the verifier's
checks pass along paths in the prover message graph.

**Reference:** Coloring rules described on page 11 (Section 5.1). -/
def FRI_is_green {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (f_0 : P.D_0 → F)
    (T : FRITranscript P) (i : ℕ) (x : F) : Prop :=
  if h : i < P.num_foldings then
    let y := x ^ (P.m ⟨i, h⟩)
    FRI_is_green P f_0 T (i + 1) y ∧ FRI_fold_check P f_0 T ⟨i, h⟩ y
  else
    true
termination_by P.num_foldings - i
decreasing_by
  simp_wf
  omega

/-- The set of Green nodes at layer i.

G_i := {x ∈ D_i : FRI_is_green(i, x)}

This is the set of nodes where all verifier checks pass along paths from the root.

**Reference:** Used in soundness proof on page 11 (Section 5.1). -/
def FRI_green_set {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (f_0 : P.D_0 → F)
    (T : FRITranscript P) (i : ℕ) : Finset F :=
  (FRI_domain P i).filter (FRI_is_green P f_0 T i)

/-
\item \textbf{Verifier decision phase:}
    \begin{enumerate}
        \item \textbf{Final function check.} The verifier reads the final function $f_\NumberFRIFoldings$ in full and asserts that $f_\NumberFRIFoldings \in \code_\NumberFRIFoldings$.
        \item \textbf{Local fold checks.} For every repetition $j = 1, \dots, \NumberFRIRepetitions$:
        \begin{itemize}
            \item Set $s_j^{(0)} = s_j$.
            \item For every folding round $i = 1, \dots, \NumberFRIFoldings$:
                \begin{itemize}
                    \item Set $s_j^{(i)} := {(s_j^{(i-1)})}^{\numberoffunctions_i} $.
                    \item Query $\foldfunction(f_{i-1}, {\numberoffunctions_i}, \verifiermessage_{i})(s_j^{(i)})$. This involves querying $f_{i-1}$ at all the points $x \in \Block(s_j^{(i)})$.
                    \item Assert that $\foldfunction(f_{i-1},{\numberoffunctions_i}, \verifiermessage_{i})(s_j^{(i)}) = f_i(s_j^{(i)})$.
                \end{itemize}
        \end{itemize}
    \end{enumerate}
-/
/-- Get the final oracle function at round k (the last folding round).
    If num_foldings = 0, returns f_0. Otherwise returns T.f (num_foldings - 1). -/
def FRI_final_oracle {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (f_0 : P.D_0 → F)
    (T : FRITranscript P) : FRI_domain P P.num_foldings → F :=
  if h : P.num_foldings = 0 then
    fun x =>
      have hx : x.val ∈ P.D_0 := by
        have := x.property
        simp only [FRI_domain, h] at this
        exact this
      f_0 ⟨x.val, hx⟩
  else
    fun x =>
      have hi : P.num_foldings - 1 < P.num_foldings := Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos
      -- T.f ⟨k-1, hi⟩ expects element of FRI_domain P ((k-1)+1) = FRI_domain P k
      have h_idx : P.num_foldings = (P.num_foldings - 1) + 1 := by omega
      have hx' : x.val ∈ FRI_domain P ((P.num_foldings - 1) + 1) := by rw [← h_idx]; exact x.property
      T.f ⟨P.num_foldings - 1, hi⟩ ⟨x.val, hx'⟩

/-- Get the oracle function at round i (for i : Fin (num_foldings + 1)).
    Round 0 returns f_0, rounds 1..k return T.f (i-1). -/
def FRI_f {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (f_0 : P.D_0 → F)
    (T : FRITranscript P) (i : Fin (P.num_foldings + 1)) : FRI_domain P i → F :=
  if h0 : i.val = 0 then
    fun x =>
      have hx : x.val ∈ P.D_0 := by
        have := x.property
        simp only [FRI_domain, h0] at this
        exact this
      f_0 ⟨x.val, hx⟩
  else
    have hi : i.val - 1 < P.num_foldings := by omega
    fun x =>
      have h_idx : i.val = (i.val - 1) + 1 := by omega
      have hx' : x.val ∈ FRI_domain P ((i.val - 1) + 1) := by rw [← h_idx]; exact x.property
      T.f ⟨i.val - 1, hi⟩ ⟨x.val, hx'⟩

/-- The verifier accepts if the final function is a codeword and all local fold checks pass for the sampled query points. -/
def FRI_verifier_accepts {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (f_0 : P.D_0 → F)
    (T : FRITranscript P) : Prop :=
  let final_check := FRI_final_oracle P f_0 T ∈ FRI_code P P.num_foldings
  let local_checks := ∀ (j : Fin P.q_rep) (i : Fin P.num_foldings),
    FRI_local_check P f_0 T (T.s j) i
  final_check ∧ local_checks

/-
We will now \emph{color} the graph to reflect the verifier's observations and its eventual output.
Roughly, our coloring therefore considers all such paths and marks them as $\Red$ if any of the verifier's assertions fail, and $\Green$ otherwise.
-/
lemma FRI_domain_step_prop {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (i : ℕ) (h : i < P.num_foldings) (x : F) (hx : x ∈ FRI_domain P i) :
    x ^ (P.m ⟨i, h⟩) ∈ FRI_domain P (i + 1) := by
  rw [FRI_domain]
  simp [h]
  unfold pow_domain
  exact Finset.mem_image_of_mem _ hx

/-- Helper lemma: D_{i+1} = D_i^{m_{i+1}} -/
lemma FRI_domain_succ_eq {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (i : ℕ) (h : i < P.num_foldings) :
    FRI_domain P (i + 1) = pow_domain (FRI_domain P i) (P.m ⟨i, h⟩) := by
      rw [FRI_domain]; simp [h]

/-- Helper lemma: d_{i+1} = d_i / m_{i+1} -/
lemma FRI_degree_succ_eq {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (i : ℕ) (h : i < P.num_foldings) :
    FRI_degree P (i + 1) = FRI_degree P i / P.m ⟨i, h⟩ := by
      rw [FRI_degree]; simp [h]

/-
the $\Green$ nodes in the graph correspond to subsets $W_i$ of the evaluation domains $\evaldomain_i$ where the $\foldfunction$ function was applied honestly, that is
\(
    \restrictedfun{f_i}{W_i} = \restrictedfun{\foldfunction(f_{i-1}, \numberoffunctions_i, \verifiermessage)}{W_i}.
\)
-/

/-- The proximity bound for the Powers proximity generator.

B(ρ) = (1 + ρ)/2

This bound is proven in prior work (not formalized here).

**Reference:** Lemma 2.5 (page 4) citing proven bounds from [ArnonCFY24a]. -/
noncomputable def PowersBound (ρ : ℝ) : ℝ := (1 + ρ) / 2

/-- Definitions of delta_star and error functions for FRI round-by-round soundness -/
def FRI_delta_star (bound : ℝ) (delta : ℝ) : ℝ :=
  min delta (1 - bound)

def FRI_error_fold (P : FRIParameters F) (bound : ℝ) (errorstar : ℕ → ℝ → ℝ) (i : Fin P.num_foldings) (delta : ℝ) : ℝ :=
  errorstar (P.m i) (FRI_delta_star bound delta)

def FRI_error_query (P : FRIParameters F) (bound : ℝ) (delta : ℝ) : ℝ :=
  (1 - FRI_delta_star bound delta) ^ P.q_rep

/-- The error function for the Powers proximity generator.

err*(C, m, δ) = ((m - 1) · d) / (ρ · |F|)

where C = RS[F, L, d] has rate ρ = d/|L|.

This error bound is proven in prior work (not formalized here). It bounds the
probability of the bad event for mutual correlated agreement.

**Reference:** Lemma 2.5 (page 4) citing proven bounds from [ArnonCFY24a]. -/
noncomputable def PowersError {F : Type*} [Fintype F] (m : ℕ) (d : ℕ) (ρ : ℝ) : ℝ :=
  ((m - 1 : ℝ) * d) / (ρ * Fintype.card F)

/-- Cast of C_{i+1} to the type expected by FoldingBadEvent -/
def FRI_code_cast {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (i : ℕ) (h : i < P.num_foldings) :
    Submodule F ({ x // x ∈ pow_domain (FRI_domain P i) (P.m ⟨i, h⟩) } → F) :=
  let e : { x // x ∈ pow_domain (FRI_domain P i) (P.m ⟨i, h⟩) } ≃ { x // x ∈ FRI_domain P (i + 1) } :=
    Equiv.subtypeEquiv (Equiv.refl F) (fun x => by
      have h_domain_succ : FRI_domain P (i + 1) = pow_domain (FRI_domain P i) (P.m ⟨i, h⟩) := by
        apply FRI_domain_succ_eq P i h;
      simp [h_domain_succ])
  (FRI_code P (i + 1)).map (LinearEquiv.funCongrLeft F F e)

/-
Helper function to extend a function defined on a domain to the whole field by setting it to 0 outside the domain.
-/
/-- Helper to extend a function on a domain to the whole field by zero -/
def extend_by_zero {F : Type*} [Field F] [DecidableEq F] (D : Finset F) (f : D → F) : F → F :=
  fun x => if h : x ∈ D then f ⟨x, h⟩ else 0

/-
Lemma: If $S \subseteq D_i$, then $S^{m_i} \subseteq D_{i+1}$.
-/
lemma FRI_pow_domain_subset {F : Type*} [Field F] [DecidableEq F] (P : FRIParameters F) (i : ℕ) (h : i < P.num_foldings) (S : Finset F) (hS : S ⊆ FRI_domain P i) :
    pow_domain S (P.m ⟨i, h⟩) ⊆ FRI_domain P (i + 1) := by
  intro z hz
  rw [pow_domain] at hz
  rcases (Finset.mem_image.mp hz) with ⟨x, hx, rfl⟩
  apply FRI_domain_step_prop P i h x
  apply hS hx

/-
We define the bad event for the folding lemma, which corresponds to the existence of a large set $S$ where the folded function agrees with a codeword, but the original function does not agree with any codeword on $S$.
-/
/-- The bad event for the folding lemma -/
def Folding_Bad_Event {F : Type*} [Field F] [DecidableEq F]
  (D : Finset F) (m : ℕ) (d : ℕ) (f : D → F) (alpha : F) (delta : ℝ) : Prop :=
  ∃ (S : Finset F),
    S ⊆ D ∧
    let D_next := pow_domain D m
    let S_next := pow_domain S m
    (S_next.card : ℝ) ≥ (1 - delta) * (D_next.card : ℝ) ∧
    (∃ (u : D_next → F), u ∈ reedSolomon D_next (d / m) ∧
      ∀ z, z ∈ S_next →
        Fold D m (extend_by_zero D f) alpha z =
          extend_by_zero D_next u z) ∧
    (∀ (v : D → F), v ∈ reedSolomon D d →
      ¬ ∀ x, x ∈ S → extend_by_zero D f x = extend_by_zero D v x)

/-- A proximity generator is a function that takes a size m and returns a probability mass function over vectors of length m.

Used to generate random coefficients for linear combinations in mutual correlated agreement.

**Reference:** Definition 2.2 (page 3). -/
def ProximityGenerator (F : Type*) [Field F] [DecidableEq F] := (m : ℕ) → PMF (Fin m → F)

/-- The bad event for mutual correlated agreement.

The bad event occurs when:
- There exists a large set S ⊆ L with |S| ≥ (1 - δ) · |L|
- The linear combination ∑ r_j · f_j agrees with some codeword u ∈ C on S
- But at least one f_i does not agree with any codeword on S

**Reference:** Definition 2.2 (page 3-4). -/
def BadEvent {F : Type*} [Field F] [DecidableEq F] {L : Type*} [Fintype L]
    (C : Submodule F (L → F)) (m : ℕ) (f : Fin m → (L → F)) (δ : ℝ) (r : Fin m → F) : Prop :=
  ∃ S : Finset L, (S.card : ℝ) ≥ (1 - δ) * (Fintype.card L : ℝ) ∧
    (∃ u ∈ C, ∀ x ∈ S, u x = ∑ j, r j * f j x) ∧
    (∃ i : Fin m, ∀ u' ∈ C, ∃ x ∈ S, u' x ≠ f i x)

/-- The Powers proximity generator.

Powers(m; r) := (1, r, r², ..., r^{m-1}) for uniform random r ∈ F.

**Reference:** Definition 2.4 (page 4). -/
def powersGenerator {F : Type*} [Field F] [DecidableEq F] [Fintype F] [Nonempty F] : ProximityGenerator F :=
  fun _m => (PMF.uniformOfFintype F).map (fun r i => r ^ (i : ℕ))

/-- Mutual correlated agreement property.

A proximity generator Gen has mutual correlated agreement for code C with proximity
bound B and error err* if for all functions f_1, ..., f_m and all δ ∈ [0, 1 - B),
the probability of the bad event is bounded by err*(C, m, δ).

This is the key property used to prove FRI's folding soundness.

**Reference:** Definition 2.2 (page 3-4). -/
def MutualCorrelatedAgreement {F : Type*} [Field F] [DecidableEq F] [MeasurableSpace F] [DiscreteMeasurableSpace F] {L : Type*} [Fintype L]
    (Gen : ProximityGenerator F)
    (C : Submodule F (L → F))
    (bound : ℝ)
    (errorstar : ℕ → ℝ → ℝ) : Prop :=
  ∀ (m : ℕ) (f : Fin m → (L → F)) (δ : ℝ),
    0 ≤ δ → δ < 1 - bound →
    (Gen m).toMeasure {r | BadEvent C m f δ r} ≤ ENNReal.ofReal (errorstar m δ)

/-
We define functions $f_1,\dots,f_m\colon \evaldomain^\numberoffunctions \rightarrow \FF$ so that $\foldfunction(f, \numberoffunctions, r) = \sum_{i=1}^\numberoffunctions r^{i-1} f_i$.
Recall the polynomials $\poly{p}_{f,z}$ as defined in \cref{def:foldfunction}. We let $f_i$ be the function that maps $z$ to the $i$-th coefficient of $\poly{p}_{f,z}$.
-/
/-- The i-th component of the folding decomposition of f -/
def folding_component {F : Type*} [Field F] [DecidableEq F] (D : Finset F) (m : ℕ) (f : F → F) (i : Fin m) (z : F) : F :=
  (Lagrange.interpolate (Block D m z) id f).coeff i

/-
The size of a block is at most $m$, because the elements are roots of $X^m - z$.
-/
lemma card_block_le_m {F : Type*} [Field F] [DecidableEq F] (D : Finset F) (m : ℕ) (z : F) (hm : m > 0) :
    (Block D m z).card ≤ m := by
      have h_roots : (Block D m z).card ≤ (Polynomial.roots (Polynomial.X ^ m - Polynomial.C z)).toFinset.card := by
        refine Finset.card_le_card ?_;
        intro x hx;
        simp_all +decide [ Block ];
        exact ne_of_apply_ne Polynomial.natDegree ( by rw [ Polynomial.natDegree_X_pow_sub_C ] ; aesop );
      exact h_roots.trans ( le_trans ( Multiset.toFinset_card_le _ ) ( le_trans ( Polynomial.card_roots' _ ) ( by erw [ Polynomial.natDegree_X_pow_sub_C ] ) ) )

/-
The components of the folding decomposition as functions on the next domain.
-/
/-- The components of the folding decomposition as functions on the next domain -/
def folding_components {F : Type*} [Field F] [DecidableEq F] (D : Finset F) (m : ℕ) (f : F → F) : Fin m → (pow_domain D m → F) :=
  fun i z => folding_component D m f i (z : F)

/-
The degree of the interpolating polynomial on a block is less than $m$.
-/
lemma degree_interpolate_lt_m {F : Type*} [Field F] [DecidableEq F] (D : Finset F) (m : ℕ) (hm : m > 0) (f : F → F) (z : F) :
    (Lagrange.interpolate (Block D m z) id f).degree < m := by
      refine' lt_of_le_of_lt ( Polynomial.degree_sum_le _ _ ) _;
      rw [ Finset.sup_lt_iff ];
      · intro b hb;
        by_cases h : f b = 0 <;> simp_all +decide [ Lagrange.degree_basis ];
        · exact WithBot.bot_lt_coe m;
        · exact lt_of_lt_of_le ( Nat.sub_lt ( Finset.card_pos.mpr ⟨ b, hb ⟩ ) zero_lt_one ) ( card_block_le_m D m z hm );
      · exact WithBot.bot_lt_coe m

/-
We define functions $f_1,\dots,f_m\colon \evaldomain^\numberoffunctions \rightarrow \FF$ so that $\foldfunction(f, \numberoffunctions, r) = \sum_{i=1}^\numberoffunctions r^{i-1} f_i$.
-/
lemma fold_eq_sum_components {F : Type*} [Field F] [DecidableEq F] (D : Finset F) (m : ℕ) (hm : m > 0) (f : F → F) (alpha : F) (z : F) :
    Fold D m f alpha z = ∑ i : Fin m, (alpha ^ (i : ℕ)) * folding_component D m f i z := by
      rw [Fold]
      generalize_proofs at *;
      rw [ Polynomial.eval_eq_sum_range' ];
      rw [ Finset.sum_range, Finset.sum_congr rfl ] ; intros ; ring!;
      have h_deg : Polynomial.degree (Lagrange.interpolate (Block D m z) id f) < m := by
        exact degree_interpolate_lt_m D m hm f z;
      contrapose! h_deg;
      rw [ Polynomial.degree_eq_natDegree ] <;> aesop

/-
Helper lemma: sum over Fin m equals sum over range m with terms reordered.
-/
lemma sum_fin_eq_sum_range_poly {R : Type*} [CommSemiring R] (m : ℕ) (c : ℕ → R) (x : R) :
    ∑ i : Fin m, x ^ (i : ℕ) * c i = ∑ i ∈ Finset.range m, c i * x ^ i := by
      simp +decide only [mul_comm, Finset.sum_range]

/-
The bad event for Lemma 5.1 (Folding soundness): there exists a large set S such
that S^m agrees with C1 via folding, but S does not agree with C0.

This is when folding fails to preserve agreement sets.
-/
def FoldingBadEvent {F : Type*} [Field F] [DecidableEq F]
    (D : Finset F) (m : ℕ) (C0 : Submodule F (D → F)) (C1 : Submodule F (pow_domain D m → F))
    (f : F → F) (delta : ℝ) (r : F) : Prop :=
  ∃ S : Finset F, S ⊆ D ∧
    let S_next := pow_domain S m
    (S_next.card : ℝ) ≥ (1 - delta) * (pow_domain D m).card ∧
    (∃ u' ∈ C1, ∀ z ∈ S_next, Fold D m f r z = if h : z ∈ pow_domain D m then u' ⟨z, h⟩ else 0) ∧
    (∀ u ∈ C0, ¬ ∀ x ∈ S, (if h : x ∈ D then u ⟨x, h⟩ else 0) = f x)

/-
We define a function to reconstruct a polynomial from its components $P(X) = \sum P_i(X^m) X^i$ and prove that if $\deg(P_i) < d/m$, then $\deg(P) < d$.
-/

/-- Construct a polynomial P from components P_i such that P(X) = sum P_i(X^m) * X^i -/
def poly_from_components {F : Type*} [Semiring F] (m : ℕ) (P_i : Fin m → Polynomial F) : Polynomial F :=
  ∑ i : Fin m, (P_i i).comp (Polynomial.X ^ m) * Polynomial.X ^ (i : ℕ)

/-- Degree bound for reconstructed polynomial -/
lemma degree_reconstruct_poly_lt {F : Type*} [Field F] [DecidableEq F] (m : ℕ) (d : ℕ) (p : Fin m → Polynomial F)
    (h : ∀ i, (p i).degree < d / m) :
    (poly_from_components m p).degree < d := by
      refine' lt_of_le_of_lt ( Polynomial.degree_sum_le _ _ ) ( Finset.sup_lt_iff _ |>.2 _ );
      · exact WithBot.bot_lt_coe d;
      · intro i _;
        by_cases hi : p i = 0 <;> simp_all +decide;
        · exact WithBot.bot_lt_coe _;
        · refine' lt_of_le_of_lt ( add_le_add_right ( Polynomial.degree_le_natDegree ) _ ) _;
          rw [ Polynomial.natDegree_comp, Polynomial.natDegree_X_pow ];
          exact_mod_cast ( by nlinarith [ Nat.div_mul_le_self d m, show ( Polynomial.natDegree ( p i ) : ℕ ) < d / m from by simpa [ Polynomial.degree_eq_natDegree hi ] using h i, Fin.is_lt i ] : ( Polynomial.natDegree ( p i ) : ℕ ) * m + i < d )

/-- The degree of poly_from_components is less than d if the components have degree less than d/m -/
lemma degree_poly_from_components_lt {F : Type*} [Field F] [DecidableEq F] (m : ℕ) (d : ℕ) (hm : m > 0) (hd : d ≥ m)
    (P_i : Fin m → Polynomial F)
    (h_deg : ∀ i, (P_i i).degree < d / m) :
    (poly_from_components m P_i).degree < d := by
  rw [poly_from_components]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff]
  · intro i hi
    have h_deg_i := h_deg i
    by_cases hP_i : P_i i = 0 <;> simp_all +decide [ Polynomial.degree_eq_natDegree ];
    · exact WithBot.bot_lt_coe _;
    · rw [ Polynomial.degree_eq_natDegree ];
      · rw [ Polynomial.natDegree_comp, Polynomial.natDegree_X_pow ] ; norm_cast ; nlinarith [ Nat.div_mul_le_self d m, Fin.is_lt i ];
      · rw [ Ne.eq_def, Polynomial.comp_eq_zero_iff ] ; aesop
  · exact WithBot.bot_lt_coe d

/-- Evaluation of poly_from_components at y is sum P_i(y^m) * y^i -/
lemma eval_poly_from_components {F : Type*} [CommSemiring F] (m : ℕ) (P_i : Fin m → Polynomial F) (y : F) :
    (poly_from_components m P_i).eval y = ∑ i : Fin m, (P_i i).eval (y ^ m) * y ^ (i : ℕ) := by
      simp +decide [ poly_from_components, Polynomial.eval_finset_sum ]

/-
We define a function to reconstruct a function from its components $f(x) = \sum f_i(x^m) x^i$.
-/
/-- Reconstruct a function from its components -/
def reconstruct_func {F : Type*} [Field F] [DecidableEq F] (m : ℕ) (u : Fin m → F → F) (x : F) : F :=
  ∑ i : Fin m, u i (x ^ m) * x ^ (i : ℕ)

/-
Reconstruction preserves code membership.
-/
lemma reconstruct_func_in_code {F : Type*} [Field F] [DecidableEq F] (D : Finset F) (m : ℕ) (d : ℕ)
    (u : Fin m → F → F) (hu : ∀ i, (pow_domain D m : Set F).restrict (u i) ∈ reedSolomon (pow_domain D m) (d / m)) :
    (D : Set F).restrict (reconstruct_func m u) ∈ reedSolomon D d := by
      choose y hy hy' using hu;
      refine' ⟨ ∑ i, Polynomial.comp ( y i ) ( Polynomial.X ^ m ) * Polynomial.X ^ ( i : ℕ ), _, _ ⟩;
      · have := @degree_reconstruct_poly_lt;
        specialize @this F _ _ m d y ; simp_all +decide [ Polynomial.mem_degreeLT ];
        convert this using 1;
      · ext x;
        simp_all +decide [ pow_domain, evalOn ];
        exact Finset.sum_congr rfl fun i _ => by have := congr_fun ( hy' i ) ⟨ ( x : F ) ^ m, Finset.mem_image_of_mem _ x.2 ⟩ ; aesop;

/-
$f(y) = \sum_{i=0}^{m-1} f_i(y^m) y^i$.
-/
lemma reconstruction_from_components {F : Type*} [Field F] [DecidableEq F] (D : Finset F) (m : ℕ) (hm : m > 0) (f : F → F) (y : F) (hy : y ∈ D) :
    f y = ∑ i : Fin m, folding_component D m f i (y ^ m) * y ^ (i : ℕ) := by
      convert fold_eq_sum_components D m hm f y ( y ^ m ) using 1
      generalize_proofs at *;
      · unfold Fold;
        have h_eval : Polynomial.eval y (Lagrange.interpolate (Block D m (y ^ m)) id f) = f y := by
          simp +decide [ Lagrange.interpolate_apply ];
          rw [ Polynomial.eval_finset_sum, Finset.sum_eq_single y ] <;> simp_all +decide [ Lagrange.basis ];
          · simp +decide [ Polynomial.eval_prod, Lagrange.basisDivisor ];
            rw [ Finset.prod_eq_one fun x hx => inv_mul_cancel₀ <| sub_ne_zero_of_ne <| by aesop ] ; simp +decide;
          · intro b hb hby; rw [ Polynomial.eval_prod ] ;
            exact Or.inr ( Finset.prod_eq_zero ( Finset.mem_erase_of_ne_of_mem ( Ne.symm hby ) ( show y ∈ Block D m ( y ^ m ) from Finset.mem_filter.mpr ⟨ hy, by aesop ⟩ ) ) ( by simp +decide [ Lagrange.basisDivisor ] ) );
          · exact fun h => False.elim <| h <| Finset.mem_filter.mpr ⟨ hy, by ring ⟩;
        rw [ ← h_eval, Polynomial.eval_eq_sum_range ];
      · ac_rfl

/-
If the components agree on $S^m$, then the reconstructed function agrees on $S$.
-/
lemma reconstruction_local_agreement {F : Type*} [Field F] [DecidableEq F] (D : Finset F) (m : ℕ) (hm : m > 0)
    (f : F → F) (S : Finset F) (hS : S ⊆ D) (u : Fin m → F → F)
    (hu : ∀ i, ∀ z ∈ pow_domain S m, folding_component D m f i z = u i z) :
    ∀ y ∈ S, f y = reconstruct_func m u y := by
  intro y hy
  rw [reconstruction_from_components D m hm f y (hS hy)]
  unfold reconstruct_func
  apply Finset.sum_congr rfl
  intro i _
  rw [hu i (y ^ m)]
  apply Finset.mem_image_of_mem
  exact hy

/-
If polynomials P_i agree with the folding components of f on S^m, then the combined polynomial agrees with f on S.
-/
lemma poly_from_components_eval_eq_f {F : Type*} [Field F] [DecidableEq F]
    (D : Finset F) (m : ℕ) (hm : m > 0)
    (f : F → F) (S : Finset F) (hS : S ⊆ D)
    (P_i : Fin m → Polynomial F)
    (h_agree : ∀ i, ∀ z ∈ pow_domain S m, (P_i i).eval z = folding_component D m f i z) :
    ∀ x ∈ S, (poly_from_components m P_i).eval x = f x := by
  intro x hx
  rw [eval_poly_from_components]
  rw [reconstruction_from_components D m hm f x (hS hx)]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [h_agree]
  apply Finset.mem_image_of_mem _ hx

/-
If the folding components of f agree with codewords in C1 on S^m, then f agrees with a codeword in C0 on S.
-/
lemma folding_components_in_code_implies_f_in_code {F : Type*} [Field F] [DecidableEq F]
    (D : Finset F) (m : ℕ) (d : ℕ) (hm : m > 0) (hd : d ≥ m)
    (f : F → F) (S : Finset F) (hS : S ⊆ D)
    (u' : Fin m → (pow_domain D m → F))
    (hu' : ∀ i, u' i ∈ reedSolomon (pow_domain D m) (d / m))
    (h_agree : ∀ i, ∀ z ∈ pow_domain S m, folding_component D m f i z = if h : z ∈ pow_domain D m then u' i ⟨z, h⟩ else 0) :
    ∃ u ∈ reedSolomon D d, ∀ (x : F) (hx : x ∈ S), u ⟨x, hS hx⟩ = f x := by
      contrapose! hu'
      generalize_proofs at *;
      simp_all +decide [ reedSolomon ];
      contrapose! hu';
      choose p hp using hu';
      use poly_from_components m p;
      constructor;
      · refine' Polynomial.mem_degreeLT.mpr _;
        convert degree_poly_from_components_lt m d hm hd p _;
        exact fun i => Polynomial.mem_degreeLT.mp ( hp i |>.1 );
      · intro x hx;
        have := reconstruction_from_components D m hm f x ( hS hx );
        simp_all +decide [ evalOn, poly_from_components ];
        refine' Finset.sum_congr rfl fun i _ => _;
        rw [ h_agree i ( x ^ m ) ];
        · simp +decide [ ← hp i |>.2 ];
          exact fun h => False.elim <| h <| Finset.mem_image_of_mem _ <| hS hx;
        · exact Finset.mem_image_of_mem _ hx



end
