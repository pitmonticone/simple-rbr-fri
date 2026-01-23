/-
# SimpleRbrFri - Main Entry Point for FRI Formalization

This file serves as the main entry point for the FRI (Fast Reed-Solomon Interactive Oracle Proofs)
formalization following the simplified round-by-round soundness proof.

Lean version: leanprover/lean4:v4.24.0
Mathlib version: f897ebcf72cd16f89ab4577d0c826cd14afaafc7

## Module Structure

The FRI formalization follows mathlib conventions with modules organized by topic:

1. **SimpleRbrFri.Core** - Core FRI definitions and basic properties
   - Basic definitions (relDistance, IsFoldable, Block, Fold)
   - FRI protocol structure (FRIParameters, FRITranscript)
   - Verification predicates (FRI_local_check, FRI_fold_check)
   - Bad events and soundness framework

2. **SimpleRbrFri.State** - State definitions and canonical bad events
   - State tracking (FRI_State)
   - Canonical distance bounds (FRI_distance_star with slack term)
   - Canonical bad event definitions (FRI_BadEvent, FRI_Is_Large_Subset)
   - Query phase definitions (FRI_W, FRI_BadQuery_Points)
   - Domain size properties (FRI_Domain_Size_Property)

3. **SimpleRbrFri.FoldingSoundness** - Folding phase soundness (Lemma 5.1)
   - Folding event analysis
   - Component closeness lemmas
   - MCA (Mutual Correlated Agreement) connections
   - Main theorem: FRI_folding_soundness

4. **SimpleRbrFri.QuerySoundness** - Query phase analysis (Claim 5.3)
   - Query phase agreement propagation (FRI_W_large_propagation)
   - Agreement at rounds (FRI_agreement_at_round, FRI_agreement_propagation)
   - Green set properties
   - W set size bounds
   - Main theorem: FRI_query_soundness

5. **SimpleRbrFri.Soundness** - Main FRI Round-by-Round Soundness (Theorem 5.2)
   - State transition properties
   - Query probability analysis
   - State transition probabilities
   - **Main theorem: FRI_RBR_Soundness** ⭐

6. **SimpleRbrFri.Completeness** - Honest prover and completeness proof
   - Honest prover algorithm (FRI_honest_fold, FRI_honest_transcript)
   - Completeness lemmas
   - Main theorem: FRI_Perfect_Completeness

## Usage

To use the FRI formalization, simply import this file:
```lean
import SimpleRbrFri
```

This will give you access to all FRI definitions, lemmas, and theorems.

## Main Results

The key results available after importing this file include:

- **FRI_RBR_Soundness**: The main round-by-round soundness theorem (Theorem 5.2) ⭐
- **FRI_folding_soundness**: Folding round soundness (Lemma 5.1)
- **FRI_query_soundness**: Query round soundness (Claim 5.3)
- **FRI_Perfect_Completeness**: Perfect completeness of the FRI protocol
- **folding_preserves_agreement**: Agreement preservation under folding (Lemma 4.9)

-/

-- Import all SimpleRbrFri modules in dependency order
import SimpleRbrFri.Core
import SimpleRbrFri.State
import SimpleRbrFri.FoldingSoundness
import SimpleRbrFri.QuerySoundness
import SimpleRbrFri.Soundness
import SimpleRbrFri.Completeness

set_option linter.mathlibStandardSet false

/-!
## Quick Reference

Here are some key definitions and theorems available:

### Core Definitions
- `FRIParameters`: FRI protocol parameters
- `FRITranscript`: Full protocol execution trace
- `FRI_domain`: Evaluation domains at each round
- `FRI_code`: Reed-Solomon codes at each round

### Soundness Framework
- `FRI_State`: State function for round-by-round soundness
- `FRI_distance_star`: Distance bound with slack term (δ* = min{δ, 1-B(ρ)-1/|L₀|})
- `FRI_BadEvent`: Bad event for folding rounds

### Main Theorems
- `FRI_RBR_Soundness`: Round-by-round soundness (Theorem 5.2)
- `FRI_folding_soundness`: Folding soundness (Lemma 5.1)
- `FRI_query_soundness`: Query soundness (Claim 5.3)
- `powers_generator_proven_security_bounds`: Powers generator security (Lemma 4.9)

### Utility Functions
- `relDistance`: Fractional Hamming distance
- `Fold`: Folding operation for functions
- `Block`: Preimage of m-th power map

-/
