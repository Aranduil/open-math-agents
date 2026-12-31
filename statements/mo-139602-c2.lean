-- corrects: mo-139602
import Mathlib

/-!
Source: https://mathoverflow.net/questions/139602
Credit: E. B. Dynkin, Sufficient statistics and extreme points, Ann. Probab. 6 (1978) 705-730
(the decomposition on standard spaces); D. T. H. Worm and S. C. Hille, Ergodic decompositions
associated with regular Markov operators on Polish spaces, Ergodic Theory Dynam. Systems 31
(2011) 571-597 (Corollary 5.4.9, Theorem 5.4.11 and Corollary 5.4.12 of Chapter 5 of Worm's
Leiden thesis, 2010). Claimed here: only the complete Lean formalization, not the mathematics
and not a first solution.

Earlier work. PythonProgrammer77 answered the question in writing in a comment on upstream review
issue 236942 (27 December 2026, 12:34 UTC, commit b1fad115ac78), with one step in Lean; that step
is his. The authors of the four pieces of this proof and its reader did not open that answer or
his files; only the coordinator looked at his README headings and his 34-line Lean file, to check
for a complete proof. This statement comes from the MathOverflow question and the site's review,
and the proof was made from the older sources above. Lean results nearby, for one measurable map
or under compactness: google-deepmind/formal-papers, commit 73c76b4ba558,
PaperLib/Dynamics/Ergodic/FoliatedMinimal.lean
(ProbabilityTheory.exists_isKernelSemigroupErgodic_of_exists_invariant, an ergodic measure for
weakly Feller kernels when an invariant measure lives on a compact set),
PaperLib/Probability/Ergodic/MarkovErgodic.lean
(ProbabilityTheory.Kernel.Invariant.ergodic_shift_markovChainLaw_tfae, equivalent forms of
ergodicity) and PaperLib/Probability/Ergodic/ErgodicDecomposition.lean (the decomposition for one
map, ae_ergodic_ergodicComponentKernel); TauCetiProject/TauCeti, commit 1ed31474a31e,
TauCeti/Probability/Ergodic/Decomposition.lean (MeasurePreserving.ae_ergodic_ergodicComponentKernel);
lacey-gatech/CantorSzemeredi, commit 72fcda80efa0, CantorSzemeredi/Proof/ErgodicDecomposition.lean
(fibre, the conditional kernel on the almost invariant sets, and exists_countable_piSystem). The
route of this proof was chosen after looking at that file: its last step, conditional measures
made ergodic through a countable generating family, is the same argument, written here for a
Markov kernel; no code was copied. No complete Lean proof of this statement was found in upstream
issues and pull requests or in these libraries on 30 December 2026.

The problem text says: Can we deduce the existence of an ergodic measure if we know that an
invariant measure exists, but the state space is noncompact? ... Can we deduce that an ergodic
invariant measure exists? (And can we deduce the existence of two distinct ergodic invariant
measures from the existence of two distinct invariant measures?)

The merged statement formalized only the compact Krein-Milman lemma.

Readings of the question, one per line:
- invariant measure means invariant probability measure, since Krein-Milman and ergodicity
  are about probability measures; the state space is Polish (complete and separable);
- the Markov operator is the one given by a transition kernel κ, f ↦ (x ↦ ∫ f d(κ x)), as the
  question's Markov chain corresponding to P needs (not every Markov operator on bounded
  functions is of this kind, Worm's thesis, Section 3.3).
Stated here:
1. every invariant probability measure gives an ergodic invariant probability measure;
2. two distinct invariant probability measures give two distinct ergodic ones;
3. the ergodic decomposition behind both: an invariant probability measure μ is the mixture
   μ = ∫ η x dμ(x) of a Markov kernel η whose values are μ-almost surely ergodic.

Ergodic means invariant, probability, and every set A that is invariant up to μ-null sets
(κ x A = 1_A x for μ-almost every x) has measure 0 or 1. This is equivalent to the definition
by strictly invariant sets (Worm and Hille, Lemma 5.4.2).
-/

namespace OMA.S_mo_139602_c2

open MeasureTheory ProbabilityTheory

/-- `A` is invariant for the kernel `κ` up to `μ`-null sets. -/
def InvSet {X : Type*} [MeasurableSpace X] (κ : Kernel X X) (μ : Measure X) (A : Set X) : Prop :=
  MeasurableSet A ∧ ∀ᵐ x ∂μ, κ x A = A.indicator 1 x

/-- `ν` is an ergodic invariant probability measure of `κ`. -/
def IsErgodic {X : Type*} [MeasurableSpace X] (κ : Kernel X X) (ν : Measure X) : Prop :=
  IsProbabilityMeasure ν ∧ κ.Invariant ν ∧ ∀ A, InvSet κ ν A → ν A = 0 ∨ ν A = 1

theorem main : ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] (κ : Kernel X X) [IsMarkovKernel κ],
    (∀ μ : Measure X, IsProbabilityMeasure μ → κ.Invariant μ → ∃ ν, IsErgodic κ ν) ∧
    (∀ μ₁ μ₂ : Measure X, IsProbabilityMeasure μ₁ → IsProbabilityMeasure μ₂ →
      κ.Invariant μ₁ → κ.Invariant μ₂ → μ₁ ≠ μ₂ →
      ∃ ν₁ ν₂, IsErgodic κ ν₁ ∧ IsErgodic κ ν₂ ∧ ν₁ ≠ ν₂) ∧
    (∀ μ : Measure X, IsProbabilityMeasure μ → κ.Invariant μ →
      ∃ η : Kernel X X, IsMarkovKernel η ∧ μ.bind η = μ ∧ ∀ᵐ x ∂μ, IsErgodic κ (η x)) := by
  sorry

end OMA.S_mo_139602_c2
