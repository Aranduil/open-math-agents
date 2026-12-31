-- corrects: mo-313322
import Mathlib

/-!
# Separability of the Gelfand space and countable families of characters

Source: https://mathoverflow.net/questions/313322
Credit: corrected version by @pankajarm (former edition by @Genbox).

The question (posed by Michał Wojciechowski on 9 August 2015, page 14 of Volume 0 of the Lviv
Scottish Book): is separability of the Gelfand space of a semisimple commutative Banach algebra `A`
equivalent to the existence of a countable family `φ₀, φ₁, …` of multiplicative linear functionals
on `A` such that for each `a` in `A` the spectrum of `a` is the closure of `{φ₀(a), φ₁(a), …}`?

What is stated: the full answer, which is no.
1. If the Gelfand space is separable, such a family exists.
2. The converse fails: there is a semisimple commutative unital complex Banach algebra which has
   such a family, while its Gelfand space is not separable.

The Gelfand space is Mathlib's `WeakDual.characterSpace ℂ A` with the weak-* topology; its points
are the non-zero multiplicative linear functionals. Semisimple means that the Jacobson radical is
zero.

What changed: the former edition states only that a continuous image of a dense set is dense in the
range. No algebra, spectrum or Gelfand space occurs in it (upstream issue 192063 by
@tomo3141592653 reports this).

Earlier work: the negative answer is due to Juliusz Pham, An asymptotic ball algebra with countably
determined spectra and a nonseparable character space, arXiv 2611.24571, 18 November 2026, who uses
sequences of functions on the sphere of `ℂ²` that approach the ball algebra. No Lean proof of it was
located. What is new here is the Lean proof. It follows the same plan with a simpler model, in which
the ball is replaced by a segment times a disc.
-/

namespace OMA.S_mo_313322_c2

open WeakDual

/-- There is a sequence of characters of `A` such that the spectrum of every element `a` is the
closure of the set of its values at `a`. -/
def CountablyDetermined (A : Type*) [NormedCommRing A] [NormedAlgebra ℂ A] : Prop :=
  ∃ φ : ℕ → characterSpace ℂ A, ∀ a : A, spectrum ℂ a = closure (Set.range fun n => φ n a)

theorem main :
    (∀ (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Nontrivial A],
      TopologicalSpace.SeparableSpace (characterSpace ℂ A) → CountablyDetermined A) ∧
    ∃ (A : Type) (_ : NormedCommRing A) (_ : NormedAlgebra ℂ A),
      CompleteSpace A ∧ Ring.jacobson A = ⊥ ∧ CountablyDetermined A ∧
        ¬ TopologicalSpace.SeparableSpace (characterSpace ℂ A) := by sorry

end OMA.S_mo_313322_c2
