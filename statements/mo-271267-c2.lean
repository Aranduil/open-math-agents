-- corrects: mo-271267
import Mathlib

/-!
# Undecidable equality in the universal group of a computable monoid

Source: https://mathoverflow.net/questions/271267
Credit: corrected version by @pankajarm (former edition by @AndrewG179).

The former edition gave the cross-product test for cancellative commutative
monoids. The question asks when the left adjoint on models admits decidable
equality and explicitly raises the passage from monoids to groups. This
edition gives a negative answer to the general guarantee, by a counterexample
in that very passage. Multiplication and equality in the input monoid are
computable in its given coding. The universal property specifies the free
group on that monoid, and even equality of the images of two input elements
is undecidable. A procedure comparing arbitrary group words would in
particular compare these one-letter words.
-/

namespace OMA.S_mo_271267_c2

def Universal {M G : Type} [Monoid M] [Group G] (η : M →* G) : Prop :=
  ∀ (H : Type) [Group H] (f : M →* H), ∃! g : G →* H, g.comp η = f

theorem main :
    ∃ (M : Type) (_ : Monoid M) (_ : Primcodable M) (_ : DecidableEq M),
      Computable₂ (fun a b : M => a * b) ∧
      ComputablePred (fun p : M × M => p.1 = p.2) ∧
      ∃ (G : Type) (_ : Group G) (η : M →* G), Universal η ∧
        ¬ ComputablePred (fun p : M × M => η p.1 = η p.2) := by
  sorry

end OMA.S_mo_271267_c2
