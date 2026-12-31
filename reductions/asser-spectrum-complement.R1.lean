import OMAStatements.S_asser_spectrum_complement

-- Reduction asser-spectrum-complement.R1 of Asser's problem: is the complement of a first-order spectrum again a spectrum?
-- Credit: @adavidzh

namespace OMA.R_asser_spectrum_complement_R1
open OMA.S_asser_spectrum_complement
open FirstOrder FirstOrder.Language

/-- First half. -/
def H1 : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}), Nonempty (FirstOrder.Language.{0, 0}) → Finite L.Symbols →
      ∀ φ : L.Sentence,
        ∃ (L' : FirstOrder.Language.{0, 0}), Finite L'.Symbols ∧
          ∃ ψ : L'.Sentence,
            Spec L' ψ = {n : ℕ | 0 < n ∧ n ∉ Spec L φ}

/-- Second half. -/
def H2 : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}), ¬ Nonempty (FirstOrder.Language.{0, 0}) → Finite L.Symbols →
      ∀ φ : L.Sentence,
        ∃ (L' : FirstOrder.Language.{0, 0}), Finite L'.Symbols ∧
          ∃ ψ : L'.Sentence,
            Spec L' ψ = {n : ℕ | 0 < n ∧ n ∉ Spec L φ}

theorem main : H1 → H2 →
    type_of% @OMA.S_asser_spectrum_complement.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro L
  by_cases hc : Nonempty (FirstOrder.Language.{0, 0})
  · exact @h1 L hc
  · exact @h2 L hc

end OMA.R_asser_spectrum_complement_R1
