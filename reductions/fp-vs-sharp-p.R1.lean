import OMAStatements.S_fp_vs_sharp_p

-- Reduction fp-vs-sharp-p.R1 of FP versus #P
-- Credit: @adavidzh

namespace OMA.R_fp_vs_sharp_p_R1
open OMA.S_fp_vs_sharp_p

/-- First half. -/
def H1 : Prop :=
  ∀ (V : List Bool → Bool) (p : Polynomial ℕ), Function.Injective V → PolyTimeBool V →
    ∃ g : List Bool → List Bool, PolyTimeFun g ∧
      ∀ x, g x = Nat.bits (countWitnesses V p x)

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : List Bool → Bool) (p : Polynomial ℕ), ¬ Function.Injective V → PolyTimeBool V →
    ∃ g : List Bool → List Bool, PolyTimeFun g ∧
      ∀ x, g x = Nat.bits (countWitnesses V p x)

theorem main : H1 → H2 →
    type_of% @OMA.S_fp_vs_sharp_p.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V p
  by_cases hc : Function.Injective V
  · exact @h1 V p hc
  · exact @h2 V p hc

end OMA.R_fp_vs_sharp_p_R1
