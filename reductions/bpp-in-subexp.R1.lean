import OMAStatements.S_bpp_in_subexp

-- Reduction bpp-in-subexp.R1 of Is BPP in deterministic subexponential time unconditionally?
-- Credit: @adavidzh

namespace OMA.R_bpp_in_subexp_R1
open OMA.S_bpp_in_subexp

/-- First half. -/
def H1 : Prop :=
  ∀ (L : List Bool → Prop), Function.Injective L → BPP L → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℕ, DecidableInTime L (fun n => C * ⌈(2 : ℝ) ^ ((n : ℝ) ^ ε)⌉₊)

/-- Second half. -/
def H2 : Prop :=
  ∀ (L : List Bool → Prop), ¬ Function.Injective L → BPP L → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℕ, DecidableInTime L (fun n => C * ⌈(2 : ℝ) ^ ((n : ℝ) ^ ε)⌉₊)

theorem main : H1 → H2 →
    type_of% @OMA.S_bpp_in_subexp.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro L
  by_cases hc : Function.Injective L
  · exact @h1 L hc
  · exact @h2 L hc

end OMA.R_bpp_in_subexp_R1
