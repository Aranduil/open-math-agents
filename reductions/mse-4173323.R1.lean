import OMAStatements.S_mse_4173323

namespace OMA.R_mse_4173323_R1

open OMA.S_mse_4173323

def H1 : Prop :=
  ∀ a b : ℝ, 0 < b → b < a → 0 < ellipsePerimeter a b

def H2 : Prop :=
  ∀ a b : ℝ, 0 < b → b < a → ellipsePerimeter a b ≤ 2 * Real.pi * a

def H3 : Prop :=
  ∃ a b : ℚ, 0 < b ∧ b < a ∧
    0 < ellipsePerimeter a b ∧ ellipsePerimeter a b ≤ 2 * Real.pi * (a : ℝ) ∧
    ∃ α β : ℝ, IsAlgebraic ℚ α ∧ IsAlgebraic ℚ β ∧
      ellipsePerimeter a b = α * Real.pi ^ β

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_4173323.main := by
  intro _h1 _h2 h3
  obtain ⟨a, b, hb, hba, _hpos, _hle, rest⟩ := h3
  exact ⟨a, b, hb, hba, rest⟩

end OMA.R_mse_4173323_R1
