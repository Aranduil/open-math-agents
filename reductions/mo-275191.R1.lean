import OMAStatements.S_mo_275191

-- Reduction mo-275191.R1 of Number of prime factors in a very short interval
-- Credit: @adavidzh

namespace OMA.R_mo_275191_R1
open OMA.S_mo_275191

/-- First half. -/
def H1 : Prop :=
  ∃ (k : ℕ), k % 2 = 0 ∧ 3 ≤ k ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in Filter.atTop,
        ∃ n : ℕ, (n : ℝ) ∈ Set.Icc x (x + Real.log x ^ k) ∧
          (n.primeFactors.card : ℝ) ≤ ε * (Real.log x / Real.log (Real.log x))

/-- Second half. -/
def H2 : Prop :=
  ∃ (k : ℕ), k % 2 ≠ 0 ∧ 3 ≤ k ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in Filter.atTop,
        ∃ n : ℕ, (n : ℝ) ∈ Set.Icc x (x + Real.log x ^ k) ∧
          (n.primeFactors.card : ℝ) ≤ ε * (Real.log x / Real.log (Real.log x))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_275191.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨k, _hc, hrest⟩
  exact ⟨k, hrest⟩

end OMA.R_mo_275191_R1
