import OMAStatements.S_tcs500_1020_polynomial_length_constant_query_locally

-- Reduction tcs500-1020-polynomial-length-constant-query-locally.R1 of Polynomial-length constant-query locally decodable codes
-- Credit: @adavidzh

namespace OMA.R_tcs500_1020_polynomial_length_constant_query_locally_R1
open OMA.S_tcs500_1020_polynomial_length_constant_query_locally

/-- First half. -/
def H1 : Prop :=
  ∃ (q : ℕ), q % 2 = 0 ∧ ∃ (C d δ : ℝ), 1 ≤ q ∧ 1 ≤ C ∧ 1 ≤ d ∧ 0 < δ ∧ δ < 1 / 2 ∧
    ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, k ≤ n ∧ (n : ℝ) ≤ C * (k : ℝ) ^ d ∧
      ∃ enc : (Fin k → Bool) → (Fin n → Bool), Function.Injective enc ∧
        ∀ i, LocallyDecodes enc q δ i

/-- Second half. -/
def H2 : Prop :=
  ∃ (q : ℕ), q % 2 ≠ 0 ∧ ∃ (C d δ : ℝ), 1 ≤ q ∧ 1 ≤ C ∧ 1 ≤ d ∧ 0 < δ ∧ δ < 1 / 2 ∧
    ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, k ≤ n ∧ (n : ℝ) ≤ C * (k : ℝ) ^ d ∧
      ∃ enc : (Fin k → Bool) → (Fin n → Bool), Function.Injective enc ∧
        ∀ i, LocallyDecodes enc q δ i

theorem main : H1 → H2 →
    type_of% @OMA.S_tcs500_1020_polynomial_length_constant_query_locally.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨q, _hc, hrest⟩
  exact ⟨q, hrest⟩

end OMA.R_tcs500_1020_polynomial_length_constant_query_locally_R1
