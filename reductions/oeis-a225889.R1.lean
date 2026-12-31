import OMAStatements.S_oeis_a225889

-- Reduction oeis-a225889.R1 of A225889: Least prime pm such that n = pm-p{m-1}+...+(-1)^(m-k)*pk for some 0<k<m, where p_j denotes the j-th prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a225889_R1
open OMA.S_oeis_a225889

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n →
    (∃ k m : ℕ, 0 < k ∧ k < m ∧ alt k m = n ∧ (pr m : ℝ) ≤ 2 * n + 2.2 * Real.sqrt n) ∧
    (Odd n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ alt k m = n ∧ (pr m : ℝ) ≤ n + 4.6 * Real.sqrt n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n →
    (∃ k m : ℕ, 0 < k ∧ k < m ∧ alt k m = n ∧ (pr m : ℝ) ≤ 2 * n + 2.2 * Real.sqrt n) ∧
    (Odd n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ alt k m = n ∧ (pr m : ℝ) ≤ n + 4.6 * Real.sqrt n)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a225889.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a225889_R1
