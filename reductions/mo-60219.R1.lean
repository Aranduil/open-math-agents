import OMAStatements.S_mo_60219

-- Reduction mo-60219.R1 of Lower bounds on sums of S-units
-- Credit: @adavidzh

namespace OMA.R_mo_60219_R1
open OMA.S_mo_60219

/-- First half. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ), S.Nonempty → (∀ p ∈ S, p.Prime) →
      ∃ C k δ : ℝ, 0 < C ∧ 0 < k ∧ 0 < δ ∧ δ < 1 ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x : Fin (n + 1) → ℚ, (∀ i, IsSUnit S (x i)) →
          (∀ I : Finset (Fin (n + 1)), I.Nonempty → ∑ i ∈ I, x i ≠ 0) →
            C ^ (-((n : ℝ) ^ k)) * heightH S x ^ (1 - δ) < sumN S x

/-- Second half. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ), ¬ S.Nonempty → (∀ p ∈ S, p.Prime) →
      ∃ C k δ : ℝ, 0 < C ∧ 0 < k ∧ 0 < δ ∧ δ < 1 ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x : Fin (n + 1) → ℚ, (∀ i, IsSUnit S (x i)) →
          (∀ I : Finset (Fin (n + 1)), I.Nonempty → ∑ i ∈ I, x i ≠ 0) →
            C ^ (-((n : ℝ) ^ k)) * heightH S x ^ (1 - δ) < sumN S x

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_60219.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro S
  by_cases hc : S.Nonempty
  · exact @h1 S hc
  · exact @h2 S hc

end OMA.R_mo_60219_R1
