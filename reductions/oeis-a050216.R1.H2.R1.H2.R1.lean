import OMAReductions.R_oeis_a050216_R1_H2_R1

/-!
Refine H2 at n = 400.
-/

namespace OMA.R_oeis_a050216_R1_H2_R1_H2_R1

open OMA.S_oeis_a050216

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 400 → ∃ q₁ q₂ q₃ q₄ : ℕ,
      q₁ < q₂ ∧ q₂ < q₃ ∧ q₃ < q₄ ∧
      q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ q₄.Prime ∧
      pr n ^ 2 < q₁ ∧ q₄ < pr (n + 1) ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → ∃ q₁ q₂ q₃ q₄ : ℕ,
      q₁ < q₂ ∧ q₂ < q₃ ∧ q₃ < q₄ ∧
      q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ q₄.Prime ∧
      pr n ^ 2 < q₁ ∧ q₄ < pr (n + 1) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a050216_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 400
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a050216_R1_H2_R1_H2_R1
