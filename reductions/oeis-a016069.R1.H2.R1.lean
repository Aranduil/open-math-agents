import OMAReductions.R_oeis_a016069_R1
import Mathlib
namespace OMA.R_oeis_a016069_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 100 < n → n = 101 → OMA.S_oeis_a016069.a n = ((n - 1) % 3 + 1) * 10 ^ ((n + 2) / 3 - 7)
def H2 : Prop := ∀ n : ℕ, 100 < n → n ≠ 101 → OMA.S_oeis_a016069.a n = ((n - 1) % 3 + 1) * 10 ^ ((n + 2) / 3 - 7)
theorem main : H1 → H2 → OMA.R_oeis_a016069_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 101
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a016069_R1_H2_R1
