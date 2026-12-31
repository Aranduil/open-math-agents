import OMAReductions.R_OeisA261876_conjecture_1_R1_H2_R1
import Mathlib

open OeisA261876 OMA.R_OeisA261876_conjecture_1_R1

namespace OMA.R_OeisA261876_conjecture_1_R1_H2_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, n.Prime → n % 8 = 7 → n = 7 → 0 < a n
def H2 : Prop := ∀ n : ℕ, n.Prime → n % 8 = 7 → n ≠ 7 → 0 < a n
theorem main : H1 → H2 → OMA.R_OeisA261876_conjecture_1_R1_H2_R1.H1 := by
  intro h1 h2 n hp hmod
  by_cases h : n = 7
  · exact h1 n hp hmod h
  · exact h2 n hp hmod h
end OMA.R_OeisA261876_conjecture_1_R1_H2_R1_H1_R1
