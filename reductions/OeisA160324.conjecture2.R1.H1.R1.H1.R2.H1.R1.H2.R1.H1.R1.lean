import OMAReductions.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2_H1_R1_H2_R1

/-!
Bisect H1 band (1000000300, 2000000600] at n = 1500000450.
-/

namespace OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1

open MeasureTheory
open OeisA160324
open OeisA160324

def H1 : Prop :=
  ∀ n : ℕ, 1000000300 < n → n ≤ 1500000450 → (6*n+1)%35∈[0,14,15,21,25,30] →
    ∃ x a b : ℤ, 6*(n:ℤ)+1=6*x^2+a^2+3*b^2 ∧ a%3=2 ∧ -1≤a+3*b ∧
      (|a-b|=1 ∨ |a-b|%4=3)

def H2 : Prop :=
  ∀ n : ℕ, 1500000450 < n → n ≤ 2000000600 → (6*n+1)%35∈[0,14,15,21,25,30] →
    ∃ x a b : ℤ, 6*(n:ℤ)+1=6*x^2+a^2+3*b^2 ∧ a%3=2 ∧ -1≤a+3*b ∧
      (|a-b|=1 ∨ |a-b|%4=3)

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 1500000450
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1
