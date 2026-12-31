import OMAReductions.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2_H2_R1_H2_R1

/-!
Refine H2 at n = 4000001200.
-/

namespace OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1

open MeasureTheory
open OeisA160324
open OeisA160324

def H1 : Prop :=
  ∀ n : ℕ, 2000000600 < n → n ≤ 4000001200 → (6*n+1)%35∈[1,4,9,11,16,29] →
    ∃ x a b : ℤ, 6*(n:ℤ)+1=6*x^2+a^2+3*b^2 ∧ a%3=2 ∧ -1≤a+3*b ∧
      (|a-b|=1 ∨ |a-b|%4=3)

def H2 : Prop :=
  ∀ n : ℕ, 4000001200 < n → (6*n+1)%35∈[1,4,9,11,16,29] →
    ∃ x a b : ℤ, 6*(n:ℤ)+1=6*x^2+a^2+3*b^2 ∧ a%3=2 ∧ -1≤a+3*b ∧
      (|a-b|=1 ∨ |a-b|%4=3)

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 4000001200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1
