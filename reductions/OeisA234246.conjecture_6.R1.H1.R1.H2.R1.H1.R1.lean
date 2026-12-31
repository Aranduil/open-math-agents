import OMAReductions.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1

/-!
Bisect H1 band (7, 307] at n = 157.
-/

namespace OMA.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1_H1_R1

open Nat

def H1 : Prop :=
  ∀ n : ℕ, 7 < n → n ≤ 157 → Even n →
    n ∉ (([10, 12, 24, 26, 34, 50, 60, 68, 128, 142, 186, 312] : List ℕ) ++
      [18, 66, 88, 120, 122, 140, 200, 204, 206, 264, 272, 294, 302,
      326, 394, 660, 666, 680, 866, 1062, 1322, 1622, 1748, 2222]) →
    ∃ v m : ℕ, Odd v ∧ v < n ∧ (n - v).Prime ∧
      (v - v.totient) + 1 + m * (m + 1) = n

def H2 : Prop :=
  ∀ n : ℕ, 157 < n → n ≤ 307 → Even n →
    n ∉ (([10, 12, 24, 26, 34, 50, 60, 68, 128, 142, 186, 312] : List ℕ) ++
      [18, 66, 88, 120, 122, 140, 200, 204, 206, 264, 272, 294, 302,
      326, 394, 660, 666, 680, 866, 1062, 1322, 1622, 1748, 2222]) →
    ∃ v m : ℕ, Odd v ∧ v < n ∧ (n - v).Prime ∧
      (v - v.totient) + 1 + m * (m + 1) = n

theorem main : H1 → H2 → OMA.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 157
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1_H1_R1
