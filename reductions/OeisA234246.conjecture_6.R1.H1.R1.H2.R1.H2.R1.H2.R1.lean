import OMAReductions.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1228.
-/

namespace OMA.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Nat

def H1 : Prop :=
  ∀ n : ℕ, 614 < n → n ≤ 1228 → Even n →
    n ∉ (([10, 12, 24, 26, 34, 50, 60, 68, 128, 142, 186, 312] : List ℕ) ++
      [18, 66, 88, 120, 122, 140, 200, 204, 206, 264, 272, 294, 302,
      326, 394, 660, 666, 680, 866, 1062, 1322, 1622, 1748, 2222]) →
    ∃ v m : ℕ, Odd v ∧ v < n ∧ (n - v).Prime ∧
      (v - v.totient) + 1 + m * (m + 1) = n

def H2 : Prop :=
  ∀ n : ℕ, 1228 < n → Even n →
    n ∉ (([10, 12, 24, 26, 34, 50, 60, 68, 128, 142, 186, 312] : List ℕ) ++
      [18, 66, 88, 120, 122, 140, 200, 204, 206, 264, 272, 294, 302,
      326, 394, 660, 666, 680, 866, 1062, 1322, 1622, 1748, 2222]) →
    ∃ v m : ℕ, Odd v ∧ v < n ∧ (n - v).Prime ∧
      (v - v.totient) + 1 + m * (m + 1) = n

theorem main : H1 → H2 → OMA.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1228
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1_H2_R1_H2_R1
