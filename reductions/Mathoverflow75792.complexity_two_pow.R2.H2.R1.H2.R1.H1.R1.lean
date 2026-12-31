import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R2_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at n = 450.
-/

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R2_H2_R1_H2_R1_H1_R1

open Mathoverflow75792

def H1 : Prop :=
  ∀ n u v a b : ℕ, 300 < n → n ≤ 450 → 126 < n → u + v = 2 ^ (n - 1) →
    Reachable (2 * u) a → Reachable (2 * v) b → a + b < 2 * n →
    a + b + 3 ≤ complexity u + complexity v + 4 → False

def H2 : Prop :=
  ∀ n u v a b : ℕ, 450 < n → n ≤ 600 → 126 < n → u + v = 2 ^ (n - 1) →
    Reachable (2 * u) a → Reachable (2 * v) b → a + b < 2 * n →
    a + b + 3 ≤ complexity u + complexity v + 4 → False

theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 n u v a b hlo hhi
  by_cases h : n ≤ 450
  · exact h1 n u v a b hlo h
  · exact h2 n u v a b (Nat.lt_of_not_ge h) hhi

end OMA.R_Mathoverflow75792_complexity_two_pow_R2_H2_R1_H2_R1_H1_R1
