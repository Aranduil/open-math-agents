import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R2_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R2_H2_R1_H1_R1

open Mathoverflow75792

def H1 : Prop :=
  ∀ n u v a b : ℕ, n ≤ 150 → 126 < n → u + v = 2 ^ (n - 1) →
    Reachable (2 * u) a → Reachable (2 * v) b → a + b < 2 * n →
    a + b + 3 ≤ complexity u + complexity v + 4 → False

def H2 : Prop :=
  ∀ n u v a b : ℕ, 150 < n → n ≤ 300 → 126 < n → u + v = 2 ^ (n - 1) →
    Reachable (2 * u) a → Reachable (2 * v) b → a + b < 2 * n →
    a + b + 3 ≤ complexity u + complexity v + 4 → False

theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R2_H2_R1.H1 := by
  intro h1 h2 n u v a b hhi
  by_cases h : n ≤ 150
  · exact h1 n u v a b h
  · exact h2 n u v a b (Nat.lt_of_not_ge h) hhi

end OMA.R_Mathoverflow75792_complexity_two_pow_R2_H2_R1_H1_R1
