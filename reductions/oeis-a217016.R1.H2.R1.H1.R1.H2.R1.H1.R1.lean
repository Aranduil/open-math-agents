import OMAReductions.R_oeis_a217016_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (305, 610] at n = 457.
-/

namespace OMA.R_oeis_a217016_R1_H2_R1_H1_R1_H2_R1_H1_R1

open scoped BigOperators
open OMA.S_oeis_a217016 OMA.R_oeis_a217016_R1

def H1 : Prop :=
  ∀ n : ℕ, 305 < n → n ≤ 457 → ∀ r ∈ S n,
    2 ∣ r → ¬ r.Prime → ¬ ((r - 1).Prime ∧ (r + 1).Prime) →
    ¬ ((∏ k ∈ Finset.range n, Nat.nth Nat.Prime k) ∣ r) →
    (∃ q : ℕ, q.Prime ∧ q ∣ r ∧ prime n < q) →
    r ≤ (∏ k ∈ Finset.range n, Nat.nth Nat.Prime k) ^ (2 * (Nat.nth Nat.Prime n - 1)) →
    (n = 5 → r < 840) →
    ∃ r' ∈ S n, r' < r

def H2 : Prop :=
  ∀ n : ℕ, 457 < n → n ≤ 610 → ∀ r ∈ S n,
    2 ∣ r → ¬ r.Prime → ¬ ((r - 1).Prime ∧ (r + 1).Prime) →
    ¬ ((∏ k ∈ Finset.range n, Nat.nth Nat.Prime k) ∣ r) →
    (∃ q : ℕ, q.Prime ∧ q ∣ r ∧ prime n < q) →
    r ≤ (∏ k ∈ Finset.range n, Nat.nth Nat.Prime k) ^ (2 * (Nat.nth Nat.Prime n - 1)) →
    (n = 5 → r < 840) →
    ∃ r' ∈ S n, r' < r

theorem main : H1 → H2 → OMA.R_oeis_a217016_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 457
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a217016_R1_H2_R1_H1_R1_H2_R1_H1_R1
