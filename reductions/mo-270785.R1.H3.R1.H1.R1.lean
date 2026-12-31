import OMAReductions.R_mo_270785_R1_H3_R1

/-!
Bisect H1 at r = 150.
-/

namespace OMA.R_mo_270785_R1_H3_R1_H1_R1

open Polynomial Finset

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 150 → 5 ≤ r → ∀ (a : ℕ → ℤ), a 0 = 1 →
    (∀ n, a (n + 1) = -∑ k ∈ Finset.range (min n (r - 1) + 1), (n.choose k : ℤ) * a (n - k)) →
    ∀ n, r < n → (∀ q : ℕ, q.Prime → q ∣ n * (n - 1) * (n - 3) * (n - 4) → q ≤ r) → a n ≠ 0

def H2 : Prop :=
  ∀ r : ℕ, 150 < r → r ≤ 300 → 5 ≤ r → ∀ (a : ℕ → ℤ), a 0 = 1 →
    (∀ n, a (n + 1) = -∑ k ∈ Finset.range (min n (r - 1) + 1), (n.choose k : ℤ) * a (n - k)) →
    ∀ n, r < n → (∀ q : ℕ, q.Prime → q ∣ n * (n - 1) * (n - 3) * (n - 4) → q ≤ r) → a n ≠ 0

theorem main : H1 → H2 → OMA.R_mo_270785_R1_H3_R1.H1 := by
  intro h1 h2 r hhi
  by_cases h : r ≤ 150
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_270785_R1_H3_R1_H1_R1
