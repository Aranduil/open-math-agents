import OMAReductions.R_oeis_a372030_R1_H1_R1_H2_R1

/-!
Bisect H1 band (0, 300] at v = 150.
-/

namespace OMA.R_oeis_a372030_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a372030

def H1 : Prop :=
  ∀ v : ℕ, 0 < v → v ≤ 150 → (∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) →
    (∀ n : ℕ, 0 < n → a n ≠ v) →
    (∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ ∃ m : ℕ, v < m ∧ m ≤ a k + v ∧ m ∉ terms (k - 1)) →
    ∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ a k + v ∉ terms (k - 1)

def H2 : Prop :=
  ∀ v : ℕ, 150 < v → v ≤ 300 → (∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) →
    (∀ n : ℕ, 0 < n → a n ≠ v) →
    (∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ ∃ m : ℕ, v < m ∧ m ≤ a k + v ∧ m ∉ terms (k - 1)) →
    ∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ a k + v ∉ terms (k - 1)

theorem main : H1 → H2 → OMA.R_oeis_a372030_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 v hlo hhi
  by_cases h : v ≤ 150
  · exact h1 v hlo h
  · exact h2 v (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a372030_R1_H1_R1_H2_R1_H1_R1
