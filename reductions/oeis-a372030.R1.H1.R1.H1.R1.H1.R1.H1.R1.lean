import OMAReductions.R_oeis_a372030_R1_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 band (0, 150] at v = 75.
-/

namespace OMA.R_oeis_a372030_R1_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a372030

def H1 : Prop :=
  ∀ v : ℕ, 0 < v → v ≤ 75 → (∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) →
    (∀ n : ℕ, 0 < n → a n ≠ v) →
    ∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ ∃ m : ℕ, v < m ∧ m ≤ a k + v ∧ m ∉ terms (k - 1)

def H2 : Prop :=
  ∀ v : ℕ, 75 < v → v ≤ 150 → (∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) →
    (∀ n : ℕ, 0 < n → a n ≠ v) →
    ∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ ∃ m : ℕ, v < m ∧ m ≤ a k + v ∧ m ∉ terms (k - 1)

theorem main : H1 → H2 → OMA.R_oeis_a372030_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 v hlo hhi
  by_cases h : v ≤ 75
  · exact h1 v hlo h
  · exact h2 v (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a372030_R1_H1_R1_H1_R1_H1_R1_H1_R1
