import OMAReductions.R_oeis_a234515_R1_H1_R1_H1_R1

/-!
Refine H2 at m = 300.
-/

namespace OMA.R_oeis_a234515_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a234515

def H1 : Prop :=
  ∀ m n : ℕ, 150 < m → m ≤ 300 → m ≤ 300 → 2 ≤ m → 2 ≤ n → (∀ i j : ℕ, 0 < i → 0 < j → m ^ i ≠ n ^ j) → k m ≠ k n

def H2 : Prop :=
  ∀ m n : ℕ, 300 < m → m ≤ 300 → 2 ≤ m → 2 ≤ n → (∀ i j : ℕ, 0 < i → 0 < j → m ^ i ≠ n ^ j) → k m ≠ k n

theorem main : H1 → H2 → OMA.R_oeis_a234515_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 m n hlo
  by_cases h : m ≤ 300
  · exact h1 m n hlo h
  · exact h2 m n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a234515_R1_H1_R1_H1_R1_H2_R1
