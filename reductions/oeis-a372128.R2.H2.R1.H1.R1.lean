import OMAReductions.R_oeis_a372128_R2_H2_R1

/-!
Bisect H1 band (0, 300] at m = 150.
-/

namespace OMA.R_oeis_a372128_R2_H2_R1_H1_R1

open OMA.S_oeis_a372128

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 150 → (∀ z : ℕ, m < z → (z ||| m) = z → ∃ k, a (k + 1) = z) →
    ∃ i, a (i + 1) = m

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → (∀ z : ℕ, m < z → (z ||| m) = z → ∃ k, a (k + 1) = z) →
    ∃ i, a (i + 1) = m

theorem main : H1 → H2 → OMA.R_oeis_a372128_R2_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 150
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a372128_R2_H2_R1_H1_R1
