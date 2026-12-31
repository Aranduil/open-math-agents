import OMAReductions.R_oeis_a351338_R4

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a351338_R4_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 9 = 4 →
    ∃ m x y z : ℕ, z ≤ m ∧ (n : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 9 = 4 →
    ∃ m x y z : ℕ, z ≤ m ∧ (n : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3)

theorem main : H1 → H2 → OMA.R_oeis_a351338_R4.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a351338_R4_H1_R1
