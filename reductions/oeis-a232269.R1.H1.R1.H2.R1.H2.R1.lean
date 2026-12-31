import OMAReductions.R_oeis_a232269_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 8000.
-/

namespace OMA.R_oeis_a232269_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 4000 < n → n ≤ 8000 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * n + 1 ∧ Nat.Prime (x ^ 3 + y ^ 2) ∧
      Nat.Prime (x ^ 2 + y ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 8000 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * n + 1 ∧ Nat.Prime (x ^ 3 + y ^ 2) ∧
      Nat.Prime (x ^ 2 + y ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a232269_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 8000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a232269_R1_H1_R1_H2_R1_H2_R1
