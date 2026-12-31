import OMAReductions.R_oeis_a338139_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 3000.
-/

namespace OMA.R_oeis_a338139_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1500 < n → n ≤ 3000 → n % 2 = 1 →
    (¬ ∃ b z w : ℕ, ((∃ r : ℕ, b = 4 ^ r) ∨ b = 2 ∨ b = 5 ∨ b = 10) ∧
      n = b + z ^ 2 + w ^ 2) →
    ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k

def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → n % 2 = 1 →
    (¬ ∃ b z w : ℕ, ((∃ r : ℕ, b = 4 ^ r) ∨ b = 2 ∨ b = 5 ∨ b = 10) ∧
      n = b + z ^ 2 + w ^ 2) →
    ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k

theorem main : H1 → H2 → OMA.R_oeis_a338139_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 3000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a338139_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
