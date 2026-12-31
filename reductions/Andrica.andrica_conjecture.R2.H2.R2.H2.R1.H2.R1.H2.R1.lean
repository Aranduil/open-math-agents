import OMAReductions.R_Andrica_andrica_conjecture_R2_H2_R2_H2_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_Andrica_andrica_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m x : ℕ, 600 < m → m ≤ 1200 → 2 ≤ m → x % 2 = 0 → m ^ 2 ≤ x + m → x ≤ m * (m + 1) →
    (m + 1).Prime → (m + 1) ^ 2 < x + 2 * m →
    ∃ y z : ℕ, x < y ∧ y < z ∧ z < x + 2 * m ∧
      ∀ r : ℕ, r.Prime → r ≤ m → ¬ r ∣ y ∧ ¬ r ∣ z

def H2 : Prop :=
  ∀ m x : ℕ, 1200 < m → 2 ≤ m → x % 2 = 0 → m ^ 2 ≤ x + m → x ≤ m * (m + 1) →
    (m + 1).Prime → (m + 1) ^ 2 < x + 2 * m →
    ∃ y z : ℕ, x < y ∧ y < z ∧ z < x + 2 * m ∧
      ∀ r : ℕ, r.Prime → r ≤ m → ¬ r ∣ y ∧ ¬ r ∣ z

theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 m x hlo
  by_cases h : m ≤ 1200
  · exact h1 m x hlo h
  · exact h2 m x (Nat.lt_of_not_ge h)

end OMA.R_Andrica_andrica_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1
