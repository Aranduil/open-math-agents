import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1

/-!
Refine H2 at x = 1200.
-/

namespace OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1

open scoped Nat.Prime

def H1 : Prop :=
  ∀ x y : ℕ, 600 < x → x ≤ 1200 → 69 ≤ y → y ^ 2 < x → x % 2 ≠ y % 2 →
    19 ≤ Nat.primeCounting y → (x + y).Prime → ((x + y) % 6 = 1 ∨ (x + y) % 6 = 5) →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

def H2 : Prop :=
  ∀ x y : ℕ, 1200 < x → 69 ≤ y → y ^ 2 < x → x % 2 ≠ y % 2 →
    19 ≤ Nat.primeCounting y → (x + y).Prime → ((x + y) % 6 = 1 ∨ (x + y) % 6 = 5) →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

theorem main : H1 → H2 → OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 x y hlo
  by_cases h : x ≤ 1200
  · exact h1 x y hlo h
  · exact h2 x y (Nat.lt_of_not_ge h)

end OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1
