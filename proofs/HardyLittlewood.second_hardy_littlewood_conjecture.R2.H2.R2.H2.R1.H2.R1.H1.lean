import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1

-- Step HardyLittlewood.second_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction HardyLittlewood.second_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ x y : ℕ, 300 < x → x ≤ 600 → 69 ≤ y → y ^ 2 < x → x % 2 ≠ y % 2 →     19 ≤ Nat.primeCounting y → (x + y).Prime → ((x + y) % 6 = 1 ∨ (x + y) % 6 = 5) →     Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

theorem OMA.solution : OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro x y _ hx hy hsq
  exfalso
  have h : 69 ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hy 2
  omega
