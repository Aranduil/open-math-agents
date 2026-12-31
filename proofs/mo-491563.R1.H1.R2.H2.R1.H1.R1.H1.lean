import OMAReductions.R_mo_491563_R1_H1_R2_H2_R1_H1_R1

-- Step mo-491563.R1.H1.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction mo-491563.R1.H1.R2.H2.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ n b e : ℕ, n ≤ 150 → 2187 < n → 3 ≤ b → ¬ 2 ∣ b → ¬ 5 ∣ b →     3 ≤ e → e.Prime → e < n →     (∀ p k a r : ℕ, p.Prime → p ≤ n → 0 < k → 0 < a → r < p^k → n = a*p^k+r →       p ∣ a * centralTrinomial a → p ∣ a * centralTrinomial (a-1) →       p ∣ centralTrinomial a * centralTrinomial r → p^2 ∣ centralTrinomial a * centralTrinomial r) →     centralTrinomial n ≠ b^e

theorem OMA.solution : OMA.R_mo_491563_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro x
  repeat' (first | (exfalso; omega) | (exfalso; linarith) | intro _)
