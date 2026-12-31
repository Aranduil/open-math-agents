import OMAReductions.R_oeis_a007366_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a007366.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a007366.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 600 < n → n ≤ 1200 → n.Coprime 30 → Squarefree n → 10 ^ 10807 < n →     ¬ ∀ p : ℕ, p.Prime → (p ∣ n ↔ 5 < p ∧ p - 1 ∣ 200 * n)

theorem OMA.solution : OMA.R_oeis_a007366_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hle _ _ hgt
  have hpow : (10 : ℕ) ^ 4 ≤ 10 ^ 10807 :=
    Nat.pow_le_pow_right (by decide) (by decide)
  exact (Nat.not_lt_of_ge (hle.trans ((by decide : 1200 ≤ 10 ^ 4).trans hpow)) hgt).elim
