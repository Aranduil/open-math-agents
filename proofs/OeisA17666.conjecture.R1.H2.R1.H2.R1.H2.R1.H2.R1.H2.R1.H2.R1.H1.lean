import OMAReductions.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step OeisA17666.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA17666.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n k p e m : ℕ, 600 < n → n ≤ 1200 → 1 < n → Odd n → 3 ≤ k → 7 ≤ n.primeFactors.card →     k % 4 = 2 → p.Prime → p % 4 = 1 → 5 ≤ e → e % 4 = 1 → p.Coprime m →     n = p ^ e * m ^ 2 → sigma 1 n ≠ k * n

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k p e m hlo hhi _ _ _ _ _ hp hp4 he _ _ hfactor _
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  have hbound : 5 ^ 5 ≤ n := calc
    5 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left hp5 5
    _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    _ ≤ n := Nat.le_of_dvd (by omega) ⟨m ^ 2, hfactor⟩
  exact (by decide : ¬ (5 : ℕ) ^ 5 ≤ 1200) (hbound.trans hhi)
