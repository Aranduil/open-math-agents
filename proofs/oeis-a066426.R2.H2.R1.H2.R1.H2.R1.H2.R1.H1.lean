import OMAReductions.R_oeis_a066426_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a066426.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a066426.R2.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ o : ℕ, 600 < o → o ≤ 1200 → Squarefree o → o % 6 = 5 →     (∀ p ∈ o.primeFactors, p % 6 = 5 ∧ (5 ∣ o → p % 5 ≠ 1)) →     ((5 ∣ o ∧ 373 ≤ o.primeFactors.card ∧ 10 ^ 1263 < o) ∨       (¬5 ∣ o ∧ 514 ≤ o.primeFactors.card ∧ 10 ^ 1752 < o)) →     (((o + 3) / 2).Prime ∨ ((o + 15) / 2).Prime) →     2 * o.totient + 3 ≠ o

theorem OMA.solution : OMA.R_oeis_a066426_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro o _ ho _ _ _ h
  rcases h with ⟨_, _, h₅⟩ | ⟨_, _, h₀⟩
  · have hbound : 1200 ≤ (10 : ℕ) ^ 1263 := by decide +kernel
    exact (not_lt_of_ge (ho.trans hbound) h₅).elim
  · have hbound : 1200 ≤ (10 : ℕ) ^ 1752 := by decide +kernel
    exact (not_lt_of_ge (ho.trans hbound) h₀).elim
