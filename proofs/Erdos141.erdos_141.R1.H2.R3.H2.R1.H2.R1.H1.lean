import OMAReductions.R_Erdos141_erdos_141_R1_H2_R3_H2_R1_H2_R1

-- Step Erdos141.erdos_141.R1.H2.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos141.erdos_141.R1.H2.R3.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ (k : ℕ), k % 2 = 0 → k % 2 ≠ 0 → 11 ≤ k → ∀ a M : ℕ, 0 < M →     (∀ q : ℕ, q.Prime → q ∣ M → ∀ i < k, ¬ q ∣ a + i * k.factorial) →     ∃ p : ℕ, M < p ∧ p ≡ a [MOD M] ∧ ∀ i < k, (p + i * k.factorial).Prime

theorem OMA.solution : OMA.R_Erdos141_erdos_141_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro k he ho
  exact (ho he).elim
