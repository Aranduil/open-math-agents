import OMAReductions.R_oeis_a256174_R1_H2_R1_H2_R2_H1_R1

-- Step oeis-a256174.R1.H2.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a256174.R1.H2.R1.H2.R2.H1.R1
-- Credit: @Cameron-Lyons
theorem OMA.solution : OMA.R_oeis_a256174_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro b _ u g
  have h : ∀ t ≤ 10, ¬∀ p < 12, ∀ e < 4, Nat.Prime p → p^e ∣ t*(t+1) → p^e < t := by decide +kernel
  exact (h b u λ p _ e _ ↦ g p e).elim
