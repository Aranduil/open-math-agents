import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H3_R2_H2_R1

-- Proof of Erdos128.erdos_128.R2.H3.R5.H3.R2.H2.R1.H2.
-- Credit: @charlesbreeze
-- Credit: @adavidzh (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404908
theorem OMA.solution :
    OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R2_H2_R1.H2 := by
  intro V inst G hEmpty hn
  have hz : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun v => hEmpty ⟨v⟩⟩
  omega
