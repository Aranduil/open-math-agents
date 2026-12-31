import OMAReductions.R_Erdos128_erdos_128_R3_H2_R3_H1_R1_H2_R1

-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4660197def03a84a05554362258ab645190f2c98/reductions/Erdos128.erdos_128.R3.H2.R3.H1.R1.H2.R1.lean

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H2_R3_H1_R1_H2_R1.H2 := by
  intro V _ _ G _ empty card
  exact (empty (Fintype.card_pos_iff.mp (lt_trans (by decide : 0 < 10) card))).elim
