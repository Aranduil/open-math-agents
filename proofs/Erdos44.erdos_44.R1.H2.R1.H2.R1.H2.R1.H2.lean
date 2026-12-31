import OMAReductions.R_Erdos44_erdos_44_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos44.erdos_44.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos44.erdos_44.R1.H2.R1.H2.R1.H2.R1
-- Credit: @doncan-orozco
-- A finset with at least three elements is nonempty, contradicting the hypothesis.

theorem OMA.solution : OMA.R_Erdos44_erdos_44_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun _ _ hne _ hc => absurd (Finset.card_pos.mp (by omega)) hne
