import OMAReductions.R_Erdos70_erdos_70_R2_H2_R1_H2_R3_H2_R1

-- Step Erdos70.erdos_70.R2.H2.R1.H2.R3.H2.R1.H2: hypothesis H2 of reduction Erdos70.erdos_70.R2.H2.R1.H2.R3.H2.R1
-- Credit: @doncan-orozco
-- The ordinal β witnesses that Ordinal is nonempty, contradicting the hypothesis.

theorem OMA.solution : OMA.R_Erdos70_erdos_70_R2_H2_R1_H2_R3_H2_R1.H2 :=
  fun β _ hβ => absurd ⟨β⟩ hβ
