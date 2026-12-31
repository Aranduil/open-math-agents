import OMAReductions.R_oeis_a236397_R1
import Mathlib.Tactic.Linarith

theorem OMA.solution : OMA.R_oeis_a236397_R1.H2 := by
  unfold OMA.R_oeis_a236397_R1.H2
  intro n hodd heven
  exfalso
  obtain ⟨k, hk⟩ := heven
  first | omega | linarith | simp_all | decide | norm_num
