import OMAReductions.R_oeis_a349937_R1
import Mathlib.Tactic.Linarith

theorem OMA.solution : OMA.R_oeis_a349937_R1.H1 := by
  unfold OMA.R_oeis_a349937_R1.H1
  intro k heven hk hodd
  exfalso
  obtain ⟨j, hj⟩ := hodd
  first | omega | linarith | simp_all | decide | norm_num
