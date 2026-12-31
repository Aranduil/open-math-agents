import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R2
import Mathlib

-- Credit: @weed1231

open Real in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R2.H1 :=
  fun x y δ hx _ h => by
    have := log_pos hx
    rw [sub_eq_add_neg, ← log_exp (-δ), add_comm, ← log_mul (exp_pos _).ne' this.ne']
    exact log_le_log (mul_pos (exp_pos _) this)
      (by rw [← log_rpow (by linarith)]; exact log_le_log (rpow_pos_of_pos (by linarith) _) h)
