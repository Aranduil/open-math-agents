import OMAReductions.R_wp_do_the_ulam_numbers_have_a_positive_density_c2_R1
import Mathlib

-- Credit: @jmillertasirio
/- Consecutive terms increase, from the two initial values onward. -/

theorem OMA.solution : OMA.R_wp_do_the_ulam_numbers_have_a_positive_density_c2_R1.H2 := by
  rintro u hinj ⟨h0, h1, hnext⟩
  have h : StrictMono u := by
    apply strictMono_nat_of_lt_succ
    intro n
    cases n with
    | zero => simp [h0, h1]
    | succ k => exact (hnext (k + 2) (by omega)).1.1
  exact (hinj h.injective).elim
