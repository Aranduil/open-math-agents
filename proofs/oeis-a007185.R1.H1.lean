import OMAReductions.R_oeis_a007185_R1
import Mathlib

-- Credit: @jmillertasirio
/- Every even modulus has a common divisor with ten. -/

theorem OMA.solution : OMA.R_oeis_a007185_R1.H1 := by
  intro m he _ hc
  have h : 2 ∣ Nat.gcd m 10 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero he) (by decide)
  rw [hc.gcd_eq_one] at h
  exact (by decide : ¬ (2 : ℕ) ∣ 1) h |>.elim
