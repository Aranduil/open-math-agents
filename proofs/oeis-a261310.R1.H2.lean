import OMAReductions.R_oeis_a261310_R1
import Mathlib

open OMA.S_oeis_a261310

namespace OMA.P_oeis_a261310_R1

lemma parity (n : ℕ) (hn : 1 ≤ n) : a n % 2 = n % 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [a]
    | succ n =>
      specialize ih (by omega)
      unfold a
      rw [if_neg (by omega)]
      have hg : (a (n + 1)).gcd (10 * (n + 1) + 9) % 2 ≠ 0 := by
        intro he
        have hd : 2 ∣ 10 * (n + 1) + 9 :=
          dvd_trans (Nat.dvd_of_mod_eq_zero he) (Nat.gcd_dvd_right _ _)
        omega
      omega

end OMA.P_oeis_a261310_R1

open OMA.P_oeis_a261310_R1 in
theorem OMA.solution : OMA.R_oeis_a261310_R1.H2 := by
  unfold OMA.R_oeis_a261310_R1.H2
  intro n hodd hn ha
  have hp := parity n hn
  rw [ha] at hp
  omega