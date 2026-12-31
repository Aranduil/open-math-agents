import OMAReductions.R_oeis_a160198_R1
import Mathlib

open OMA.S_oeis_a160198

theorem OMA.solution : OMA.R_oeis_a160198_R1.H1 := by
  intro n he hn
  refine ⟨1, Or.inl ?_⟩
  change f (2 * n + 1) < 2 * n + 1
  unfold f oddPart
  rw [show (2 * n + 1) / 2 = n by omega]
  have hv : 1 ≤ padicValNat 2 (3 * n + 2) :=
    one_le_padicValNat_of_dvd (by omega) (by omega)
  have hd : 2 ≤ 2 ^ padicValNat 2 (3 * n + 2) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hv
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 ^ padicValNat 2 (3*n+2))).mpr
  exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left (2*n+1) hd)
