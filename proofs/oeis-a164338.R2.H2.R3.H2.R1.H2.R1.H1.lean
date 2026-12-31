import OMAReductions.R_oeis_a164338_R2_H2_R3_H2_R1_H2_R1
import Mathlib

open OMA.S_oeis_a164338

-- Step oeis-a164338.R2.H2.R3.H2.R1.H2.R1.H1.
-- Every y with 0 < y <= 10 has at most 2 decimal digits, so the hypothesis
-- that y has at least 241 digits cannot hold.

theorem OMA.solution : OMA.R_oeis_a164338_R2_H2_R3_H2_R1_H2_R1.H1 := by
  intro y k hpos hle hpair hnz hlen hstretch
  have hy : y < 100 := by omega
  have hlen2 : (Nat.digits 10 y).length ≤ 2 := by
    have := Nat.digits_length_le_iff (b := 10) (k := 2) (by decide) y
    exact this.mpr (by norm_num; exact hy)
  omega
