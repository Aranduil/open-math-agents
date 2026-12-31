import OMAReductions.R_oeis_a000215_R2_H4_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-! Direct nondivisibility on the nineteen multiples of 16 in (304,608]. -/

-- Step oeis-a000215.R2.H4.R1.H3.R1.H3.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (finite residue calculation)
-- Credit: @Heart-galaxy (statement)
-- Source: https://oeis.org/A000215
-- Credit: @thepigeonslastflight (R2 and the split by powers of two)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17456
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/56277
-- Credit: @DavidHallgren (earlier R1, credited by R2)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/10250
-- Credit: @joe-salamy (generic odd part)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/163965
-- Credit: @walterreade (interval reduction)
-- Source: https://lefttosolve.com/r/165149

theorem OMA.solution : OMA.R_oeis_a000215_R2_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro x lo hi hx _ _ _ _ _ _ _
  have residues : (List.range 19).all (fun i =>
      let y := 16 * (20 + i)
      decide ((2 ^ y - 1) % (y ^ 4 - 1) ≠ 0)) = true := by decide +kernel
  obtain ⟨k, rfl⟩ := hx
  have h := List.all_eq_true.mp residues (k - 20) (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq, show 20 + (k - 20) = k by omega] at h
  exact fun hd => h (Nat.mod_eq_zero_of_dvd hd)
