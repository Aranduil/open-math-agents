import OMAReductions.R_collatz_four_block_escape_R1
import Mathlib

-- Credit: @jmillertasirio
/- Even inputs already lie outside the four odd residues. -/

theorem OMA.solution : OMA.R_collatz_four_block_escape_R1.H1 := by
  intro n hn _
  refine ⟨0, ?_⟩
  simp only [Nat.mul_zero, Function.iterate_zero_apply, Finset.mem_insert,
    Finset.mem_singleton]
  omega
