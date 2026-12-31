import OMAReductions.R_oeis_a336744_c2_R1

/-!
# The universal fixed-point cycle `Orb b 1` in A336744 (`R1.H1`)

For every base `b >= 2`, `Nat.digits b 1 = [1]`, so `Ssq b 1 = 1 ^ 2 = 1`.
Hence `1` is a periodic point of `Ssq b` with period `1`, giving `Orb b 1 ∈ Cycles b`.
-/

open OMA.S_oeis_a336744_c2

theorem OMA.solution : OMA.R_oeis_a336744_c2_R1.H1 := by
  intro b hb
  refine ⟨1, ⟨le_rfl, 1, le_rfl, ?_⟩, rfl⟩
  simp only [Function.iterate_one, Ssq]
  rw [Nat.digits_of_lt b 1 (by omega) (by omega)]
  simp
