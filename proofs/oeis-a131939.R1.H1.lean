import OMAReductions.R_oeis_a131939_R1
import Mathlib
-- Step oeis-a131939.R1.H1: hypothesis H1 of reduction oeis-a131939.R1
-- Credit: @shanyao114

def W : List ℕ := [0, 27, 18, 63, 8, 45, 12, 20, 130, 138, 154, 52, 30, 561, 78, 1194, 1930, 4277, 292,
  5343, 26353]

theorem OMA.solution : OMA.R_oeis_a131939_R1.H1 := fun n h1 h2 => by
  obtain ⟨a, b, c⟩ := ((by decide +kernel : ∀ n ≤ 20, n < 1 ∨ ((W.getD n 0).primeFactorsList.length = 3 ∧
    (W.getD n 0 + n).primeFactorsList.length = 3 ∧
      ∀ i < n, 0 < i → (W.getD n 0 + i).primeFactorsList.length ≠ 3)) n h2).resolve_left (by omega)
  refine ⟨_, a, b, fun j h3 h4 => ?_⟩
  have := c (j - W.getD n 0) (by omega) (by omega)
  rw [Nat.add_sub_cancel' h3.le] at this
  exact this
