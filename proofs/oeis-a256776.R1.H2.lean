import OMAReductions.R_oeis_a256776_R1
import Mathlib.Data.Set.Finite.Basic

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A256776
-- This transfer does not require equidistribution of the three admissible classes.

theorem OMA.solution : OMA.R_oeis_a256776_R1.H2 := by
  intro h
  let f := fun m : ℕ => (10 * m + 1)^2 + 256
  have hf : StrictMono f := by
    intro m n hmn
    change (10 * m + 1)^2 + 256 < (10 * n + 1)^2 + 256
    exact Nat.add_lt_add_right (Nat.pow_lt_pow_left (by omega) (by decide)) _
  apply (h.image hf.injective.injOn).mono
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨hm, 10 * m + 1, rfl⟩
