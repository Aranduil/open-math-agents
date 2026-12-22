import OMAReductions.R_oeis_a151750_R1_H2_R1
import Mathlib

theorem OMA.solution :
    OMA.R_oeis_a151750_R1_H2_R1.H1 := by
  have hcheck : ∀ n ∈ Finset.range 3501,
      (∀ d ∈ Nat.digits 3 n, 2 * d < 3) → (∀ d ∈ Nat.digits 5 n, 2 * d < 5) →
      (∀ d ∈ Nat.digits 7 n, 2 * d < 7) → (∀ d ∈ Nat.digits 11 n, 2 * d < 11) →
      n = 0 ∨ n = 1 ∨ n = 3160 := by
    decide +kernel
  intro n hle
  exact hcheck n (Finset.mem_range.mpr (by omega))
