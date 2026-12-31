import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R2_H2_R1

-- Step LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R2.H2.R1.H2: hypothesis H2 of reduction LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R2.H2.R1
-- Credit: @doncan-orozco
-- An empty vertex type has 0 vertices, which contradicts 5 ≤ Fintype.card V.

theorem OMA.solution : OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R2_H2_R1.H2 := by
  intro V _ _ G _ hV h5
  have : IsEmpty V := not_nonempty_iff.mp hV
  rw [Fintype.card_eq_zero] at h5
  omega
