import OMAReductions.R_Erdos470_erdos_470_parts_ii_R2_H2_R3

-- Step Erdos470.erdos_470.parts.ii.R2.H2.R3.H1: hypothesis H1 of reduction Erdos470.erdos_470.parts.ii.R2.H2.R3
-- Credit: @v3ai
-- Write r = (j*p) % d, so d*q = j*p - r with 0 < r < d. Since d*q < C = M*p + M, j ≤ M,
-- hence C - d*q = (M-j)*p + (M+r) with M + r < M + d = p, so the remainder mod p is M + r ≥ M + 1.

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_ii_R2_H2_R3.H1 := by
  intro M d j hd p q C hr hlt
  have hdiv : d * q + j * p % d = j * p := Nat.div_add_mod (j * p) d
  have hmod : j * p % d < d := Nat.mod_lt _ (by omega)
  have hC : C = M * p + M := by simp only [C]; ring
  have hj : j ≤ M := by
    by_contra h
    have : (M + 1) * p ≤ j * p := Nat.mul_le_mul_right p (by omega)
    have hp : p = M + d := rfl
    rw [add_mul, one_mul] at this
    omega
  have hjp : j * p ≤ M * p := Nat.mul_le_mul_right p hj
  have hsub : (M - j) * p = M * p - j * p := Nat.sub_mul M j p
  have hkey : C - d * q = (M - j) * p + (M + j * p % d) := by omega
  have hsmall : M + j * p % d < p := by
    have hp : p = M + d := rfl
    omega
  rw [hkey, Nat.mul_add_mod_of_lt hsmall]
  omega
