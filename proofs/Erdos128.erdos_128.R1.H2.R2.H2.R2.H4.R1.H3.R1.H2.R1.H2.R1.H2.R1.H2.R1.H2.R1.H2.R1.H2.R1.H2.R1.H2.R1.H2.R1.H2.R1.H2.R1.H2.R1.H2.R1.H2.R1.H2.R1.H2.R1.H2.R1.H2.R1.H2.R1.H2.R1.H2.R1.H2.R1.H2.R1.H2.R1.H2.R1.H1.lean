import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! A square gives an affine lower bound for each quadratic block term. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro I _ A T L Z hEmpty hQuadratic b r hb
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hQuadratic b)
  by_cases hA : A i = 0
  · simp [hA, hEmpty i hA]
  · have hPos : (0 : ℚ) < A i := by exact_mod_cast Nat.pos_of_ne_zero hA
    have hScale : 0 ≤ 2*b i+L := by
      have hbi : 0 ≤ b i := hb i
      positivity
    have hSquare := sq_nonneg ((T i : ℚ)-(b i+r i)*A i)
    have hLe : r i*(2*T i-(2*b i+r i)*A i) ≤ ((T i : ℚ)-b i*A i)^2/A i := by
      apply (le_div_iff₀ hPos).2
      linarith only [show
        ((T i : ℚ)-b i*A i)^2-r i*(2*T i-(2*b i+r i)*A i)*A i =
          ((T i : ℚ)-(b i+r i)*A i)^2 by ring, hSquare]
    have hScaled := mul_le_mul_of_nonneg_left hLe hScale
    linarith only [hScaled, show
      (2*b i+(L : ℚ))*r i*(2*T i-(2*b i+r i)*A i) =
        (2*b i+L)*(r i*(2*T i-(2*b i+r i)*A i)) by ring,
      show (2*b i+(L : ℚ))*((T i : ℚ)-b i*A i)^2/A i =
        (2*b i+L)*(((T i : ℚ)-b i*A i)^2/A i) by rw [mul_div_assoc]]
