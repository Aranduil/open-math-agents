import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Use the exact cubic remainder at each block's rational center. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro I _ A T L Z hMass hEmpty hCubic b
  classical
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hCubic
  by_cases hA : A i = 0
  · simp [hA, hEmpty i hA]
  · have hPos : (0 : ℚ) < A i := by exact_mod_cast Nat.pos_of_ne_zero hA
    have hMassQ : (L : ℚ)*A i ≤ T i := by exact_mod_cast hMass i
    let m : ℚ := (T i : ℚ)/A i
    have hm : (L : ℚ) ≤ m := (le_div_iff₀ hPos).2 hMassQ
    have hT : (T i : ℚ) = m*A i := (div_mul_cancel₀ _ hPos.ne').symm
    have hGap := mul_nonneg (mul_nonneg hPos.le (sub_nonneg.mpr hm)) (sq_nonneg (m-b i))
    rw [hT]
    calc
      _ = (A i : ℚ)*(3*b i^2*m-2*b i^3+(2*b i+L)*(m-b i)^2) := by
        field_simp
      _ ≤ (A i : ℚ)*m^3 := by linarith only [show
          (A i : ℚ)*m^3-(A i : ℚ)*(3*b i^2*m-2*b i^3+(2*b i+L)*(m-b i)^2)
            = (A i : ℚ)*(m-L)*(m-b i)^2 by ring, hGap]
      _ = _ := by
        field_simp
