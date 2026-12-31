import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Choose integer block weights proportional to the mean degree in each block. -/

open scoped BigOperators
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro I _ _ A T Z hEmpty hMoment
  classical
  let a (i : I) := max 1 (A i)
  have ha (i : I) : 0 < a i := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let r := ∏ i, a i
  let b (i : I) := (∏ j ∈ univ.erase i, a j) * T i
  have hr : 0 < r := Finset.prod_pos fun i _ => ha i
  have hScale (i : I) : b i * a i = r * T i := by
    have hProd := Finset.prod_erase_mul (s := (univ : Finset I)) a (mem_univ i)
    dsimp only [b, r]
    rw [mul_right_comm, hProd]
  let q (i : I) : ℚ := (T i : ℚ) / (A i : ℚ)
  have hrQ : 0 < (r : ℚ) := by exact_mod_cast hr
  have hWeight (i : I) : (b i : ℚ) = r * q i := by
    by_cases hA : A i = 0
    · have hT := hEmpty i hA
      simp [b, q, hT]
    · have hEq : a i = A i := max_eq_right (Nat.one_le_iff_ne_zero.mpr hA)
      have hCast : (b i : ℚ) * (A i : ℚ) = (r : ℚ) * (T i : ℚ) := by
        exact_mod_cast (hEq ▸ hScale i)
      have hNe : (A i : ℚ) ≠ 0 := by exact_mod_cast hA
      change (b i : ℚ) = (r : ℚ) * ((T i : ℚ) / (A i : ℚ))
      rw [← mul_div_assoc, eq_div_iff hNe]
      exact hCast
  have hQuad (i : I) : (b i : ℚ)^2 * T i = (r : ℚ)^2 * ((T i : ℚ)^3 / (A i : ℚ)^2) := by
    rw [hWeight]
    dsimp only [q]
    ring
  have hCube (i : I) : (b i : ℚ)^3 * A i = (r : ℚ)^3 * ((T i : ℚ)^3 / (A i : ℚ)^2) := by
    rw [hWeight]
    dsimp only [q]
    by_cases hA : (A i : ℚ) = 0
    · simp [hA]
    · field_simp
  have hC : 6*(r : ℚ)*(∑ i,(b i : ℚ)^2*T i) ≤
      2*(r : ℚ)^3*Z+4*(∑ i,(b i : ℚ)^3*A i) := by exact_mod_cast hMoment r b
  simp_rw [hQuad, hCube, ← mul_sum] at hC
  let W := ∑ i,(T i : ℚ)^3 / (A i : ℚ)^2
  change 6*(r : ℚ)*((r : ℚ)^2*W) ≤ 2*(r : ℚ)^3*Z+4*((r : ℚ)^3*W) at hC
  change W ≤ (Z : ℚ)
  have hCancel : (r : ℚ)^3 * W ≤ (r : ℚ)^3 * Z := by linarith only [hC]
  exact le_of_mul_le_mul_left hCancel (pow_pos hrQ _)
