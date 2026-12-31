import OMAReductions.R_mo_283615_R1

-- Step mo-283615.R1.H2: hypothesis H2 of reduction mo-283615.R1
-- Credit: @PythonProgrammer77
-- H2 := ∀ y : ℝ, 0 < y → y < 1 →     HasSum (fun k : ℕ => (binDigit y (k+1) : ℝ) / 2^(k+1)) y

open OMA.S_mo_283615 Finset Filter Topology

-- The truncation at depth n is within one grid interval of y.
-- This includes dyadic inputs, with the terminating digit convention.
theorem OMA.solution : OMA.R_mo_283615_R1.H2 := by
  intro y hy h
  let u := fun n : ℕ => (⌊(2:ℝ)^n * y⌋₊ : ℝ) / 2^n
  have diff (k : ℕ) :
      (binDigit y (k+1) : ℝ) / 2^(k+1) = u (k+1) - u k := by
    have e : (binDigit y (k+1) : ℝ) + 2 * (⌊(2:ℝ)^k * y⌋₊ : ℝ) =
        (⌊(2:ℝ)^(k+1)*y⌋₊ : ℝ) := by
      have a := Nat.mod_add_div ⌊(2:ℝ)^(k+1)*y⌋₊ 2
      rw [← Nat.floor_div_natCast, Nat.cast_ofNat,
        show (2:ℝ)^(k+1)*y / 2 = 2^k*y by ring] at a
      unfold binDigit
      exact_mod_cast a
    unfold u
    rw [← e,pow_succ]
    field_simp
    <;> ring
  have u0 : u 0 = 0 := by simp [u,Nat.floor_eq_zero.mpr h]
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity) _).mpr
  simp only [diff,sum_range_sub,u0,sub_zero]
  have lo : Tendsto (fun n : ℕ => y - (1/2 : ℝ)^n) atTop (𝓝 y) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := y) (f := atTop (α := ℕ))).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo tendsto_const_nhds ?_ ?_
  · intro n
    change y - (1/2:ℝ)^n ≤ u n
    unfold u
    rw [div_pow,one_pow,sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity),mul_comm]
    exact le_of_lt (Nat.lt_floor_add_one _)
  · intro n
    change u n ≤ y
    unfold u
    rw [div_le_iff₀ (by positivity),mul_comm y]
    exact Nat.floor_le (by positivity)
