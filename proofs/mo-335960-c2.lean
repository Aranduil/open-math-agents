import OMAStatements.S_mo_335960_c2

open OMA.S_mo_335960_c2
open Filter

private theorem fraction_formula (n : ℕ) (x : ℝ) (hx : 2 ≤ x) :
    fraction n x = partialSum (n + 1) +
      1 / ((n + 1).factorial : ℝ) * (x - 1) /
        (((n + 1 : ℕ) : ℝ) * x + 1 - ((n + 1 : ℕ) : ℝ)) := by
  have ps (m : ℕ) : partialSum (m + 1) = partialSum m + 1 / ((m + 1).factorial : ℝ) := by
    unfold partialSum
    rw [Finset.sum_range_succ]
  induction n generalizing x with
  | zero =>
    norm_num [fraction, partialSum, Finset.sum_range_succ]
    have hx0 : x ≠ 0 := by linarith
    field_simp
    <;> ring
  | succ n ih =>
    let k : ℝ := (n + 1 : ℕ)
    have hk : 1 ≤ k := by
      dsimp [k]
      exact_mod_cast (show 1 ≤ n + 1 by omega)
    let y : ℝ := k + 3 - (k + 1) / x
    have hx0 : 0 < x := by linarith
    have hy : 2 ≤ y := by
      dsimp [y]
      rw [le_sub_iff_add_le]
      have h : (k + 1) / x ≤ k + 1 := (div_le_iff₀ hx0).2 (by nlinarith)
      linarith
    have hleft : 0 < k * y + 1 - k := by nlinarith
    have hright : 0 < (k + 1) * x + 1 - (k + 1) := by nlinarith
    have hy_eq : (n : ℝ) + 4 - ((n : ℝ) + 2) / x = y := by
      dsimp [y, k]
      push_cast
      ring
    rw [fraction, hy_eq, ih y hy, ps (n + 1), Nat.factorial_succ (n + 1), Nat.cast_mul]
    simp only [Nat.cast_succ (n + 1)]
    change partialSum (n + 1) + 1 / ((n + 1).factorial : ℝ) * (y - 1) /
        (k * y + 1 - k) =
      partialSum (n + 1) + 1 / ((k + 1) * ((n + 1).factorial : ℝ)) +
        1 / ((k + 1) * ((n + 1).factorial : ℝ)) * (x - 1) /
          ((k + 1) * x + 1 - (k + 1))
    rw [add_assoc (partialSum (n + 1))]
    congr 1
    have hf : 0 < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
    have hk0 : 0 < k + 1 := by linarith
    field_simp [hleft.ne', hright.ne', hf.ne', hk0.ne']
    dsimp [y]
    field_simp [hx0.ne']
    ring_nf
    have hden : -k + k * x * 2 - k ^ 2 + k ^ 2 * x + x ≠ 0 := by
      calc
        -k + k * x * 2 - k ^ 2 + k ^ 2 * x + x = (k + 1) * ((k + 1) * x + 1 - (k + 1)) := by ring
        _ ≠ 0 := (mul_pos hk0 hright).ne'
    linear_combination (-1 - k + k * x + x * 2) * (inv_mul_cancel₀ hden)

theorem OMA.solution : type_of% @OMA.S_mo_335960_c2.main := by
  refine ⟨fraction_formula, ?_, ?_, ?_⟩
  · intro n
    let k : ℝ := (n + 1 : ℕ)
    have hk : 0 < k := by
      dsimp [k]
      exact_mod_cast Nat.succ_pos n
    have hshift : Tendsto (fun x : ℝ => x - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1) tendsto_id
    have hinv : Tendsto (fun x : ℝ => (x - 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hshift
    have hratio : Tendsto (fun x : ℝ => 1 / (k + (x - 1)⁻¹)) atTop (nhds (1 / k)) := by
      simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).div
        (tendsto_const_nhds.add hinv : Tendsto (fun x : ℝ => k + (x - 1)⁻¹) atTop
          (nhds (k + 0))) (by simpa using hk.ne')
    refine (tendsto_const_nhds.add (hratio.const_mul (1 / ((n + 1).factorial : ℝ)))).congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [fraction_formula n x hx, mul_div_assoc]
    have ht : 0 < x - 1 := by linarith
    have hd : 0 < k * x + 1 - k := by nlinarith
    have hi : 0 < k + (x - 1)⁻¹ := add_pos hk (inv_pos.mpr ht)
    have h : 1 / (k + (x - 1)⁻¹) = (x - 1) / (k * x + 1 - k) := by
      field_simp [hi.ne', hd.ne', ht.ne']
      <;> ring
    rw [h]
  all_goals
    have hshift : Tendsto (fun n : ℕ => n + 2) atTop atTop :=
      tendsto_atTop_mono (fun n => show n ≤ n + 2 by omega) tendsto_id
    have hsum : Tendsto (fun n => partialSum (n + 1)) atTop (nhds (Real.exp 1)) := by
      rw [Real.exp_eq_exp_ℝ]
      simpa [partialSum, Function.comp_def] using
        ((NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).tendsto_sum_nat.comp hshift)
    have hnat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => show n ≤ n + 1 by omega) tendsto_id)
    have hsmall : Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hnat
    have hfac (n : ℕ) : 0 ≤ 1 / ((n + 1).factorial : ℝ) ∧ 1 / ((n + 1).factorial : ℝ) ≤ 1 := by
      have h : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (n + 1)
      constructor
      · positivity
      · apply (div_le_iff₀ (by linarith)).2
        linarith
    have hadd (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n ∧ r n ≤ 1 / ((n + 1 : ℕ) : ℝ)) :
        Tendsto (fun n => partialSum (n + 1) + 1 / ((n + 1).factorial : ℝ) * r n)
          atTop (nhds (Real.exp 1)) := by
      have hzero : Tendsto (fun n => 1 / ((n + 1).factorial : ℝ) * r n) atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmall
          (fun n => mul_nonneg (hfac n).1 (hr n).1)
          (fun n => (mul_le_of_le_one_left (hr n).1 (hfac n).2).trans (hr n).2)
      simpa using hsum.add hzero
  · exact hadd _ (fun n => ⟨by positivity, le_rfl⟩)
  · refine (hadd (fun n => (((n : ℝ) + 3) - 1) /
        (((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 3) + 1 - ((n + 1 : ℕ) : ℝ))) (fun n => ?_)).congr ?_
    · let k : ℝ := (n + 1 : ℕ)
      let x : ℝ := (n : ℝ) + 3
      have hk : 0 < k := by
        dsimp [k]
        exact_mod_cast Nat.succ_pos n
      have hx : 2 ≤ x := by
        dsimp [x]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hd : 0 < k * x + 1 - k := by nlinarith
      change 0 ≤ (x - 1) / (k * x + 1 - k) ∧ (x - 1) / (k * x + 1 - k) ≤ 1 / k
      exact ⟨div_nonneg (by linarith) hd.le, (div_le_div_iff₀ hd hk).2 (by nlinarith)⟩
    · intro n
      rw [fraction_formula n _ (by linarith [Nat.cast_nonneg (α := ℝ) n]), mul_div_assoc]
