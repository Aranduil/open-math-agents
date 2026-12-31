import OMAStatements.S_arxiv_2201_00125_c2

open OMA.S_arxiv_2201_00125_c2
open scoped BigOperators

private theorem pow_four_half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
  calc
    (4 : ℝ) ^ (1 / 2 : ℝ) = ((2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    _ = 2 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num

private theorem pow_sixteen_quarter : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
  calc
    (16 : ℝ) ^ (1 / 4 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    _ = 2 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num

private theorem last_entry (a : ℝ) : ![a, 1, 1] (2 : Fin 3) = 1 := rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2201_00125_c2.main) := by
  intro h
  have hrank : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    norm_num [Module.finrank_prod]
  obtain ⟨f, v, k, hk, ht, hn⟩ :=
    (h ℝ (ℝ × ℝ) 3 2 hrank (by decide) (by decide)
      ![4, 1, 1] ![4, 1, 1] ![16, 1, 1]
      (by intro i; fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ, last_entry])).2
      (by
        refine ⟨1 / 2, 1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
        all_goals
          intro i
          rw [Fin.sum_univ_three]
          fin_cases i <;>
            norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ, last_entry, pow_four_half,
              pow_sixteen_quarter, Real.one_rpow])
  have hnorm (x : ℝ × ℝ) (i : Fin 3) (hi : i = 1 ∨ i = 2) :
      ‖f i x • v i‖ ≤ ‖x‖ := by
    have hf : ‖f i‖ = 1 := by
      rcases hi with rfl | rfl <;> exact (hn _).1
    have hv : ‖v i‖ = 1 := by
      rcases hi with rfl | rfl <;> exact (hn _).2.1
    rw [norm_smul, hv, mul_one]
    simpa [hf] using (f i).le_opNorm x
  have hn1 (x : ℝ × ℝ) := hnorm x 1 (Or.inl rfl)
  have hn2 (x : ℝ × ℝ) := hnorm x 2 (Or.inr rfl)
  have hker : ∃ x : ℝ × ℝ, x ≠ 0 ∧ f 0 x = 0 := by
    let e : ℝ × ℝ := (1, 0)
    let g : ℝ × ℝ := (0, 1)
    by_cases he : f 0 e = 0
    · exact ⟨e, by norm_num [e], he⟩
    · refine ⟨f 0 g • e - f 0 e • g, ?_, ?_⟩
      · intro hz
        have hs := congrArg Prod.snd hz
        change f 0 g * 0 - f 0 e * 1 = 0 at hs
        apply he
        linarith
      · simp [mul_comm]
  obtain ⟨x, hx, hxk⟩ := hker
  have hkt : ‖k‖ ≤ 2 := by
    have hs := ht x
    rw [Fin.sum_univ_three, hxk, zero_smul, zero_add] at hs
    have hb : ‖k‖ * ‖x‖ ≤ 2 * ‖x‖ := by
      rw [← norm_smul, ← hs, two_mul]
      exact (norm_add_le _ _).trans (add_le_add (hn1 x) (hn2 x))
    exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr hx)
  have hv0 : ‖v 0‖ = 4 := by simpa using (hn 0).2.1
  have hc0 : ‖f 0 (v 0)‖ = 16 := by simpa using (hn 0).2.2
  have hs := ht (v 0)
  rw [Fin.sum_univ_three] at hs
  have heq : f 0 (v 0) • v 0 =
      k • v 0 - (f 1 (v 0) • v 1 + f 2 (v 0) • v 2) := by
    apply eq_sub_of_add_eq
    simpa only [add_assoc] using hs
  have hbound := (norm_sub_le (k • v 0) (f 1 (v 0) • v 1 + f 2 (v 0) • v 2)).trans
    (add_le_add (le_refl _) ((norm_add_le _ _).trans (add_le_add (hn1 (v 0)) (hn2 (v 0)))))
  rw [← heq, norm_smul, norm_smul, hv0, hc0] at hbound
  linarith
