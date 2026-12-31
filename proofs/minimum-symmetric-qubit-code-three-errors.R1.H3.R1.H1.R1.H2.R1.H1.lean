import OMAReductions.R_minimum_symmetric_qubit_code_three_errors_R1_H3_R1_H1_R1_H2_R1

open OMA.S_minimum_symmetric_qubit_code_three_errors

theorem OMA.solution :
    OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H3_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨U, hU_ortho, hU_kl⟩
  refine ⟨fun a k => U a k.val * (Real.sqrt ((35 : ℕ).choose k.val : ℝ) : ℂ), ?_, ?_⟩
  · intro a b
    have hsum :
        (∑ k : Fin 36,
            star (U a k.val * (Real.sqrt ((35 : ℕ).choose k.val : ℝ) : ℂ)) *
              (U b k.val * (Real.sqrt ((35 : ℕ).choose k.val : ℝ) : ℂ))) =
        ∑ k ∈ Finset.range 36, ((35 : ℕ).choose k : ℂ) * (star (U a k) * U b k) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsq :
          ((Real.sqrt ((35 : ℕ).choose k.val : ℝ) : ℂ) *
            (Real.sqrt ((35 : ℕ).choose k.val : ℝ) : ℂ)) = ((35 : ℕ).choose k.val : ℂ) := by
        norm_cast
        exact Real.mul_self_sqrt (Nat.cast_nonneg _)
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [← hsq]
      ring
    rw [hsum]
    exact hU_ortho a b
  · intro P hP
    obtain ⟨lam, hlam⟩ := hU_kl P hP
    refine ⟨lam, fun a b => ?_⟩
    have hfun : ∀ c : Fin 2,
        (fun x : Fin 35 → Bool =>
          let k := (Finset.univ.filter (fun i : Fin 35 => x i = true)).card
          U c k * (Real.sqrt ((35 : ℕ).choose k : ℝ) : ℂ) /
            (Real.sqrt ((35 : ℕ).choose k : ℝ) : ℂ)) =
        (fun x : Fin 35 → Bool =>
          U c (Finset.univ.filter (fun i : Fin 35 => x i = true)).card) := by
      intro c
      funext x
      set k := (Finset.univ.filter (fun i : Fin 35 => x i = true)).card
      have hk : k ≤ 35 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 35)
      have hpos : (0 : ℝ) < ((35 : ℕ).choose k : ℝ) := by
        exact_mod_cast Nat.choose_pos hk
      have hne : (Real.sqrt ((35 : ℕ).choose k : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
      exact mul_div_cancel_right₀ (U c k) hne
    simpa only [hfun] using hlam a b
