import OMAStatements.S_mo_86963
open Matrix (conjTranspose_apply cons_val_one cons_val_zero det_fin_two of_apply)
open Complex (mul_conj normSq normSq_conj normSq_eq_zero normSq_nonneg)
open Real

private noncomputable def mkSU2 (a b : ℂ)
    (h : normSq a + normSq b = 1) :
    Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine ⟨Matrix.of ![![a, -starRingEnd ℂ b], ![b, starRingEnd ℂ a]], ?_, ?_⟩
  · rw [SetLike.mem_coe, Matrix.mem_unitaryGroup_iff]
    ext i j
    have hC : a * starRingEnd ℂ a + b * starRingEnd ℂ b = 1 := by
      rw [mul_conj, mul_conj]
      exact_mod_cast h
    have hC' : starRingEnd ℂ a * a + starRingEnd ℂ b * b = 1 := by
      rw [mul_comm _ a, mul_comm _ b, mul_conj, mul_conj]
      exact_mod_cast h
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two]
    · linear_combination hC
    · ring
    · ring
    · linear_combination hC'
  · rw [SetLike.mem_coe, MonoidHom.mem_mker, Matrix.coe_detMonoidHom, det_fin_two]
    simp only [of_apply, cons_val_zero, cons_val_one]
    have hC : a * starRingEnd ℂ a + b * starRingEnd ℂ b = 1 := by
      rw [mul_conj, mul_conj]
      exact_mod_cast h
    linear_combination hC

private lemma mul_E11_conjTranspose (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    U * Matrix.of ![![1, 0], ![0, 0]] * V.conjTranspose =
      Matrix.of ![![U 0 0 * starRingEnd ℂ (V 0 0), U 0 0 * starRingEnd ℂ (V 1 0)],
                  ![U 1 0 * starRingEnd ℂ (V 0 0), U 1 0 * starRingEnd ℂ (V 1 0)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two]

private lemma normSq_col0_of_su2 (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    normSq (U.1 0 0) + normSq (U.1 1 0) = 1 := by
  have hU : U.1.conjTranspose * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2.1
  have h00 := congr_fun (congr_fun hU 0) 0
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq,
    Fin.sum_univ_two, Complex.star_def] at h00
  rw [mul_comm _ (U.1 0 0), mul_comm _ (U.1 1 0), mul_conj, mul_conj] at h00
  exact_mod_cast h00

theorem OMA.solution : type_of% @OMA.S_mo_86963.main := by
  intro M
  constructor
  · rintro ⟨hdet, hnorm⟩
    have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by
      rwa [det_fin_two] at hdet
    have had : M 0 0 * M 1 1 = M 0 1 * M 1 0 := sub_eq_zero.mp hdet'
    by_cases h0 : normSq (M 0 0) + normSq (M 1 0) = 0
    · have ha : M 0 0 = 0 := by
        have h1 : 0 ≤ normSq (M 0 0) := normSq_nonneg _
        have h2 : 0 ≤ normSq (M 1 0) := normSq_nonneg _
        exact normSq_eq_zero.mp (by linarith)
      have hc : M 1 0 = 0 := by
        have h1 : 0 ≤ normSq (M 0 0) := normSq_nonneg _
        have h2 : 0 ≤ normSq (M 1 0) := normSq_nonneg _
        exact normSq_eq_zero.mp (by linarith)
      have hbd : normSq (M 0 1) + normSq (M 1 1) = 1 := by
        rw [ha, hc, Complex.normSq_zero] at hnorm
        linarith
      refine ⟨mkSU2 (M 0 1) (M 1 1) hbd, mkSU2 0 1 (by simp), ?_⟩
      rw [mul_E11_conjTranspose]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mkSU2, ha, hc]
    · have hpos : 0 < normSq (M 0 0) + normSq (M 1 0) := by
        have h1 : 0 ≤ normSq (M 0 0) := normSq_nonneg _
        have h2 : 0 ≤ normSq (M 1 0) := normSq_nonneg _
        exact lt_of_le_of_ne (by linarith) (Ne.symm h0)
      set r : ℝ := sqrt (normSq (M 0 0) + normSq (M 1 0))
      have hr_pos : 0 < r := sqrt_pos.mpr hpos
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hr_sq : r ^ 2 = normSq (M 0 0) + normSq (M 1 0) :=
        sq_sqrt hpos.le
      have hr_sqC : (r : ℂ) ^ 2 =
          M 0 0 * starRingEnd ℂ (M 0 0) + M 1 0 * starRingEnd ℂ (M 1 0) := by
        rw [mul_conj, mul_conj]
        exact_mod_cast hr_sq
      set u1 : ℂ := M 0 0 / (r : ℂ)
      set u2 : ℂ := M 1 0 / (r : ℂ)
      set v1 : ℂ := (r : ℂ)
      set v2 : ℂ := (M 0 1 * starRingEnd ℂ (M 0 0) + M 1 1 * starRingEnd ℂ (M 1 0)) / (r : ℂ)
      have hu : normSq u1 + normSq u2 = 1 := by
        simp only [u1, u2, map_div₀, Complex.normSq_ofReal]
        rw [← add_div, ← sq, hr_sq, div_self hpos.ne']
      have huv1 : u1 * v1 = M 0 0 := div_mul_cancel₀ _ hr_ne
      have huv3 : u2 * v1 = M 1 0 := div_mul_cancel₀ _ hr_ne
      have huv2 : u1 * v2 = M 0 1 := by
        have hnum : M 0 0 * (M 0 1 * starRingEnd ℂ (M 0 0) + M 1 1 * starRingEnd ℂ (M 1 0)) =
            M 0 1 * (r : ℂ) ^ 2 := by
          rw [hr_sqC]
          linear_combination starRingEnd ℂ (M 1 0) * had
        calc u1 * v2
            = (M 0 0 * (M 0 1 * starRingEnd ℂ (M 0 0) + M 1 1 * starRingEnd ℂ (M 1 0))) /
                ((r : ℂ) * (r : ℂ)) := by simp only [u1, v2]; ring
          _ = (M 0 1 * (r : ℂ) ^ 2) / (r : ℂ) ^ 2 := by rw [hnum, sq]
          _ = M 0 1 := mul_div_cancel_right₀ _ (pow_ne_zero 2 hr_ne)
      have huv4 : u2 * v2 = M 1 1 := by
        have hnum : M 1 0 * (M 0 1 * starRingEnd ℂ (M 0 0) + M 1 1 * starRingEnd ℂ (M 1 0)) =
            M 1 1 * (r : ℂ) ^ 2 := by
          rw [hr_sqC]
          linear_combination -starRingEnd ℂ (M 0 0) * had
        calc u2 * v2
            = (M 1 0 * (M 0 1 * starRingEnd ℂ (M 0 0) + M 1 1 * starRingEnd ℂ (M 1 0))) /
                ((r : ℂ) * (r : ℂ)) := by simp only [u2, v2]; ring
          _ = (M 1 1 * (r : ℂ) ^ 2) / (r : ℂ) ^ 2 := by rw [hnum, sq]
          _ = M 1 1 := mul_div_cancel_right₀ _ (pow_ne_zero 2 hr_ne)
      have hv : normSq (starRingEnd ℂ v1) + normSq (starRingEnd ℂ v2) = 1 := by
        rw [normSq_conj, normSq_conj]
        have hprod : (normSq u1 + normSq u2) *
            (normSq v1 + normSq v2) = 1 := by
          calc (normSq u1 + normSq u2) * (normSq v1 + normSq v2)
              = normSq (u1 * v1) + normSq (u1 * v2) +
                normSq (u2 * v1) + normSq (u2 * v2) := by
                  simp only [map_mul]; ring
            _ = normSq (M 0 0) + normSq (M 0 1) +
                normSq (M 1 0) + normSq (M 1 1) := by
                  rw [huv1, huv2, huv3, huv4]
            _ = 1 := hnorm
        rw [hu, one_mul] at hprod
        exact hprod
      refine ⟨mkSU2 u1 u2 hu, mkSU2 (starRingEnd ℂ v1) (starRingEnd ℂ v2) hv, ?_⟩
      rw [mul_E11_conjTranspose]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mkSU2, huv1, huv2, huv3, huv4]
  · rintro ⟨U, V, rfl⟩
    rw [mul_E11_conjTranspose]
    refine ⟨?_, ?_⟩
    · rw [det_fin_two]
      simp only [of_apply, cons_val_zero, cons_val_one]
      ring
    · simp only [of_apply, cons_val_zero, cons_val_one,
        map_mul, normSq_conj]
      have hU := normSq_col0_of_su2 U
      have hV := normSq_col0_of_su2 V
      calc normSq (U.1 0 0) * normSq (V.1 0 0) +
            normSq (U.1 0 0) * normSq (V.1 1 0) +
            normSq (U.1 1 0) * normSq (V.1 0 0) +
            normSq (U.1 1 0) * normSq (V.1 1 0)
          = (normSq (U.1 0 0) + normSq (U.1 1 0)) *
            (normSq (V.1 0 0) + normSq (V.1 1 0)) := by ring
        _ = 1 * 1 := by rw [hU, hV]
        _ = 1 := one_mul 1
