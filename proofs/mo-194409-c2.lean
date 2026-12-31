import OMAStatements.S_mo_194409_c2

section
open Polynomial

private theorem star_mul_eq {w : ℂ} {k : ℕ} (hk : k ≠ 0) (hw : w ^ k = 1) :
    (starRingEnd ℂ) w * w = 1 := by
  simp [Complex.conj_mul', Complex.norm_eq_one_of_pow_eq_one hw hk]

theorem OMA.solution : type_of% @OMA.S_mo_194409_c2.main := by
  refine ⟨?_, ?_, fun p hp _ => ?_, fun k P ω α m hk hω hα hm => ?_⟩
  -- the two explicit examples share one script
  iterate 2
    refine ⟨?_, fun i => ?_, ?_, ?_, fun w k hk hw hz => ?_, fun w hw => ?_⟩
    iterate 4 simp (maxDischargeDepth := 4) [coeff_X_pow, coeff_X, coeff_one,
      natDegree_add_eq_left_of_natDegree_lt] <;> split_ifs <;> omega
    -- no root of unity is a root
    · have hc := congrArg (starRingEnd ℂ) hz
      simp at hz hc
      have := star_mul_eq hk.ne' hw
      grind
    -- integrality of the squared norm
    · rcases eq_or_ne w 1 with rfl | h
      · norm_num; exact ⟨_, rfl⟩
      · have := star_mul_eq (by norm_num) hw
        simp [← Complex.ofReal_inj, ← Complex.mul_conj']
        first | exact ⟨2, by grind⟩ | exact ⟨3, by grind⟩
  -- the family: the p-th cyclotomic polynomial
  · have := Fact.mk hp
    refine ⟨cyclotomic p ℤ, cyclotomic_coeff_zero ℤ hp.one_lt,
      fun i => by simp [cyclotomic_prime, coeff_X_pow, le_or_gt],
      by simp [natDegree_cyclotomic, hp.pos],
      by simp [natDegree_cyclotomic, Nat.totient_lt, hp.one_lt], fun w hw => ?_⟩
    rcases eq_or_ne w 1 with rfl | h
    exacts [⟨p ^ 2, by simp [cyclotomic_prime, eval₂_finsetSum]⟩,
      ⟨0, by simp [cyclotomic_prime, eval₂_finsetSum, geom_sum_eq h, hw]⟩]
  -- Galois constancy
  · have he (w : ℂ) (hw : w ^ k = 1) :
        aeval w (P * P.comp (X ^ (k - 1)) - C (m : ℤ)) = 0 ↔
          ‖P.eval₂ (Int.castRingHom ℂ) w‖ ^ 2 = m := by
      have hs := left_inv_eq_right_inv (star_mul_eq hk.ne' hw) ((mul_pow_sub_one hk.ne' w).trans hw)
      simp [← Complex.ofReal_inj, ← Complex.mul_conj', hom_eval₂, RingHom.eq_intCast', hs, aeval_def,
        eval₂_comp, sub_eq_zero]
    have hd := minpoly.isIntegrallyClosed_dvd (hω.isIntegral hk) ((he ω hω.pow_eq_one).2 hm)
    rw [← cyclotomic_eq_minpoly hω hk, cyclotomic_eq_minpoly hα hk] at hd
    exact (he α hα.pow_eq_one).1 (aeval_eq_zero_of_dvd_aeval_eq_zero hd (minpoly.aeval ℤ α))

end
