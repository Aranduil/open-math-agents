import OMAStatements.S_mo_366487
import Mathlib

-- Source: https://mathoverflow.net/questions/366487
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/77c18525a9709b885d046ae5429f7a2ff5dcd7fd/proofs/mo-366487.lean
-- Test the literal inequality with the multiplicative height of the number.
-- The asymptotic exponent in https://arxiv.org/abs/0906.4286 is a different assertion.
open Polynomial OMA.S_mo_366487

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366487.main) := by
  intro h
  set p : ℤ[X] := C 11 * X ^ 2 + C 7 * X + C 1 with hp
  have hdeg : p.natDegree = 2 := natDegree_quadratic (by norm_num)
  set s : ℂ := ((√(5 : ℝ) : ℝ) : ℂ) with hsdef
  have hs : s ^ 2 = 5 := by
    rw [hsdef, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hdegC : (p.map (Int.castRingHom ℂ)).natDegree = 2 := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hdeg]
  have hroot : ∀ z : ℂ, z = (-7 + s) / 22 ∨ z = (-7 - s) / 22 →
      (p.map (Int.castRingHom ℂ)).IsRoot z := by
    intro z hz
    rw [IsRoot.def, eval_map, hp]
    simp
    rcases hz with rfl | rfl <;> linear_combination (1 / 44 : ℂ) * hs
  have hprim : p.IsPrimitive := by
    intro r hr
    apply isUnit_of_dvd_one
    simpa [hp] using ((Polynomial.C_dvd_iff_dvd_coeff r p).mp hr 0)
  have hirr : Irreducible (p.map (Int.castRingHom ℚ)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hdeg]
      simp
    · intro x hx
      rw [IsRoot.def, eval_map, hp] at hx
      simp at hx
      have h5 : ((22 * x + 7 : ℚ) : ℝ) ^ 2 = 5 := by
        have : (22 * x + 7) ^ 2 = (5 : ℚ) := by linear_combination 44 * hx
        exact_mod_cast this
      apply Nat.prime_five.irrational_sqrt
      exact ⟨|22 * x + 7|, by rw [Rat.cast_abs, Nat.cast_ofNat, ← h5, Real.sqrt_sq_eq_abs]⟩
  have hab : (-7 + s) / 22 ≠ (-7 - s) / 22 := by
    intro h'
    have : s = 0 := by linear_combination 11 * h'
    norm_num [this] at hs
  have key := h p _ _ hprim hirr (by rw [hdeg]) (hroot _ (Or.inl rfl)) (hroot _ (Or.inr rfl)) hab
  rw [hdeg] at key
  -- the Mahler measure is at most 19
  have hM : (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 19 := by
    refine (mahlerMeasure_le_sum_norm_coeff _).trans ?_
    rw [Polynomial.sum_over_range _ (fun n => norm_zero), hdegC]
    simp [Finset.sum_range_succ, hp, coeff_X, coeff_one]
    norm_num
  set M := (p.map (Int.castRingHom ℂ)).mahlerMeasure with hMdef
  have hnorm : ‖(-7 + s) / 22 - (-7 - s) / 22‖ = √5 / 11 := by
    rw [show (-7 + s) / 22 - (-7 - s) / 22 = s / 11 by ring, norm_div, hsdef, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    norm_num
  rw [hnorm] at key
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at key
  rw [← Real.sqrt_eq_rpow] at key
  -- key : √5 / 11 ≥ 1 / √M
  have hMpos : 0 < M := by
    apply mahlerMeasure_pos_of_ne_zero
    apply ne_zero_of_natDegree_gt (n := 0)
    rw [hdegC]
    norm_num
  -- Clearing the positive denominators reduces the contradiction to 5M < 121.
  have hlt : √5 / 11 * √M < 1 := by
    rw [div_mul_eq_mul_div, ← Real.sqrt_mul (by norm_num), div_lt_one (by norm_num),
      Real.sqrt_lt' (by norm_num)]
    linarith only [show M ≤ 19 from hM]
  exact hlt.not_ge ((div_le_iff₀ (Real.sqrt_pos.2 hMpos)).mp key)
