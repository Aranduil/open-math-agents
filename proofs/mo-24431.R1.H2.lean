import OMAReductions.R_mo_24431_R1

namespace OMA.P_mo_24431

open Finset

/-- The summand of `G`. -/
noncomputable def TG (r s N b w : ℤ) : ℂ :=
  (-1 : ℂ) ^ (b * w) * (Real.sin (Real.pi * w / r) : ℂ) * (Real.sin (Real.pi * w / s) : ℂ) *
    Complex.exp (Real.pi * Complex.I * (w : ℂ) ^ 2 * N / (2 * r * s))

theorem sin_map (d v w m : ℤ) (hd : d ≠ 0) (h : v = w + 2 * d * m) :
    Real.sin (Real.pi * v / d) = Real.sin (Real.pi * w / d) := by
  rw [← Real.sin_add_int_mul_two_pi (Real.pi * w / d) m, h]
  congr 1
  push_cast
  field_simp

/-- How the summand transforms under `w ↦ v`. -/
theorem TG_map (r s N b w v j k c d : ℤ) (hr : r ≠ 0) (hs : s ≠ 0) (hj : v = w + 2 * j)
    (hk : v ^ 2 = w ^ 2 + 4 * r * s * k)
    (h1 : Real.sin (Real.pi * v / r) = c * Real.sin (Real.pi * w / r))
    (h2 : Real.sin (Real.pi * v / s) = d * Real.sin (Real.pi * w / s)) :
    TG r s N b v = c * d * TG r s N b w := by
  have e : Complex.exp (Real.pi * Complex.I * (v : ℂ) ^ 2 * N / (2 * r * s)) =
      Complex.exp (Real.pi * Complex.I * (w : ℂ) ^ 2 * N / (2 * r * s)) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k * N, by
      rw [show (v : ℂ) ^ 2 = w ^ 2 + 4 * r * s * k by exact_mod_cast hk]; push_cast; field_simp; ring⟩
  unfold TG
  rw [e, h1, h2, hj, mul_add, zpow_add₀ (by norm_num), mul_left_comm b, zpow_mul _ 2]
  norm_num
  ring

theorem blocks (p : ℕ) [NeZero p] (F : ZMod p → ℂ) (hF : ∑ x, F x = 0) (c : ZMod p) (q : ℕ) :
    ∑ n ∈ range (p * q), F (n + c) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, sum_range_add, ih, zero_add, ← hF, ← Equiv.sum_comp (Equiv.addRight c) F,
      ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => congrArg (F <| · + c) ?_
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    exact Fin.cast_val_eq_self i

end OMA.P_mo_24431

open OMA.P_mo_24431 Finset in
theorem OMA.solution : OMA.R_mo_24431_R1.H2 := by
  intro r s N a b hr hs hg
  obtain ⟨x, y, hb⟩ := Int.isCoprime_iff_gcd_eq_one.2 hg
  change ∑ w ∈ Icc (0 : ℤ) (r * s * a), TG r s N b w = 0
  rcases lt_or_ge (r * s * a) 0 with hK | hK
  · simp [Icc_eq_empty_of_lt hK]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hK
  have : NeZero (2 * r * s).natAbs := ⟨by simp [hr, hs]⟩
  let F : ZMod (2 * r * s).natAbs → ℂ := fun z => TG r s N b z.val
  have hper : ∀ v w : ℤ, (v : ZMod (2 * r * s).natAbs) = w → TG r s N b v = TG r s N b w := by
    intro v w h
    obtain ⟨t, ht⟩ := Int.natAbs_dvd.1 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm)
    obtain rfl : v = w + 2 * r * s * t := by linear_combination ht
    rw [TG_map r s N b w _ (r * s * t) (t * (w + r * s * t)) 1 1 hr hs (by ring) (by ring)]
    · simp
    · rw [sin_map r _ w (s * t) hr (by ring), Int.cast_one, one_mul]
    · rw [sin_map s _ w (r * t) hs (by ring), Int.cast_one, one_mul]
  have hF : ∀ w : ℤ, F w = TG r s N b w := fun w => hper _ _ (by simp)
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - 2 * s * y := ⟨_, rfl⟩
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub (u * u) 1 (2 * r * s).natAbs).2
    (Int.natAbs_dvd.2 ⟨2 * x * y, by rw [hu]; linear_combination (-4 * s * y) * hb⟩)
  rw [Int.cast_mul, Int.cast_one] at h1
  have hS : ∑ z, F z = 0 := by
    have h : ∑ z, F (u * z) = ∑ z, F z := (Units.mkOfMulEqOne _ _ h1).mulLeft_bijective.sum_comp F
    have h' : ∀ z, F (u * z) = -F z := fun z => by
      obtain ⟨w, rfl⟩ := ZMod.intCast_surjective z
      rw [← Int.cast_mul, hF, hF, TG_map r s N b w _ (-(s * y * w)) (-(x * y * w ^ 2)) (-1) 1 hr hs
        (by rw [hu]; ring) (by rw [hu]; linear_combination (4 * s * y * w ^ 2) * hb)]
      · simp
      · rw [sin_map r _ (-w) (x * w) hr (by rw [hu]; linear_combination (-2 * w) * hb)]
        simp [neg_div]
      · rw [sin_map s _ w (-(y * w)) hs (by rw [hu]; ring), Int.cast_one, one_mul]
    rw [sum_congr rfl fun z _ => h' z, sum_neg_distrib] at h
    linear_combination (-1 / 2 : ℂ) * h
  have hm0 : TG r s N b m = 0 := by
    have : Real.sin (Real.pi * ((m : ℤ) : ℝ) / s) = 0 :=
      Real.sin_eq_zero_iff.2 ⟨r * a, by rw [← hm]; push_cast; field_simp⟩
    rw [TG, this, Complex.ofReal_zero, mul_zero, zero_mul]
  have sym := sum_Icc_of_even_eq_range (f := TG r s N b) (fun w => by
    simp [TG, neg_div, zpow_neg, ← inv_zpow]) m
  have e2 : ∑ w ∈ Icc (-m : ℤ) m, TG r s N b w = 0 := by
    rw [sum_Icc_eq_sum_Ico_add _ (by omega), hm0, add_zero, Int.Ico_eq_finset_map, sum_map,
      show (m - -m : ℤ).toNat = (2 * r * s).natAbs * a.natAbs by
        rw [← Int.natAbs_mul, mul_assoc 2 r, mul_assoc, hm]; omega]
    refine (sum_congr rfl fun n _ => ?_).trans (blocks _ F hS (-m) a.natAbs)
    rw [add_comm, ← hF]; simp
  have e1 : ∑ w ∈ Icc (0 : ℤ) m, TG r s N b w = ∑ n ∈ range (m + 1), TG r s N b n := by
    simp [Int.Icc_eq_finset_map]
  rw [e2, show TG r s N b 0 = 0 by simp [TG], sub_zero, two_nsmul] at sym
  rw [hm, e1]
  linear_combination (-1 / 2 : ℂ) * sym
