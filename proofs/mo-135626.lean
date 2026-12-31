import OMAStatements.S_mo_135626

open OMA.S_mo_135626

/-- Each new rational lies in the preceding interval, which is then shrunk to keep
all the approximation inequalities strict. -/
private theorem approximation_interval (κ : ℝ) (N : ℕ) :
    ∃ (l u : ℝ) (Q : ℕ) (r : Fin N → ℚ),
      0 ≤ l ∧ l < u ∧ u ≤ 1 ∧ 0 < Q ∧ Function.Injective r ∧
        ∀ i, (r i).den ≤ Q ∧ (r i : ℝ) ≤ l ∧
          ∀ x : ℝ, l < x → x < u → IsRothApproximation κ x (r i) := by
  induction N with
  | zero =>
    exact ⟨0, 1, 1, Fin.elim0, le_rfl, zero_lt_one, le_rfl, Nat.one_pos,
      fun i => i.elim0, fun i => i.elim0⟩
  | succ N ih =>
    obtain ⟨l, u, Q, r, hl, hlu, hu, hQ, hr, h⟩ := ih
    obtain ⟨q, hlq, hqu⟩ := exists_rat_btwn hlu
    have hrad : 0 < (q.den : ℝ) ^ (-κ) := Real.rpow_pos_of_pos (by exact_mod_cast q.den_pos) _
    refine ⟨(q : ℝ), min u ((q : ℝ) + (q.den : ℝ) ^ (-κ)), max Q q.den,
      Fin.snoc r q, hl.trans hlq.le, lt_min hqu (lt_add_of_pos_right _ hrad),
      (min_le_left _ _).trans hu, hQ.trans_le (le_max_left _ _), ?_, ?_⟩
    · refine Fin.snoc_injective_iff.mpr ⟨hr, ?_⟩
      rintro ⟨i, hi⟩
      exact (not_le_of_gt hlq) (by simpa only [hi] using (h i).2.1)
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
        refine ⟨le_max_right _ _, le_rfl, fun x hqx hx => ?_⟩
        rw [IsRothApproximation, abs_of_pos (sub_pos.mpr hqx)]
        exact sub_lt_iff_lt_add.mpr ((lt_min_iff.mp hx).2.trans_eq (add_comm _ _))
      · simp only [Fin.snoc_castSucc]
        obtain ⟨hd, hj, hjapprox⟩ := h j
        exact ⟨hd.trans (le_max_left _ _), hj.trans hlq.le, fun x hqx hx =>
          hjapprox x (hlq.trans hqx) (hx.trans_le (min_le_left _ _))⟩

private theorem sqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem unit_power (n : ℕ) :
    ∃ a b : ℤ,
      (a : ℝ) + b * Real.sqrt 2 = (3 - 2 * Real.sqrt 2) ^ n ∧
      (a : ℝ) - b * Real.sqrt 2 = (3 + 2 * Real.sqrt 2) ^ n := by
  induction n with
  | zero => exact ⟨1, 0, by norm_num⟩
  | succ n ih =>
    obtain ⟨a, b, ha, hb⟩ := ih
    refine ⟨3 * a - 4 * b, 3 * b - 2 * a, ?_, ?_⟩
    · rw [pow_succ, ← ha]
      push_cast
      linear_combination 2 * (b : ℝ) * sqrt_two_sq
    · rw [pow_succ, ← hb]
      push_cast
      linear_combination 2 * (b : ℝ) * sqrt_two_sq

/-- Positive integer multiples of powers of the unit $3-2\sqrt{2}$ meet every
open subinterval of $(0,1)$ with arbitrarily large conjugate. -/
private theorem quadratic_in_interval {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u)
    (hu : u ≤ 1) (T : ℝ) :
    ∃ a b : ℤ, b ≠ 0 ∧ l < (a : ℝ) + b * Real.sqrt 2 ∧
      (a : ℝ) + b * Real.sqrt 2 < u ∧ T < |(a : ℝ) - b * Real.sqrt 2| := by
  have hs : 1 < Real.sqrt 2 := by nlinarith [sqrt_two_sq, Real.sqrt_nonneg (2 : ℝ)]
  have hs' : Real.sqrt 2 < 3 / 2 := by
    nlinarith [sqrt_two_sq, sq_nonneg (Real.sqrt 2 - 3 / 2)]
  have hpos : 0 < 3 - 2 * Real.sqrt 2 := by linarith
  have hlt : 3 - 2 * Real.sqrt 2 < 1 := by linarith
  have hT : 0 < |T| + 1 := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (lt_min (sub_pos.mpr hlu) (one_div_pos.mpr hT)) hlt
  let t : ℝ := (3 - 2 * Real.sqrt 2) ^ n
  have ht : 0 < t := pow_pos hpos _
  obtain ⟨a, b, ha, hb⟩ := unit_power n
  change (a : ℝ) + b * Real.sqrt 2 = t at ha
  let m : ℤ := ⌊l / t⌋ + 1
  have hm : (1 : ℝ) ≤ m := by
    have hm₀ : (0 : ℤ) ≤ ⌊l / t⌋ := Int.floor_nonneg.mpr (div_nonneg hl ht.le)
    have hm₁ : (1 : ℤ) ≤ m := by dsimp [m]; omega
    exact_mod_cast hm₁
  have hml : l < (m : ℝ) * t := (div_lt_iff₀ ht).mp (by
    simp [m])
  have hmu : (m : ℝ) * t < u := by
    have h : (m : ℝ) ≤ l / t + 1 := by
      simpa [m] using add_le_add_right (Int.floor_le (l / t)) (1 : ℝ)
    have h' : (m : ℝ) * t ≤ l + t := by
      calc
        (m : ℝ) * t ≤ (l / t + 1) * t := mul_le_mul_of_nonneg_right h ht.le
        _ = l + t := by rw [add_mul, div_mul_cancel₀ _ ht.ne', one_mul]
    exact h'.trans_lt (by linarith [(lt_min_iff.mp hn).1])
  have hnorm : t * ((a : ℝ) - b * Real.sqrt 2) = 1 := by
    rw [hb]
    change (3 - 2 * Real.sqrt 2) ^ n * (3 + 2 * Real.sqrt 2) ^ n = 1
    rw [← mul_pow, show (3 - 2 * Real.sqrt 2) * (3 + 2 * Real.sqrt 2) = 1 by
      linear_combination -4 * sqrt_two_sq, one_pow]
  have hlarge : |T| + 1 < (m : ℝ) * ((a : ℝ) - b * Real.sqrt 2) := by
    apply (mul_lt_mul_iff_left₀ ht).mp
    calc
      (|T| + 1) * t < 1 := by
        rw [mul_comm]
        exact (lt_div_iff₀ hT).mp (lt_min_iff.mp hn).2
      _ ≤ (m : ℝ) := hm
      _ = ((m : ℝ) * ((a : ℝ) - b * Real.sqrt 2)) * t := by
        rw [mul_assoc, mul_comm _ t, hnorm, mul_one]
  have hα : ((m * a : ℤ) : ℝ) + (m * b : ℤ) * Real.sqrt 2 = (m : ℝ) * t := by
    rw [← ha]
    push_cast
    ring
  have hβ : ((m * a : ℤ) : ℝ) - (m * b : ℤ) * Real.sqrt 2 =
      (m : ℝ) * ((a : ℝ) - b * Real.sqrt 2) := by
    push_cast
    ring
  rw [← hβ] at hlarge
  refine ⟨m * a, m * b, ?_, hα ▸ hml, hα ▸ hmu, ?_⟩
  · intro h
    rw [h, Int.cast_zero, zero_mul, sub_zero] at hlarge
    rw [← hα, h, Int.cast_zero, zero_mul, add_zero] at hmu
    linarith [abs_nonneg T]
  · have hT' := le_abs_self T
    have hβ' := le_abs_self (((m * a : ℤ) : ℝ) - (m * b : ℤ) * Real.sqrt 2)
    linarith

open Polynomial in
private theorem integral_and_quadratic (a b : ℤ) (hb : b ≠ 0) :
    IsIntegral ℤ ((a : ℝ) + b * Real.sqrt 2) ∧
      (minpoly ℚ ((a : ℝ) + b * Real.sqrt 2)).natDegree = 2 := by
  let α : ℝ := a + b * Real.sqrt 2
  let p : ℤ[X] := (X ^ 2 - C (2 * b ^ 2)).comp (X - C a)
  have hp : p.Monic := (monic_X_pow_sub_C _ (n := 2) (by decide)).comp_X_sub_C a
  have hdeg : p.natDegree = 2 := by
    dsimp only [p]
    rw [natDegree_comp, natDegree_X_pow_sub_C, natDegree_X_sub_C, mul_one]
  have hroot : aeval α p = 0 := by
    simp only [p, α, aeval_comp, map_sub, map_pow, aeval_X, aeval_C]
    change (((a : ℝ) + b * Real.sqrt 2) - a) ^ 2 - ((2 * b ^ 2 : ℤ) : ℝ) = 0
    push_cast
    linear_combination (b : ℝ) ^ 2 * sqrt_two_sq
  let q := p.map (algebraMap ℤ ℚ)
  have hq : q.Monic := hp.map _
  have hqroot : aeval α q = 0 := by
    dsimp only [q]
    rw [aeval_map_algebraMap]
    exact hroot
  have hα : Irrational α := by
    dsimp [α]
    exact (irrational_sqrt_two.intCast_mul hb).intCast_add a
  refine ⟨⟨p, hp, hroot⟩, le_antisymm ?_ ?_⟩
  · rw [← hdeg, ← hp.natDegree_map (algebraMap ℤ ℚ)]
    exact natDegree_le_natDegree (minpoly.min ℚ α hq hqroot)
  · exact (minpoly.two_le_natDegree_iff ⟨q, hq, hqroot⟩).mpr hα

theorem OMA.solution : type_of% @OMA.S_mo_135626.main := by
  intro κ _ N
  obtain ⟨l, u, Q, r, hl, hlu, hu, hQ, hr, h⟩ := approximation_interval κ N
  refine ⟨Q, hQ, fun T => ?_⟩
  obtain ⟨a, b, hb, hal, hau, haT⟩ := quadratic_in_interval hl hlu hu T
  obtain ⟨hint, hdeg⟩ := integral_and_quadratic a b hb
  exact ⟨a, b, hb, hl.trans_lt hal, hau.trans_le hu, hint, hdeg, haT, r, hr,
    fun i => ⟨(h i).1, (h i).2.2 _ hal hau⟩⟩
