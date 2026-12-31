import OMAStatements.S_mo_194409_c2

open OMA.S_mo_194409_c2 Polynomial

private theorem unit_norm {w : ℂ} {k : ℕ} (hk : 0 < k) (hw : w ^ k = 1) :
    ‖w‖ = 1 := by
  have h := congrArg (fun z : ℂ => ‖z‖) hw
  simp only [norm_pow, norm_one] at h
  have h' : ‖w‖ ^ k = (1 : ℝ) ^ k := by simpa using h
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (Nat.ne_of_gt hk)).mp h'

private theorem mul_star_eq {w : ℂ} {k : ℕ} (hk : 0 < k) (hw : w ^ k = 1) :
    w * (starRingEnd ℂ) w = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, unit_norm hk hw]
  norm_num

private theorem norm_cast_mul (w : ℂ) :
    ((‖w‖ ^ 2 : ℝ) : ℂ) = w * (starRingEnd ℂ) w := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem star_eval (P : Polynomial ℤ) (w : ℂ) :
    (starRingEnd ℂ) (P.eval₂ (Int.castRingHom ℂ) w) =
      P.eval₂ (Int.castRingHom ℂ) ((starRingEnd ℂ) w) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]
  | monomial n a => simp

private theorem geometric_zero {w : ℂ} {k : ℕ} (hw : w ^ k = 1) (hne : w ≠ 1) :
    (∑ i ∈ Finset.range k, w ^ i) = 0 := by
  have h := geom_sum_mul w k
  rw [hw, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)

private theorem geometric_case (p : ℕ) (hp3 : 3 ≤ p) :
    ∃ P : Polynomial ℤ, P.coeff 0 = 1 ∧
    (∀ i : ℕ, P.coeff i = 0 ∨ P.coeff i = 1) ∧
    0 < P.natDegree ∧ P.natDegree < p ∧
    (∀ w : ℂ, w ^ p = 1 → ∃ n : ℕ, ‖P.eval₂ (Int.castRingHom ℂ) w‖ ^ 2 = (n : ℝ)) := by
  let P : Polynomial ℤ := ∑ i ∈ Finset.range (p - 1), X ^ i
  have hc (i : ℕ) : P.coeff i = if i < p - 1 then 1 else 0 := by
    simp [P, coeff_sum, coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  have hd : P.natDegree = p - 2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [hc, if_neg (by omega)]
    · rw [hc, if_pos (by omega)]
      norm_num
  refine ⟨P, by rw [hc, if_pos (by omega)], fun i => ?_, by omega, by omega, ?_⟩
  · rw [hc]
    split <;> simp
  · intro w hw
    have he : P.eval₂ (Int.castRingHom ℂ) w = ∑ i ∈ Finset.range (p - 1), w ^ i := by
      simp [P, eval₂_finset_sum]
    rw [he]
    by_cases h : w = 1
    · subst w
      use (p - 1) ^ 2
      simp
    · have hz := geometric_zero hw h
      rw [← Nat.sub_add_cancel (show 1 ≤ p by omega), Finset.sum_range_succ] at hz
      have hs : (∑ i ∈ Finset.range (p - 1), w ^ i) = -(w ^ (p - 1)) :=
        eq_neg_of_add_eq_zero_left hz
      use 1
      simp [hs, norm_pow, unit_norm (by omega : 0 < p) hw]

private theorem reverse7 {x y : ℂ} (h : x * y = 1) :
    x ^ 3 * (y ^ 3 + y + 1) = x ^ 3 + x ^ 2 + 1 := by
  calc
    _ = (x * y) ^ 3 + x ^ 2 * (x * y) + x ^ 3 := by ring
    _ = _ := by rw [h]; ring

private theorem reverse13 {x y : ℂ} (h : x * y = 1) :
    x ^ 6 * (y ^ 6 + y ^ 5 + y ^ 2 + 1) = x ^ 6 + x ^ 4 + x + 1 := by
  calc
    _ = (x * y) ^ 6 + x * (x * y) ^ 5 + x ^ 4 * (x * y) ^ 2 + x ^ 6 := by ring
    _ = _ := by rw [h]; ring

private theorem example7 : IsMagical 7 (X ^ 3 + X + 1) := by
  have hd : (X ^ 3 + X + 1 : Polynomial ℤ).natDegree = 3 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      simp [coeff_add, coeff_X_pow, coeff_X, coeff_one, show i ≠ 3 by omega,
        show 1 ≠ i by omega, show i ≠ 0 by omega]
    · norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one]
  refine ⟨by norm_num [coeff_add, coeff_X_pow], ?_, by omega, by omega, ?_, ?_⟩
  · intro i
    have h : i = 0 ∨ i = 1 ∨ i = 3 ∨ (i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 3) := by omega
    rcases h with rfl | rfl | rfl | ⟨h0, h1, h3⟩
    · norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one]
    · norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one]
    · norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one]
    · simp [coeff_add, coeff_X_pow, coeff_X, coeff_one, h0, h1.symm, h3]
  · intro w k hk hw hz
    simp at hz
    have hc := congrArg (starRingEnd ℂ) hz
    simp at hc
    have hr := reverse7 (mul_star_eq hk hw)
    rw [hc, mul_zero] at hr
    have h : (3 : ℂ) = 0 := by
      linear_combination (-2*w^2-w+2)*hz - (2*w^2-w+1)*hr
    norm_num at h
  · intro w hw
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one]
    by_cases h : w = 1
    · subst w
      use 9
      have hn : (1 ^ 3 + 1 + 1 : ℂ) = (3 : ℕ) := by norm_num
      norm_num [hn]
    · use 2
      apply Complex.ofReal_injective
      rw [norm_cast_mul]
      push_cast
      simp only [map_add, map_pow, map_one]
      have hw0 : w ≠ 0 := by intro hz; simp [hz] at hw
      apply mul_left_cancel₀ (pow_ne_zero 3 hw0)
      rw [mul_left_comm, reverse7 (mul_star_eq (by decide : 0 < 7) hw)]
      have hg := geometric_zero hw h
      simp [Finset.sum_range_succ] at hg
      linear_combination hg

private theorem example13 : IsMagical 13 (X ^ 6 + X ^ 5 + X ^ 2 + 1) := by
  have hd : (X ^ 6 + X ^ 5 + X ^ 2 + 1 : Polynomial ℤ).natDegree = 6 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      simp [coeff_add, coeff_X_pow, coeff_one, show i ≠ 6 by omega,
        show i ≠ 5 by omega, show i ≠ 2 by omega, show i ≠ 0 by omega]
    · norm_num [coeff_add, coeff_X_pow, coeff_one]
  refine ⟨by norm_num [coeff_add, coeff_X_pow], ?_, by omega, by omega, ?_, ?_⟩
  · intro i
    have h : i = 0 ∨ i = 2 ∨ i = 5 ∨ i = 6 ∨ (i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 5 ∧ i ≠ 6) := by omega
    rcases h with rfl | rfl | rfl | rfl | ⟨h0, h2, h5, h6⟩
    · norm_num [coeff_add, coeff_X_pow, coeff_one]
    · norm_num [coeff_add, coeff_X_pow, coeff_one]
    · norm_num [coeff_add, coeff_X_pow, coeff_one]
    · norm_num [coeff_add, coeff_X_pow, coeff_one]
    · simp [coeff_add, coeff_X_pow, coeff_one, h0, h2, h5, h6]
  · intro w k hk hw hz
    simp at hz
    have hc := congrArg (starRingEnd ℂ) hz
    simp at hc
    have hr := reverse13 (mul_star_eq hk hw)
    rw [hc, mul_zero] at hr
    have h : (8 : ℂ) = 0 := by
      linear_combination (5*w^5+w^4+6*w^3+2*w^2-2*w+3)*hz -
        (-5*w^5-6*w^4-2*w^3-2*w^2-3*w+5)*hr
    norm_num at h
  · intro w hw
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one]
    by_cases h : w = 1
    · subst w
      use 16
      have hn : (1 ^ 6 + 1 ^ 5 + 1 ^ 2 + 1 : ℂ) = (4 : ℕ) := by norm_num
      norm_num [hn]
    · use 3
      apply Complex.ofReal_injective
      rw [norm_cast_mul]
      push_cast
      simp only [map_add, map_pow, map_one]
      have hw0 : w ≠ 0 := by intro hz; simp [hz] at hw
      apply mul_left_cancel₀ (pow_ne_zero 6 hw0)
      rw [mul_left_comm, reverse13 (mul_star_eq (by decide : 0 < 13) hw)]
      have hg := geometric_zero hw h
      simp [Finset.sum_range_succ] at hg
      linear_combination hg

theorem OMA.solution : type_of% @OMA.S_mo_194409_c2.main := by
  refine ⟨example7, example13, fun p _ hm => geometric_case p (by omega), ?_⟩
  intro k P ω α m hk hω hα hm
  let Q : Polynomial ℤ := P * P.comp (X ^ (k - 1)) - C (m : ℤ)
  have he (w : ℂ) (hw : w ^ k = 1) :
      aeval w Q = (↑(‖P.eval₂ (Int.castRingHom ℂ) w‖ ^ 2 : ℝ) : ℂ) - (m : ℂ) := by
    have hw0 : w ≠ 0 := by intro hz; simp [hz, Nat.ne_of_gt hk] at hw
    have hs : (starRingEnd ℂ) w = w ^ (k - 1) := by
      apply mul_left_cancel₀ hw0
      rw [mul_star_eq hk hw, ← pow_succ', show k - 1 + 1 = k by omega, hw]
    rw [norm_cast_mul, star_eval, hs]
    simp [Q, aeval_def, eval₂_comp]
  have hQω : aeval ω Q = 0 := by rw [he ω hω.pow_eq_one, hm]; simp
  have hd := minpoly.isIntegrallyClosed_dvd (hω.isIntegral hk) hQω
  rw [← cyclotomic_eq_minpoly hω hk, cyclotomic_eq_minpoly hα hk] at hd
  have hQα := (minpoly.isIntegrallyClosed_dvd_iff (hα.isIntegral hk) Q).mpr hd
  rw [he α hα.pow_eq_one, sub_eq_zero] at hQα
  exact_mod_cast hQα
