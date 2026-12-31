import OMAStatements.S_mo_495502
import Mathlib

/-! The spectral, radial and one-dimensional Green matrix parts follow the previous proof, shortened. New: both heat kernel integrals come from the single
identity `Q`, linear in a parameter `s`. After `t = r^2` it is one change of variables, `u = m r - a / (2 r)`, in the Gaussian integral of
`exp (-u^2) * (1 + s * u / √(u^2 + 2 m a))`, whose odd part vanishes. This replaces the error function, its limits and the two antiderivatives. -/

open OMA.S_mo_495502 renaming radialNorm → ρ, diracGreen1D → K, heatKernel1D → H
open OMA.S_mo_495502 MeasureTheory Filter Topology Set Matrix Real Function

theorem ℓ {l : ℝ} (h : l ≠ 0) : ∫ t in Ioi 0, exp (-(t * l ^ 2)) = (l ^ 2)⁻¹ := by
  simpa [mul_comm] using integral_exp_mul_Ioi (a := -l ^ 2) (by simp; positivity) 0

theorem Q {m a : ℝ} (k : 0 < m) (l : 0 < a) s : ∫ t in Ioi 0, ((1 + s) * m + (1 - s) * a / (2 * t)) * H m a t = exp (-m * a) := by
  let w u := u / √(u ^ 2 + 2 * m * a)
  have n u : u ^ 2 < u ^ 2 + 2 * m * a := by simp; positivity
  have N : Integrable fun u ↦ exp (-u ^ 2) := by simpa using integrable_exp_neg_mul_sq one_pos
  have i : Integrable fun u ↦ exp (-u ^ 2) * w u := N.mul_bdd (c := 1) (by fun_prop) (.of_forall fun u ↦ by
    simpa [w, abs_div, abs_of_nonneg] using div_le_one_of_le₀ (abs_le_sqrt (n u).le) (sqrt_nonneg _))
  have o : ∫ u, exp (-u ^ 2) * w u = 0 := by
    have := integral_neg_eq_self (fun u ↦ exp (-u ^ 2) * w u) volume
    simp [w, neg_div, integral_neg] at this
    grind
  have j u : ∃ t, 0 < t ∧ m * t - a / 2 * t⁻¹ = u := by
    obtain ⟨q, h, _⟩ : ∃ q, q ^ 2 = u ^ 2 + 2 * m * a ∧ 0 < u + q := ⟨_, sq_sqrt (by positivity), by linarith [neg_sqrt_lt_of_sq_lt (n u)]⟩
    exact ⟨(u + q) / (2 * m), by positivity, by grind⟩
  have e := integral_image_eq_integral_abs_deriv_smul (f := fun t ↦ m * t - a / 2 * t⁻¹) measurableSet_Ioi
    (fun t (h : 0 < t) ↦ ((hasDerivAt_const_mul m).sub ((hasDerivAt_inv h.ne').const_mul (a / 2))).hasDerivWithinAt)
    (StrictMonoOn.injOn fun x (h : 0 < x) y _ l ↦ by gcongr) fun u ↦ exp (-m * a) / √π * (exp (-u ^ 2) * (1 + s * w u))
  simp [image, j] at e
  rw [← integral_comp_rpow_Ioi_of_pos two_pos]
  refine (setIntegral_congr_fun measurableSet_Ioi fun r (p : 0 < r) ↦ ?_).trans (e.symm.trans ?_)
  · have z : √((m * r - a / 2 * r⁻¹) ^ 2 + 2 * m * a) = m * r + a / 2 * r⁻¹ := by
      rw [← sqrt_sq (show 0 ≤ m * r + a / 2 * r⁻¹ by positivity)]
      congr 1
      grind
    have y : H m a (r ^ 2) = exp (-m * a) * exp (-(m * r - a / 2 * r⁻¹) ^ 2) / (2 * √π * r) := by
      rw [H, rpow_neg (by positivity), ← sqrt_eq_rpow, ← exp_add, mul_comm, ← div_eq_mul_inv]
      congr 2
      · grind
      · norm_num [sqrt_mul, p.le, pi_nonneg]
    norm_num [w, z, y]
    rw [abs_of_pos (by positivity)]
    field_simp
    ring
  · rw [integral_const_mul]
    simp [mul_add, mul_left_comm _ s, integral_const_mul, integral_add N (i.const_mul s), o, show ∫ u : ℝ, exp (-u ^ 2) = √π by simpa using integral_gaussian 1]
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_495502.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n D h k
    have s : D.IsHermitian := h
    obtain ⟨U, l, a, b, rfl⟩ : ∃ (U : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ D = U * diagonal l * Uᵀ :=
      ⟨s.eigenvectorUnitary, s.eigenvalues, s.eigenvectorUnitary.2.1, s.eigenvectorUnitary.2.2, s.spectral_theorem⟩
    have z : ∀ k, l k ≠ 0 := by simp_all [Finset.prod_eq_zero_iff]
    let M (f : Fin n → ℝ) := U * diagonal f * Uᵀ
    have S f i j : M f i j = ∑ k, U i k * f k * U j k := by simp [M, mul_apply, diagonal_apply]
    have P f g : M f * M g = M fun k ↦ f k * g k := by
      simp [M, mul_assoc, ← mul_assoc Uᵀ U, a, ← mul_assoc (diagonal f)]
    have E {f g} (w : ∀ k, f k * g k = 1) : (M f)⁻¹ = M g := inv_eq_right_inv (by simp [P, w, M, b])
    have I (c : Fin n → ℝ) i j : ∫ t in Ioi 0, M (fun k ↦ c k * exp (-(t * l k ^ 2))) i j = M (fun k ↦ c k * (l k ^ 2)⁻¹) i j := by
      simp only [S]
      rw [integral_finset_sum _ fun k _ ↦ (((Integrable.of_integral_ne_zero (by simp [ℓ (z k), z])).const_mul _).const_mul _).mul_const _]
      simp [integral_const_mul, integral_mul_const, ℓ, z]
    have e := E (f := l) (g := fun k ↦ l k * (l k ^ 2)⁻¹) (by simp [← mul_assoc, ← sq, z])
    have o := E (f := fun k ↦ l k * l k) (g := fun k ↦ (l k ^ 2)⁻¹) (by simp [← sq, z])
    simp only [M] at P e o I S
    refine ⟨U, l, a, b, rfl, z, by simpa, fun t i j ↦ ?_, fun i j ↦ by simpa [P, o] using I 1 i j, fun i j ↦ by simpa [P, e] using I l i j, by rw [P, o, P, e]⟩
    simp (disch := fun_prop) [P, S, deriv_fun_sum, ← Finset.sum_neg_distrib]
    congr! 1
    ring
  · exact fun l h ↦ ⟨by simp [ℓ h], by simp [integral_const_mul, ℓ h]; grind⟩
  · intro m x n h
    have q := Q n (abs_pos.2 h)
    simp only [show H m |x| = H m x by ext; simp [H]] at q
    constructor
    · rw [← q 1, ← integral_div]
      congr! 2
      grind
    · rw [← q (-1), ← integral_div, ← integral_const_mul]
      congr! 2 with t
      split_ifs <;> grind [abs_of_pos, abs_of_nonpos]
  · intro m x n h
    have ⟨s, e, q⟩ : ∃ s : ℝ, s * s = 1 ∧ ∀ᶠ y in 𝓝 x, (if 0 < y then 1 else -1) = s ∧ |y| = s * y := by
      obtain h | h := h.lt_or_gt
      · exact ⟨-1, by simp, (gt_mem_nhds h).mono fun y _ ↦ by grind⟩
      · exact ⟨1, by simp, (lt_mem_nhds h).mono fun y _ ↦ by grind⟩
    have D i j : deriv (fun y ↦ K m y i j) x = -m * s * (exp (-m * (s * x)) / 2) * (![![1, s], ![-s, -1]] : Fin 2 → Fin 2 → ℝ) i j :=
      (((((hasDerivAt_const_mul s).const_mul (-m)).exp.div_const 2).mul_const _).congr_of_eventuallyEq (q.mono fun y h ↦ by simp only [K, h]; rfl)).deriv.trans (by ring)
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [diracOp1D, D] <;> simp [K, q.self_of_nhds] <;> grind
    · intro i j
      have := add_one_le_exp (-(m * |x|))
      have := exp_le_one_iff.2 (show -(m * |x|) ≤ 0 by simp; positivity)
      rw [K]
      split_ifs <;> fin_cases i <;> fin_cases j <;> simp <;> grind
  · intro m _
    have t (A : Matrix (Fin 2) (Fin 2) ℝ) S : Tendsto (fun x ↦ (exp (-m * |x|) / 2) • A) (𝓝[S] 0) (𝓝 ((1 / 2 : ℝ) • A)) := by
      simpa using ((by fun_prop : Continuous fun x ↦ (exp (-m * |x|) / 2) • A).tendsto 0).mono_left nhdsWithin_le_nhds
    exact ⟨tendsto_nhdsWithin_congr (fun x (h : 0 < x) ↦ by simp only [K, if_pos h]; rfl) (t _ _),
      tendsto_nhdsWithin_congr (fun x (h : x < 0) ↦ by simp only [K, if_neg h.not_gt, neg_neg]; rfl) (t _ _),
      by ext i j; fin_cases i <;> fin_cases j <;> norm_num⟩
  · intro d x c h
    have n {y : Fin d → ℝ} (h : y ≠ 0) : 0 < ρ y := sqrt_pos.2 (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) (by simpa [sq_pos_iff, ne_iff] using h))
    have R (p : ℝ) {y : Fin d → ℝ} (h : y ≠ 0) i : HasDerivAt (fun s ↦ ρ (update y i s) ^ p) (p * y i * ρ y ^ (p - 2)) (y i) := by
      have w : 0 < √(∑ k, y k ^ 2) := n h
      refine (((HasDerivAt.fun_sum (u := .univ) fun k _ ↦ (hasDerivAt_pi.1 (hasDerivAt_update y i (y i)) k).fun_pow 2).sqrt (by simpa using (sqrt_pos.1 w).ne')).rpow_const (.inl (by simpa using w.ne'))).congr_deriv ?_
      simp [ρ, Pi.single_apply, rpow_sub w]
      field_simp
    have N : ρ x ^ 2 = ∑ k, x k ^ 2 := sq_sqrt (by positivity)
    intro G pG
    have g i {y} (h : y ≠ 0) : pG i y = (2 - d) * y i * ρ y ^ (-d : ℝ) := (R (2 - d) h i).deriv.trans (by ring_nf)
    refine ⟨(g · h), (Finset.sum_congr rfl fun i _ ↦ ((hasDerivAt_const_mul (2 - d : ℝ)).mul (R (-d) h i) |>.congr_of_eventuallyEq
        (((hasDerivAt_update x i (x i)).continuousAt.eventually_ne (by simpa)).mono fun s h ↦ by simp [g i h])).deriv.trans
        (show _ = (2 - d) * ρ x ^ (-d : ℝ) * (1 - d / ρ x ^ 2 * x i ^ 2) by simp [rpow_sub (n h)]; ring)).trans ?_, ?_⟩
    · simp only [← Finset.mul_sum, Finset.sum_sub_distrib, ← N]
      simp [(n h).ne']
    · have : (3 : ℝ) ≤ d := mod_cast c
      simp only [g _ h, mul_pow, ← Finset.sum_mul, ← Finset.mul_sum, ← N]
      refine (congrArg sqrt ?_).trans (sqrt_sq (mul_nonneg (by linarith) (rpow_nonneg (n h).le _)))
      rw [sub_eq_add_neg 1, rpow_add (n h)]
      simp
      ring
