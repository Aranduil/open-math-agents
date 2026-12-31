import OMAStatements.S_mo_315834_c2

namespace OMA.P_mo_315834_c2
open OMA.S_mo_315834_c2 Real Finset EuclideanGeometry

variable {n : ℕ}

theorem contDiff_f (a : Fin n → ℝ) (c : ℝ) : ContDiff ℝ 2 (f a c) := by
  unfold f
  have h := contDiff_norm_sq (n := 2) ℝ (E := EuclideanSpace ℝ (Fin n))
  exact (contDiff_const.div (contDiff_const.add h) fun x => by positivity).sub (by fun_prop)

theorem bl_grad (a : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    (∃ M : ℝ, ∀ x, ‖gradient (f a c) x‖ ≤ M) ∧ ∃ L : NNReal, LipschitzWith L (gradient (f a c)) := by
  let p : EuclideanSpace ℝ (Fin n) → WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := fun x => WithLp.toLp 2 (x, 1)
  have hp : ∀ x, ‖p x‖ ^ 2 = 1 + ‖x‖ ^ 2 := fun x => by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [p, add_comm]
  have hp1 : ∀ x, 1 ≤ ‖p x‖ := fun x => by nlinarith [hp x, norm_nonneg (p x), sq_nonneg ‖x‖]
  have hz : LipschitzWith 1 fun x => inversion 0 1 (p x) := LipschitzWith.of_dist_le_mul fun x y => by
    have h : ∀ x, p x ≠ 0 := fun x => norm_pos_iff.1 (by linarith [hp1 x])
    have e : dist (p x) (p y) = dist x y := by simp [p, WithLp.prod_dist_eq_of_L2]
    rw [dist_inversion_inversion (h x) (h y), e, dist_zero_right, dist_zero_right, NNReal.coe_one, one_pow]
    exact mul_le_mul_of_nonneg_right
      (div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le (hp1 x) (hp1 y)) (by positivity)) dist_nonneg
  let V := fun x : EuclideanSpace ℝ (Fin n) => ((inversion 0 1 (p x)).ofLp,
    (fun i => cos (a i * x i)), fun i => sin (a i * x i))
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin n → ℝ :=
    ContinuousLinearMap.pi fun i => a i • EuclideanSpace.proj i
  have hm : ∀ φ : ℝ → ℝ, LipschitzWith 1 φ → LipschitzWith (1 * ‖A‖₊) fun (x : EuclideanSpace ℝ (Fin n)) i => φ (a i * x i) := fun φ h =>
    (show LipschitzWith 1 fun (y : Fin n → ℝ) i => φ (y i) from LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
      exact fun i => (h.dist_le_mul _ _).trans (by simpa using dist_le_pi_dist x y i)).comp A.lipschitz
  let g : ℝ → ℝ := fun s => s⁻¹ * expNegInvGlue s
  have hg : ContDiff ℝ 1 g := by simpa using expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := 1) .X
  let Φ := fun v : (EuclideanSpace ℝ (Fin n) × ℝ) × (Fin n → ℝ) × (Fin n → ℝ) =>
    (2 * v.1.2 + 2 * exp (c ^ 2)⁻¹ * g (c ^ 2 * v.1.2) * ∏ i, v.2.1 i) •
        innerSL ℝ v.1.1 -
      (exp (c ^ 2)⁻¹ * expNegInvGlue (c ^ 2 * v.1.2)) •
        ∑ i, (∏ j ∈ univ.erase i, v.2.1 j) • -v.2.2 i • a i • EuclideanSpace.proj i
  have hB : ContDiff ℝ 1 fun v : (EuclideanSpace ℝ (Fin n) × ℝ) × (Fin n → ℝ) × (Fin n → ℝ) => innerSL ℝ v.1.1 :=
    (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp contDiff_fst.fst
  have hΦ : ContDiff ℝ 1 Φ := by dsimp only [Φ]; fun_prop
  have hd : ∀ x, HasFDerivAt (f a c) (Φ (V x)) x := fun x => by
    have hN := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have h1 := ((hasDerivAt_inv (by positivity : 1 + ‖x‖ ^ 2 ≠ 0)).comp_hasFDerivAt x (hN.const_add 1)).const_mul (-1)
    have h2 := HasFDerivAt.finsetProd (u := univ) (x := x) fun i _ =>
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.const_mul (a i)).cos
    have h3 := (hN.neg.mul_const (c ^ 2)⁻¹).exp
    refine (h1.sub (h2.mul h3)).congr_fderiv ?_
    have := hc.ne'
    have : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hG : exp (-‖x‖ ^ 2 * (c ^ 2)⁻¹) = exp (c ^ 2)⁻¹ * expNegInvGlue (c ^ 2 * (1 + ‖x‖ ^ 2)⁻¹) := by
      rw [expNegInvGlue, if_neg (not_le.2 (by positivity)), ← exp_add]
      congr 1; field_simp; ring
    have hz1 : (inversion 0 1 (p x)).ofLp = ((1 + ‖x‖ ^ 2)⁻¹ • x, (1 + ‖x‖ ^ 2)⁻¹) := by
      rw [inversion, dist_zero_right, div_pow, hp]; simp [p]
    simp only [Φ, V, g, hz1, Pi.neg_apply, hG, map_smulₛₗ, conj_trivial, PiLp.proj_apply]
    match_scalars <;> field_simp <;> ring
  have hm1 : ∀ x, V x ∈ Metric.closedBall 0 1 := fun x => by
    refine mem_closedBall_zero_iff.2 (norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩)
    · refine ((WithLp.prod_lipschitzWith_ofLp 2 _ _).norm_le_mul rfl (inversion 0 1 (p x))).trans ?_
      rw [NNReal.coe_one, one_mul, ← dist_zero_right, dist_inversion_center, one_pow, dist_zero_right]
      exact div_le_one_of_le₀ (hp1 x) (norm_nonneg _)
    all_goals exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp [V, abs_cos_le_one, abs_sin_le_one]
  have hk := isCompact_closedBall (0 : (EuclideanSpace ℝ (Fin n) × ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) 1
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn hΦ.continuous.continuousOn
  obtain ⟨K, hK⟩ := hΦ.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) hk
  have e : fderiv ℝ (f a c) = Φ ∘ V := funext fun x => (hd x).fderiv
  unfold gradient
  rw [e]
  exact ⟨⟨M, fun x => (LinearIsometryEquiv.norm_map _ _).trans_le (hM _ (hm1 x))⟩, _,
    (InnerProductSpace.toDual ℝ _).symm.lipschitz.comp (lipschitzOnWith_univ.1 (hK.comp
      (((WithLp.prod_lipschitzWith_ofLp 2 _ _).comp hz).prodMk
        ((hm _ lipschitzWith_cos).prodMk (hm _ lipschitzWith_sin))).lipschitzOnWith fun x _ => hm1 x))⟩

theorem f_min (a : Fin n → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
    f a c 0 < f a c x := by
  have h0 : f a c 0 = -2 := by simp [f]; norm_num
  have : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : -1 < -1 / (1 + ‖x‖ ^ 2) := by rw [lt_div_iff₀ (by positivity)]; nlinarith
  have h2 : (∏ i, cos (a i * x i)) * exp (-‖x‖ ^ 2 / c ^ 2) ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_prod, abs_exp]
    exact mul_le_one₀ (prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => abs_cos_le_one _) (exp_pos _).le
      (exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by simp) (sq_nonneg _)))
  rw [h0]; unfold f; linarith

theorem local_min (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) {c : ℝ} (hc : 0 < c) (k : Fin n → ℤ)
    (hk : k ≠ 0)
    (h : (∑ i, (2 * π * k i / a i) ^ 2) * (1 + ∑ i, (2 * π * k i / a i) ^ 2) ≤ c ^ 2) :
    ∃ x : EuclideanSpace ℝ (Fin n),
      (∀ i, |x i - 2 * π * k i / a i| < π / (2 * a i)) ∧ IsLocalMin (f a c) x ∧ f a c 0 < f a c x := by
  have hd : ∀ i, 0 < π / (2 * a i) := fun i => by have := ha i; positivity
  obtain ⟨p, hp⟩ : ∃ p : EuclideanSpace ℝ (Fin n), ∀ i, p i = 2 * π * k i / a i :=
    ⟨WithLp.toLp 2 fun i => 2 * π * k i / a i, fun i => rfl⟩
  simp only [← hp, ← EuclideanSpace.real_norm_sq_eq] at h ⊢
  have hne : ∀ x : EuclideanSpace ℝ (Fin n), (∀ i, |x i - p i| < π / (2 * a i)) → x ≠ 0 := by
    rintro x hx rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
    have h1 := hx i
    have h2 : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    have e : p i = k i * (4 * (π / (2 * a i))) := by rw [hp]; ring
    have := hd i
    rw [PiLp.zero_apply, zero_sub, abs_neg, e, abs_mul,
      abs_of_pos (by positivity : 0 < 4 * (π / (2 * a i)))] at h1
    nlinarith
  have hpn : 0 < ‖p‖ := norm_pos_iff.2 (hne p fun i => by simpa using hd i)
  have hfp : f a c p < -1 := by
    have hcos : ∏ i, cos (a i * p i) = 1 := prod_eq_one fun i _ => by
      rw [show a i * p i = k i * (2 * π) by rw [hp]; have := (ha i).ne'; field_simp, cos_int_mul_two_pi]
    unfold f
    rw [hcos, one_mul, neg_div, neg_div]
    have h1 := add_one_lt_exp (x := -(‖p‖ ^ 2 / c ^ 2)) (neg_ne_zero.2 (by positivity))
    have h2 : ‖p‖ ^ 2 / c ^ 2 ≤ 1 / (1 + ‖p‖ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  let e := PiLp.homeomorph 2 fun _ : Fin n => ℝ
  have hK : IsCompact (e ⁻¹' Set.univ.pi fun i => Metric.closedBall (p i) (π / (2 * a i))) :=
    e.isCompact_preimage.2 (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have hpK : p ∈ e ⁻¹' Set.univ.pi fun i => Metric.closedBall (p i) (π / (2 * a i)) :=
    fun i _ => Metric.mem_closedBall_self (hd i).le
  obtain ⟨x, hxK, hx⟩ := hK.exists_isMinOn ⟨p, hpK⟩ (contDiff_f a c).continuous.continuousOn
  have hxU : ∀ i, |x i - p i| < π / (2 * a i) := fun i => by
    refine lt_of_le_of_ne (hxK i trivial) fun heq => ?_
    have hz : cos (a i * x i) = 0 := by
      have hai := (ha i).ne'
      rw [show a i * x i = a i * (x i - p i) + k i * (2 * π) by rw [hp]; field_simp; ring,
        cos_add_int_mul_two_pi, ← cos_abs, abs_mul, abs_of_pos (ha i), heq,
        show a i * (π / (2 * a i)) = π / 2 by field_simp, cos_pi_div_two]
    have h0 : f a c x = -1 / (1 + ‖x‖ ^ 2) := by
      unfold f; rw [prod_eq_zero (mem_univ i) hz]; ring
    have h1 : -1 ≤ -1 / (1 + ‖x‖ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg ‖x‖]
    have h2 : f a c x ≤ f a c p := hx hpK
    linarith
  have hU := (isOpen_set_pi Set.finite_univ fun i _ =>
    Metric.isOpen_ball (x := p i) (ε := π / (2 * a i))).preimage e.continuous
  exact ⟨x, hxU, hx.isLocalMin (Filter.mem_of_superset (hU.mem_nhds fun i _ => hxU i)
    fun y hy i hi => Metric.ball_subset_closedBall (hy i hi)), f_min a c x (hne x hxU)⟩

end OMA.P_mo_315834_c2

open OMA.S_mo_315834_c2 OMA.P_mo_315834_c2 Real Finset in
theorem OMA.solution : type_of% @OMA.S_mo_315834_c2.main := by
  intro n hn a ha N hN
  let R := ∑ i, (2 * π * N / a i) ^ 2
  have hR : 0 ≤ R := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨1 + R, by positivity, fun c hc => ?_⟩
  have hc0 : 0 < c := by linarith
  have key := fun (k : Fin n → ℤ) (hk : k ≠ 0) (hkN : ∀ i, |k i| ≤ (N : ℤ)) =>
    local_min a ha hc0 k hk (by
      have h1 : ∑ i, (2 * π * k i / a i) ^ 2 ≤ R := sum_le_sum fun i _ => by
        have : (k i : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
          exact_mod_cast sq_le_sq' (abs_le.1 (hkN i)).1 (abs_le.1 (hkN i)).2
        simp only [div_pow, mul_pow]; gcongr
      have h0 : 0 ≤ ∑ i, (2 * π * k i / a i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      nlinarith)
  refine ⟨contDiff_f a c, fun hconv => ?_, f_min a c, fun x => by simp [f], key, bl_grad a hc0⟩
  obtain ⟨x, -, hx, hlt⟩ := key (fun _ => 1) (fun h => by simpa using congrFun h ⟨0, hn⟩)
    (fun _ => by simpa using hN)
  exact not_le.2 hlt (IsMinOn.of_isLocalMin_of_convex_univ hx hconv 0)
