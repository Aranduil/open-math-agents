import OMAStatements.S_mo_102487_c2

namespace OMA.P_mo_102487_c2

open OMA.S_mo_102487_c2
open MeasureTheory ComplexConjugate
open scoped InnerProductSpace lp

lemma dual_of_basis {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ι ℂ H) : IsDualFramePair e e := by
  have key h : HasSum (fun n => ‖⟪e n, h⟫_ℂ‖ ^ 2) (‖h‖ ^ 2) := by
    simpa [e.repr_apply_apply] using lp.hasSum_norm (p := 2) (by norm_num) (e.repr h)
  have hfr : IsFrame e := ⟨1, 1, one_pos, fun h => ⟨(key h).summable, by simp [(key h).tsum_eq]⟩⟩
  exact ⟨hfr, hfr, fun h => by simpa [e.repr_apply_apply] using e.hasSum_repr h⟩

section A
variable {G H ι : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
  (μ : Measure G) [μ.IsAddRightInvariant]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H G ℂ]

variable (H) in
noncomputable def rep (x : G) : H := RKHS.kerFun H x 1

lemma rep_inner (x : G) (h : H) : ⟪rep H x, h⟫_ℂ = h x := by simp [rep]

lemma rep_symm (x y : G) : conj (rep H x y) = rep H y x := by
  rw [← rep_inner y, ← rep_inner x, inner_conj_symm]

lemma ker_hasSum {f g : ι → H} (hd : IsDualFramePair f g) (x y : G) :
    HasSum (fun n => f n x * conj (g n y)) (rep H y x) := by
  simpa [inner_smul_right, rep_inner, ← inner_conj_symm (g _), mul_comm] using
    (hd.2.2 (rep H y)).mapL (innerSL ℂ (rep H x))

lemma inv_iff (hL : HasL2Inner μ H) :
    (∃ k : G → ℂ, ∀ x y, rep H y x = k (x - y)) ↔ TranslationInvariant G H := by
  constructor
  · rintro ⟨k, hk⟩ a h
    let J : H →ₗᵢ[ℂ] Lp ℂ 2 μ := LinearMap.isometryOfInner
      { toFun := fun w => (hL.1 w).toLp _
        map_add' := fun u v => by simp [← MemLp.toLp_add, RKHS.coe_add]; rfl
        map_smul' := fun c v => by simp [← MemLp.toLp_const_smul, RKHS.coe_smul]; rfl }
      fun u v => by
        rw [hL.2, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hL.1 u).coeFn_toLp, (hL.1 v).coeFn_toLp] with y h1 h2
        simp [h1, h2, mul_comm]
    have hm := (hL.1 h).comp_measurePreserving (measurePreserving_add_right μ a)
    refine ⟨J.toContinuousLinearMap.adjoint (hm.toLp _), fun x => ?_⟩
    rw [← rep_inner, ContinuousLinearMap.adjoint_inner_right, ← rep_inner (x + a),
      hL.2, ← integral_add_right_eq_self _ a, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hL.1 (rep H x)).coeFn_toLp, hm.coeFn_toLp] with y h1 h2
    have : rep H (x + a) (y + a) = rep H x y := by rw [hk, hk, add_sub_add_right_eq_sub]
    simp [J, h1, h2, this, mul_comm]
  · intro hT
    refine ⟨rep H 0, fun x y => ?_⟩
    obtain ⟨v, hv⟩ := hT (-y) (rep H 0)
    have : v = rep H y := by
      refine ext_inner_right ℂ fun h => ?_
      obtain ⟨w, hw⟩ := hT y h
      rw [rep_inner, show h y = w 0 by simp [hw], ← rep_inner 0 w, hL.2, hL.2, ← integral_add_right_eq_self (μ := μ) _ y]
      congr 1; ext z
      simp [hv, hw]
    simp [← this, hv, sub_eq_add_neg]

end A

section C
open AddCircle ContinuousMap
variable {T : ℝ} [hT : Fact (0 < T)]

lemma fourier_ker (n : ℤ) (x y : AddCircle T) :
    fourier n x * conj (fourier n y) = fourier n (x - y) := by
  rw [← fourier_neg]
  simp [fourier_apply, sub_eq_add_neg, toCircle_add, smul_add]

noncomputable def u : C(AddCircle T, ℂ) := ⟨fun x => Circle.exp ‖x‖, by fun_prop⟩

lemma u_conj (x : AddCircle T) : conj (u x) * u x = 1 := by simp [u, Complex.conj_mul']

noncomputable def phi (n : ℤ) : C(AddCircle T, ℂ) := u * fourier n

lemma phi_ker (n : ℤ) (x y : AddCircle T) :
    phi n x * conj (phi n y) = u x * conj (u y) * fourier n (x - y) := by
  rw [← fourier_ker]; simp [phi]; ring

lemma phi_on : Orthonormal ℂ
    (fun n => toLp 2 (haarAddCircle (T := T)) ℂ (phi n)) := by
  have h := orthonormal_iff_ite.1 (orthonormal_fourier (T := T))
  refine orthonormal_iff_ite.2 fun i j => (?_ : _ = _).trans (h i j)
  simp only [fourierLp, ContinuousMap.inner_toLp]
  congr 1; ext x
  simp only [phi, ContinuousMap.mul_apply, map_mul]
  linear_combination (fourier j x * conj (fourier i x)) * u_conj x

lemma phi_dual : IsDualFramePair
    (fun n => toLp 2 (haarAddCircle (T := T)) ℂ (phi n))
    (fun n => toLp 2 (haarAddCircle (T := T)) ℂ (phi n)) := by
  have hm : DenseRange (ContinuousLinearMap.mul ℂ C(AddCircle T, ℂ) u) :=
    Function.Surjective.denseRange fun f => ⟨star u * f, by
      ext x; simp [← mul_assoc, mul_comm (u x), u_conj]⟩
  have hd := DenseRange.topologicalClosure_map_submodule
    (f := (toLp 2 (haarAddCircle (T := T)) ℂ).comp (ContinuousLinearMap.mul ℂ _ u))
    ((toLp_denseRange ℂ _ ℂ (by simp)).comp hm (map_continuous _)) span_fourier_closure_eq_top
  rw [Submodule.map_span, ← Set.range_comp] at hd
  have := dual_of_basis (HilbertBasis.mk phi_on hd.ge)
  rwa [HilbertBasis.coe_mk phi_on hd.ge] at this

lemma phi_not (F : Finset ℤ) (hF : F.Nonempty) : ¬ IsConvolutionKernel
    (fun x y : AddCircle T => ∑ n ∈ F, phi n x * conj (phi n y)) := by
  rintro ⟨k, hk⟩
  have hT0 := hT.out
  have hcont : Continuous (fun t : ℝ => (∑ n ∈ F, fourier n (t : AddCircle T) : ℂ)) := by fun_prop
  obtain ⟨δ, hD, h0, h1⟩ := ((((hcont.continuousAt (x := 0)).eventually_ne (y := 0)
    (by simp [hF.ne_empty])).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (show 0 < min (T / 2) 1 by positivity))).exists
  rw [lt_min_iff] at h1
  have e := hk δ 0
  rw [show (δ : AddCircle T) - 0 = 0 - -δ by simp, ← hk 0 (-δ)] at e
  simp only [phi_ker, ← Finset.mul_sum, sub_zero, zero_sub, neg_neg] at e
  have n1 : ‖(δ : AddCircle T)‖ = δ := by
    rw [(norm_coe_eq_abs_iff T hT0.ne').2] <;> simp [abs_of_pos, h0, hT0, h1.1.le]
  have e2 := Complex.conj_eq_iff_im.1 (show conj (u (δ : AddCircle T)) = u (δ : AddCircle T) by
    simpa [u] using (mul_right_cancel₀ hD e).symm)
  simp [u, n1, Complex.exp_ofReal_mul_I_im] at e2
  exact (Real.sin_pos_of_pos_of_lt_pi h0 (h1.2.trans (by linarith [Real.pi_gt_three]))).ne' e2

end C

section B

noncomputable instance rk : RKHS ℂ ℓ²(ℤ, ℂ) ℝ ℂ where
  coeCLM := ContinuousLinearMap.pi fun x => lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 ⌊x⌋
  coeCLM_injective c d h := lp.ext (funext fun n => by
    have := congrFun h n; simp at this; exact this)

lemma rk_apply (c : ℓ²(ℤ, ℂ)) (x : ℝ) : (DFunLike.coe c : ℝ → ℂ) x = c ⌊x⌋ := rfl

lemma mp_floor : MeasurePreserving (fun x : ℝ => ⌊x⌋) volume Measure.count :=
  ⟨Int.measurable_floor, Measure.ext_of_singleton fun n => by
    simp [Measure.map_apply Int.measurable_floor, Int.preimage_floor_singleton]⟩

lemma l2 : HasL2Inner volume ℓ²(ℤ, ℂ) := by
  refine ⟨fun c => MemLp.comp_measurePreserving (g := fun n => c n) ?_ mp_floor, fun c d => ?_⟩
  · rw [memLp_two_iff_integrable_sq_norm .of_discrete, integrable_count_iff]
    simpa using (lp.memℓp c).summable (by simp)
  · have hi : Integrable (fun n => conj (c n) * d n) (Measure.count : Measure ℤ) :=
      integrable_count_iff.2 (by simpa [mul_comm] using (lp.summable_inner (𝕜 := ℂ) c d).norm)
    simp only [rk_apply]
    rw [← integral_map (f := fun n => conj (c n) * d n) Int.measurable_floor.aemeasurable .of_discrete,
      mp_floor.map_eq, integral_countable hi, lp.inner_eq_tsum]
    simp [mul_comm]

noncomputable def bas : HilbertBasis ℤ ℂ ℓ²(ℤ, ℂ) := ⟨.refl ℂ _⟩

lemma bas_apply (n : ℤ) (x : ℝ) : (DFunLike.coe (bas n) : ℝ → ℂ) x = if ⌊x⌋ = n then 1 else 0 := by
  rw [rk_apply, ← bas.repr_symm_single]
  change (lp.single 2 n (1 : ℂ) : ℤ → ℂ) ⌊x⌋ = _
  simp [Pi.single_apply]

end B

end OMA.P_mo_102487_c2

theorem OMA.solution : type_of% @OMA.S_mo_102487_c2.main := by
  refine ⟨?_, ⟨lp (fun _ : ℤ => ℂ) 2, _, _, inferInstance, OMA.P_mo_102487_c2.rk, OMA.P_mo_102487_c2.bas,
    OMA.P_mo_102487_c2.l2, fun n x => ?_, OMA.P_mo_102487_c2.bas.orthonormal,
    OMA.P_mo_102487_c2.dual_of_basis OMA.P_mo_102487_c2.bas, ?_⟩,
    fun T _ => ⟨fun F => ⟨fun z => ∑ n ∈ F, fourier n z, fun x y => ?_⟩, OMA.P_mo_102487_c2.phi,
      OMA.P_mo_102487_c2.phi_on, OMA.P_mo_102487_c2.phi_dual, OMA.P_mo_102487_c2.phi_not⟩⟩
  · intro G H ι _ _ _ _ _ _ μ _ _ _ _ _ f g hL hd
    have K x y := OMA.P_mo_102487_c2.ker_hasSum hd x y
    refine ⟨fun x y => (K x y).summable, fun h x => ?_, ?_⟩
    · rw [← OMA.P_mo_102487_c2.rep_inner, hL.2]
      simp only [(K _ _).tsum_eq, ← OMA.P_mo_102487_c2.rep_symm x, mul_comm]
    · simp only [(K _ _).tsum_eq]
      exact OMA.P_mo_102487_c2.inv_iff μ hL
  · simp [OMA.P_mo_102487_c2.bas_apply, Set.indicator_apply, Int.floor_eq_iff]
  · rintro ⟨k, hk⟩
    have e := (hk 0 (1 / 2)).trans ((by norm_num : k (0 - 1 / 2) = k (1 / 2 - 1)).trans (hk (1 / 2) 1).symm)
    norm_num [OMA.P_mo_102487_c2.bas_apply, ite_mul] at e
  · exact Finset.sum_congr rfl fun n _ => OMA.P_mo_102487_c2.fourier_ker n x y
