import OMAStatements.S_arxiv_2508_04639_c2

open OMA.S_arxiv_2508_04639_c2
open scoped BigOperators ENNReal

noncomputable section

private abbrev H := lp (fun _ : ℕ => ℝ) 2
private def w (n : ℕ) : ℝ := (n.factorial : ℝ)⁻¹
private lemma w_ne (n : ℕ) : w n ≠ 0 := by
  exact inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)

private lemma bound (v : H) (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    ‖v n * w n‖ * r ^ n ≤ ‖v‖ * (r ^ n / n.factorial) := by
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ w n by unfold w; positivity)]
  calc
    ‖v n‖ * w n * r ^ n ≤ ‖v‖ * w n * r ^ n := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by norm_num) v n)
          (by unfold w; positivity)) (pow_nonneg hr n)
    _ = _ := by unfold w; rw [div_eq_mul_inv]; ring

private lemma summNorm (v : H) (r : ℝ) (hr : 0 ≤ r) :
    Summable (fun n => ‖v n * w n‖ * r ^ n) := by
  refine ((Real.summable_pow_div_factorial r).mul_left ‖v‖).of_norm_bounded ?_
  intro n
  rw [Real.norm_of_nonneg (by positivity)]
  exact bound v r hr n

private lemma summ (v : H) (x : ℝ) :
    Summable (fun n => v n * w n * x ^ n) := by
  apply Summable.of_norm
  simpa only [norm_mul, norm_pow] using summNorm v ‖x‖ (norm_nonneg x)

private def emb : H →ₗ[ℝ] (ℝ → ℝ) where
  toFun v x := ∑' n, v n * w n * x ^ n
  map_add' u v := by
    ext x
    simpa only [Pi.add_apply, lp.coeFn_add, add_mul] using
      (summ u x).tsum_add (summ v x)
  map_smul' c v := by
    ext x
    simpa only [Pi.smul_apply, smul_eq_mul, lp.coeFn_smul, RingHom.id_apply, mul_assoc] using
      (summ v x).tsum_mul_left c

private def series (v : H) : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ (fun n => v n * w n)

private lemma expansion (v : H) : HasFPowerSeriesOnBall (emb v) (series v) 0 ⊤ := by
  refine ⟨?_, by simp, ?_⟩
  · have hr : (series v).radius = ⊤ := by
      apply ENNReal.eq_top_of_forall_nnreal_le
      intro r
      apply FormalMultilinearSeries.le_radius_of_summable
      simpa [series, FormalMultilinearSeries.ofScalars, norm_smul,
        ContinuousMultilinearMap.norm_mkPiAlgebraFin] using
        summNorm v r r.coe_nonneg
    rw [hr]
  · intro x hx
    change HasSum (fun n => series v n (fun _ => x)) (emb v (0 + x))
    rw [zero_add]
    refine (summ v x).hasSum.congr_fun ?_
    intro n
    simp [series, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

private def hb : HilbertBasis ℕ ℝ H := .ofRepr (LinearIsometryEquiv.refl ℝ H)
private def basis (n : ℕ) : H := hb n

private lemma basis_eq (n : ℕ) : basis n = lp.single 2 n 1 := by
  unfold basis
  rw [← hb.repr_symm_single]
  have hid (v : H) : hb.repr.symm v = v := by
    apply hb.repr.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [hid]

private lemma emb_basis (n : ℕ) : emb (basis n) = fun x => w n * x ^ n := by
  funext x
  change (∑' k, basis n k * w k * x ^ k) = _
  rw [tsum_eq_single n]
  · simp [basis_eq]
  · intro k hk
    rw [basis_eq, lp.single_apply_ne _ _ _ hk, zero_mul, zero_mul]

private lemma deriv_basis (i j : ℕ) (x : ℝ) :
    iteratedDeriv i (emb (basis j)) x =
      w j * ((j.descFactorial i : ℕ) : ℝ) * x ^ (j - i) := by
  rw [emb_basis]
  simp [iteratedDeriv_const_mul_field, iteratedDeriv_pow, mul_assoc]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2508_04639_c2.main) := by
  classical
  intro h
  have hi : Function.Injective emb := by
    intro u v huv
    have he := (expansion u).hasFPowerSeriesAt.eq_formalMultilinearSeries
      (huv ▸ (expansion v).hasFPowerSeriesAt)
    ext n
    have hn := congrFun (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ he) n
    exact mul_right_cancel₀ (w_ne n) hn
  have ha (v : H) : AnalyticOnNhd ℝ (emb v) Set.univ := by
    intro x hx
    exact (expansion v).analyticAt_of_mem (by simp [Metric.eball_top])
  have hc (x : ℝ) : Continuous (fun v : H => emb v x) := by
    let ev : H →ₗ[ℝ] ℝ := (LinearMap.proj x).comp emb
    have hev (v : H) : ‖ev v‖ ≤ (∑' n : ℕ, ‖x‖ ^ n / n.factorial) * ‖v‖ := by
      change ‖∑' n, v n * w n * x ^ n‖ ≤ _
      apply (tsum_of_norm_bounded ((Real.summable_pow_div_factorial ‖x‖).mul_left ‖v‖).hasSum ?_).trans
      · rw [tsum_mul_left, mul_comm]
      · intro n
        simpa only [norm_mul, norm_pow] using bound v ‖x‖ (norm_nonneg x) n
    exact (ev.mkContinuous _ hev).continuous
  have ho : Orthonormal ℝ basis := hb.orthonormal
  have hs : (Submodule.span ℝ (Set.range basis)).topologicalClosure = ⊤ := hb.dense_span
  have hz (x : ℝ) : emb (basis 0) x ≠ 0 := by
    simp [emb_basis, w]
  have hw (m : ℕ) (x : ℝ) :
      wronskian (fun j : Fin m => emb (basis j.val)) x ≠ 0 := by
    unfold wronskian
    rw [Matrix.det_of_isUpperTriangular]
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      simp [deriv_basis, Nat.descFactorial_self, w, Nat.factorial_ne_zero]
    · intro i j hij
      have hlt : j.val < i.val := hij
      simp [deriv_basis, Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
  obtain ⟨a, hr, hf, _⟩ := h ℝ H ℕ emb basis hi
    (fun v => (continuousOn_univ.mp (ha v).continuousOn).measurable)
    ha hc ho hs ⟨0, hz⟩
    (fun hf => False.elim (@not_finite ℕ inferInstance hf))
    (fun _ _ => ⟨Equiv.refl _, hz, fun m _ x => hw m x⟩)
  have horder : basisOrder ℕ = none := by
    simp [basisOrder, show ¬ Finite ℕ from fun hf => @not_finite ℕ inferInstance hf]
  rw [horder] at hr hf
  obtain ⟨j, hj⟩ := hr 0
  have hh := (hf.1 j).2 0
  have hs₀ : (∑' i, a i 0 * iteratedDeriv i (emb (basis j)) 0) = a j 0 := by
    rw [tsum_eq_single j]
    · rw [emb_basis, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, if_pos rfl]
      simp [w, Nat.factorial_ne_zero]
    · intro i hij
      rw [emb_basis, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, if_neg hij]
      simp
  exact hj (hs₀.symm.trans hh.tsum_eq)
