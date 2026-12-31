import OMAStatements.S_arxiv_2508_04639_c2

namespace OMA.P_arxiv_2508_04639_c2

open OMA.S_arxiv_2508_04639_c2
open Filter Topology

private abbrev Fock : Type := lp (fun _ : ℕ => ℂ) 2

private noncomputable def invSqrtFact (n : ℕ) : ℝ :=
  (Real.sqrt (n.factorial : ℝ))⁻¹

private lemma invSqrtFact_pos (n : ℕ) : 0 < invSqrtFact n :=
  inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n)))

private lemma invSqrtFact_ne_zero (n : ℕ) : (invSqrtFact n : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (invSqrtFact_pos n).ne'

private lemma summable_pow_invSqrtFact (r : ℝ) (hr : 0 ≤ r) :
    Summable fun n : ℕ => r ^ n * invSqrtFact n := by
  by_cases h0 : r = 0
  · subst h0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    simp only [Finset.mem_singleton] at hn
    simp [zero_pow hn]
  · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm h0)
    have hpos : ∀ n : ℕ, 0 < r ^ n * invSqrtFact n := fun n =>
      mul_pos (pow_pos hrp n) (invSqrtFact_pos n)
    apply summable_of_ratio_test_tendsto_lt_one (l := 0) (by norm_num)
    · exact Eventually.of_forall fun n => (hpos n).ne'
    · have hratio : ∀ n : ℕ,
          ‖r ^ (n + 1) * invSqrtFact (n + 1)‖ / ‖r ^ n * invSqrtFact n‖ =
            r * (Real.sqrt (n + 1 : ℝ))⁻¹ := by
        intro n
        rw [Real.norm_of_nonneg (hpos (n + 1)).le, Real.norm_of_nonneg (hpos n).le]
        have hf : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hsqrt : Real.sqrt ((n + 1).factorial : ℝ) =
            Real.sqrt (n + 1 : ℝ) * Real.sqrt (n.factorial : ℝ) := by
          rw [hf, Real.sqrt_mul (by positivity)]
        simp only [invSqrtFact, hsqrt, pow_succ]
        have h1 : Real.sqrt (n.factorial : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have h2 : Real.sqrt (n + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have h3 : r ^ n ≠ 0 := (pow_pos hrp n).ne'
        field_simp
      simp_rw [hratio]
      have ht : Tendsto (fun n : ℕ => (Real.sqrt (n + 1 : ℝ))⁻¹) atTop (𝓝 0) := by
        refine tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ?_)
        exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
      simpa using ht.const_mul r

private lemma summable_term (c : Fock) (z : ℂ) :
    Summable fun n : ℕ => ‖c n * (invSqrtFact n : ℂ) * z ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_pow_invSqrtFact ‖z‖ (norm_nonneg z)).mul_left ‖c‖)
  have hcn : ‖c n‖ ≤ ‖c‖ := lp.norm_apply_le_norm (by norm_num) c n
  have hinv : 0 ≤ invSqrtFact n := (invSqrtFact_pos n).le
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hinv]
  calc ‖c n‖ * invSqrtFact n * ‖z‖ ^ n
      ≤ ‖c‖ * invSqrtFact n * ‖z‖ ^ n := by gcongr
    _ = ‖c‖ * (‖z‖ ^ n * invSqrtFact n) := by ring

private noncomputable def fockEval (c : Fock) (z : ℂ) : ℂ :=
  ∑' n : ℕ, c n * (invSqrtFact n : ℂ) * z ^ n

private noncomputable def fockEmbed : Fock →ₗ[ℂ] (ℂ → ℂ) where
  toFun := fockEval
  map_add' c d := by
    funext z
    simp only [fockEval, lp.coeFn_add, Pi.add_apply, add_mul]
    exact (summable_term c z).of_norm.tsum_add (summable_term d z).of_norm
  map_smul' a c := by
    funext z
    simp only [fockEval, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact tsum_mul_left

private noncomputable def fockSeries (c : Fock) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun n => c n * (invSqrtFact n : ℂ)

private lemma fockEmbed_hasFPowerSeriesOnBall (c : Fock) :
    HasFPowerSeriesOnBall (fockEmbed c) (fockSeries c) 0 ⊤ := by
  refine ⟨?_, by simp, ?_⟩
  · rw [top_le_iff]
    by_contra hne
    have hlt : (fockSeries c).radius < ⊤ := lt_top_iff_ne_top.mpr hne
    let r : NNReal := (fockSeries c).radius.toNNReal + 1
    have hsum := (summable_pow_invSqrtFact (r : ℝ) r.coe_nonneg).mul_left ‖c‖
    have hlim : Tendsto (fun n : ℕ => ‖c‖ * ((r : ℝ) ^ n * invSqrtFact n)) atTop (𝓝 0) :=
      hsum.tendsto_atTop_zero
    obtain ⟨B, hB⟩ := hlim.bddAbove_range
    have hle : (r : ENNReal) ≤ (fockSeries c).radius := by
      refine FormalMultilinearSeries.le_radius_of_bound (fockSeries c) (max B 0) fun n => ?_
      have hnorm_p : ‖fockSeries c n‖ = ‖c n * (invSqrtFact n : ℂ)‖ := by
        simp [fockSeries]
      have hinv : 0 ≤ invSqrtFact n := (invSqrtFact_pos n).le
      rw [hnorm_p, norm_mul, Complex.norm_real, Real.norm_of_nonneg hinv]
      have hcn : ‖c n‖ ≤ ‖c‖ := lp.norm_apply_le_norm (by norm_num) c n
      calc ‖c n‖ * invSqrtFact n * (r : ℝ) ^ n
          ≤ ‖c‖ * invSqrtFact n * (r : ℝ) ^ n := by gcongr
        _ = ‖c‖ * ((r : ℝ) ^ n * invSqrtFact n) := by ring
        _ ≤ B := hB ⟨n, rfl⟩
        _ ≤ max B 0 := le_max_left _ _
    have hgt : (fockSeries c).radius < (r : ENNReal) := by
      have heq : ((fockSeries c).radius.toNNReal : ENNReal) = (fockSeries c).radius :=
        ENNReal.coe_toNNReal hne
      calc (fockSeries c).radius
          = ((fockSeries c).radius.toNNReal : ENNReal) := heq.symm
        _ < ((fockSeries c).radius.toNNReal : ENNReal) + 1 := by
            exact ENNReal.lt_add_right ENNReal.coe_ne_top one_ne_zero
        _ = (r : ENNReal) := by simp [r]
    exact not_le_of_gt hgt hle
  · intro y _
    simp only [zero_add, fockEmbed, LinearMap.coe_mk, AddHom.coe_mk, fockEval]
    have heq : (fun n : ℕ => fockSeries c n fun _ => y) =
        fun n : ℕ => c n * (invSqrtFact n : ℂ) * y ^ n := by
      funext n
      simp [fockSeries, mul_comm]
    rw [heq]
    exact (summable_term c y).of_norm.hasSum

private lemma fockEmbed_analytic (c : Fock) : AnalyticOnNhd ℂ (fockEmbed c) Set.univ := by
  have h := (fockEmbed_hasFPowerSeriesOnBall c).analyticOnNhd
  rwa [Metric.eball_top] at h

private lemma fockEmbed_measurable (c : Fock) :
    @Measurable ℂ ℂ (borel ℂ) (borel ℂ) (fockEmbed c) := by
  have hcont : Continuous (fockEmbed c) :=
    continuousOn_univ.mp (fockEmbed_analytic c).continuousOn
  exact hcont.measurable

private lemma fockEmbed_injective : Function.Injective fockEmbed := by
  intro c d hcd
  have h0 : fockEmbed (c - d) = 0 := by rw [map_sub, hcd, sub_self]
  have hs : HasFPowerSeriesAt (0 : ℂ → ℂ) (fockSeries (c - d)) 0 := by
    rw [← h0]
    exact (fockEmbed_hasFPowerSeriesOnBall (c - d)).hasFPowerSeriesAt
  have hzero : HasFPowerSeriesAt (𝕜 := ℂ) (0 : ℂ → ℂ) (0 : FormalMultilinearSeries ℂ ℂ ℂ) 0 := by
    have hb : HasFPowerSeriesOnBall (𝕜 := ℂ) (0 : ℂ → ℂ) (0 : FormalMultilinearSeries ℂ ℂ ℂ) 0 1 :=
      ⟨by simp, zero_lt_one, fun _ => by simp [hasSum_zero]⟩
    exact hb.hasFPowerSeriesAt
  have hser : fockSeries (c - d) = 0 := hs.eq_formalMultilinearSeries hzero
  have hsc : (fun n : ℕ => (c - d) n * (invSqrtFact n : ℂ)) = 0 :=
    (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp hser
  have hsub0 : c - d = 0 := by
    ext n
    have hn : (c - d) n * (invSqrtFact n : ℂ) = 0 := congrFun hsc n
    exact (mul_eq_zero.mp hn).resolve_right (invSqrtFact_ne_zero n)
  exact sub_eq_zero.mp hsub0

private lemma fockEmbed_eval_continuous (z : ℂ) : Continuous (fun c : Fock => fockEmbed c z) := by
  let L : Fock →ₗ[ℂ] ℂ := {
    toFun := fun c => fockEmbed c z
    map_add' := fun c d => congrFun (fockEmbed.map_add c d) z
    map_smul' := fun a c => congrFun (fockEmbed.map_smul a c) z
  }
  refine (L.mkContinuous (∑' n : ℕ, ‖z‖ ^ n * invSqrtFact n) fun c => ?_).continuous
  change ‖fockEval c z‖ ≤ _
  calc ‖∑' n : ℕ, c n * (invSqrtFact n : ℂ) * z ^ n‖
      ≤ ∑' n : ℕ, ‖c n * (invSqrtFact n : ℂ) * z ^ n‖ :=
        norm_tsum_le_tsum_norm (summable_term c z)
    _ ≤ ∑' n : ℕ, ‖c‖ * (‖z‖ ^ n * invSqrtFact n) := by
        refine (summable_term c z).tsum_le_tsum (fun n => ?_)
          ((summable_pow_invSqrtFact ‖z‖ (norm_nonneg z)).mul_left ‖c‖)
        have hcn : ‖c n‖ ≤ ‖c‖ := lp.norm_apply_le_norm (by norm_num) c n
        have hinv : 0 ≤ invSqrtFact n := (invSqrtFact_pos n).le
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hinv]
        calc ‖c n‖ * invSqrtFact n * ‖z‖ ^ n
            ≤ ‖c‖ * invSqrtFact n * ‖z‖ ^ n := by gcongr
          _ = ‖c‖ * (‖z‖ ^ n * invSqrtFact n) := by ring
    _ = (∑' n : ℕ, ‖z‖ ^ n * invSqrtFact n) * ‖c‖ := by rw [tsum_mul_left, mul_comm]

private noncomputable def fockBasis (n : ℕ) : Fock :=
  lp.single 2 n (1 : ℂ)

private lemma fockBasis_orthonormal : Orthonormal ℂ fockBasis := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_eq_tsum]
  by_cases h : i = j
  · subst h
    simp only [if_true]
    rw [tsum_eq_single i]
    · simp [fockBasis]
    · intro k hk
      simp [fockBasis, hk]
  · simp only [if_neg h]
    have hzero : (fun k : ℕ => @inner ℂ ℂ _ (fockBasis i k) (fockBasis j k)) = fun _ => 0 := by
      funext k
      by_cases hki : k = i
      · subst hki
        simp [fockBasis, h]
      · simp [fockBasis, Pi.single_apply, hki]
    rw [hzero, tsum_zero]

private lemma fockBasis_dense :
    (Submodule.span ℂ (Set.range fockBasis)).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hsum : HasSum (fun n : ℕ => lp.single 2 n (f n)) f := lp.hasSum_single (by norm_num) f
  refine mem_closure_of_tendsto hsum.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
  refine Submodule.sum_mem _ fun n _ => ?_
  have heq : lp.single 2 n (f n) = f n • fockBasis n := by
    ext k
    simp only [fockBasis, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single,
      Pi.single_apply]
    split_ifs <;> ring
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

private lemma fockEmbed_basis (n : ℕ) :
    fockEmbed (fockBasis n) = fun z : ℂ => (invSqrtFact n : ℂ) * z ^ n := by
  funext z
  change ∑' k : ℕ, (lp.single 2 n (1 : ℂ) : Fock) k * (invSqrtFact k : ℂ) * z ^ k = _
  rw [tsum_eq_single n]
  · simp
  · intro k hk
    simp [hk]

private lemma iteratedDeriv_pow_eq (j n : ℕ) :
    iteratedDeriv j (fun z : ℂ => z ^ n) =
      fun z : ℂ => (n.descFactorial j : ℂ) * z ^ (n - j) := by
  induction j with
  | zero =>
    funext z; simp
  | succ j ih =>
    funext z
    rw [iteratedDeriv_succ, ih, deriv_const_mul _ (differentiableAt_pow (n - j)),
      (hasDerivAt_pow (n - j) z).deriv]
    by_cases h : j < n
    · have hsub : n - j - 1 = n - (j + 1) := by omega
      rw [hsub, Nat.descFactorial_succ]
      push_cast; ring
    · have hsub : n - j = 0 := by omega
      have hds : n.descFactorial (j + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [hsub]

private lemma iteratedDeriv_basis_eq (j n : ℕ) (z : ℂ) :
    iteratedDeriv j (fockEmbed (fockBasis n)) z =
      (invSqrtFact n : ℂ) * (n.descFactorial j : ℂ) * z ^ (n - j) := by
  rw [fockEmbed_basis, iteratedDeriv_const_mul_field, iteratedDeriv_pow_eq]
  ring

private lemma iteratedDeriv_basis_zero (j n : ℕ) :
    iteratedDeriv j (fockEmbed (fockBasis n)) 0 =
      if j = n then (invSqrtFact n : ℂ) * (n.factorial : ℂ) else 0 := by
  rw [iteratedDeriv_basis_eq]
  by_cases h : j = n
  · subst h
    simp [Nat.descFactorial_self]
  · simp only [if_neg h]
    by_cases hlt : j < n
    · rw [zero_pow (by omega)]; ring
    · have hds : n.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [hds]

private lemma fock_wronskian_ne_zero (m : ℕ) (z : ℂ) :
    wronskian (fun j : Fin m => fockEmbed (fockBasis j.val)) z ≠ 0 := by
  unfold wronskian
  let M : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun i j => iteratedDeriv i.val (fockEmbed (fockBasis j.val)) z
  have htri : M.BlockTriangular id := by
    intro i j hij
    change iteratedDeriv i.val (fockEmbed (fockBasis j.val)) z = 0
    rw [iteratedDeriv_basis_eq]
    have hlt : j.val < i.val := hij
    have hds : j.val.descFactorial i.val = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
    simp [hds]
  change M.det ≠ 0
  rw [htri.det_fintype]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  let : Unique { a : Fin m // id a = i } :=
    ⟨⟨⟨i, rfl⟩⟩, fun x => Subtype.ext x.2⟩
  rw [Matrix.det_unique]
  change iteratedDeriv i.val (fockEmbed (fockBasis i.val)) z ≠ 0
  rw [iteratedDeriv_basis_eq, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  exact mul_ne_zero (invSqrtFact_ne_zero i.val)
    (Nat.cast_ne_zero.mpr (Nat.factorial_pos i.val).ne')

end OMA.P_arxiv_2508_04639_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2508_04639_c2.main) := by
  intro hmain
  have hres := hmain ℂ OMA.P_arxiv_2508_04639_c2.Fock ℕ
    OMA.P_arxiv_2508_04639_c2.fockEmbed
    OMA.P_arxiv_2508_04639_c2.fockBasis
    OMA.P_arxiv_2508_04639_c2.fockEmbed_injective
    OMA.P_arxiv_2508_04639_c2.fockEmbed_measurable
    OMA.P_arxiv_2508_04639_c2.fockEmbed_analytic
    OMA.P_arxiv_2508_04639_c2.fockEmbed_eval_continuous
    OMA.P_arxiv_2508_04639_c2.fockBasis_orthonormal
    OMA.P_arxiv_2508_04639_c2.fockBasis_dense
    ⟨0, fun z => by
      rw [OMA.P_arxiv_2508_04639_c2.fockEmbed_basis]
      simp [OMA.P_arxiv_2508_04639_c2.invSqrtFact]⟩
    (fun hfin => (not_finite_iff_infinite.mpr inferInstance hfin).elim)
    (fun _ _ => ⟨Equiv.refl ℕ,
      fun z => by
        rw [OMA.P_arxiv_2508_04639_c2.fockEmbed_basis]
        simp [OMA.P_arxiv_2508_04639_c2.invSqrtFact],
      fun m _ z => OMA.P_arxiv_2508_04639_c2.fock_wronskian_ne_zero m z⟩)
  have hord : OMA.S_arxiv_2508_04639_c2.basisOrder ℕ = none := by
    unfold OMA.S_arxiv_2508_04639_c2.basisOrder
    rw [if_neg (not_finite_iff_infinite.mpr inferInstance)]
  rw [hord] at hres
  obtain ⟨a, hreg, hfund, _⟩ := hres
  obtain ⟨j₀, hj₀⟩ := hreg 0
  have hsol : HasSum
      (fun j => a j 0 * iteratedDeriv j (OMA.P_arxiv_2508_04639_c2.fockEmbed
        (OMA.P_arxiv_2508_04639_c2.fockBasis j₀)) 0) 0 :=
    (hfund.1 j₀).2 0
  have heq : (fun j => a j 0 * iteratedDeriv j (OMA.P_arxiv_2508_04639_c2.fockEmbed
        (OMA.P_arxiv_2508_04639_c2.fockBasis j₀)) 0) =
      fun j => if j = j₀ then a j₀ 0 * ((OMA.P_arxiv_2508_04639_c2.invSqrtFact j₀ : ℂ) *
        (j₀.factorial : ℂ)) else 0 := by
    funext j
    rw [OMA.P_arxiv_2508_04639_c2.iteratedDeriv_basis_zero]
    split_ifs with h
    · subst h; rfl
    · ring
  rw [heq] at hsol
  have hval : a j₀ 0 * ((OMA.P_arxiv_2508_04639_c2.invSqrtFact j₀ : ℂ) *
      (j₀.factorial : ℂ)) = 0 :=
    (hasSum_ite_eq j₀ _).unique hsol
  have hnz : (OMA.P_arxiv_2508_04639_c2.invSqrtFact j₀ : ℂ) * (j₀.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (OMA.P_arxiv_2508_04639_c2.invSqrtFact_ne_zero j₀)
      (Nat.cast_ne_zero.mpr (Nat.factorial_pos j₀).ne')
  exact hj₀ ((mul_eq_zero.mp hval).resolve_right hnz)
