import OMAReductions.R_DeGiorgi_DeGiorgi_six_R1

/-!
# Reduction of `DeGiorgi.DeGiorgi_six.R1.H2` to two dimension-8 statements

The open core `H2` of `DeGiorgi.DeGiorgi_six.R1` asks that a bounded solution `u` of
`Δu + u - u³ = 0` in dimension 6 with positive first partial derivative has supremum at least `1`
along every line in the first coordinate direction.

What is proved here (no gaps):
* cylindrical extension, applied twice: for `π : ℝ^(m+1) → ℝ^m` forgetting the last coordinate,
  `u ∘ π` is again a bounded solution with positive first partial derivative (its Laplacian at `x`
  is the Laplacian of `u` at `π x`, computed in the standard orthonormal basis, whose last vector
  lies in the kernel of `π`); so `U = u ∘ π₆ ∘ π₇` is such a solution on `ℝ⁸`, and along the line
  through the doubly embedded point `ι₇ (ι₆ x)` it takes exactly the values of `u` along the line
  through `x`;
* an Omori-Yau type maximum principle for bounded `C²` functions (near-maximum points with almost
  nonpositive Laplacian), giving `|u| ≤ 1`, hence `-1 < u < 1` under positive first derivative,
  and that such a solution exceeds every negative threshold somewhere;
* the assembly: if the supremum `S` of `u` along the line through `x` were below `1`, a point
  `y ∈ ℝ⁸` with `S < U y` exists (for `S < 0` by the maximum principle, for `0 ≤ S` by `H1`), and
  `H2` transports this to the lifted line, contradicting the definition of `S`.

Remaining (both in dimension 8, so they also refine the one-sided core of
`DeGiorgi.DeGiorgi_le_eight.R1`, which is their conjunction):
* `H1` (global supremum): a bounded solution with positive first partial derivative exceeds every
  threshold `c ∈ [0, 1)` somewhere, i.e. `sup u = 1` (negative thresholds are proved here);
* `H2` (constancy of the limit profile): the limit `u⁺(x) = lim_{t → ∞} u (x + t e₀)` is at least
  every value of `u`, i.e. every line in the first coordinate direction approaches the global
  supremum.

The maximum principle section and the Laplacian of a cylindrical function follow the merged
reduction `DeGiorgi.DeGiorgi_le_eight.R1`.
-/
namespace OMA.R_DeGiorgi_DeGiorgi_six_R1_H2_R2

open ContDiff Set InnerProductSpace EuclideanGeometry Metric Filter Topology
open scoped Laplacian

/-- Forget the last coordinate. -/
private noncomputable def proj (m : ℕ) : ℝ^(m + 1) →L[ℝ] ℝ^m :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun x => WithLp.toLp 2 (fun i : Fin m => x i.castSucc)
       map_add' := fun _ _ => by ext i; rfl
       map_smul' := fun _ _ => by ext i; rfl } : ℝ^(m + 1) →ₗ[ℝ] ℝ^m)

/-- Append a zero last coordinate. -/
private noncomputable def emb (m : ℕ) : ℝ^m →L[ℝ] ℝ^(m + 1) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun y => WithLp.toLp 2 (Fin.snoc (fun i : Fin m => y i) (0 : ℝ))
       map_add' := fun _ _ => by
         ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
       map_smul' := fun _ _ => by
         ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.snoc_last, Fin.snoc_castSucc] } :
      ℝ^m →ₗ[ℝ] ℝ^(m + 1))

section MaxPrinciple

variable {n : ℕ}


private lemma line_deriv {u : ℝ^n → ℝ} (hu : ContDiff ℝ 2 u) (x d : ℝ^n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u (x + s • d)) (fderiv ℝ u (x + t • d) d) t :=
  (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
    (by simpa using (((hasDerivAt_id t).smul_const d).const_add x))

private lemma line_second {u : ℝ^n → ℝ} (hu : ContDiff ℝ 2 u) (x d : ℝ^n) :
    HasDerivAt (fun t : ℝ => fderiv ℝ u (x + t • d) d) (((fderiv ℝ (fderiv ℝ u) x d) d)) 0 := by
  have hF : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hl : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x)
  have h := (hF.differentiable one_ne_zero (x + (0 : ℝ) • d)).hasFDerivAt.comp_hasDerivAt 0 hl
  have he := h.clm_apply (hasDerivAt_const (0 : ℝ) d)
  simpa using he

private lemma second_neg_dir (u : ℝ^n → ℝ) (x d : ℝ^n) :
    ((fderiv ℝ (fderiv ℝ u) x (-d)) (-d)) = ((fderiv ℝ (fderiv ℝ u) x d) d) := by
  simp

private lemma sum_second {u : ℝ^n → ℝ} (b : OrthonormalBasis (Fin n) ℝ (ℝ^n)) (x : ℝ^n) :
    (Δ u) x = ∑ i : Fin n, ((fderiv ℝ (fderiv ℝ u) x (b i)) (b i)) := by
  simp [laplacian_eq_iteratedFDeriv_orthonormalBasis u b, iteratedFDeriv_two_apply]

private lemma quadratic_deriv (a b c t : ℝ) :
    HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) (b + 2 * c * t) t := by
  have h := (((hasDerivAt_id t).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 t).const_mul c)
  change HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) _ t at h
  simpa [mul_comm c, mul_assoc, mul_left_comm] using h

private lemma affine_deriv (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => a + b * s) b t := by
  simpa using (((hasDerivAt_id t).const_mul b).const_add a)

private lemma local_max_second_nonpos {f g : ℝ → ℝ} {s : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g s 0)
    (hm : IsLocalMax f 0) : s ≤ 0 := by
  by_contra! hs
  have hg0 : g 0 = 0 := (hf 0).deriv.symm.trans hm.deriv_eq_zero
  have hslope : Tendsto (fun t : ℝ => (t - 0)⁻¹ • (g t - g 0)) (𝓝[≠] (0 : ℝ)) (𝓝 s) :=
    hasDerivAt_iff_tendsto_slope.mp hg
  have hpos_ev : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), 0 < (t - 0)⁻¹ • (g t - g 0) :=
    hslope.eventually (lt_mem_nhds hs)
  have hcomb : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), 0 < (t - 0)⁻¹ • (g t - g 0) ∧ f t ≤ f 0 :=
    hpos_ev.and (hm.filter_mono nhdsWithin_le_nhds)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
  obtain ⟨δ, hδpos, hδ⟩ := hcomb
  have hhalf_pos : 0 < δ / 2 := half_pos hδpos
  have hcont : ContinuousOn f (Icc 0 (δ / 2)) :=
    fun t _ => (hf t).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Ioo 0 (δ / 2)) :=
    fun t _ => (hf t).differentiableAt.differentiableWithinAt
  obtain ⟨c, ⟨hc0, hc1⟩, hcmvt⟩ := exists_deriv_eq_slope f hhalf_pos hcont hdiff
  have hc_dist : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc0]
    linarith
  have hc_ne : c ≠ 0 := hc0.ne'
  have hgc_slope : 0 < (c - 0)⁻¹ • (g c - g 0) := (hδ hc_dist hc_ne).1
  rw [sub_zero, hg0, sub_zero, smul_eq_mul] at hgc_slope
  have hgc_pos : 0 < g c := by
    have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc0
    nlinarith
  have hhalf_dist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hhalf_pos]
    linarith
  have hle : f (δ / 2) ≤ f 0 := (hδ hhalf_dist hhalf_pos.ne').2
  have hslope_nonpos : (f (δ / 2) - f 0) / (δ / 2 - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith)
  rw [(hf c).deriv] at hcmvt
  linarith

/-- Omori-Yau style maximum principle on `ℝ^n`: for any `C^2` function bounded above,
any basepoint `x₀`, and any `ε > 0`, there is a point `x` where `u x` is almost as large as
`u x₀` and `Δ u x ≤ 2 n ε`. -/
lemma exists_near_max_laplacian_le {u : ℝ^n → ℝ} (hu : ContDiff ℝ 2 u)
    {C : ℝ} (hC : ∀ x, u x ≤ C) (x₀ : ℝ^n) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ^n, u x₀ - ε * ‖x₀‖ ^ 2 ≤ u x ∧ (Δ u) x ≤ 2 * (n : ℝ) * ε := by
  let v : ℝ^n → ℝ := fun x => u x - ε * ‖x‖ ^ 2
  have hv_cont : Continuous v := by
    dsimp [v]
    exact hu.continuous.sub (continuous_const.mul (continuous_norm.pow 2))
  let R : ℝ := max ‖x₀‖ (Real.sqrt (max 0 ((C - v x₀) / ε))) + 1
  have hR_ge_x₀ : ‖x₀‖ ≤ R := by
    dsimp [R]
    linarith [le_max_left ‖x₀‖ (Real.sqrt (max 0 ((C - v x₀) / ε)))]
  have hR_ge_sqrt : Real.sqrt (max 0 ((C - v x₀) / ε)) ≤ R := by
    dsimp [R]
    linarith [le_max_right ‖x₀‖ (Real.sqrt (max 0 ((C - v x₀) / ε)))]
  have hx₀_mem : x₀ ∈ closedBall (0 : ℝ^n) R := by
    rw [mem_closedBall, dist_zero_right]
    exact hR_ge_x₀
  obtain ⟨x, hx_mem, hx_max⟩ := (isCompact_closedBall (0 : ℝ^n) R).exists_isMaxOn
    ⟨x₀, hx₀_mem⟩ hv_cont.continuousOn
  have hglobal : ∀ y : ℝ^n, v y ≤ v x := by
    intro y
    by_cases hy : y ∈ closedBall (0 : ℝ^n) R
    · exact isMaxOn_iff.mp hx_max y hy
    · have hnorm_gt : R < ‖y‖ := by
        rw [mem_closedBall, dist_zero_right, not_le] at hy
        exact hy
      have hsqrt_le_y : Real.sqrt (max 0 ((C - v x₀) / ε)) ≤ ‖y‖ :=
        hR_ge_sqrt.trans hnorm_gt.le
      have hsq : max 0 ((C - v x₀) / ε) ≤ ‖y‖ ^ 2 := by
        have hnn : 0 ≤ Real.sqrt (max 0 ((C - v x₀) / ε)) := Real.sqrt_nonneg _
        have h1 : (Real.sqrt (max 0 ((C - v x₀) / ε))) ^ 2 ≤ ‖y‖ ^ 2 :=
          sq_le_sq' (by linarith) hsqrt_le_y
        rwa [Real.sq_sqrt (le_max_left _ _)] at h1
      have hdiv : (C - v x₀) / ε ≤ ‖y‖ ^ 2 := (le_max_right _ _).trans hsq
      have hmul : C - v x₀ ≤ ε * ‖y‖ ^ 2 := by
        have h1 := (div_le_iff₀ hε).mp hdiv
        linarith
      have hvy : v y ≤ v x₀ := by
        dsimp [v]
        linarith [hC y]
      exact hvy.trans (isMaxOn_iff.mp hx_max x₀ hx₀_mem)
  refine ⟨x, ?_, ?_⟩
  · have hvx₀ : v x₀ ≤ v x := hglobal x₀
    dsimp [v] at hvx₀
    have hnn : 0 ≤ ε * ‖x‖ ^ 2 := by positivity
    linarith
  · let b := EuclideanSpace.basisFun (Fin n) ℝ
    rw [sum_second b x]
    have hterm : ∀ i : Fin n, ((fderiv ℝ (fderiv ℝ u) x (b i)) (b i)) ≤ 2 * ε := by
      intro i
      let e := b i
      have he : ‖e‖ = 1 := b.orthonormal.norm_eq_one i
      let a := ε * ‖x‖ ^ 2
      let b1 := 2 * ε * inner ℝ x e
      let F (t : ℝ) := u (x + t • e) - (a + b1 * t + ε * t ^ 2)
      let D (t : ℝ) := fderiv ℝ u (x + t • e) e - (b1 + 2 * ε * t)
      have hF_eq : ∀ t : ℝ, F t = v (x + t • e) := by
        intro t
        dsimp [F, v, a, b1]
        rw [norm_add_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
          real_inner_smul_right]
        ring
      have hmF : IsLocalMax F 0 := by
        refine Filter.Eventually.of_forall fun t => ?_
        rw [hF_eq t, hF_eq 0, zero_smul, add_zero]
        exact hglobal (x + t • e)
      have hF : ∀ t, HasDerivAt F (D t) t := fun t =>
        (line_deriv hu x e t).sub (quadratic_deriv a b1 ε t)
      have hD : HasDerivAt D (((fderiv ℝ (fderiv ℝ u) x e) e) - 2 * ε) 0 :=
        (line_second hu x e).sub (affine_deriv b1 (2 * ε) 0)
      have hle := local_max_second_nonpos hF hD hmF
      linarith
    calc
      ∑ i : Fin n, ((fderiv ℝ (fderiv ℝ u) x (b i)) (b i)) ≤ ∑ _i : Fin n, (2 * ε) :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = 2 * (n : ℝ) * ε := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Upper bound `u x ≤ 1` for every bounded classical solution of `Δ u + u - u^3 = 0`. -/
lemma le_one_of_isBoundedSolution [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (x₀ : ℝ^n) : u x₀ ≤ 1 := by
  by_contra! hgt
  obtain ⟨C, hC⟩ := hu.bounded
  let δ := u x₀ - 1
  have hδ : 0 < δ := sub_pos.mpr hgt
  let s := 1 + δ / 2
  have hs1 : 1 < s := by dsimp [s]; linarith
  have hs_gap : 0 < s ^ 3 - s := by
    have hfac : s ^ 3 - s = s * (s - 1) * (s + 1) := by ring
    rw [hfac]
    have h1 : 0 < s := by linarith
    have h2 : 0 < s - 1 := by linarith
    have h3 : 0 < s + 1 := by linarith
    positivity
  let E := ‖x₀‖ ^ 2 + 1
  have hE : 0 < E := by dsimp [E]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let ε := min (δ / (2 * E)) ((s ^ 3 - s) / (4 * (n : ℝ)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨x, hx_val, hx_lap⟩ := exists_near_max_laplacian_le hu.regular
    (fun y => (le_abs_self (u y)).trans (hC y)) x₀ hε
  have hε_x₀ : ε * ‖x₀‖ ^ 2 ≤ δ / 2 := by
    calc
      ε * ‖x₀‖ ^ 2 ≤ ε * E := by
        apply mul_le_mul_of_nonneg_left _ hε.le
        dsimp [E]; linarith
      _ ≤ (δ / (2 * E)) * E := mul_le_mul_of_nonneg_right (min_le_left _ _) hE.le
      _ = δ / 2 := by field_simp
  have hux_ge : s ≤ u x := by
    dsimp [s, δ] at *
    linarith
  have hcub_mono : s ^ 3 - s ≤ (u x) ^ 3 - u x := by
    have hfac : (u x) ^ 3 - u x - (s ^ 3 - s) = (u x - s) * ((u x) ^ 2 + u x * s + s ^ 2 - 1) := by
      ring
    have h1 : 0 ≤ u x - s := sub_nonneg.mpr hux_ge
    have h2 : 0 ≤ (u x) ^ 2 + u x * s + s ^ 2 - 1 := by nlinarith
    linarith [mul_nonneg h1 h2]
  have hlap_lt : 2 * (n : ℝ) * ε < s ^ 3 - s := by
    have h1 : ε ≤ (s ^ 3 - s) / (4 * (n : ℝ)) := min_le_right _ _
    have h2 : 2 * (n : ℝ) * ε ≤ (s ^ 3 - s) / 2 := by
      calc
        2 * (n : ℝ) * ε ≤ 2 * (n : ℝ) * ((s ^ 3 - s) / (4 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (s ^ 3 - s) / 2 := by field_simp; ring
    linarith
  have hpde : (u x) ^ 3 - u x = (Δ u) x := by linarith [hu.solution x]
  linarith

/-- Negating a bounded solution yields another bounded solution. -/
lemma neg_isBoundedSolution [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u) :
    DeGiorgi.IsBoundedSolution (-u) := by
  refine ⟨hu.regular.neg, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hu.bounded
    exact ⟨C, fun x => by simpa using hC x⟩
  · intro x
    rw [laplacian_neg]
    simp only [Pi.neg_apply]
    linear_combination (-1 : ℝ) * hu.solution x

/-- Global maximum principle: every bounded classical solution of `Δ u + u - u^3 = 0` on `ℝ^n`
satisfies `|u x| ≤ 1` everywhere. -/
lemma abs_le_one_of_isBoundedSolution [NeZero n] {u : ℝ^n → ℝ}
    (hu : DeGiorgi.IsBoundedSolution u) (x : ℝ^n) : |u x| ≤ 1 := by
  rw [abs_le]
  refine ⟨?_, le_one_of_isBoundedSolution hu x⟩
  have h := le_one_of_isBoundedSolution (neg_isBoundedSolution hu) x
  simp only [Pi.neg_apply] at h
  linarith

/-- Strict monotonicity of `u` along every line in the first coordinate direction. -/
lemma strictMono_line [NeZero n]
    {u : ℝ^n → ℝ} (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : ℝ^n) :
    StrictMono (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ))) := by
  let e₀ : ℝ^n := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  refine strictMono_of_deriv_pos fun t => ?_
  have hpos : 0 < lineDeriv ℝ u (x + t • e₀) e₀ := hu_pos (x + t • e₀)
  have hshift :
      deriv (fun s : ℝ => u (x + s • e₀)) (t + 0) =
      deriv (fun s : ℝ => u (x + (t + s) • e₀)) 0 :=
    (deriv_comp_const_add (f := fun s : ℝ => u (x + s • e₀)) t 0).symm
  rw [add_zero] at hshift
  have hfun :
      (fun s : ℝ => u (x + (t + s) • e₀)) =
      (fun s : ℝ => u ((x + t • e₀) + s • e₀)) := by
    funext s
    rw [add_smul, add_assoc]
  rw [hshift, hfun]
  exact hpos

/-- Strict bounds `-1 < u x < 1` for every bounded solution with positive first derivative. -/
lemma abs_lt_one_of_pos_deriv [NeZero n] {u : ℝ^n → ℝ}
    (hu : DeGiorgi.IsBoundedSolution u) (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : ℝ^n) :
    -1 < u x ∧ u x < 1 := by
  have hmono := strictMono_line hu_pos x
  have hlt1 : u (x + (0 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) <
      u (x + (1 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) := hmono (by norm_num)
  have hlt2 : u (x + (-1 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) <
      u (x + (0 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) := hmono (by norm_num)
  simp only [zero_smul, add_zero] at hlt1 hlt2
  have hb1 := (abs_le.mp (abs_le_one_of_isBoundedSolution hu
    (x + (1 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)))).2
  have hb2 := (abs_le.mp (abs_le_one_of_isBoundedSolution hu
    (x + (-1 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)))).1
  exact ⟨by linarith, by linarith⟩

/-- A bounded monotone solution cannot stay uniformly below any strictly negative threshold. -/
lemma exists_gt_of_neg_threshold [NeZero n] {u : ℝ^n → ℝ}
    (hu : DeGiorgi.IsBoundedSolution u) (hu_pos : DeGiorgi.HasPositiveDeriv u)
    {M : ℝ} (hM : M < 0) : ∃ x : ℝ^n, M < u x := by
  by_contra! hle
  have h0 : -1 < u 0 := (abs_lt_one_of_pos_deriv hu hu_pos 0).1
  let a := (u 0 - 1) / 2
  have ha_gt : -1 < a := by dsimp [a]; linarith
  have ha_lt : a < u 0 := by dsimp [a]; linarith
  have ha_neg : a < 0 := lt_of_lt_of_le ha_lt ((hle 0).trans hM.le)
  have h1a : 0 < 1 - a ^ 2 := by nlinarith
  have hgap : 0 < (-M) * (1 - a ^ 2) := mul_pos (by linarith) h1a
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let ε := ((-M) * (1 - a ^ 2)) / (4 * (n : ℝ))
  have hε : 0 < ε := by positivity
  obtain ⟨x, hx_val, hx_lap⟩ := exists_near_max_laplacian_le hu.regular hle 0 hε
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero] at hx_val
  have hux_ge : a < u x := ha_lt.trans_le hx_val
  have hux_le : u x ≤ M := hle x
  have hux_sq : (u x) ^ 2 ≤ a ^ 2 := by nlinarith
  have hcub_ge : (-M) * (1 - a ^ 2) ≤ (u x) ^ 3 - u x := by
    have h1 : 1 - a ^ 2 ≤ 1 - (u x) ^ 2 := by linarith
    have h2 : -M ≤ -(u x) := by linarith
    have h3 : 0 ≤ 1 - a ^ 2 := by nlinarith
    have h4 : (-M) * (1 - a ^ 2) ≤ (-(u x)) * (1 - (u x) ^ 2) :=
      mul_le_mul h2 h1 h3 (by linarith)
    linarith
  have hlap_lt : 2 * (n : ℝ) * ε < (-M) * (1 - a ^ 2) := by
    have h1 : 2 * (n : ℝ) * ε = ((-M) * (1 - a ^ 2)) / 2 := by
      dsimp [ε]; field_simp; ring
    linarith
  have hpde : (u x) ^ 3 - u x = (Δ u) x := by linarith [hu.solution x]
  linarith


end MaxPrinciple

/-- Global supremum in dimension 8: a bounded solution with positive first partial derivative
exceeds every threshold in `[0, 1)` somewhere. -/
def H1 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 8) → ℝ, DeGiorgi.IsBoundedSolution u → DeGiorgi.HasPositiveDeriv u →
    ∀ c : ℝ, 0 ≤ c → c < 1 → ∃ y : EuclideanSpace ℝ (Fin 8), c < u y

/-- Constancy of the limit profile in dimension 8: along every line in the first coordinate
direction, a bounded solution with positive first partial derivative eventually exceeds every
value it takes anywhere. -/
def H2 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 8) → ℝ, DeGiorgi.IsBoundedSolution u → DeGiorgi.HasPositiveDeriv u →
    ∀ (x y : EuclideanSpace ℝ (Fin 8)) (c : ℝ), c < u y →
      ∃ t : ℝ, c < u (x + t • EuclideanSpace.single 0 1)

theorem proj_apply (m : ℕ) (x : ℝ^(m + 1)) (i : Fin m) : proj m x i = x i.castSucc := rfl

theorem proj_emb (m : ℕ) (y : ℝ^m) : proj m (emb m y) = y := by
  ext i
  simp [proj, emb, Fin.snoc_castSucc]

theorem proj_single_castSucc (m : ℕ) (i : Fin m) :
    proj m (EuclideanSpace.single i.castSucc (1 : ℝ)) = EuclideanSpace.single i (1 : ℝ) := by
  ext j
  rw [proj_apply, PiLp.single_apply, PiLp.single_apply]
  by_cases h : j = i
  · subst h; simp
  · have h' : j.castSucc ≠ i.castSucc := fun hc => h (Fin.castSucc_injective m hc)
    simp [h, h']

theorem proj_single_last (m : ℕ) :
    proj m (EuclideanSpace.single (Fin.last m) (1 : ℝ)) = 0 := by
  ext j
  rw [proj_apply, PiLp.single_apply, PiLp.zero_apply]
  have h : j.castSucc ≠ Fin.last m := Fin.castSucc_ne_last j
  simp [h]

theorem proj_single_zero (m : ℕ) [NeZero m] :
    proj m (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin m) (1 : ℝ) := by
  have h0 : (0 : Fin (m + 1)) = (0 : Fin m).castSucc := by
    ext
    simp
  rw [h0]
  exact proj_single_castSucc m 0

/-- The Laplacian of a cylindrical function is the Laplacian of its profile. -/
theorem laplacian_comp_proj {m : ℕ} {u : ℝ^m → ℝ} (hu : ContDiff ℝ 2 u) (x : ℝ^(m + 1)) :
    Δ (u ∘ proj m) x = Δ u (proj m x) := by
  have hL1 := laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ proj m)
    (EuclideanSpace.basisFun (Fin (m + 1)) ℝ)
  have hL2 := laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin m) ℝ)
  rw [congrFun hL1 x, congrFun hL2 (proj m x)]
  have hcomp : ∀ w : Fin 2 → ℝ^(m + 1),
      iteratedFDeriv ℝ 2 (u ∘ proj m) x w = iteratedFDeriv ℝ 2 u (proj m x) (proj m ∘ w) := by
    intro w
    have h := (proj m).iteratedFDeriv_comp_right (i := 2) hu x (by norm_num)
    simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_def] using
      congrFun (congrArg DFunLike.coe h) w
  simp_rw [hcomp]
  rw [Fin.sum_univ_castSucc]
  have hlast : iteratedFDeriv ℝ 2 u (proj m x)
      (proj m ∘ ![EuclideanSpace.basisFun (Fin (m + 1)) ℝ (Fin.last m),
        EuclideanSpace.basisFun (Fin (m + 1)) ℝ (Fin.last m)]) = 0 := by
    refine ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2) ?_
    simp [EuclideanSpace.basisFun_apply, proj_single_last]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ext k
  fin_cases k <;> simp [EuclideanSpace.basisFun_apply, proj_single_castSucc]

/-- Cylindrical extension of a bounded solution with positive first partial derivative. -/
theorem lift {m : ℕ} [NeZero m] {u : ℝ^m → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hp : DeGiorgi.HasPositiveDeriv u) :
    DeGiorgi.IsBoundedSolution (u ∘ proj m) ∧ DeGiorgi.HasPositiveDeriv (u ∘ proj m) := by
  refine ⟨⟨hu.regular.comp (proj m).contDiff, ?_, ?_⟩, ?_⟩
  · obtain ⟨C, hC⟩ := hu.bounded
    exact ⟨C, fun x => hC (proj m x)⟩
  · intro x
    rw [laplacian_comp_proj hu.regular x]
    exact hu.solution (proj m x)
  · intro x
    have hud : DifferentiableAt ℝ u (proj m x) :=
      (hu.regular.differentiable (by norm_num)) (proj m x)
    have hvd : DifferentiableAt ℝ (u ∘ proj m) x := hud.comp x (proj m).differentiableAt
    rw [hvd.lineDeriv_eq_fderiv]
    have hfd : fderiv ℝ (u ∘ proj m) x = (fderiv ℝ u (proj m x)).comp (proj m) :=
      (HasFDerivAt.comp x hud.hasFDerivAt (proj m).hasFDerivAt).fderiv
    rw [hfd, ContinuousLinearMap.comp_apply, proj_single_zero m, ← hud.lineDeriv_eq_fderiv]
    exact hp (proj m x)

/-- The line through the embedded point projects onto the line through the original point. -/
theorem proj_line (m : ℕ) [NeZero m] (x : ℝ^m) (t : ℝ) :
    proj m (emb m x + t • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) =
      x + t • EuclideanSpace.single (0 : Fin m) (1 : ℝ) := by
  rw [map_add, map_smul, proj_emb, proj_single_zero]

theorem main : H1 → H2 → OMA.R_DeGiorgi_DeGiorgi_six_R1.H2 := by
  intro h1 h2 u hu hp x
  obtain ⟨hv7, hvp7⟩ := lift hu hp
  obtain ⟨hv, hvp⟩ := lift hv7 hvp7
  have hb : BddAbove (Set.range fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 6) (1 : ℝ))) := by
    obtain ⟨C, hC⟩ := hu.bounded
    exact ⟨C, by rintro _ ⟨t, rfl⟩; exact (le_abs_self _).trans (hC _)⟩
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨y, hy⟩ : ∃ y : ℝ^(6 + 1 + 1),
      (⨆ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin 6) (1 : ℝ))) < ((u ∘ proj 6) ∘ proj 7) y := by
    rcases lt_or_ge (⨆ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin 6) (1 : ℝ))) 0 with hS | hS
    · exact exists_gt_of_neg_threshold hv hvp hS
    · exact h1 ((u ∘ proj 6) ∘ proj 7) hv hvp _ hS hlt
  obtain ⟨t, ht⟩ := h2 ((u ∘ proj 6) ∘ proj 7) hv hvp (emb 7 (emb 6 x)) y _ hy
  have hval : ((u ∘ proj 6) ∘ proj 7) (emb 7 (emb 6 x) + t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) =
      u (x + t • EuclideanSpace.single (0 : Fin 6) (1 : ℝ)) := by
    simp only [Function.comp_apply]
    rw [proj_line 7 (emb 6 x) t, proj_line 6 x t]
  rw [hval] at ht
  exact absurd (le_ciSup hb t) (not_le.mpr ht)

end OMA.R_DeGiorgi_DeGiorgi_six_R1_H2_R2
