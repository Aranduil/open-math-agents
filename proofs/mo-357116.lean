import OMAStatements.S_mo_357116

/-!
# Solution to MathOverflow 357116 (Fredholm transversality on the unit sphere)

We prove that for every real Hilbert space `H` (finite- or infinite-dimensional, separable or
non-separable), there exists a surjective `C^∞` map `f : H → H` that is Fredholm transversal to
the unit sphere `P = Metric.sphere (0 : H) 1`:

* If `H` is finite-dimensional, `f = id` works since every pair of subspaces forms a Fredholm pair.
* If `H` is infinite-dimensional, we construct a dense subset `D` of the closed unit ball of `H`
  with `#(ℤ × D) ≤ #I` (for a Hilbert basis indexed by `I`) and define a smooth bump series
  `f x = Gpos x + ∑' k : ℕ, χ ((k + 1) * Θ x) • Gneg k x`, where `Θ x ≥ 0` is a `C^∞` detector of
  the transition zones where `φ'` is nonzero. Greedy dyadic approximation in `D` gives surjectivity
  (on the locus `Θ x = 0`), while for every `x : H` the derivative `fderiv ℝ f x` has
  finite-dimensional range (either `Θ x = 0` so the tail derivative vanishes identically, or
  `Θ x > 0` so the tail truncates locally to a finite sum). Since `T_y P = (ℝ ∙ y)ᗮ` is closed of
  codimension `1`, `(range (fderiv ℝ f x), T_{f x} P)` is a Fredholm pair whenever `f x ∈ P`.
-/

namespace MO357116

open OMA.S_mo_357116
open scoped ContDiff BigOperators Topology

universe u

/-! ## Section 1: Tangent space of the unit sphere and finite-rank Fredholm pairs -/

lemma smoothTangentSet_unitSphere {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {y : H} (hy : y ∈ Metric.sphere (0 : H) 1) :
    (((ℝ ∙ y)ᗮ : Submodule ℝ H) : Set H) = smoothTangentSet (Metric.sphere (0 : H) 1) y := by
  have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy
  ext w
  rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
  constructor
  · intro hyw
    let s : ℝ → ℝ := fun t => (Real.sqrt (1 + ‖w‖ ^ 2 * t ^ 2))⁻¹
    let γ : ℝ → H := fun t => s t • (y + t • w)
    have hpos : ∀ t : ℝ, 0 < 1 + ‖w‖ ^ 2 * t ^ 2 := fun t => by positivity
    have hpoly : ContDiff ℝ ∞ (fun t : ℝ => 1 + ‖w‖ ^ 2 * t ^ 2) :=
      contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
    have hsqrt : ContDiff ℝ ∞ (fun t : ℝ => Real.sqrt (1 + ‖w‖ ^ 2 * t ^ 2)) :=
      contDiff_iff_contDiffAt.mpr fun t => hpoly.contDiffAt.sqrt (hpos t).ne'
    have hs : ContDiff ℝ ∞ s :=
      hsqrt.inv fun t => (Real.sqrt_pos.mpr (hpos t)).ne'
    have hγ : ContDiff ℝ ∞ γ :=
      hs.smul (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hs0 : s 0 = 1 := by simp [s]
    have hds0 : HasDerivAt s 0 0 := by
      have hp : HasDerivAt (fun t : ℝ => 1 + ‖w‖ ^ 2 * t ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖w‖ ^ 2)).const_add 1
      have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (1 + ‖w‖ ^ 2 * t ^ 2)) 0 0 := by
        simpa using hp.sqrt (by norm_num : (1 + ‖w‖ ^ 2 * (0 : ℝ) ^ 2) ≠ 0)
      have hinv : HasDerivAt s (-0 / (Real.sqrt (1 + ‖w‖ ^ 2 * (0 : ℝ) ^ 2)) ^ 2) 0 :=
        hsq.inv (by norm_num : Real.sqrt (1 + ‖w‖ ^ 2 * (0 : ℝ) ^ 2) ≠ 0)
      simpa only [neg_zero, zero_div] using hinv
    have hdγ0 : HasDerivAt γ w 0 := by
      have hlin : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
      have hsm : HasDerivAt γ (s 0 • w + (0 : ℝ) • (y + (0 : ℝ) • w)) 0 := hds0.smul hlin
      simpa [hs0] using hsm
    refine ⟨γ, hγ, by simp [γ, hs0], hdγ0.deriv, 1, one_pos, fun t _ => ?_⟩
    simp only [Metric.mem_sphere, dist_zero_right, γ, s, norm_smul, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hnorm_sq : ‖y + t • w‖ ^ 2 = 1 + ‖w‖ ^ 2 * t ^ 2 := by
      rw [norm_add_sq_real, hy_norm, inner_smul_right, hyw, norm_smul, Real.norm_eq_abs]
      ring_nf; rw [sq_abs]
    have hnorm : ‖y + t • w‖ = Real.sqrt (1 + ‖w‖ ^ 2 * t ^ 2) := by
      rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hpos t)).ne']
  · rintro ⟨γ, hγ, hγ0, hdγ0, ε, hε, hmem⟩
    have hd : HasDerivAt γ w 0 := by
      rw [← hdγ0]
      exact (hγ.differentiable (by simp)).differentiableAt.hasDerivAt
    have hinner : HasDerivAt (fun t : ℝ => @inner ℝ H _ (γ t) (γ t))
        (@inner ℝ H _ y w + @inner ℝ H _ w y) 0 := by
      simpa [hγ0] using hd.inner ℝ hd
    have hev : (fun t : ℝ => @inner ℝ H _ (γ t) (γ t)) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
      have h1 : ‖γ t‖ = 1 := by
        simpa [Metric.mem_sphere] using hmem t (by simpa [Real.dist_eq] using ht)
      rw [real_inner_self_eq_norm_sq, h1, one_pow]
    have h0 : @inner ℝ H _ y w + @inner ℝ H _ w y = 0 :=
      hinner.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev)
    rw [real_inner_comm y w] at h0
    linarith

lemma isFredholmPair_of_finiteDimensional_left {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    (y : H) :
    IsFredholmPair V (ℝ ∙ y)ᗮ := by
  let W : Submodule ℝ H := (ℝ ∙ y)ᗮ
  have hVcl : IsClosed (V : Set H) := V.closed_of_finiteDimensional
  have hWcl : IsClosed (W : Set H) := Submodule.isClosed_orthogonal _
  have hinf : FiniteDimensional ℝ ↥(V ⊓ W) := Submodule.finiteDimensional_inf_left V W
  have hcodW : FiniteDimensional ℝ (H ⧸ W) := by
    let φ : H →ₗ[ℝ] ℝ := (innerSL ℝ y).toLinearMap
    have hker : LinearMap.ker φ = W := by
      ext z
      simp [φ, W, Submodule.mem_orthogonal_singleton_iff_inner_right]
    let f : (H ⧸ W) →ₗ[ℝ] ℝ := Submodule.liftQ W φ (by rw [hker])
    have hfinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]
    exact FiniteDimensional.of_injective f hfinj
  refine ⟨hVcl, hWcl, hinf, ?_, ?_⟩
  · by_cases hle : V ≤ W
    · rwa [sup_eq_right.mpr hle]
    · have htop : V ⊔ W = ⊤ := by
        rw [eq_top_iff]
        obtain ⟨v, hvV, hvW⟩ : ∃ v ∈ V, v ∉ W := by
          by_contra! h; exact hle h
        have hy_v : @inner ℝ H _ y v ≠ 0 := by
          simpa [W, Submodule.mem_orthogonal_singleton_iff_inner_right] using hvW
        intro z _
        let c : ℝ := @inner ℝ H _ y z / @inner ℝ H _ y v
        have hzW : z - c • v ∈ W := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
            inner_smul_right]
          simp [c, div_mul_cancel₀ _ hy_v]
        have : z = c • v + (z - c • v) := by abel
        rw [this]
        exact Submodule.add_mem_sup (V.smul_mem c hvV) hzW
      rw [htop]
      exact isClosed_univ
  · exact Module.Finite.of_surjective (Submodule.factor (le_sup_right : W ≤ V ⊔ W))
      (Submodule.factor_surjective le_sup_right)

/-! ## Section 2: Local `C^∞` convergence of series of smooth maps on open balls -/

lemma contDiff_of_local_tsum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : ℕ → E → F) (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hbound : ∀ x₀ : E, ∃ v : ℕ → ℕ → ℝ,
      (∀ p : ℕ, Summable (v p)) ∧
      (∀ (p n : ℕ) (x : E), x ∈ Metric.ball x₀ 1 → ‖iteratedFDeriv ℝ p (f n) x‖ ≤ v p n)) :
    ContDiff ℝ ∞ (fun x => ∑' n, f n x) := by
  have hiter : ∀ (x₀ : E) (v : ℕ → ℕ → ℝ),
      (∀ p : ℕ, Summable (v p)) →
      (∀ (p n : ℕ) (x : E), x ∈ Metric.ball x₀ 1 → ‖iteratedFDeriv ℝ p (f n) x‖ ≤ v p n) →
      ∀ (p : ℕ), ∀ x ∈ Metric.ball x₀ 1,
        iteratedFDeriv ℝ p (fun y => ∑' n, f n y) x = ∑' n, iteratedFDeriv ℝ p (f n) x ∧
        HasFDerivAt (iteratedFDeriv ℝ p (fun y => ∑' n, f n y))
          (∑' n, fderiv ℝ (iteratedFDeriv ℝ p (f n)) x) x := by
    intro x₀ v hv hvb p
    induction p with
    | zero =>
      intro x hx
      have heq0 : ∀ y ∈ Metric.ball x₀ 1,
          iteratedFDeriv ℝ 0 (fun z => ∑' n, f n z) y = ∑' n, iteratedFDeriv ℝ 0 (f n) y := by
        intro y _
        simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
        exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.map_tsum
      refine ⟨heq0 x hx, ?_⟩
      have hsum0 : Summable (fun n => iteratedFDeriv ℝ 0 (f n) x₀) :=
        Summable.of_norm_bounded (hv 0) fun n => hvb 0 n x₀ (Metric.mem_ball_self one_pos)
      have hfd : HasFDerivAt (fun y => ∑' n, iteratedFDeriv ℝ 0 (f n) y)
          (∑' n, fderiv ℝ (iteratedFDeriv ℝ 0 (f n)) x) x :=
        hasFDerivAt_tsum_of_isPreconnected (hv 1) Metric.isOpen_ball
          (convex_ball x₀ 1).isPreconnected
          (fun n y _ => ((hf n).differentiable_iteratedFDeriv (by simp)).differentiableAt.hasFDerivAt)
          (fun n y hy => by
            rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
            exact hvb 1 n y hy)
          (Metric.mem_ball_self one_pos) hsum0 hx
      exact hfd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) heq0)
    | succ p ih =>
      have heqp : ∀ y ∈ Metric.ball x₀ 1,
          iteratedFDeriv ℝ (p + 1) (fun z => ∑' n, f n z) y =
            ∑' n, iteratedFDeriv ℝ (p + 1) (f n) y := by
        intro y hy
        simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
        rw [(ih y hy).2.fderiv]
        exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (p + 1) => E) F).symm
          |>.toContinuousLinearEquiv.map_tsum
      intro x hx
      refine ⟨heqp x hx, ?_⟩
      have hsum_p : Summable (fun n => iteratedFDeriv ℝ (p + 1) (f n) x₀) :=
        Summable.of_norm_bounded (hv (p + 1)) fun n =>
          hvb (p + 1) n x₀ (Metric.mem_ball_self one_pos)
      have hfd : HasFDerivAt (fun y => ∑' n, iteratedFDeriv ℝ (p + 1) (f n) y)
          (∑' n, fderiv ℝ (iteratedFDeriv ℝ (p + 1) (f n)) x) x :=
        hasFDerivAt_tsum_of_isPreconnected (hv (p + 2)) Metric.isOpen_ball
          (convex_ball x₀ 1).isPreconnected
          (fun n y _ => ((hf n).differentiable_iteratedFDeriv
            (by exact_mod_cast WithTop.coe_lt_top (p + 1))).differentiableAt.hasFDerivAt)
          (fun n y hy => by
            rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
            exact hvb (p + 2) n y hy)
          (Metric.mem_ball_self one_pos) hsum_p hx
      exact hfd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) heqp)
  rw [contDiff_iff_continuous_differentiable]
  refine ⟨fun p _ => continuous_iff_continuousAt.mpr fun x₀ => ?_,
    fun p _ x₀ => ?_⟩
  · obtain ⟨v, hv, hvb⟩ := hbound x₀
    exact (hiter x₀ v hv hvb p x₀ (Metric.mem_ball_self one_pos)).2.continuousAt
  · obtain ⟨v, hv, hvb⟩ := hbound x₀
    exact (hiter x₀ v hv hvb p x₀ (Metric.mem_ball_self one_pos)).2.differentiableAt

lemma summable_poly_mul_half_pow (d : ℕ) :
    Summable (fun k : ℕ => ((k : ℝ) + 2) ^ d * ((2 : ℝ)⁻¹) ^ (k + 1)) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ d * ((2 : ℝ)⁻¹) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one d (by norm_num : ‖(2 : ℝ)⁻¹‖ < 1)
  have h2 : Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) ^ d * ((2 : ℝ)⁻¹) ^ (k + 2)) :=
    (summable_nat_add_iff 2).mpr h1
  refine (h2.mul_left (2 : ℝ)).congr fun k => ?_
  push_cast
  ring

/-! ## Section 3: Smooth bump functions with global `C^p` bounds -/

lemma exists_global_iteratedFDeriv_bound (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : HasCompactSupport g) (p : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ‖iteratedFDeriv ℝ p g t‖ ≤ B := by
  have hcont : Continuous (fun t : ℝ => ‖iteratedFDeriv ℝ p g t‖) :=
    (hg.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
  have hcs : HasCompactSupport (fun t : ℝ => ‖iteratedFDeriv ℝ p g t‖) :=
    (hsupp.iteratedFDeriv p).norm
  obtain ⟨t₀, ht₀⟩ := hcont.exists_forall_ge_of_hasCompactSupport hcs
  exact ⟨‖iteratedFDeriv ℝ p g t₀‖, norm_nonneg _, ht₀⟩

lemma exists_bumps :
    ∃ (φ ψ χ : ℝ → ℝ),
      ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ χ ∧
      HasCompactSupport φ ∧ HasCompactSupport ψ ∧ HasCompactSupport χ ∧
      φ 0 = 0 ∧ φ 1 = 1 ∧ (∀ t : ℝ, t ≤ 3 / 8 → φ t = 0) ∧
      (∀ t : ℝ, 0 ≤ ψ t) ∧ ψ 0 = 0 ∧ ψ 1 = 0 ∧ (∀ t : ℝ, t ≤ 3 / 8 → ψ t = 0) ∧
      (∀ t : ℝ, deriv φ t ≠ 0 → 1 ≤ ψ t) ∧
      χ 0 = 1 ∧ (∀ t : ℝ, 1 ≤ t → χ t = 0) := by
  let bφ : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let bψ₁ : ContDiffBump (5 / 8 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let bψ₂ : ContDiffBump (11 / 8 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let bχ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : ℝ → ℝ := bφ
  let ψ : ℝ → ℝ := fun t => bψ₁ t + bψ₂ t
  let χ : ℝ → ℝ := bχ
  have hφ_zero : ∀ t : ℝ, |t - 1| ≥ 1 / 2 → φ t = 0 := fun t ht =>
    bφ.zero_of_le_dist (by simpa [bφ, Real.dist_eq] using ht)
  have hφ_one : ∀ t : ℝ, |t - 1| ≤ 1 / 4 → φ t = 1 := fun t ht =>
    bφ.one_of_mem_closedBall (by simpa [bφ, Metric.mem_closedBall, Real.dist_eq] using ht)
  have hψ₁_zero : ∀ t : ℝ, |t - 5 / 8| ≥ 1 / 4 → bψ₁ t = 0 := fun t ht =>
    bψ₁.zero_of_le_dist (by simpa [bψ₁, Real.dist_eq] using ht)
  have hψ₂_zero : ∀ t : ℝ, |t - 11 / 8| ≥ 1 / 4 → bψ₂ t = 0 := fun t ht =>
    bψ₂.zero_of_le_dist (by simpa [bψ₂, Real.dist_eq] using ht)
  refine ⟨φ, ψ, χ, bφ.contDiff, bψ₁.contDiff.add bψ₂.contDiff, bχ.contDiff,
    bφ.hasCompactSupport, bψ₁.hasCompactSupport.add bψ₂.hasCompactSupport,
    bχ.hasCompactSupport, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hφ_zero 0 (by norm_num)
  · exact hφ_one 1 (by norm_num)
  · intro t ht; exact hφ_zero t (by rw [abs_of_neg (by linarith)]; linarith)
  · intro t; exact add_nonneg bψ₁.nonneg bψ₂.nonneg
  · simp only [ψ, hψ₁_zero 0 (by norm_num), hψ₂_zero 0 (by norm_num), add_zero]
  · simp only [ψ, hψ₁_zero 1 (by norm_num), hψ₂_zero 1 (by norm_num), add_zero]
  · intro t ht
    simp only [ψ, hψ₁_zero t (by rw [abs_of_neg (by linarith)]; linarith),
      hψ₂_zero t (by rw [abs_of_neg (by linarith)]; linarith), add_zero]
  · intro t hdt
    by_cases h1 : t < 1 / 2
    · exfalso; apply hdt
      have hev : φ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [gt_mem_nhds h1] with s hs
        exact hφ_zero s (by rw [abs_of_neg (by linarith)]; linarith)
      simpa using hev.deriv_eq
    · by_cases h2 : t ≤ 3 / 4
      · have hone : bψ₁ t = 1 := bψ₁.one_of_mem_closedBall (by
          simp only [bψ₁, Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith)
        have hnn : 0 ≤ bψ₂ t := bψ₂.nonneg
        dsimp only [ψ]; linarith
      · by_cases h3 : t < 5 / 4
        · exfalso; apply hdt
          have hev : φ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
            filter_upwards [Ioo_mem_nhds (by linarith : (3 / 4 : ℝ) < t) h3] with s hs
            exact hφ_one s (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2])
          simpa using hev.deriv_eq
        · by_cases h4 : t ≤ 3 / 2
          · have hone : bψ₂ t = 1 := bψ₂.one_of_mem_closedBall (by
              simp only [bψ₂, Metric.mem_closedBall, Real.dist_eq, abs_le]
              constructor <;> linarith)
            have hnn : 0 ≤ bψ₁ t := bψ₁.nonneg
            dsimp only [ψ]; linarith
          · exfalso; apply hdt
            have hev : φ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
              filter_upwards [lt_mem_nhds (by linarith : (3 / 2 : ℝ) < t)] with s hs
              exact hφ_zero s (by rw [abs_of_pos (by linarith)]; linarith)
            simpa using hev.deriv_eq
  · exact bχ.one_of_mem_closedBall (by simp [bχ])
  · intro t ht; exact bχ.zero_of_le_dist (by
      simp only [bχ, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith : 0 ≤ t)]; exact ht)

lemma norm_iteratedFDeriv_comp_clm {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {p : ℕ} (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) {B : ℝ} (hB : ∀ t, ‖iteratedFDeriv ℝ p g t‖ ≤ B)
    (L : H →L[ℝ] ℝ) (x : H) :
    ‖iteratedFDeriv ℝ p (g ∘ L) x‖ ≤ B * ‖L‖ ^ p := by
  rw [L.iteratedFDeriv_comp_right hg (x := x) (i := p) (WithTop.coe_le_coe.mpr le_top)]
  refine ContinuousMultilinearMap.opNorm_le_bound (by
    exact mul_nonneg (le_trans (norm_nonneg _) (hB (L x))) (pow_nonneg (norm_nonneg L) p))
    fun m => ?_
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  calc ‖iteratedFDeriv ℝ p g (L x) (fun i => L (m i))‖
      ≤ ‖iteratedFDeriv ℝ p g (L x)‖ * ∏ i : Fin p, ‖L (m i)‖ :=
        (iteratedFDeriv ℝ p g (L x)).le_opNorm _
    _ ≤ B * ∏ i : Fin p, (‖L‖ * ‖m i‖) :=
        mul_le_mul (hB (L x))
          (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => L.le_opNorm (m i))
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (le_trans (norm_nonneg _) (hB (L x)))
    _ = B * ‖L‖ ^ p * ∏ i : Fin p, ‖m i‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_assoc]

/-! ## Section 4: Dense subset of the unit ball indexed by an orthonormal family -/

lemma exists_dense_unitBall_and_orthonormal (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hinf : ¬ FiniteDimensional ℝ H) :
    ∃ (D : Type u) (val : D → H) (u : ℤ × D → H),
      (∀ d : D, ‖val d‖ ≤ 1) ∧
      (∀ y : H, ‖y‖ ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ d : D, ‖y - val d‖ ≤ ε) ∧
      Orthonormal ℝ u := by
  obtain ⟨I, b, -⟩ := exists_hilbertBasis ℝ H
  have : Infinite I := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    let _ : Fintype I := Fintype.ofFinite I
    have : FiniteDimensional ℝ ↥(Submodule.span ℝ (Set.range b)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
    have hsp : (⊤ : Submodule ℝ H) = Submodule.span ℝ (Set.range b) := by
      apply SetLike.coe_injective
      have hd : closure ((Submodule.span ℝ (Set.range b) : Set H)) = Set.univ := by
        have h := congrArg (fun M : Submodule ℝ H => (M : Set H)) b.dense_span
        rwa [Submodule.topologicalClosure_coe, Submodule.top_coe] at h
      rw [Submodule.top_coe, ← hd,
        (Submodule.span ℝ (Set.range b)).closed_of_finiteDimensional.closure_eq]
    have : FiniteDimensional ℝ ↥(⊤ : Submodule ℝ H) := by rwa [hsp]
    exact hinf (Module.Finite.equiv Submodule.topEquiv)
  let linQ : (I →₀ ℚ) → H := fun q => q.sum fun i c => (c : ℝ) • b i
  let D : Type u := {q : I →₀ ℚ // ‖linQ q‖ ≤ 1}
  let val : D → H := fun d => linQ d.1
  have hdense : ∀ y : H, ‖y‖ ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ d : D, ‖y - val d‖ ≤ ε := by
    intro y hy ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    let y' : H := (1 - δ) • y
    have hy'_norm : ‖y'‖ ≤ 1 - δ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      exact mul_le_of_le_one_right (by linarith) hy
    have hy_y' : ‖y - y'‖ ≤ δ := by
      have : y - y' = δ • y := by simp [y', sub_smul]
      rw [this, norm_smul, Real.norm_of_nonneg hδ_pos.le]
      exact mul_le_of_le_one_right hδ_pos.le hy
    have hhs : HasSum (fun i : I => @inner ℝ H _ (b i) y' • b i) y' := by
      simpa only [b.repr_apply_apply] using b.hasSum_repr y'
    obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp
      ((Metric.tendsto_nhds.mp hhs) (δ / 2) (half_pos hδ_pos))
    have hF0 := hF F le_rfl
    rw [dist_eq_norm, norm_sub_rev] at hF0
    have hq_ex : ∀ i : I, ∃ c : ℚ,
        (i ∉ F → c = 0) ∧
        (i ∈ F → |(c : ℝ) - @inner ℝ H _ (b i) y'| < δ / (2 * (F.card + 1 : ℝ))) := by
      intro i
      by_cases hi : i ∈ F
      · have hrad : 0 < δ / (2 * (F.card + 1 : ℝ)) := by positivity
        obtain ⟨c, hc⟩ := exists_rat_btwn
          (show @inner ℝ H _ (b i) y' - δ / (2 * (F.card + 1 : ℝ)) <
            @inner ℝ H _ (b i) y' + δ / (2 * (F.card + 1 : ℝ)) by linarith)
        refine ⟨c, fun h => False.elim (h hi), fun _ => ?_⟩
        rw [abs_lt]; constructor <;> linarith [hc.1, hc.2]
      · exact ⟨0, fun _ => rfl, fun h => False.elim (hi h)⟩
    choose c hc0 hclose using hq_ex
    classical
    let q : I →₀ ℚ := Finsupp.onFinset F c (fun i hi => by
      by_contra hni; exact hi (hc0 i hni))
    have hlinq : linQ q = ∑ i ∈ F, (c i : ℝ) • b i := by
      dsimp [linQ]
      refine Finsupp.sum_of_support_subset q (fun i hi => ?_) _ (fun i _ => by simp)
      by_contra hni
      exact (Finsupp.mem_support_iff.mp hi) (hc0 i hni)
    have hdiff_F : ‖(∑ i ∈ F, @inner ℝ H _ (b i) y' • b i) - linQ q‖ ≤ δ / 2 := by
      rw [hlinq, ← Finset.sum_sub_distrib]
      refine le_trans (norm_sum_le F _) ?_
      have hle : ∑ i ∈ F, ‖@inner ℝ H _ (b i) y' • b i - (c i : ℝ) • b i‖ ≤
          ∑ _i ∈ F, δ / (2 * (F.card + 1 : ℝ)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← sub_smul, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, abs_sub_comm]
        exact (hclose i hi).le
      refine le_trans hle ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have : (F.card : ℝ) * (δ / (2 * (F.card + 1 : ℝ))) =
          (δ / 2) * ((F.card : ℝ) / (F.card + 1 : ℝ)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      rw [this]
      exact mul_le_of_le_one_right (half_pos hδ_pos).le
        ((div_le_one (by positivity)).mpr (by linarith))
    have hy'_q : ‖y' - linQ q‖ ≤ δ := by
      have hF0' : ‖y' - ∑ i ∈ F, @inner ℝ H _ (b i) y' • b i‖ ≤ δ / 2 := hF0.le
      calc ‖y' - linQ q‖
          = ‖(y' - ∑ i ∈ F, @inner ℝ H _ (b i) y' • b i) +
              ((∑ i ∈ F, @inner ℝ H _ (b i) y' • b i) - linQ q)‖ := by congr 1; abel
        _ ≤ ‖y' - ∑ i ∈ F, @inner ℝ H _ (b i) y' • b i‖ +
              ‖(∑ i ∈ F, @inner ℝ H _ (b i) y' • b i) - linQ q‖ := norm_add_le _ _
        _ ≤ δ / 2 + δ / 2 := add_le_add hF0' hdiff_F
        _ = δ := add_halves δ
    have hq_norm : ‖linQ q‖ ≤ 1 := by
      calc ‖linQ q‖ = ‖y' - (y' - linQ q)‖ := by congr 1; abel
        _ ≤ ‖y'‖ + ‖y' - linQ q‖ := norm_sub_le _ _
        _ ≤ (1 - δ) + δ := add_le_add hy'_norm hy'_q
        _ = 1 := sub_add_cancel 1 δ
    refine ⟨⟨q, hq_norm⟩, ?_⟩
    calc ‖y - linQ q‖ = ‖(y - y') + (y' - linQ q)‖ := by congr 1; abel
      _ ≤ ‖y - y'‖ + ‖y' - linQ q‖ := norm_add_le _ _
      _ ≤ δ + δ := add_le_add hy_y' hy'_q
      _ ≤ ε / 2 + ε / 2 := add_le_add hδ_le hδ_le
      _ = ε := add_halves ε
  -- Cardinality bound `#(ℤ × D) ≤ #I`
  have hcard : Cardinal.mk (ℤ × D) ≤ Cardinal.mk I := by
    have hI : Cardinal.aleph0 ≤ Cardinal.mk I := Cardinal.aleph0_le_mk I
    have hD : Cardinal.mk D ≤ Cardinal.mk (I →₀ ℚ) := Cardinal.mk_subtype_le _
    have hfs : Cardinal.mk (I →₀ ℚ) ≤ Cardinal.mk I := by
      have h1 : Cardinal.mk (I →₀ ℚ) ≤ Cardinal.mk (Σ s : Finset I, s → ℚ) := by
        refine Cardinal.mk_le_of_injective (f := fun q => ⟨q.support, fun i => q i.1⟩) ?_
        intro q₁ q₂ h
        have h12 : ∀ (s₁ s₂ : Finset I) (g₁ : s₁ → ℚ) (g₂ : s₂ → ℚ),
            (⟨s₁, g₁⟩ : Σ s : Finset I, s → ℚ) = ⟨s₂, g₂⟩ →
            ∃ hs : s₁ = s₂, ∀ (i : I) (hi : i ∈ s₁), g₁ ⟨i, hi⟩ = g₂ ⟨i, hs ▸ hi⟩ := by
          intro s₁ s₂ g₁ g₂ he
          cases he
          exact ⟨rfl, fun _ _ => rfl⟩
        obtain ⟨hs, hval⟩ := h12 _ _ _ _ h
        ext i
        by_cases hi : i ∈ q₁.support
        · exact hval i hi
        · have hi₂ : i ∉ q₂.support := by rwa [← hs]
          rw [Finsupp.notMem_support_iff.mp hi, Finsupp.notMem_support_iff.mp hi₂]
      refine le_trans h1 ?_
      rw [Cardinal.mk_sigma]
      have hQ : Cardinal.mk ℚ = Cardinal.aleph0 := Cardinal.mk_denumerable ℚ
      have hle_sum : Cardinal.sum (fun s : Finset I => Cardinal.mk (s → ℚ)) ≤
          Cardinal.sum (fun _s : Finset I => Cardinal.aleph0.{u}) := by
        refine Cardinal.sum_le_sum _ _ fun s => ?_
        rw [Cardinal.mk_pi, hQ, Cardinal.prod_const, Cardinal.lift_aleph0, Cardinal.lift_id',
          Cardinal.mk_fintype, Fintype.card_coe]
        have hpow : ∀ n : ℕ, Cardinal.aleph0.{u} ^ (n : Cardinal.{u}) ≤ Cardinal.aleph0.{u} := by
          intro n
          induction n with
          | zero => rw [Nat.cast_zero, Cardinal.power_zero]; exact Cardinal.one_le_aleph0
          | succ n ih =>
            rw [Nat.cast_succ, Cardinal.power_add, Cardinal.power_one]
            exact le_trans (mul_le_mul' ih le_rfl) (Cardinal.mul_eq_self le_rfl).le
        exact hpow s.card
      refine le_trans hle_sum ?_
      simp only [Cardinal.sum_const, Cardinal.lift_id, Cardinal.mk_finset_of_infinite]
      exact le_trans (mul_le_mul' le_rfl hI) (Cardinal.mul_eq_self hI).le
    rw [Cardinal.mk_prod, Cardinal.mk_int, Cardinal.lift_aleph0, Cardinal.lift_id']
    calc Cardinal.aleph0.{u} * Cardinal.mk D
        ≤ Cardinal.mk I * Cardinal.mk I := mul_le_mul' hI (le_trans hD hfs)
      _ = Cardinal.mk I := Cardinal.mul_eq_self hI
  obtain ⟨ι⟩ := Cardinal.le_def (ℤ × D) I |>.mp hcard
  exact ⟨D, val, fun p => b (ι p), fun d => d.2, hdense, b.orthonormal.comp ι ι.injective⟩

lemma summable_orthonormal_smul {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : ℕ → H} (hv : Orthonormal ℝ v) {c : ℕ → ℝ}
    (hc : Summable (fun n : ℕ => c n ^ 2)) :
    Summable (fun n : ℕ => c n • v n) := by
  refine summable_iff_cauchySeq_finset.mpr (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
  obtain ⟨s, hs⟩ := Metric.cauchySeq_iff'.mp hc.hasSum.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s, fun t hst => ?_⟩
  rw [dist_eq_norm, ← Finset.sum_sdiff_eq_sub hst]
  have hpyth : ‖∑ n ∈ t \ s, c n • v n‖ ^ 2 = ∑ n ∈ t \ s, c n ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, hv.1 i, one_pow, mul_one, sq]
    · intro j _ hji; rw [hv.2 hji.symm, mul_zero, mul_zero]
    · intro h; exact False.elim (h hi)
  have hlt_sq : ∑ n ∈ t \ s, c n ^ 2 < ε ^ 2 := by
    have h := hs t hst
    rwa [Real.dist_eq, ← Finset.sum_sdiff_eq_sub hst,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (by rwa [hpyth])

lemma exists_dyadic_preimage {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {D : Type u} [DecidableEq D] (val : D → H) (u : ℤ × D → H)
    (hval_le : ∀ d : D, ‖val d‖ ≤ 1)
    (hdense : ∀ y : H, ‖y‖ ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ d : D, ‖y - val d‖ ≤ ε)
    (hu : Orthonormal ℝ u) (y : H) :
    ∃ (M : ℕ) (dseq : ℕ → D) (x : H),
      (∀ p : ℕ × D, @inner ℝ H _ (u (p.1, p.2)) x =
        if p.1 ≤ M ∧ p.2 = dseq (M - p.1) then 1 else 0) ∧
      (∀ (k : ℕ) (d : D), ((k : ℝ) + 2) * @inner ℝ H _ (u (-(k + 1 : ℤ), d)) x =
        if d = dseq (M + k + 1) then 1 else 0) ∧
      HasSum (fun k : ℕ => ((2 : ℝ)⁻¹) ^ (k + 1) • val (dseq (M + k + 1)))
        (y - ∑ n ∈ Finset.range (M + 1), ((2 : ℝ) ^ (M - n)) • val (dseq n)) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ‖y‖ ≤ (2 : ℝ) ^ M := by
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ‖y‖ (by norm_num : (1 : ℝ) < 2)
    exact ⟨M, hM.le⟩
  let step : ℕ → H → D := fun n r =>
    if hr : ‖((2 : ℝ) ^ ((M : ℤ) - (n : ℤ)))⁻¹ • r‖ ≤ 1 then
      (hdense _ hr (1 / 2) (by norm_num)).choose
    else
      (hdense 0 (by simp) (1 / 2) (by norm_num)).choose
  let rem : ℕ → H := fun n =>
    Nat.rec y (fun k rk => rk - ((2 : ℝ) ^ ((M : ℤ) - (k : ℤ))) • val (step k rk)) n
  have hrem_zero : rem 0 = y := rfl
  have hrem_succ : ∀ n : ℕ,
      rem (n + 1) = rem n - ((2 : ℝ) ^ ((M : ℤ) - (n : ℤ))) • val (step n (rem n)) :=
    fun _ => rfl
  let dseq : ℕ → D := fun n => step n (rem n)
  have hrem_norm : ∀ n : ℕ, ‖rem n‖ ≤ (2 : ℝ) ^ ((M : ℤ) - (n : ℤ)) := by
    intro n
    induction n with
    | zero => rw [hrem_zero]; simpa using hM
    | succ n ih =>
      have hpow_pos : 0 < (2 : ℝ) ^ ((M : ℤ) - (n : ℤ)) := by positivity
      have hscaled : ‖((2 : ℝ) ^ ((M : ℤ) - (n : ℤ)))⁻¹ • rem n‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpow_pos.le),
          inv_mul_le_iff₀ hpow_pos, mul_one]
        exact ih
      have hd_spec : ‖((2 : ℝ) ^ ((M : ℤ) - (n : ℤ)))⁻¹ • rem n - val (dseq n)‖ ≤ 1 / 2 := by
        dsimp only [dseq, step]; rw [dif_pos hscaled]
        exact (hdense _ hscaled (1 / 2) (by norm_num)).choose_spec
      have hrew : rem (n + 1) = ((2 : ℝ) ^ ((M : ℤ) - (n : ℤ))) •
          (((2 : ℝ) ^ ((M : ℤ) - (n : ℤ)))⁻¹ • rem n - val (dseq n)) := by
        rw [hrem_succ, smul_sub, smul_smul, mul_inv_cancel₀ hpow_pos.ne', one_smul]
      rw [hrew, norm_smul, Real.norm_of_nonneg hpow_pos.le]
      calc (2 : ℝ) ^ ((M : ℤ) - (n : ℤ)) *
              ‖((2 : ℝ) ^ ((M : ℤ) - (n : ℤ)))⁻¹ • rem n - val (dseq n)‖
          ≤ (2 : ℝ) ^ ((M : ℤ) - (n : ℤ)) * (2 : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (by linarith) hpow_pos.le
        _ = (2 : ℝ) ^ ((M : ℤ) - ((n + 1 : ℕ) : ℤ)) := by
            rw [← zpow_neg_one, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1; push_cast; ring
  have hrem_sum : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ((2 : ℝ) ^ ((M : ℤ) - (n : ℤ))) • val (dseq n) = y - rem N := by
    intro N
    induction N with
    | zero => simp [hrem_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hrem_succ]
      change (y - rem N) + _ = y - (rem N - _); abel
  let idx : ℕ → ℤ × D := fun n => ((M : ℤ) - (n : ℤ), dseq n)
  have hidx_inj : Function.Injective idx := fun n₁ n₂ h => by
    have : (M : ℤ) - (n₁ : ℤ) = (M : ℤ) - (n₂ : ℤ) := congrArg Prod.fst h
    omega
  let c : ℕ → ℝ := fun n => if n ≤ M then 1 else (((n - M - 1 : ℕ) : ℝ) + 2)⁻¹
  have hc_l2 : Summable (fun n : ℕ => c n ^ 2) := by
    have h2 : Summable (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    have htail : Summable (fun k : ℕ => c (k + (M + 1)) ^ 2) :=
      h2.congr fun k => by
        have hnot : ¬ (k + (M + 1) ≤ M) := by omega
        have hsub : k + (M + 1) - M - 1 = k := by omega
        dsimp only [c]
        rw [if_neg hnot, hsub, inv_pow, one_div, Nat.cast_add, Nat.cast_ofNat]
    exact (summable_nat_add_iff (M + 1)).mp htail
  have hsum_x : Summable (fun n : ℕ => c n • u (idx n)) :=
    summable_orthonormal_smul (hu.comp idx hidx_inj) hc_l2
  let x : H := ∑' n : ℕ, c n • u (idx n)
  have hinner_x : ∀ p : ℤ × D,
      @inner ℝ H _ (u p) x = if h : ∃ n : ℕ, idx n = p then c h.choose else 0 := by
    intro p
    change (innerSL ℝ (u p)) (∑' n : ℕ, c n • u (idx n)) = _
    rw [(innerSL ℝ (u p)).map_tsum hsum_x]
    by_cases hex : ∃ n : ℕ, idx n = p
    · rw [dif_pos hex]
      let n₀ := hex.choose
      have hn₀ : idx n₀ = p := hex.choose_spec
      rw [tsum_eq_single n₀]
      · have hu1 : @inner ℝ H _ (u p) (u (idx n₀)) = 1 := by
          rw [← hn₀, real_inner_self_eq_norm_sq, hu.1 (idx n₀), one_pow]
        rw [map_smul, innerSL_apply_apply, hu1, smul_eq_mul, mul_one]
      · intro n hn
        rw [map_smul, innerSL_apply_apply, ← hn₀, hu.2 (hidx_inj.ne hn.symm), smul_zero]
    · rw [dif_neg hex]
      have hfn0 : (fun n : ℕ => (innerSL ℝ (u p)) (c n • u (idx n))) = fun _ => 0 := by
        ext n
        rw [map_smul, innerSL_apply_apply, hu.2 (fun h => hex ⟨n, h.symm⟩), smul_zero]
      rw [hfn0, tsum_zero]
  refine ⟨M, dseq, x, ?_, ?_, ?_⟩
  · rintro ⟨r, d⟩
    dsimp only
    rw [hinner_x ((r : ℤ), d)]
    by_cases h : r ≤ M ∧ d = dseq (M - r)
    · have hidx : idx (M - r) = ((r : ℤ), d) := Prod.ext (by dsimp only [idx]; omega) h.2.symm
      have hex : ∃ n : ℕ, idx n = ((r : ℤ), d) := ⟨M - r, hidx⟩
      rw [if_pos h, dif_pos hex, show hex.choose = M - r from
        hidx_inj (hex.choose_spec.trans hidx.symm)]
      simp [c]
    · have hnex : ¬ ∃ n : ℕ, idx n = ((r : ℤ), d) := by
        rintro ⟨n, hn⟩
        have h1 : (M : ℤ) - (n : ℤ) = (r : ℤ) := congrArg Prod.fst hn
        exact h ⟨by omega, by
          have hnr : n = M - r := by omega
          rw [← hnr]; exact (congrArg Prod.snd hn).symm⟩
      rw [if_neg h, dif_neg hnex]
  · intro k d
    rw [hinner_x (-(k + 1 : ℤ), d)]
    by_cases hd : d = dseq (M + k + 1)
    · have hidx : idx (M + k + 1) = (-(k + 1 : ℤ), d) :=
        Prod.ext (by dsimp only [idx]; push_cast; ring) hd.symm
      have hex : ∃ n : ℕ, idx n = (-(k + 1 : ℤ), d) := ⟨M + k + 1, hidx⟩
      rw [if_pos hd, dif_pos hex, show hex.choose = M + k + 1 from
        hidx_inj (hex.choose_spec.trans hidx.symm)]
      have hnot : ¬ (M + k + 1 ≤ M) := by omega
      have hsub : M + k + 1 - M - 1 = k := by omega
      have hne : ((k : ℝ) + 2) ≠ 0 := by positivity
      simp [c, if_neg hnot, hsub, mul_inv_cancel₀ hne]
    · have hnex : ¬ ∃ n : ℕ, idx n = (-(k + 1 : ℤ), d) := by
        rintro ⟨n, hn⟩
        have h1 : (M : ℤ) - (n : ℤ) = -(k + 1 : ℤ) := congrArg Prod.fst hn
        have hnm : n = M + k + 1 := by omega
        subst hnm; exact hd (congrArg Prod.snd hn).symm
      rw [if_neg hd, dif_neg hnex, mul_zero]
  · let headSum : H := ∑ n ∈ Finset.range (M + 1), ((2 : ℝ) ^ (M - n)) • val (dseq n)
    have hhead : ∑ n ∈ Finset.range (M + 1), ((2 : ℝ) ^ ((M : ℤ) - (n : ℤ))) • val (dseq n) =
        headSum := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnM : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      rw [show (M : ℤ) - (n : ℤ) = ((M - n : ℕ) : ℤ) by omega, zpow_natCast]
    let tail : ℕ → H := fun k => ((2 : ℝ)⁻¹) ^ (k + 1) • val (dseq (M + k + 1))
    have htail_summ : Summable (fun k : ℕ => ‖tail k‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => ?_) (summable_geometric_two.mul_left (2 : ℝ)⁻¹)
      have hnn : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (k + 1) := pow_nonneg (by norm_num) _
      dsimp only [tail]
      rw [norm_smul, Real.norm_of_nonneg hnn]
      simpa only [pow_succ', one_div] using mul_le_of_le_one_right hnn (hval_le (dseq (M + k + 1)))
    refine (hasSum_iff_tendsto_nat_of_summable_norm htail_summ).mpr (Metric.tendsto_atTop.mpr ?_)
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨K₀, fun K hK => ?_⟩
    have hpart : ∑ k ∈ Finset.range K, tail k = (y - headSum) - rem (M + 1 + K) := by
      have htot := hrem_sum (M + 1 + K)
      rw [Finset.sum_range_add, hhead] at htot
      have hshift : ∑ k ∈ Finset.range K,
          ((2 : ℝ) ^ ((M : ℤ) - ((M + 1 + k : ℕ) : ℤ))) • val (dseq (M + 1 + k)) =
          ∑ k ∈ Finset.range K, tail k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [tail]
        rw [show (M : ℤ) - ((M + 1 + k : ℕ) : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast, inv_pow, show M + 1 + k = M + k + 1 by omega]
      rw [hshift] at htot
      calc ∑ k ∈ Finset.range K, tail k
          = (headSum + ∑ k ∈ Finset.range K, tail k) - headSum := by abel
        _ = (y - rem (M + 1 + K)) - headSum := by rw [htot]
        _ = (y - headSum) - rem (M + 1 + K) := by abel
    rw [hpart, dist_eq_norm, show (y - headSum - rem (M + 1 + K)) - (y - headSum) =
      -rem (M + 1 + K) by abel, norm_neg]
    have hle1 : ‖rem (M + 1 + K)‖ ≤ ((2 : ℝ)⁻¹) ^ (K + 1) := by
      refine le_trans (hrem_norm (M + 1 + K)) (le_of_eq ?_)
      rw [show (M : ℤ) - ((M + 1 + K : ℕ) : ℤ) = -((K + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, inv_pow]
    exact lt_of_le_of_lt hle1
      (lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hK₀)

lemma finite_active_coords {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {α : Type u} {u : α → H} (hu : Orthonormal ℝ u) (x : H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset α,
      (∀ a : α, δ < @inner ℝ H _ (u a) x → a ∈ S) ∧
      (S.card : ℝ) ≤ ‖x‖ ^ 2 / δ ^ 2 := by
  have hbound : ∀ T : Finset α, (∀ a ∈ T, δ < @inner ℝ H _ (u a) x) →
      (T.card : ℝ) ≤ ‖x‖ ^ 2 / δ ^ 2 := by
    intro T hT
    rw [le_div_iff₀ (sq_pos_of_pos hδ), ← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum fun a ha => ?_) (hu.sum_inner_products_le x)
    have hlt := hT a ha
    simpa [Real.norm_eq_abs, sq_abs] using sq_le_sq' (by linarith) hlt.le
  have hfin : {a : α | δ < @inner ℝ H _ (u a) x}.Finite := by
    by_contra hinf
    obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ ^ 2 / δ ^ 2)
    obtain ⟨T, hTsub, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf n
    have hle := hbound T fun a ha => hTsub ha
    rw [hTcard] at hle
    linarith
  refine ⟨hfin.toFinset, fun a ha => hfin.mem_toFinset.mpr ha,
    hbound hfin.toFinset fun a ha => hfin.mem_toFinset.mp ha⟩

/-! ## Section 5: Universal `C^∞` surjection `H → H` with everywhere finite-rank derivative -/

theorem exists_smooth_finiteRank_surjection (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hinf : ¬ FiniteDimensional ℝ H) :
    ∃ f : H → H,
      ContDiff ℝ ∞ f ∧
      Function.Surjective f ∧
      ∀ x : H, FiniteDimensional ℝ ↥(LinearMap.range ((fderiv ℝ f x) : H →ₗ[ℝ] H)) := by
  classical
  obtain ⟨φ, ψ, χ, hφ, hψ, hχ, hφ_cs, hψ_cs, hχ_cs,
    hφ0, hφ1, hφ_le, hψ_nn, hψ0, hψ1, hψ_le, hφ'_ψ, hχ0, hχ_ge⟩ := exists_bumps
  choose Bφ hBφ_nn hBφ using exists_global_iteratedFDeriv_bound φ hφ hφ_cs
  choose Bψ hBψ_nn hBψ using exists_global_iteratedFDeriv_bound ψ hψ hψ_cs
  choose Bχ hBχ_nn hBχ using exists_global_iteratedFDeriv_bound χ hχ hχ_cs
  obtain ⟨D, val, u, hval_le, hdense, hu⟩ := exists_dense_unitBall_and_orthonormal H hinf
  -- Coordinate continuous linear functionals
  let coord : ℤ × D → (H →L[ℝ] ℝ) := fun p => innerSL ℝ (u p)
  have hcoord_norm : ∀ p, ‖coord p‖ ≤ 1 := fun p => by
    rw [innerSL_apply_norm, hu.1 p]
  -- Nonnegative-scale map `Gpos`
  let Gpos : H → H := fun x => ∑' p : ℕ × D, (((2 : ℝ) ^ p.1) * φ (coord (p.1, p.2) x)) • val p.2
  have hGpos_loc : ∀ x : H, ∃ S : Finset (ℕ × D),
      Gpos =ᶠ[𝓝 x] fun z => ∑ p ∈ S, (((2 : ℝ) ^ p.1) * φ (coord (p.1, p.2) z)) • val p.2 := by
    intro x
    have hu_nat : Orthonormal ℝ (fun p : ℕ × D => u (p.1, p.2)) :=
      hu.comp (fun p : ℕ × D => ((p.1 : ℤ), p.2)) fun p₁ p₂ h => by
        cases p₁; cases p₂; simp only [Prod.mk.injEq, Nat.cast_inj] at h; exact Prod.ext h.1 h.2
    obtain ⟨S, hS, -⟩ := finite_active_coords hu_nat x (by norm_num : (0 : ℝ) < 1 / 4)
    refine ⟨S, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 8)] with z hz
    have hdist : ‖z - x‖ < 1 / 8 := by simpa [dist_eq_norm] using hz
    refine tsum_eq_sum fun p hp => ?_
    have hle : coord (p.1, p.2) x ≤ 1 / 4 := le_of_not_gt fun hgt => hp (hS p hgt)
    have hdiff : coord (p.1, p.2) z - coord (p.1, p.2) x ≤ 1 / 8 := by
      rw [← map_sub]
      exact le_trans (le_abs_self _) (le_trans ((coord (p.1, p.2)).le_opNorm _)
        (by nlinarith [hcoord_norm (p.1, p.2), norm_nonneg (z - x)]))
    rw [hφ_le _ (by linarith), mul_zero, zero_smul]
  have hGpos_smooth : ContDiff ℝ ∞ Gpos := by
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨S, hS⟩ := hGpos_loc x
    have hsum : ContDiff ℝ ∞
        (fun z => ∑ p ∈ S, (((2 : ℝ) ^ p.1) * φ (coord (p.1, p.2) z)) • val p.2) :=
      ContDiff.sum fun p _ =>
        (contDiff_const.mul (hφ.comp (coord (p.1, p.2)).contDiff)).smul contDiff_const
    exact hsum.contDiffAt.congr_of_eventuallyEq hS
  have hGpos_finrank : ∀ x : H, FiniteDimensional ℝ ↥(LinearMap.range ((fderiv ℝ Gpos x) : H →ₗ[ℝ] H)) := by
    intro x
    obtain ⟨S, hS⟩ := hGpos_loc x
    rw [hS.fderiv_eq]
    let g : ℕ × D → H → H := fun p z => (((2 : ℝ) ^ p.1) * φ (coord (p.1, p.2) z)) • val p.2
    have hdiff : ∀ p ∈ S, DifferentiableAt ℝ (g p) x := fun p _ =>
      ((differentiableAt_const _).mul
        ((hφ.differentiable (by simp)).differentiableAt.comp x
          (coord (p.1, p.2)).differentiableAt)).smul_const (val p.2)
    let W : Submodule ℝ H := Submodule.span ℝ (S.image (fun p => val p.2) : Set H)
    have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet _)
    have hle : LinearMap.range ((fderiv ℝ (fun z => ∑ p ∈ S, g p z) x) : H →ₗ[ℝ] H) ≤ W := by
      rintro _ ⟨v, rfl⟩
      have hfd : fderiv ℝ (fun z => ∑ p ∈ S, g p z) x = ∑ p ∈ S, fderiv ℝ (g p) x :=
        fderiv_fun_sum hdiff
      change (fderiv ℝ (fun z => ∑ p ∈ S, g p z) x) v ∈ W
      rw [hfd, FunLike.coe_sum, Finset.sum_apply]
      refine Submodule.sum_mem W fun p hp => ?_
      have hsc : DifferentiableAt ℝ (fun z => ((2 : ℝ) ^ p.1) * φ (coord (p.1, p.2) z)) x :=
        (differentiableAt_const _).mul
          ((hφ.differentiable (by simp)).differentiableAt.comp x
            (coord (p.1, p.2)).differentiableAt)
      have hgp : fderiv ℝ (g p) x v =
          (fderiv ℝ (fun z => ((2 : ℝ) ^ p.1) * φ (coord (p.1, p.2) z)) x v) • val p.2 := by
        simpa [g] using ContinuousLinearMap.ext_iff.mp (fderiv_smul_const hsc (val p.2)) v
      rw [hgp]
      exact W.smul_mem _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp)))
    exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  -- Negative-scale maps `hk k` and `Gneg k` for `k : ℕ` (corresponding to `r = -(k + 1 : ℤ)`, scale `k + 2`)
  let sc : ℕ → ℝ := fun k => (k : ℝ) + 2
  let Lneg : ℕ → D → (H →L[ℝ] ℝ) := fun k d => sc k • coord (-(k + 1 : ℤ), d)
  have hLneg_norm : ∀ k d, ‖Lneg k d‖ ≤ sc k := fun k d => by
    have hpos : 0 < sc k := by dsimp [sc]; positivity
    rw [norm_smul, Real.norm_of_nonneg hpos.le]
    exact mul_le_of_le_one_right hpos.le (hcoord_norm _)
  have hneg_loc : ∀ (k : ℕ) (x : H), ∃ S : Finset D,
      (S.card : ℝ) ≤ 16 * sc k ^ 2 * ‖x‖ ^ 2 ∧
      ∀ᶠ z in 𝓝 x, ∀ d : D, d ∉ S → Lneg k d z ≤ 3 / 8 := by
    intro k x
    have hsc_pos : 0 < sc k := by dsimp [sc]; positivity
    have hu_k : Orthonormal ℝ (fun d : D => u (-(k + 1 : ℤ), d)) :=
      hu.comp (fun d => (-(k + 1 : ℤ), d)) fun d₁ d₂ h => (Prod.mk.inj h).2
    obtain ⟨S, hS, hcard⟩ := finite_active_coords hu_k x (show 0 < 1 / (4 * sc k) by positivity)
    refine ⟨S, ?_, ?_⟩
    · calc (S.card : ℝ) ≤ ‖x‖ ^ 2 / (1 / (4 * sc k)) ^ 2 := hcard
        _ = 16 * sc k ^ 2 * ‖x‖ ^ 2 := by field_simp; ring
    · filter_upwards [Metric.ball_mem_nhds x (show 0 < 1 / (8 * sc k) by positivity)] with z hz d hd
      have hdist : ‖z - x‖ < 1 / (8 * sc k) := by simpa [dist_eq_norm] using hz
      have hxle : coord (-(k + 1 : ℤ), d) x ≤ 1 / (4 * sc k) :=
        le_of_not_gt fun hgt => hd (hS d hgt)
      have hdiff : Lneg k d z - Lneg k d x ≤ 1 / 8 := by
        rw [← map_sub]
        calc Lneg k d (z - x) ≤ ‖Lneg k d (z - x)‖ := le_abs_self _
          _ ≤ ‖Lneg k d‖ * ‖z - x‖ := (Lneg k d).le_opNorm _
          _ ≤ sc k * (1 / (8 * sc k)) :=
              mul_le_mul (hLneg_norm k d) hdist.le (norm_nonneg _) hsc_pos.le
          _ = 1 / 8 := by field_simp
      have hLx : Lneg k d x ≤ 1 / 4 := by
        dsimp [Lneg]
        calc sc k * coord (-(k + 1 : ℤ), d) x ≤ sc k * (1 / (4 * sc k)) :=
              mul_le_mul_of_nonneg_left hxle hsc_pos.le
          _ = 1 / 4 := by field_simp
      linarith
  let hk : ℕ → H → ℝ := fun k x => ((2 : ℝ)⁻¹) ^ (k + 1) * ∑' d : D, ψ (Lneg k d x)
  let Gneg : ℕ → H → H := fun k x =>
    ∑' d : D, (((2 : ℝ)⁻¹) ^ (k + 1) * φ (Lneg k d x)) • val d
  have hhk_smooth : ∀ k, ContDiff ℝ ∞ (hk k) := fun k => by
    rw [contDiff_iff_contDiffAt]; intro x
    obtain ⟨S, -, hS⟩ := hneg_loc k x
    have hev : hk k =ᶠ[𝓝 x] fun z => ((2 : ℝ)⁻¹) ^ (k + 1) * ∑ d ∈ S, ψ (Lneg k d z) := by
      filter_upwards [hS] with z hz
      dsimp [hk]; congr 1
      exact tsum_eq_sum fun d hd => hψ_le _ (hz d hd)
    have hsm : ContDiff ℝ ∞ (fun z => ((2 : ℝ)⁻¹) ^ (k + 1) * ∑ d ∈ S, ψ (Lneg k d z)) :=
      contDiff_const.mul (ContDiff.sum fun d _ => hψ.comp (Lneg k d).contDiff)
    exact hsm.contDiffAt.congr_of_eventuallyEq hev
  have hGneg_smooth : ∀ k, ContDiff ℝ ∞ (Gneg k) := fun k => by
    rw [contDiff_iff_contDiffAt]; intro x
    obtain ⟨S, -, hS⟩ := hneg_loc k x
    have hev : Gneg k =ᶠ[𝓝 x]
        fun z => ∑ d ∈ S, (((2 : ℝ)⁻¹) ^ (k + 1) * φ (Lneg k d z)) • val d := by
      filter_upwards [hS] with z hz
      exact tsum_eq_sum fun d hd => by rw [hφ_le _ (hz d hd), mul_zero, zero_smul]
    have hsm : ContDiff ℝ ∞
        (fun z => ∑ d ∈ S, (((2 : ℝ)⁻¹) ^ (k + 1) * φ (Lneg k d z)) • val d) :=
      ContDiff.sum fun d _ =>
        (contDiff_const.mul (hφ.comp (Lneg k d).contDiff)).smul contDiff_const
    exact hsm.contDiffAt.congr_of_eventuallyEq hev
  have hhk_bound : ∀ (p k : ℕ) (x : H),
      ‖iteratedFDeriv ℝ p (hk k) x‖ ≤
        16 * ‖x‖ ^ 2 * Bψ p * (sc k ^ (p + 2) * ((2 : ℝ)⁻¹) ^ (k + 1)) := by
    intro p k x
    have hsc_nn : 0 ≤ sc k := by dsimp [sc]; positivity
    obtain ⟨S, hcard, hS⟩ := hneg_loc k x
    have hev : hk k =ᶠ[𝓝 x] fun z => ∑ d ∈ S, ((2 : ℝ)⁻¹) ^ (k + 1) • ψ (Lneg k d z) := by
      filter_upwards [hS] with z hz
      simp only [hk, smul_eq_mul, ← Finset.mul_sum]
      congr 1; exact tsum_eq_sum fun d hd => hψ_le _ (hz d hd)
    have hsum_it : iteratedFDeriv ℝ p (fun z => ∑ d ∈ S, ((2 : ℝ)⁻¹) ^ (k + 1) • ψ (Lneg k d z)) x =
        ∑ d ∈ S, iteratedFDeriv ℝ p (fun z => ((2 : ℝ)⁻¹) ^ (k + 1) • ψ (Lneg k d z)) x :=
      (congrFun (iteratedFDeriv_sum (u := S) (i := p)
        (f := fun d z => ((2 : ℝ)⁻¹) ^ (k + 1) • ψ (Lneg k d z)) fun d _ =>
          ((hψ.comp (Lneg k d).contDiff).const_smul (((2 : ℝ)⁻¹) ^ (k + 1))).of_le
            (WithTop.coe_le_coe.mpr le_top)) x).trans (Finset.sum_apply x S _)
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev p).self_of_nhds, hsum_it]
    refine le_trans (norm_sum_le S _) ?_
    have hterm : ∀ d ∈ S,
        ‖iteratedFDeriv ℝ p (fun z => ((2 : ℝ)⁻¹) ^ (k + 1) • ψ (Lneg k d z)) x‖ ≤
          ((2 : ℝ)⁻¹) ^ (k + 1) * (Bψ p * sc k ^ p) := by
      intro d _
      change ‖iteratedFDeriv ℝ p ((((2 : ℝ)⁻¹) ^ (k + 1)) • (ψ ∘ Lneg k d)) x‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply
          ((hψ.comp (Lneg k d).contDiff).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
        norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (le_trans (norm_iteratedFDeriv_comp_clm ψ hψ (hBψ p) (Lneg k d) x)
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hLneg_norm k d) p) (hBψ_nn p)))
        (by positivity)
    calc ∑ d ∈ S, ‖iteratedFDeriv ℝ p (fun z => ((2 : ℝ)⁻¹) ^ (k + 1) • ψ (Lneg k d z)) x‖
        ≤ ∑ _d ∈ S, ((2 : ℝ)⁻¹) ^ (k + 1) * (Bψ p * sc k ^ p) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (((2 : ℝ)⁻¹) ^ (k + 1) * (Bψ p * sc k ^ p)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (16 * sc k ^ 2 * ‖x‖ ^ 2) * (((2 : ℝ)⁻¹) ^ (k + 1) * (Bψ p * sc k ^ p)) :=
          mul_le_mul_of_nonneg_right hcard (by have := hBψ_nn p; positivity)
      _ = 16 * ‖x‖ ^ 2 * Bψ p * (sc k ^ (p + 2) * ((2 : ℝ)⁻¹) ^ (k + 1)) := by ring
  have hGneg_bound : ∀ (p k : ℕ) (x : H),
      ‖iteratedFDeriv ℝ p (Gneg k) x‖ ≤
        16 * ‖x‖ ^ 2 * Bφ p * (sc k ^ (p + 2) * ((2 : ℝ)⁻¹) ^ (k + 1)) := by
    intro p k x
    have hsc_nn : 0 ≤ sc k := by dsimp [sc]; positivity
    obtain ⟨S, hcard, hS⟩ := hneg_loc k x
    let term : D → H → H := fun d z => (((2 : ℝ)⁻¹) ^ (k + 1) * φ (Lneg k d z)) • val d
    have hev : Gneg k =ᶠ[𝓝 x] fun z => ∑ d ∈ S, term d z := by
      filter_upwards [hS] with z hz
      exact tsum_eq_sum fun d hd => by change ((_ * φ _) • val d) = 0; rw [hφ_le _ (hz d hd), mul_zero, zero_smul]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev p).self_of_nhds]
    have htsm : ∀ d : D, ContDiff ℝ ∞ (term d) := fun d =>
      (contDiff_const.mul (hφ.comp (Lneg k d).contDiff)).smul contDiff_const
    have hsum_it : iteratedFDeriv ℝ p (fun z => ∑ d ∈ S, term d z) x =
        ∑ d ∈ S, iteratedFDeriv ℝ p (term d) x :=
      (congrFun (iteratedFDeriv_sum (u := S) (i := p) fun d _ =>
        (htsm d).of_le (WithTop.coe_le_coe.mpr le_top)) x).trans (Finset.sum_apply x S _)
    rw [hsum_it]
    refine le_trans (norm_sum_le S _) ?_
    have hterm : ∀ d ∈ S, ‖iteratedFDeriv ℝ p (term d) x‖ ≤
        ((2 : ℝ)⁻¹) ^ (k + 1) * (Bφ p * sc k ^ p) := by
      intro d _
      let clm_d : ℝ →L[ℝ] H := (ContinuousLinearMap.id ℝ ℝ).smulRight (val d)
      have hclm_norm : ‖clm_d‖ ≤ 1 := by
        refine clm_d.opNorm_le_bound zero_le_one fun r => ?_
        simp only [clm_d, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
          norm_smul, one_mul]
        exact mul_le_of_le_one_right (norm_nonneg r) (hval_le d)
      let sc_fn : H → ℝ := (((2 : ℝ)⁻¹) ^ (k + 1)) • (φ ∘ Lneg k d)
      have heq_t : term d = clm_d ∘ sc_fn := by
        ext z; simp [term, clm_d, sc_fn]
      have hsc_sm : ContDiff ℝ ∞ sc_fn :=
        (hφ.comp (Lneg k d).contDiff).const_smul (((2 : ℝ)⁻¹) ^ (k + 1))
      rw [heq_t, clm_d.iteratedFDeriv_comp_left hsc_sm.contDiffAt
        (WithTop.coe_le_coe.mpr (le_top : (p : ℕ∞) ≤ ⊤))]
      refine le_trans (clm_d.norm_compContinuousMultilinearMap_le _) ?_
      refine le_trans (mul_le_of_le_one_left (norm_nonneg _) hclm_norm) ?_
      rw [iteratedFDeriv_const_smul_apply
          ((hφ.comp (Lneg k d).contDiff).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
        norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (le_trans (norm_iteratedFDeriv_comp_clm φ hφ (hBφ p) (Lneg k d) x)
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hLneg_norm k d) p) (hBφ_nn p)))
        (by positivity)
    calc ∑ d ∈ S, ‖iteratedFDeriv ℝ p (term d) x‖
        ≤ ∑ _d ∈ S, ((2 : ℝ)⁻¹) ^ (k + 1) * (Bφ p * sc k ^ p) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (((2 : ℝ)⁻¹) ^ (k + 1) * (Bφ p * sc k ^ p)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (16 * sc k ^ 2 * ‖x‖ ^ 2) * (((2 : ℝ)⁻¹) ^ (k + 1) * (Bφ p * sc k ^ p)) :=
          mul_le_mul_of_nonneg_right hcard (by have := hBφ_nn p; positivity)
      _ = 16 * ‖x‖ ^ 2 * Bφ p * (sc k ^ (p + 2) * ((2 : ℝ)⁻¹) ^ (k + 1)) := by ring
  -- Smooth transition detector `Θ : H → ℝ`
  let Θ : H → ℝ := fun x => ∑' k : ℕ, hk k x
  have hnorm_ball : ∀ (x₀ x : H), x ∈ Metric.ball x₀ 1 → ‖x‖ ^ 2 ≤ (‖x₀‖ + 1) ^ 2 := by
    intro x₀ x hx
    have hlt : ‖x‖ < ‖x₀‖ + 1 := by
      have : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using hx
      calc ‖x‖ = ‖x₀ + (x - x₀)‖ := by congr 1; abel
        _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
        _ < ‖x₀‖ + 1 := by linarith
    exact pow_le_pow_left₀ (norm_nonneg x) hlt.le 2
  have hΘ_smooth : ContDiff ℝ ∞ Θ := by
    refine contDiff_of_local_tsum hk hhk_smooth fun x₀ => ?_
    let R : ℝ := ‖x₀‖ + 1
    refine ⟨fun p k => 16 * R ^ 2 * Bψ p * (sc k ^ (p + 2) * ((2 : ℝ)⁻¹) ^ (k + 1)),
      fun p => (summable_poly_mul_half_pow (p + 2)).mul_left _,
      fun p k x hx => le_trans (hhk_bound p k x)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hnorm_ball x₀ x hx) (by norm_num)) (hBψ_nn p))
          (by dsimp [sc]; positivity))⟩
  have hhk_nn : ∀ k x, 0 ≤ hk k x := fun k x =>
    mul_nonneg (by positivity) (tsum_nonneg fun d => hψ_nn _)
  have hΘ_nn : ∀ x, 0 ≤ Θ x := fun x => tsum_nonneg fun k => hhk_nn k x
  have hhk_summable : ∀ x, Summable (fun k => hk k x) := fun x => by
    refine Summable.of_norm_bounded
      ((summable_poly_mul_half_pow 2).mul_left (16 * ‖x‖ ^ 2 * Bψ 0)) fun k => ?_
    simpa [norm_iteratedFDeriv_zero] using hhk_bound 0 k x
  -- Gated tail `Fneg x := ∑' k : ℕ, χ ((k + 1) * Θ x) • Gneg k x`
  let γ : ℕ → H → ℝ := fun k x => χ (((k + 1 : ℕ) : ℝ) * Θ x)
  let Fterm : ℕ → H → H := fun k x => γ k x • Gneg k x
  have hγ_smooth : ∀ k, ContDiff ℝ ∞ (γ k) := fun k =>
    hχ.comp (contDiff_const.mul hΘ_smooth)
  have hFterm_smooth : ∀ k, ContDiff ℝ ∞ (Fterm k) := fun k =>
    (hγ_smooth k).smul (hGneg_smooth k)
  -- Uniform local `C^p` bounds on `Fterm k` on every unit ball `Metric.ball x₀ 1`
  have hFterm_local : ∀ x₀ : H, ∃ v : ℕ → ℕ → ℝ,
      (∀ p : ℕ, Summable (v p)) ∧
      (∀ (p k : ℕ) (x : H), x ∈ Metric.ball x₀ 1 → ‖iteratedFDeriv ℝ p (Fterm k) x‖ ≤ v p k) := by
    intro x₀
    let R : ℝ := ‖x₀‖ + 1
    -- Uniform bound on `‖iteratedFDeriv ℝ i Θ x‖` for `x ∈ Metric.ball x₀ 1`
    let MΘ : ℕ → ℝ := fun i =>
      ∑' k : ℕ, 16 * R ^ 2 * Bψ i * (sc k ^ (i + 2) * ((2 : ℝ)⁻¹) ^ (k + 1))
    have hMΘ : ∀ (i : ℕ), ∀ x ∈ Metric.ball x₀ 1, ‖iteratedFDeriv ℝ i Θ x‖ ≤ MΘ i := by
      intro i x hx
      have hsum_i : Summable (fun k =>
          16 * R ^ 2 * Bψ i * (sc k ^ (i + 2) * ((2 : ℝ)⁻¹) ^ (k + 1))) :=
        (summable_poly_mul_half_pow (i + 2)).mul_left _
      have hbd : ∀ (q k : ℕ) (y : H), y ∈ Metric.ball x₀ 1 →
          ‖iteratedFDeriv ℝ q (hk k) y‖ ≤
            16 * R ^ 2 * Bψ q * (sc k ^ (q + 2) * ((2 : ℝ)⁻¹) ^ (k + 1)) := fun q k y hy =>
        le_trans (hhk_bound q k y)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hnorm_ball x₀ y hy) (by norm_num)) (hBψ_nn q))
            (by dsimp [sc]; positivity))
      -- Bound via `iteratedFDeriv ℝ i Θ x = ∑' k, iteratedFDeriv ℝ i (hk k) x`
      have heq_it : ∀ q : ℕ, ∀ y ∈ Metric.ball x₀ 1,
          iteratedFDeriv ℝ q Θ y = ∑' k, iteratedFDeriv ℝ q (hk k) y := by
        intro q
        induction q with
        | zero =>
          intro y _
          simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
          exact (continuousMultilinearCurryFin0 ℝ H ℝ).symm.toContinuousLinearEquiv.map_tsum
        | succ q ih =>
          intro y hy
          have hfd : HasFDerivAt (fun z => ∑' k, iteratedFDeriv ℝ q (hk k) z)
              (∑' k, fderiv ℝ (iteratedFDeriv ℝ q (hk k)) y) y :=
            hasFDerivAt_tsum_of_isPreconnected
              ((summable_poly_mul_half_pow (q + 3)).mul_left _)
              Metric.isOpen_ball (convex_ball x₀ 1).isPreconnected
              (fun k z _ => ((hhk_smooth k).differentiable_iteratedFDeriv
                (by exact_mod_cast WithTop.coe_lt_top q)).differentiableAt.hasFDerivAt)
              (fun k z hz => by
                rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
                exact hbd (q + 1) k z hz)
              (Metric.mem_ball_self one_pos)
              (Summable.of_norm_bounded ((summable_poly_mul_half_pow (q + 2)).mul_left _)
                fun k => hbd q k x₀ (Metric.mem_ball_self one_pos))
              hy
          have hfd' := hfd.congr_of_eventuallyEq
            (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) (ih ·))
          simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
          rw [hfd'.fderiv]
          exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q + 1) => H) ℝ).symm
            |>.toContinuousLinearEquiv.map_tsum
      have hsumm_norm : Summable (fun k => ‖iteratedFDeriv ℝ i (hk k) x‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hbd i k x hx) hsum_i
      rw [heq_it i x hx]
      exact le_trans (norm_tsum_le_tsum_norm hsumm_norm)
        (Summable.tsum_le_tsum (fun k => hbd i k x hx) hsumm_norm hsum_i)
    -- Bound on `‖iteratedFDeriv ℝ j (γ k) x‖ ≤ Cγ j * sc k ^ j`
    let Cχ : ℕ → ℝ := fun j => ∑ i ∈ Finset.range (j + 1), Bχ i
    let DΘ : ℕ → ℝ := fun j => 1 + ∑ i ∈ Finset.range (j + 1), MΘ i
    let Cγ : ℕ → ℝ := fun j => (Nat.factorial j : ℝ) * Cχ j * DΘ j ^ j
    have hγ_bd : ∀ (j k : ℕ), ∀ x ∈ Metric.ball x₀ 1,
        ‖iteratedFDeriv ℝ j (γ k) x‖ ≤ Cγ j * sc k ^ j := by
      intro j k x hx
      have hC : ∀ i ≤ j, ‖iteratedFDeriv ℝ i χ (((k + 1 : ℕ) : ℝ) * Θ x)‖ ≤ Cχ j := fun i hi =>
        le_trans (hBχ i _) (Finset.single_le_sum (fun l _ => hBχ_nn l)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
      have hDΘ_ge1 : 1 ≤ DΘ j := le_add_of_nonneg_right
        (Finset.sum_nonneg fun l _ => le_trans (norm_nonneg _) (hMΘ l x hx))
      have hsc_ge1 : 1 ≤ sc k := by dsimp [sc]; linarith
      have hD : ∀ i, 1 ≤ i → i ≤ j →
          ‖iteratedFDeriv ℝ i (((k + 1 : ℕ) : ℝ) • Θ) x‖ ≤ (DΘ j * sc k) ^ i := by
        intro i hi1 hij
        rw [iteratedFDeriv_const_smul_apply (hΘ_smooth.contDiffAt.of_le
            (WithTop.coe_le_coe.mpr le_top)), norm_smul,
          Real.norm_of_nonneg (Nat.cast_nonneg _)]
        have hk_le : ((k + 1 : ℕ) : ℝ) ≤ sc k := by dsimp [sc]; push_cast; linarith
        have hMi : MΘ i ≤ DΘ j := le_trans
          (Finset.single_le_sum (fun l _ => le_trans (norm_nonneg _) (hMΘ l x hx))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hij)))
          (le_add_of_nonneg_left zero_le_one)
        calc ((k + 1 : ℕ) : ℝ) * ‖iteratedFDeriv ℝ i Θ x‖
            ≤ sc k * MΘ i := mul_le_mul hk_le (hMΘ i x hx) (norm_nonneg _) (by linarith)
          _ = MΘ i * sc k := mul_comm _ _
          _ ≤ DΘ j * sc k := mul_le_mul_of_nonneg_right hMi (by linarith)
          _ ≤ (DΘ j * sc k) ^ i := le_self_pow₀ (one_le_mul_of_one_le_of_one_le hDΘ_ge1 hsc_ge1)
              (by omega)
      have hcomp := norm_iteratedFDeriv_comp_le hχ
        (hΘ_smooth.const_smul ((k + 1 : ℕ) : ℝ))
        (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤)) x hC hD
      calc ‖iteratedFDeriv ℝ j (γ k) x‖
          ≤ (Nat.factorial j : ℝ) * Cχ j * (DΘ j * sc k) ^ j := hcomp
        _ = Cγ j * sc k ^ j := by dsimp [Cγ]; rw [mul_pow]; ring
    let K : ℕ → ℝ := fun p =>
      ∑ j ∈ Finset.range (p + 1),
        (Nat.choose p j : ℝ) * Cγ j * (16 * R ^ 2 * Bφ (p - j))
    refine ⟨fun p k => K p * (sc k ^ (p + 2) * ((2 : ℝ)⁻¹) ^ (k + 1)),
      fun p => (summable_poly_mul_half_pow (p + 2)).mul_left (K p),
      fun p k x hx => ?_⟩
    have hsmul := norm_iteratedFDeriv_smul_le (hγ_smooth k) (hGneg_smooth k) x
      (WithTop.coe_le_coe.mpr (le_top : (p : ℕ∞) ≤ ⊤))
    refine le_trans hsmul ?_
    dsimp only [K]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 := hγ_bd j k x hx
    have h2 : ‖iteratedFDeriv ℝ (p - j) (Gneg k) x‖ ≤
        16 * R ^ 2 * Bφ (p - j) * (sc k ^ (p - j + 2) * ((2 : ℝ)⁻¹) ^ (k + 1)) :=
      le_trans (hGneg_bound (p - j) k x)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hnorm_ball x₀ x hx) (by norm_num)) (hBφ_nn (p - j)))
          (by dsimp [sc]; positivity))
    calc (Nat.choose p j : ℝ) * ‖iteratedFDeriv ℝ j (γ k) x‖ *
            ‖iteratedFDeriv ℝ (p - j) (Gneg k) x‖
        ≤ (Nat.choose p j : ℝ) * (Cγ j * sc k ^ j) *
            (16 * R ^ 2 * Bφ (p - j) * (sc k ^ (p - j + 2) * ((2 : ℝ)⁻¹) ^ (k + 1))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _) ?_
          exact mul_nonneg (Nat.cast_nonneg _) (le_trans (norm_nonneg _) h1)
      _ = (Nat.choose p j : ℝ) * Cγ j * (16 * R ^ 2 * Bφ (p - j)) *
            ((sc k ^ j * sc k ^ (p - j + 2)) * ((2 : ℝ)⁻¹) ^ (k + 1)) := by ring
      _ = (Nat.choose p j : ℝ) * Cγ j * (16 * R ^ 2 * Bφ (p - j)) *
            (sc k ^ (p + 2) * ((2 : ℝ)⁻¹) ^ (k + 1)) := by
          rw [← pow_add, show j + (p - j + 2) = p + 2 by omega]
  let Fneg : H → H := fun x => ∑' k : ℕ, Fterm k x
  have hFneg_smooth : ContDiff ℝ ∞ Fneg :=
    contDiff_of_local_tsum Fterm hFterm_smooth hFterm_local
  let f : H → H := fun x => Gpos x + Fneg x
  have hf_smooth : ContDiff ℝ ∞ f := hGpos_smooth.add hFneg_smooth
  -- Helper: finite-rank derivative of each `Gneg k`
  have hGneg_finrank : ∀ k x, FiniteDimensional ℝ ↥(LinearMap.range ((fderiv ℝ (Gneg k) x) : H →ₗ[ℝ] H)) := by
    intro k x
    obtain ⟨S, -, hS⟩ := hneg_loc k x
    let g : D → H → H := fun d z => (((2 : ℝ)⁻¹) ^ (k + 1) * φ (Lneg k d z)) • val d
    have hev : Gneg k =ᶠ[𝓝 x] fun z => ∑ d ∈ S, g d z := by
      filter_upwards [hS] with z hz
      exact tsum_eq_sum fun d hd => by simp [hφ_le _ (hz d hd)]
    rw [hev.fderiv_eq]
    have hdiff : ∀ d ∈ S, DifferentiableAt ℝ (g d) x := fun d _ =>
      ((differentiableAt_const _).mul
        ((hφ.differentiable (by simp)).differentiableAt.comp x
          (Lneg k d).differentiableAt)).smul_const (val d)
    let W : Submodule ℝ H := Submodule.span ℝ (S.image val : Set H)
    have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet _)
    have hle : LinearMap.range ((fderiv ℝ (fun z => ∑ d ∈ S, g d z) x) : H →ₗ[ℝ] H) ≤ W := by
      rintro _ ⟨v, rfl⟩
      change (fderiv ℝ (fun z => ∑ d ∈ S, g d z) x) v ∈ W
      rw [fderiv_fun_sum hdiff, FunLike.coe_sum, Finset.sum_apply]
      refine Submodule.sum_mem W fun d hd => ?_
      have hsc : DifferentiableAt ℝ (fun z => ((2 : ℝ)⁻¹) ^ (k + 1) * φ (Lneg k d z)) x :=
        (differentiableAt_const _).mul
          ((hφ.differentiable (by simp)).differentiableAt.comp x (Lneg k d).differentiableAt)
      have hgd : fderiv ℝ (g d) x v =
          (fderiv ℝ (fun z => ((2 : ℝ)⁻¹) ^ (k + 1) * φ (Lneg k d z)) x v) • val d := by
        simpa [g] using ContinuousLinearMap.ext_iff.mp (fderiv_smul_const hsc (val d)) v
      rw [hgd]
      exact W.smul_mem _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hd)))
    exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hfinrank_add : ∀ (A B : H →L[ℝ] H),
      FiniteDimensional ℝ ↥(LinearMap.range (A : H →ₗ[ℝ] H)) →
      FiniteDimensional ℝ ↥(LinearMap.range (B : H →ₗ[ℝ] H)) →
      FiniteDimensional ℝ ↥(LinearMap.range ((A + B) : H →ₗ[ℝ] H)) := by
    intro A B hA hB
    have : FiniteDimensional ℝ ↥(LinearMap.range (A : H →ₗ[ℝ] H) ⊔ LinearMap.range (B : H →ₗ[ℝ] H)) :=
      Submodule.finiteDimensional_sup (LinearMap.range (A : H →ₗ[ℝ] H)) (LinearMap.range (B : H →ₗ[ℝ] H))
    have hle : LinearMap.range ((A + B) : H →ₗ[ℝ] H) ≤ LinearMap.range (A : H →ₗ[ℝ] H) ⊔ LinearMap.range (B : H →ₗ[ℝ] H) := by
      rintro _ ⟨v, rfl⟩
      exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
    exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  -- Property 2: `FiniteDimensional ℝ (LinearMap.range ((fderiv ℝ f x) : H →ₗ[ℝ] H))` for EVERY `x : H`!
  have hf_finrank : ∀ x : H, FiniteDimensional ℝ ↥(LinearMap.range ((fderiv ℝ f x) : H →ₗ[ℝ] H)) := by
    intro x
    have hf_fd : fderiv ℝ f x = fderiv ℝ Gpos x + fderiv ℝ Fneg x :=
      fderiv_add (hGpos_smooth.differentiable (by simp)).differentiableAt
        (hFneg_smooth.differentiable (by simp)).differentiableAt
    rw [hf_fd]
    rcases eq_or_lt_of_le (hΘ_nn x) with hΘ0 | hΘpos
    · -- Case 1: `Θ x = 0` — the entire tail has `fderiv ℝ Fneg x = 0`!
      have hΘ0' : Θ x = 0 := hΘ0.symm
      have hmin : IsLocalMin Θ x := Filter.Eventually.of_forall fun z => by
        rw [hΘ0']; exact hΘ_nn z
      have hdΘ : fderiv ℝ Θ x = 0 := hmin.fderiv_eq_zero
      have hne0 : (∞ : WithTop ℕ∞) ≠ 0 := fun h => ENat.top_ne_zero (WithTop.coe_eq_zero.mp h)
      have hdγ : ∀ k, fderiv ℝ (γ k) x = 0 := fun k => by
        have hΘd : HasFDerivAt Θ (0 : H →L[ℝ] ℝ) x := by
          rw [← hdΘ]; exact (hΘ_smooth.differentiable hne0).differentiableAt.hasFDerivAt
        have h1 : HasFDerivAt (fun z => ((k + 1 : ℕ) : ℝ) * Θ z) (0 : H →L[ℝ] ℝ) x := by
          simpa only [smul_zero] using hΘd.const_mul ((k + 1 : ℕ) : ℝ)
        have h2 := ((hχ.differentiable hne0).differentiableAt.hasDerivAt).comp_hasFDerivAt x h1
        exact h2.fderiv.trans (ContinuousLinearMap.ext fun v => by simp)
      have hhk0 : ∀ k, hk k x = 0 := fun k =>
        le_antisymm (by rw [← hΘ0']; exact (hhk_summable x).le_tsum k fun j _ => hhk_nn j x)
          (hhk_nn k x)
      have hdGneg : ∀ k, fderiv ℝ (Gneg k) x = 0 := fun k => by
        obtain ⟨S, -, hS⟩ := hneg_loc k x
        have hsumψ : ∑ d ∈ S, ψ (Lneg k d x) = 0 := by
          have h0 := hhk0 k
          dsimp [hk] at h0
          have ht0 : (∑' d : D, ψ (Lneg k d x)) = 0 :=
            (mul_eq_zero.mp h0).resolve_left (by positivity)
          rw [← ht0]
          exact (tsum_eq_sum fun d hd => hψ_le _ (hS.self_of_nhds d hd)).symm
        have hψd0 : ∀ d ∈ S, ψ (Lneg k d x) = 0 := fun d hd =>
          (Finset.sum_eq_zero_iff_of_nonneg fun d' _ => hψ_nn _).mp hsumψ d hd
        have hdφ0 : ∀ d ∈ S, deriv φ (Lneg k d x) = 0 := fun d hd => by
          by_contra hne
          linarith [hφ'_ψ _ hne, hψd0 d hd]
        let g : D → H → H := fun d z => (((2 : ℝ)⁻¹) ^ (k + 1) * φ (Lneg k d z)) • val d
        have hev : Gneg k =ᶠ[𝓝 x] fun z => ∑ d ∈ S, g d z := by
          filter_upwards [hS] with z hz
          exact tsum_eq_sum fun d hd => by simp [hφ_le _ (hz d hd)]
        rw [hev.fderiv_eq]
        have hgd0 : ∀ d ∈ S, HasFDerivAt (g d) (0 : H →L[ℝ] H) x := fun d hd => by
          have hdφ : HasDerivAt φ 0 (Lneg k d x) := by
            rw [← hdφ0 d hd]
            exact (hφ.differentiable hne0).differentiableAt.hasDerivAt
          have h3 := (((hdφ.comp_hasFDerivAt x (Lneg k d).hasFDerivAt).const_mul
            (((2 : ℝ)⁻¹) ^ (k + 1))).smul_const (val d))
          have h0eq : ((((2 : ℝ)⁻¹) ^ (k + 1)) • (0 : ℝ) • Lneg k d).smulRight (val d) = 0 :=
            ContinuousLinearMap.ext fun v => by simp
          rwa [h0eq] at h3
        have hsum0 : HasFDerivAt (fun z => ∑ d ∈ S, g d z) (∑ _d ∈ S, (0 : H →L[ℝ] H)) x :=
          HasFDerivAt.fun_sum fun d hd => hgd0 d hd
        rw [Finset.sum_const_zero] at hsum0
        exact hsum0.fderiv
      have hdFterm : ∀ k, fderiv ℝ (Fterm k) x = 0 := fun k => by
        have h1 : HasFDerivAt (γ k) (0 : H →L[ℝ] ℝ) x := by
          rw [← hdγ k]; exact ((hγ_smooth k).differentiable hne0).differentiableAt.hasFDerivAt
        have h2 : HasFDerivAt (Gneg k) (0 : H →L[ℝ] H) x := by
          rw [← hdGneg k]
          exact ((hGneg_smooth k).differentiable hne0).differentiableAt.hasFDerivAt
        exact (h1.smul h2).fderiv.trans (ContinuousLinearMap.ext fun v => by simp)
      obtain ⟨v, hv, hvb⟩ := hFterm_local x
      have hfdFneg : HasFDerivAt Fneg (∑' k, fderiv ℝ (Fterm k) x) x :=
        hasFDerivAt_tsum_of_isPreconnected (hv 1) Metric.isOpen_ball
          (convex_ball x 1).isPreconnected
          (fun k y _ => (hFterm_smooth k).differentiable (by simp) |>.differentiableAt.hasFDerivAt)
          (fun k y hy => by simpa [norm_iteratedFDeriv_one] using hvb 1 k y hy)
          (Metric.mem_ball_self one_pos)
          (Summable.of_norm_bounded (hv 0) fun k => by
            simpa [norm_iteratedFDeriv_zero] using hvb 0 k x (Metric.mem_ball_self one_pos))
          (Metric.mem_ball_self one_pos)
      rw [hfdFneg.fderiv, show (∑' k, fderiv ℝ (Fterm k) x) = 0 by simp [hdFterm], add_zero]
      exact hGpos_finrank x
    · -- Case 2: `Θ x > 0` — locally `Fneg` reduces to a finite sum!
      obtain ⟨M, hM⟩ := exists_nat_gt (2 / Θ x)
      have hev_pos : ∀ᶠ z in 𝓝 x, Θ x / 2 < Θ z :=
        hΘ_smooth.continuous.continuousAt.eventually (lt_mem_nhds (half_lt_self hΘpos))
      have hev_fin : Fneg =ᶠ[𝓝 x] fun z => ∑ k ∈ Finset.range M, Fterm k z := by
        filter_upwards [hev_pos] with z hz
        refine tsum_eq_sum fun k hk => ?_
        have hkM : M ≤ k := not_lt.mp (by simpa [Finset.mem_range] using hk)
        have hge1 : 1 ≤ ((k + 1 : ℕ) : ℝ) * Θ z := by
          have hkgt : 2 / Θ x < ((k + 1 : ℕ) : ℝ) :=
            lt_trans hM (by exact_mod_cast Nat.lt_succ_of_le hkM)
          have hpos2 : 0 < Θ x / 2 := half_pos hΘpos
          calc (1 : ℝ) = (2 / Θ x) * (Θ x / 2) := by field_simp
            _ ≤ ((k + 1 : ℕ) : ℝ) * Θ z :=
                mul_le_mul hkgt.le hz.le hpos2.le (le_trans (by positivity) hkgt.le)
        change χ (((k + 1 : ℕ) : ℝ) * Θ z) • Gneg k z = 0
        rw [hχ_ge _ hge1, zero_smul]
      refine hfinrank_add _ _ (hGpos_finrank x) ?_
      rw [hev_fin.fderiv_eq]
      have hterm_fr : ∀ k : ℕ, FiniteDimensional ℝ ↥(LinearMap.range ((fderiv ℝ (Fterm k) x) : H →ₗ[ℝ] H)) := by
        intro k
        have h1 := ((hγ_smooth k).differentiable (by simp)).differentiableAt (x := x) |>.hasFDerivAt
        have h2 := ((hGneg_smooth k).differentiable (by simp)).differentiableAt (x := x) |>.hasFDerivAt
        have hft : fderiv ℝ (Fterm k) x =
            γ k x • fderiv ℝ (Gneg k) x + (fderiv ℝ (γ k) x).smulRight (Gneg k x) :=
          (h1.smul h2).fderiv
        rw [hft]
        refine hfinrank_add _ _ ?_ ?_
        · have hle : LinearMap.range ((γ k x • fderiv ℝ (Gneg k) x) : H →ₗ[ℝ] H) ≤
              LinearMap.range ((fderiv ℝ (Gneg k) x) : H →ₗ[ℝ] H) := by
            rintro _ ⟨v, rfl⟩
            exact (LinearMap.range ((fderiv ℝ (Gneg k) x) : H →ₗ[ℝ] H)).smul_mem (γ k x) ⟨v, rfl⟩
          have := hGneg_finrank k x
          exact FiniteDimensional.of_injective (Submodule.inclusion hle)
            (Submodule.inclusion_injective hle)
        · have hle : LinearMap.range (((fderiv ℝ (γ k) x).smulRight (Gneg k x)) : H →ₗ[ℝ] H) ≤
              ℝ ∙ Gneg k x := by
            rintro _ ⟨v, rfl⟩
            exact Submodule.mem_span_singleton.mpr ⟨fderiv ℝ (γ k) x v, rfl⟩
          exact FiniteDimensional.of_injective (Submodule.inclusion hle)
            (Submodule.inclusion_injective hle)
      have hsum_fr : ∀ T : Finset ℕ,
          FiniteDimensional ℝ ↥(LinearMap.range ((fderiv ℝ (fun z => ∑ k ∈ T, Fterm k z) x) : H →ₗ[ℝ] H)) := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          have he : (fun z : H => ∑ k ∈ (∅ : Finset ℕ), Fterm k z) = fun _ => 0 := by ext; simp
          rw [he, fderiv_const_apply (0 : H)]
          have hr0 : LinearMap.range ((0 : H →L[ℝ] H) : H →ₗ[ℝ] H) = ⊥ := LinearMap.range_zero
          rw [hr0]; infer_instance
        | insert a s has ih =>
          have heq : (fun z => ∑ k ∈ insert a s, Fterm k z) =
              fun z => Fterm a z + ∑ k ∈ s, Fterm k z := by
            ext z; exact Finset.sum_insert has
          have hfd_ins : fderiv ℝ (fun z => Fterm a z + ∑ k ∈ s, Fterm k z) x =
              fderiv ℝ (Fterm a) x + fderiv ℝ (fun z => ∑ k ∈ s, Fterm k z) x :=
            fderiv_add
              ((hFterm_smooth a).differentiable (by simp)).differentiableAt
              (DifferentiableAt.fun_sum fun k _ =>
                ((hFterm_smooth k).differentiable (by simp)).differentiableAt)
          rw [heq, hfd_ins]
          exact hfinrank_add _ _ (hterm_fr a) ih
      exact hsum_fr (Finset.range M)
  -- Property 3: `Function.Surjective f` via greedy dyadic expansion in `D`!
  have hf_surj : Function.Surjective f := by
    intro y
    obtain ⟨M, dseq, x, hpos_x, hneg_x, hhs_tail⟩ :=
      exists_dyadic_preimage val u hval_le hdense hu y
    have hΘx : Θ x = 0 := by
      have hfn0 : (fun k : ℕ => hk k x) = fun _ => 0 := by
        ext k; dsimp only [hk]
        have hd0 : (fun d : D => ψ (Lneg k d x)) = fun _ => 0 := by
          ext d
          change ψ (((k : ℝ) + 2) * @inner ℝ H _ (u (-(k + 1 : ℤ), d)) x) = 0
          rw [hneg_x k d]; split_ifs <;> simp [hψ1, hψ0]
        rw [hd0, tsum_zero, mul_zero]
      change (∑' k : ℕ, hk k x) = 0; rw [hfn0, tsum_zero]
    have hFterm_x : (fun k : ℕ => Fterm k x) =
        fun k : ℕ => ((2 : ℝ)⁻¹) ^ (k + 1) • val (dseq (M + k + 1)) := by
      ext k
      have hγ1 : γ k x = 1 := by simp [γ, hΘx, hχ0]
      have hGk : Gneg k x = ((2 : ℝ)⁻¹) ^ (k + 1) • val (dseq (M + k + 1)) := by
        dsimp only [Gneg]
        rw [tsum_eq_single (dseq (M + k + 1))]
        · change (((2 : ℝ)⁻¹) ^ (k + 1) *
            φ (((k : ℝ) + 2) * @inner ℝ H _ (u (-(k + 1 : ℤ), _)) x)) • _ = _
          rw [hneg_x, if_pos rfl, hφ1, mul_one]
        · intro d hd
          change (((2 : ℝ)⁻¹) ^ (k + 1) *
            φ (((k : ℝ) + 2) * @inner ℝ H _ (u (-(k + 1 : ℤ), d)) x)) • val d = 0
          rw [hneg_x, if_neg hd, hφ0, mul_zero, zero_smul]
      simp only [Fterm, hγ1, one_smul, hGk]
    have hGpos_x : Gpos x =
        ∑ n ∈ Finset.range (M + 1), ((2 : ℝ) ^ (M - n)) • val (dseq n) := by
      dsimp only [Gpos]
      let S : Finset (ℕ × D) := (Finset.range (M + 1)).image fun n => (M - n, dseq n)
      rw [tsum_eq_sum (s := S)]
      · have hinj : ∀ n₁ ∈ Finset.range (M + 1), ∀ n₂ ∈ Finset.range (M + 1),
            (M - n₁, dseq n₁) = (M - n₂, dseq n₂) → n₁ = n₂ := by
          intro n₁ h₁ n₂ h₂ h
          have : M - n₁ = M - n₂ := congrArg Prod.fst h
          simp only [Finset.mem_range] at h₁ h₂; omega
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnM : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        change ((2 : ℝ) ^ (M - n) * φ (@inner ℝ H _ (u ((M - n : ℕ), dseq n)) x)) • val (dseq n) = _
        rw [hpos_x (M - n, dseq n), if_pos ⟨Nat.sub_le M n, by rw [show M - (M - n) = n by omega]⟩,
          hφ1, mul_one]
      · rintro ⟨r, d⟩ hp
        change ((2 : ℝ) ^ r * φ (@inner ℝ H _ (u ((r : ℕ), d)) x)) • val d = 0
        have hnot : ¬ (r ≤ M ∧ d = dseq (M - r)) := by
          rintro ⟨hrM, rfl⟩
          exact hp (Finset.mem_image.mpr ⟨M - r,
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le M r)),
            Prod.ext (by omega) rfl⟩)
        rw [hpos_x (r, d), if_neg hnot, hφ0, mul_zero, zero_smul]
    exact ⟨x, by change Gpos x + (∑' k : ℕ, Fterm k x) = y; rw [hFterm_x, hhs_tail.tsum_eq, hGpos_x, add_sub_cancel]⟩
  exact ⟨f, hf_smooth, hf_surj, hf_finrank⟩

/-! ## Section 6: Main theorem (both finite- and infinite-dimensional real Hilbert spaces) -/

theorem solution_main :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
      ∃ f : H → H,
        ContDiff ℝ ∞ f ∧
        Function.Surjective f ∧
        IsFredholmTransverse f (Metric.sphere (0 : H) 1) := by
  intro H _ _ _
  by_cases hfin : FiniteDimensional ℝ H
  · refine ⟨id, contDiff_id, Function.surjective_id, fun x hx => ?_⟩
    refine ⟨(ℝ ∙ x)ᗮ, smoothTangentSet_unitSphere hx, ?_⟩
    have : FiniteDimensional ℝ ↥(LinearMap.range (fderiv ℝ (id : H → H) x : H →ₗ[ℝ] H)) :=
      Module.Finite.range _
    exact isFredholmPair_of_finiteDimensional_left _ x
  · obtain ⟨f, hf_sm, hf_surj, hf_fr⟩ := exists_smooth_finiteRank_surjection H hfin
    refine ⟨f, hf_sm, hf_surj, fun x hx => ?_⟩
    have : FiniteDimensional ℝ ↥(LinearMap.range (fderiv ℝ f x : H →ₗ[ℝ] H)) := hf_fr x
    exact ⟨(ℝ ∙ f x)ᗮ, smoothTangentSet_unitSphere hx,
      isFredholmPair_of_finiteDimensional_left _ (f x)⟩

end MO357116

theorem OMA.solution : type_of% @OMA.S_mo_357116.main :=
  MO357116.solution_main
