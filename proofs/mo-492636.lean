import OMAStatements.S_mo_492636
import Mathlib

/-!
# Disproof of MO 492636: Minguzzi's spacetime is not everywhere smoothly Wick rotatable

For every smooth profile `f : ℝ → ℝ` with `f(t) ∈ (0, π / 2]` for `t > 0` and
`f(t) ∈ [-π / 2, 0)` for `t < 0`, we show that there exists a point `p = (t₀, 0, 0, 0)` in
the region `t₀ < 0` at which Minguzzi's spacetime admits no local smooth Wick rotation to a
positive-definite Riemannian metric:

1. Using the Cauchy integral formula in each complex variable, every holomorphic Riemannian
   metric `(W, gC)` on an open set `W ⊆ ℂ⁴` is `C^∞` and has a holomorphic scalar curvature
   `scalC gC : W → ℂ`.
2. On any smooth embedded real slice `φ : U → W`, the coordinate-free Levi-Civita and Riemann
   transformation laws yield `scalC gC (φ x) = (scalR h x : ℂ)` for the induced real metric `h`.
3. For Minguzzi's metric, `scalR x = -2 · (d²/dt²)[sin(2 f(t))]` where `t = x 0`.
4. Continuity forces `f(0) = 0`; boundedness of `sin(2 f(t))` on `(-∞, 0)` rules out vanishing
   third derivative on all of `(-∞, 0)`, yielding `t₀ < 0` with `(sin(2 f))'′'(t₀) ≠ 0`.
5. At any positive-definite Wick rotation through `p = (t₀, 0, 0, 0)`, reality of `scalC` on
   both slices forces the `dt`-component of every Euclidean tangent vector to have zero
   imaginary part; since `sin(2 f(t₀)) ≤ 0`, completing the square gives an injective `ℝ`-linear
   map `ℝ⁴ → ℝ³`, a contradiction.
-/

open scoped BigOperators Matrix

namespace Mo492636Proof

open OMA.S_mo_492636

/-! ### Section 1: Real and complex Levi-Civita curvature and holomorphic regularity -/

private noncomputable def dC (F : CVec → ℂ) (z : CVec) (k : Coord) : ℂ :=
  fderiv ℂ F z (Pi.single k 1)

private noncomputable def dR (F : RVec → ℂ) (x : RVec) (a : Coord) : ℂ :=
  fderiv ℝ F x (Pi.single a 1)

private noncomputable def dRreal (F : RVec → ℝ) (x : RVec) (a : Coord) : ℝ :=
  fderiv ℝ F x (Pi.single a 1)

private noncomputable def gammaC (gC : CVec → Matrix Coord Coord ℂ) (z : CVec)
    (m i j : Coord) : ℂ :=
  (1 / 2 : ℂ) * ∑ n : Coord, (gC z)⁻¹ m n *
    (dC (fun w => gC w n j) z i + dC (fun w => gC w n i) z j - dC (fun w => gC w i j) z n)

private noncomputable def riemC (gC : CVec → Matrix Coord Coord ℂ) (z : CVec)
    (l i j k : Coord) : ℂ :=
  dC (fun w => gammaC gC w l i k) z j - dC (fun w => gammaC gC w l i j) z k +
    ∑ m : Coord, (gammaC gC z l j m * gammaC gC z m i k -
      gammaC gC z l k m * gammaC gC z m i j)

private noncomputable def scalC (gC : CVec → Matrix Coord Coord ℂ) (z : CVec) : ℂ :=
  ∑ i : Coord, ∑ k : Coord, (gC z)⁻¹ i k * ∑ l : Coord, riemC gC z l i l k

private noncomputable def gammaR (h : RVec → Matrix Coord Coord ℝ) (x : RVec)
    (d a b : Coord) : ℝ :=
  (1 / 2 : ℝ) * ∑ n : Coord, (h x)⁻¹ d n *
    (dRreal (fun y => h y n b) x a + dRreal (fun y => h y n a) x b -
      dRreal (fun y => h y a b) x n)

private noncomputable def riemR (h : RVec → Matrix Coord Coord ℝ) (x : RVec)
    (d a b c : Coord) : ℝ :=
  dRreal (fun y => gammaR h y d a c) x b - dRreal (fun y => gammaR h y d a b) x c +
    ∑ e : Coord, (gammaR h x d b e * gammaR h x e a c -
      gammaR h x d c e * gammaR h x e a b)

private noncomputable def scalR (h : RVec → Matrix Coord Coord ℝ) (x : RVec) : ℝ :=
  ∑ a : Coord, ∑ c : Coord, (h x)⁻¹ a c * ∑ d : Coord, riemR h x d a d c

private lemma fderiv_eq_sum_dC {F : CVec → ℂ} {z : CVec} (hF : DifferentiableAt ℂ F z) :
    fderiv ℂ F z =
      ∑ m : Coord, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Coord => ℂ) m).smulRight
        (dC F z m) := by
  ext v
  have hv : v = ∑ m : Coord, v m • (Pi.single m (1 : ℂ) : CVec) := by
    ext m; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  have _ := hF
  simp [dC, smul_eq_mul]

private lemma dC_eq_cderiv {W : Set CVec} (hW : IsOpen W) {F : CVec → ℂ}
    (hF : DifferentiableOn ℂ F W) {z : CVec} {r : ℝ} (hr : 0 < r)
    (hsub : ∀ w ∈ Metric.closedBall (0 : ℂ) r, z + w • (Pi.single k (1 : ℂ) : CVec) ∈ W) :
    dC F z k = Complex.cderiv r (fun w : ℂ => F (z + w • (Pi.single k (1 : ℂ) : CVec))) 0 := by
  let ek : CVec := Pi.single k 1
  let γ : ℂ → CVec := fun w => z + w • ek
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_diff : ∀ w : ℂ, HasDerivAt γ ek w := fun w => by
    have h1 : HasDerivAt (fun x : ℂ => x • ek) ((1 : ℂ) • ek) w := (hasDerivAt_id w).smul_const ek
    rw [one_smul] at h1
    exact h1.const_add z
  let U : Set ℂ := γ ⁻¹' W
  have hU : IsOpen U := hW.preimage hγ_cont
  have hsubU : Metric.closedBall (0 : ℂ) r ⊆ U := hsub
  have hgU : DifferentiableOn ℂ (F ∘ γ) U := fun w hw =>
    ((hF (γ w) hw).differentiableAt (hW.mem_nhds hw)).comp_differentiableWithinAt w
      (hγ_diff w).differentiableAt.differentiableWithinAt
  have hcdeq := Complex.cderiv_eq_deriv hU hgU hr hsubU
  change Complex.cderiv r (fun w : ℂ => F (z + w • ek)) 0 = deriv (F ∘ γ) 0 at hcdeq
  rw [hcdeq]
  have hzW : z ∈ W := by simpa [γ] using hsub 0 (Metric.mem_closedBall_self hr.le)
  have hγ0 : γ 0 = z := by simp [γ]
  have hFz : HasFDerivAt F (fderiv ℂ F z) (γ 0) := by
    rw [hγ0]; exact ((hF z hzW).differentiableAt (hW.mem_nhds hzW)).hasFDerivAt
  exact (hFz.comp_hasDerivAt 0 (hγ_diff 0)).deriv.symm

private lemma norm_pi_single_smul (w : ℂ) (k : Coord) :
    ‖w • (Pi.single k (1 : ℂ) : CVec)‖ = ‖w‖ := by
  rw [norm_smul, Pi.norm_single, norm_one, mul_one]

private lemma diffOn_dC {W : Set CVec} (hW : IsOpen W) {F : CVec → ℂ}
    (hF : DifferentiableOn ℂ F W) (k : Coord) :
    DifferentiableOn ℂ (fun z => dC F z k) W := by
  intro z₀ hz₀
  obtain ⟨ε, hε, hballW⟩ := Metric.isOpen_iff.mp hW z₀ hz₀
  let r : ℝ := ε / 5
  have hr : 0 < r := by positivity
  have hmemW : ∀ {u : CVec} {s : ℝ}, u ∈ Metric.closedBall z₀ s → s < ε → u ∈ W :=
    fun hu hs => hballW (lt_of_le_of_lt (Metric.mem_closedBall.mp hu) hs)
  have hshift : ∀ {u : CVec} {s : ℝ} {w : ℂ} (m : Coord),
      u ∈ Metric.closedBall z₀ s → ‖w‖ ≤ r →
      u + w • (Pi.single m (1 : ℂ) : CVec) ∈ Metric.closedBall z₀ (s + r) := by
    intro u s w m hu hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
    calc ‖u + w • (Pi.single m (1 : ℂ) : CVec) - z₀‖
        = ‖(u - z₀) + w • (Pi.single m (1 : ℂ) : CVec)‖ := by congr 1; abel
      _ ≤ ‖u - z₀‖ + ‖w • (Pi.single m (1 : ℂ) : CVec)‖ := norm_add_le _ _
      _ = ‖u - z₀‖ + ‖w‖ := by rw [norm_pi_single_smul]
      _ ≤ s + r := add_le_add hu hw
  -- Uniform bound M on ‖F‖ over closedBall z₀ (4 * r) ⊆ W
  let K : Set CVec := Metric.closedBall z₀ (4 * r)
  have hKW : K ⊆ W := fun u hu => hmemW hu (by simp only [r]; linarith)
  have hFcontK : ContinuousOn F K := hF.continuousOn.mono hKW
  obtain ⟨u_max, hu_max, hmax⟩ := (isCompact_closedBall z₀ (4 * r)).exists_isMaxOn
    ⟨z₀, Metric.mem_closedBall_self (by positivity)⟩ (continuous_norm.comp_continuousOn hFcontK)
  let M : ℝ := ‖F u_max‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hF_le : ∀ u ∈ K, ‖F u‖ ≤ M := fun u hu => hmax hu
  -- Cauchy estimate and continuity of dC F · m on K2 = closedBall z₀ (3 * r)
  let K2 : Set CVec := Metric.closedBall z₀ (3 * r)
  have hK2W : K2 ⊆ W := fun u hu => hmemW hu (by simp only [r]; linarith)
  let cker : ℝ → ℂ := fun θ =>
    (circleMap 0 r θ * Complex.I) * ((circleMap 0 r θ) ^ 2)⁻¹
  have hcker_norm : ∀ θ : ℝ, ‖cker θ‖ = r⁻¹ := fun θ => by
    have hcm : ‖circleMap 0 r θ‖ = r := by simp [norm_circleMap_zero, abs_of_pos hr]
    simp only [cker, norm_mul, Complex.norm_I, mul_one, norm_inv, norm_pow, hcm]
    field_simp [hr.ne']
  have hcker_cont : Continuous cker := by
    refine ((continuous_circleMap 0 r).mul continuous_const).mul (Continuous.inv₀
      ((continuous_circleMap 0 r).pow 2) fun θ => pow_ne_zero 2 (circleMap_ne_center hr.ne'))
  have hdC_int : ∀ (m : Coord), ∀ u ∈ K2,
      dC F u m = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          cker θ * F (u + circleMap 0 r θ • (Pi.single m (1 : ℂ) : CVec)) := by
    intro m u hu
    have hsub : ∀ w ∈ Metric.closedBall (0 : ℂ) r,
        u + w • (Pi.single m (1 : ℂ) : CVec) ∈ W := fun w hw => by
      refine hKW ?_
      have h1 := hshift m hu (by simpa using Metric.mem_closedBall.mp hw)
      simpa [K, show 3 * r + r = 4 * r by ring] using h1
    rw [dC_eq_cderiv (k := m) hW hF hr hsub]
    simp only [Complex.cderiv, circleIntegral, deriv_circleMap, sub_zero, smul_eq_mul, cker]
    exact congrArg _ (intervalIntegral.integral_congr fun θ _ => by ring)
  have hdC_le : ∀ (m : Coord), ∀ u ∈ K2, ‖dC F u m‖ ≤ M / r := by
    intro m u hu
    have hsub : ∀ w ∈ Metric.closedBall (0 : ℂ) r,
        u + w • (Pi.single m (1 : ℂ) : CVec) ∈ W := fun w hw =>
      hKW (by simpa [K, show 3 * r + r = 4 * r by ring] using
        hshift m hu (by simpa using Metric.mem_closedBall.mp hw))
    rw [dC_eq_cderiv (k := m) hW hF hr hsub]
    refine Complex.norm_cderiv_le hr fun w hw => hF_le _ ?_
    have hwn : ‖w‖ ≤ r := le_of_eq (by simpa using Metric.mem_sphere.mp hw)
    simpa [K, show 3 * r + r = 4 * r by ring] using hshift m hu hwn
  have hfderiv_le : ∀ u ∈ K2, ‖fderiv ℂ F u‖ ≤ 4 * (M / r) := by
    intro u hu
    rw [fderiv_eq_sum_dC ((hF u (hK2W hu)).differentiableAt (hW.mem_nhds (hK2W hu)))]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ m : Coord,
        ‖(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Coord => ℂ) m).smulRight
          (dC F u m)‖ ≤ M / r := fun m => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, norm_mul]
      calc ‖v m‖ * ‖dC F u m‖ ≤ ‖v‖ * (M / r) :=
            mul_le_mul (norm_le_pi_norm v m) (hdC_le m u hu) (norm_nonneg _) (norm_nonneg _)
        _ = M / r * ‖v‖ := mul_comm _ _
    calc ∑ m : Coord, ‖(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Coord => ℂ) m).smulRight
            (dC F u m)‖
        ≤ ∑ _m : Coord, (M / r) := Finset.sum_le_sum fun m _ => hterm m
      _ = 4 * (M / r) := by simp
  have hdC_cont : ∀ m : Coord, ContinuousOn (fun u => dC F u m) K2 := by
    intro m u hu
    refine ContinuousWithinAt.congr ?_ (fun v hv => hdC_int m v hv) (hdC_int m u hu)
    refine continuousWithinAt_const.mul ?_
    have hsub_in : ∀ v ∈ K2, ∀ θ : ℝ,
        v + circleMap 0 r θ • (Pi.single m (1 : ℂ) : CVec) ∈ K := fun v hv θ => by
      have hwn : ‖circleMap 0 r θ‖ ≤ r :=
        le_of_eq (by simp [norm_circleMap_zero, abs_of_pos hr])
      simpa [K, show 3 * r + r = 4 * r by ring] using hshift m hv hwn
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun _ => r⁻¹ * M) ?_ ?_ intervalIntegrable_const ?_
    · exact eventually_nhdsWithin_of_forall fun v hv => (Continuous.aestronglyMeasurable
        (hcker_cont.mul (hFcontK.comp_continuous
          (continuous_const.add ((continuous_circleMap 0 r).smul continuous_const))
          (hsub_in v hv))))
    · exact eventually_nhdsWithin_of_forall fun v hv => Filter.Eventually.of_forall fun θ _ => by
        rw [norm_mul, hcker_norm]
        exact mul_le_mul_of_nonneg_left (hF_le _ (hsub_in v hv θ)) (by positivity)
    · refine Filter.Eventually.of_forall fun θ _ => continuousWithinAt_const.mul ?_
      have hFc : ContinuousAt F (u + circleMap 0 r θ • (Pi.single m (1 : ℂ) : CVec)) :=
        hF.continuousOn.continuousAt (hW.mem_nhds (hKW (hsub_in u hu θ)))
      have htr : ContinuousWithinAt
          (fun x : CVec => x + circleMap 0 r θ • (Pi.single m (1 : ℂ) : CVec)) K2 u :=
        continuousWithinAt_id.add continuousWithinAt_const
      exact ContinuousAt.comp_continuousWithinAt hFc htr
  -- Differentiate under the integral sign at z₀ on ball z₀ r!
  let G : CVec → ℝ → ℂ := fun z θ =>
    cker θ * F (z + circleMap 0 r θ • (Pi.single k (1 : ℂ) : CVec))
  let G' : CVec → ℝ → (CVec →L[ℂ] ℂ) := fun z θ =>
    cker θ • fderiv ℂ F (z + circleMap 0 r θ • (Pi.single k (1 : ℂ) : CVec))
  have hshift_K2 : ∀ z ∈ Metric.ball z₀ r, ∀ θ : ℝ,
      z + circleMap 0 r θ • (Pi.single k (1 : ℂ) : CVec) ∈ K2 := fun z hz θ => by
    have hz1 : z ∈ Metric.closedBall z₀ r := Metric.ball_subset_closedBall hz
    have hwn : ‖circleMap 0 r θ‖ ≤ r :=
      le_of_eq (by simp [norm_circleMap_zero, abs_of_pos hr])
    have h2 : z + circleMap 0 r θ • (Pi.single k (1 : ℂ) : CVec) ∈ Metric.closedBall z₀ (r + r) :=
      hshift k hz1 hwn
    exact Metric.closedBall_subset_closedBall (by linarith) h2
  have hG_cont : ∀ z ∈ Metric.ball z₀ r, Continuous (G z) := fun z hz =>
    hcker_cont.mul ((hF.continuousOn.mono hK2W).comp_continuous
      (continuous_const.add ((continuous_circleMap 0 r).smul continuous_const)) (hshift_K2 z hz))
  have hG'_cont : Continuous (G' z₀) := by
    have hz0b : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr
    have hfeq : G' z₀ = fun θ => cker θ • ∑ m : Coord,
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Coord => ℂ) m).smulRight
          (dC F (z₀ + circleMap 0 r θ • (Pi.single k (1 : ℂ) : CVec)) m) := by
      ext θ v
      have huW : z₀ + circleMap 0 r θ • (Pi.single k (1 : ℂ) : CVec) ∈ W :=
        hK2W (hshift_K2 z₀ hz0b θ)
      simp only [G', fderiv_eq_sum_dC ((hF _ huW).differentiableAt (hW.mem_nhds huW))]
    rw [hfeq]
    refine hcker_cont.smul (continuous_finsetSum _ fun m _ => ?_)
    let sm : ℂ →L[ℂ] (CVec →L[ℂ] ℂ) :=
      ContinuousLinearMap.smulRightL ℂ CVec ℂ
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Coord => ℂ) m)
    exact sm.continuous.comp ((hdC_cont m).comp_continuous
      (continuous_const.add ((continuous_circleMap 0 r).smul continuous_const)) (hshift_K2 z₀ hz0b))
  have hint_diff : HasFDerivAt (fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi), G z θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), G' z₀ θ) z₀ :=
    intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := fun _ => r⁻¹ * (4 * (M / r)))
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
      (by filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with z hz
          exact (hG_cont z hz).aestronglyMeasurable)
      ((hG_cont z₀ (Metric.mem_ball_self hr)).intervalIntegrable _ _)
      hG'_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ _ z hz => by
        simp only [G', norm_smul, hcker_norm]
        exact mul_le_mul_of_nonneg_left (hfderiv_le _ (hshift_K2 z hz θ)) (by positivity))
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ z hz => by
        have huW : z + circleMap 0 r θ • (Pi.single k (1 : ℂ) : CVec) ∈ W :=
          hK2W (hshift_K2 z hz θ)
        have htr : HasFDerivAt (fun x : CVec => x + circleMap 0 r θ • (Pi.single k (1 : ℂ) : CVec))
            (ContinuousLinearMap.id ℂ CVec) z := (hasFDerivAt_id z).add_const _
        have hcomp := (((hF _ huW).differentiableAt (hW.mem_nhds huW)).hasFDerivAt.comp z htr)
        simpa [G, G', ContinuousLinearMap.comp_id] using hcomp.const_mul (cker θ))
  have hev : (fun z => dC F z k) =ᶠ[nhds z₀]
      (fun z => (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), G z θ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with z hz
    exact hdC_int k z (Metric.closedBall_subset_closedBall (by linarith)
      (Metric.ball_subset_closedBall hz))
  exact ((hint_diff.const_mul _).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt

private lemma contDiffOn_nat_of_holo {W : Set CVec} (hW : IsOpen W) :
    ∀ (n : ℕ) {F : CVec → ℂ}, DifferentiableOn ℂ F W → ContDiffOn ℂ n F W
  | 0, _, hF => contDiffOn_zero.mpr hF.continuousOn
  | n + 1, F, hF => by
    change ContDiffOn ℂ ((n : WithTop ℕ∞) + 1) F W
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hW).mpr ⟨hF, fun h => by
      simp at h, ?_⟩
    have hsum : ContDiffOn ℂ n
        (fun z : CVec => ∑ m : Coord,
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Coord => ℂ) m).smulRight
            (dC F z m)) W := by
      refine ContDiffOn.sum fun m _ => ?_
      let sm : ℂ →L[ℂ] (CVec →L[ℂ] ℂ) :=
        ContinuousLinearMap.smulRightL ℂ CVec ℂ
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Coord => ℂ) m)
      exact sm.contDiff.comp_contDiffOn (contDiffOn_nat_of_holo hW n (diffOn_dC hW hF m))
    exact hsum.congr fun z hz =>
      fderiv_eq_sum_dC ((hF z hz).differentiableAt (hW.mem_nhds hz))

private lemma diffOn_det {W : Set CVec} {M : CVec → Matrix Coord Coord ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun z => M z i j) W) :
    DifferentiableOn ℂ (fun z => (M z).det) W := by
  simp only [Matrix.det_apply']
  refine DifferentiableOn.fun_sum fun σ _ => ?_
  refine DifferentiableOn.const_mul ?_ _
  simp only [Fin.prod_univ_four]
  exact (((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3)

private lemma diffOn_inv_entry {W : Set CVec} {M : CVec → Matrix Coord Coord ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun z => M z i j) W)
    (hdet : ∀ z ∈ W, IsUnit (M z).det) (i j : Coord) :
    DifferentiableOn ℂ (fun z => (M z)⁻¹ i j) W := by
  have hadj : DifferentiableOn ℂ (fun z => (M z).adjugate i j) W := by
    simp only [Matrix.adjugate_apply]
    refine diffOn_det fun a b => ?_
    simp only [Matrix.updateRow_apply]
    by_cases haj : a = j
    · simp only [if_pos haj]; exact differentiableOn_const _
    · simp only [if_neg haj]; exact hM a b
  have hinv : DifferentiableOn ℂ (fun z => ((M z).det)⁻¹) W :=
    (diffOn_det hM).inv fun z hz => (hdet z hz).ne_zero
  have heq : ∀ z ∈ W, (M z)⁻¹ i j = ((M z).det)⁻¹ * (M z).adjugate i j := by
    intro z _
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (hinv.mul hadj).congr heq

private lemma diffOn_gammaC {W : Set CVec} {gC : CVec → Matrix Coord Coord ℂ}
    (hg : IsHolomorphicMetric W gC) (m i j : Coord) :
    DifferentiableOn ℂ (fun z => gammaC gC z m i j) W := by
  obtain ⟨hW, _, hdet, hdiff⟩ := hg
  unfold gammaC
  refine DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun n _ => ?_) _
  refine (diffOn_inv_entry hdiff hdet m n).mul ?_
  exact ((diffOn_dC hW (hdiff n j) i).add (diffOn_dC hW (hdiff n i) j)).sub
    (diffOn_dC hW (hdiff i j) n)

private lemma diffOn_scalC {W : Set CVec} {gC : CVec → Matrix Coord Coord ℂ}
    (hg : IsHolomorphicMetric W gC) :
    DifferentiableOn ℂ (scalC gC) W := by
  have hγ := diffOn_gammaC hg
  obtain ⟨hW, _, hdet, hdiff⟩ := hg
  unfold scalC riemC
  refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun k _ => ?_
  refine (diffOn_inv_entry hdiff hdet i k).mul (DifferentiableOn.fun_sum fun l _ => ?_)
  exact ((diffOn_dC hW (hγ l i k) l).sub (diffOn_dC hW (hγ l i l) k)).add
    (DifferentiableOn.fun_sum fun m _ =>
      ((hγ l l m).mul (hγ m i k)).sub ((hγ l k m).mul (hγ m i l)))

/-! ### Section 2: Pullback invariance of scalar curvature on smooth real slices -/

private lemma dR_ofReal {F : RVec → ℝ} {x : RVec} (hF : DifferentiableAt ℝ F x) (a : Coord) :
    dR (fun y => (F y : ℂ)) x a = (dRreal F x a : ℂ) := by
  unfold dR dRreal
  have h1 : HasFDerivAt (fun y => (F y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ F x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hF.hasFDerivAt
  rw [h1.fderiv]
  rfl

private lemma dR_comp_holo {F : CVec → ℂ} {φ : RVec → CVec} {x : RVec}
    (hF : DifferentiableAt ℂ F (φ x)) (hφ : DifferentiableAt ℝ φ x) (a : Coord) :
    dR (fun y => F (φ y)) x a =
      ∑ k : Coord, dC F (φ x) k * complexifyDeriv (fderiv ℝ φ x) k a := by
  unfold dR dC complexifyDeriv
  have hF' : HasFDerivAt F ((fderiv ℂ F (φ x)).restrictScalars ℝ) (φ x) :=
    hF.hasFDerivAt.restrictScalars ℝ
  have hcomp : HasFDerivAt (fun y => F (φ y))
      (((fderiv ℂ F (φ x)).restrictScalars ℝ).comp (fderiv ℝ φ x)) x :=
    hF'.comp x hφ.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  have hexp : fderiv ℝ φ x (Pi.single a 1) =
      ∑ k : Coord, (fderiv ℝ φ x (Pi.single a 1) k) • (Pi.single k (1 : ℂ) : CVec) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [hexp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, Matrix.of_apply, mul_comm]

private lemma dR_sum {ι : Type*} (s : Finset ι) {F : ι → RVec → ℂ} {x : RVec}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) (a : Coord) :
    dR (fun y => ∑ i ∈ s, F i y) x a = ∑ i ∈ s, dR (F i) x a := by
  unfold dR
  have h : HasFDerivAt (fun y => ∑ i ∈ s, F i y) (∑ i ∈ s, fderiv ℝ (F i) x) x :=
    HasFDerivAt.fun_sum fun i hi => (hF i hi).hasFDerivAt
  rw [h.fderiv, sum_apply]

private lemma dR_mul {F G : RVec → ℂ} {x : RVec}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (a : Coord) :
    dR (fun y => F y * G y) x a = dR F x a * G x + F x * dR G x a := by
  unfold dR
  have h : HasFDerivAt (fun y => F y * G y) (F x • fderiv ℝ G x + G x • fderiv ℝ F x) x :=
    hF.hasFDerivAt.mul hG.hasFDerivAt
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma dR_mul3 {F G H : RVec → ℂ} {x : RVec}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (hH : DifferentiableAt ℝ H x)
    (a : Coord) :
    dR (fun y => F y * G y * H y) x a =
      dR F x a * G x * H x + F x * dR G x a * H x + F x * G x * dR H x a := by
  rw [dR_mul (F := fun y => F y * G y) (hF.mul hG) hH, dR_mul hF hG]
  ring

private lemma dR_sub {F G : RVec → ℂ} {x : RVec}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (a : Coord) :
    dR (fun y => F y - G y) x a = dR F x a - dR G x a := by
  unfold dR
  have h : HasFDerivAt (fun y => F y - G y) (fderiv ℝ F x - fderiv ℝ G x) x :=
    hF.hasFDerivAt.sub hG.hasFDerivAt
  rw [h.fderiv]; simp

private lemma dR_add {F G : RVec → ℂ} {x : RVec}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (a : Coord) :
    dR (fun y => F y + G y) x a = dR F x a + dR G x a := by
  unfold dR
  have h : HasFDerivAt (fun y => F y + G y) (fderiv ℝ F x + fderiv ℝ G x) x :=
    hF.hasFDerivAt.add hG.hasFDerivAt
  rw [h.fderiv]; simp

private lemma dR_comm {F : RVec → ℂ} {x : RVec} (hF : ContDiffAt ℝ (⊤ : ℕ∞) F x) (a b : Coord) :
    dR (fun y => dR F y b) x a = dR (fun y => dR F y a) x b := by
  unfold dR
  have h2 : ContDiffAt ℝ 2 F x := hF.of_le (WithTop.coe_le_coe.mpr le_top)
  have hsym := h2.isSymmSndFDerivAt (by simp)
  have hev : ∀ c : Coord,
      fderiv ℝ (fun y => fderiv ℝ F y (Pi.single c 1)) x =
        (ContinuousLinearMap.apply ℝ ℂ (Pi.single c 1)).comp (fderiv ℝ (fderiv ℝ F) x) := by
    intro c
    have hdf : DifferentiableAt ℝ (fderiv ℝ F) x :=
      (h2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℂ (Pi.single c 1)).hasFDerivAt.comp x
      hdf.hasFDerivAt).fderiv
  rw [hev b, hev a, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.apply_apply]
  exact hsym.eq (Pi.single a 1) (Pi.single b 1)

private lemma contDiffOn_comp_holo {W : Set CVec} {U : Set RVec} {F : CVec → ℂ} {φ : RVec → CVec}
    (hW : IsOpen W) (hF : DifferentiableOn ℂ F W) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U)
    (hmap : Set.MapsTo φ U W) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => F (φ x)) U := by
  have hc : ContDiffOn ℂ (⊤ : ℕ∞) F W :=
    contDiffOn_infty.mpr fun n => contDiffOn_nat_of_holo hW n hF
  exact (hc.restrict_scalars ℝ).comp hφ hmap

private noncomputable def sliceMetric (gC : CVec → Matrix Coord Coord ℂ) (φ : RVec → CVec)
    (x : RVec) : Matrix Coord Coord ℝ :=
  Matrix.of fun a b =>
    (complexBilin (gC (φ x)) (fderiv ℝ φ x (Pi.single a 1)) (fderiv ℝ φ x (Pi.single b 1))).re

private lemma sum3_rearrange (A B : Coord → Coord → ℂ) (C : Coord → ℂ) :
    (1 / 2 : ℂ) * (∑ d, ∑ n, A d n * ∑ p, B p n * C p) =
      ∑ p, (∑ d, ∑ n, A d n * B p n) * ((1 / 2 : ℂ) * C p) := by
  calc (1 / 2 : ℂ) * (∑ d, ∑ n, A d n * ∑ p, B p n * C p)
      = ∑ d, ∑ p, ∑ n, A d n * B p n * ((1 / 2 : ℂ) * C p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n _ => by ring
    _ = ∑ p, ∑ d, ∑ n, A d n * B p n * ((1 / 2 : ℂ) * C p) := Finset.sum_comm
    _ = ∑ p, (∑ d, ∑ n, A d n * B p n) * ((1 / 2 : ℂ) * C p) :=
        Finset.sum_congr rfl fun p _ => by simp only [Finset.sum_mul]

private lemma sum4_rearrange (A : Coord → Coord → ℂ) (B : Coord → Coord → Coord → ℂ)
    (u v w : Coord → ℂ) :
    (∑ j, ∑ m, A j m * v j * (∑ i, ∑ r, B m i r * u i * w r)) =
      ∑ i, ∑ j, ∑ r, (∑ m, A j m * B m i r) * u i * v j * w r := by
  have hj : ∀ j : Coord,
      (∑ m, A j m * v j * (∑ i, ∑ r, B m i r * u i * w r)) =
        ∑ i, ∑ r, (∑ m, A j m * B m i r) * u i * v j * w r := fun j => by
    calc (∑ m, A j m * v j * (∑ i, ∑ r, B m i r * u i * w r))
        = ∑ m, ∑ i, ∑ r, A j m * B m i r * u i * v j * w r :=
          Finset.sum_congr rfl fun m _ => by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ i, ∑ m, ∑ r, A j m * B m i r * u i * v j * w r := Finset.sum_comm
      _ = ∑ i, ∑ r, ∑ m, A j m * B m i r * u i * v j * w r :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ r, (∑ m, A j m * B m i r) * u i * v j * w r :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by
            simp only [Finset.sum_mul]
  simp_rw [hj]
  exact Finset.sum_comm

private lemma riem_expand_rhs (D : Coord → Coord → Coord → ℂ)
    (A : Coord → Coord → ℂ) (B : Coord → Coord → Coord → ℂ)
    (u v w : Coord → ℂ) :
    (∑ i, ∑ j, ∑ r, (D i j r - D i r j + ∑ m, (A j m * B m i r - A r m * B m i j)) *
        u i * v j * w r) =
      (∑ i, ∑ r, ∑ j, D i j r * v j * u i * w r) -
      (∑ i, ∑ r, ∑ j, D i j r * w j * u i * v r) +
      (∑ i, ∑ j, ∑ r, (∑ m, A j m * B m i r) * u i * v j * w r) -
      (∑ i, ∑ j, ∑ r, (∑ m, A j m * B m i r) * u i * w j * v r) := by
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
  have ht1 : (∑ i, ∑ j, ∑ r, D i j r * u i * v j * w r) =
      (∑ i, ∑ r, ∑ j, D i j r * v j * u i * w r) :=
    Finset.sum_congr rfl fun i _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
  have ht2 : (∑ i, ∑ j, ∑ r, D i r j * u i * v j * w r) =
      (∑ i, ∑ r, ∑ j, D i j r * w j * u i * v r) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun j _ => by ring
  have ht4 : (∑ i, ∑ j, ∑ r, ∑ m, A r m * B m i j * u i * v j * w r) =
      (∑ i, ∑ j, ∑ r, ∑ m, A j m * B m i r * u i * w j * v r) :=
    Finset.sum_congr rfl fun i _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun m _ => by ring
  rw [ht1, ht2, ht4]; ring

private lemma ric_contract_rhs (A B : Matrix Coord Coord ℂ)
    (R : Coord → Coord → Coord → Coord → ℂ) (u w : Coord → ℂ)
    (hinv : ∀ k j : Coord, ∑ b, A b k * B j b = if j = k then 1 else 0) :
    (∑ b, ∑ k, A b k * ∑ i, ∑ j, ∑ r, R k i j r * u i * B j b * w r) =
      ∑ i, ∑ r, (∑ k, R k i k r) * u i * w r := by
  have hk : ∀ k : Coord,
      (∑ b, A b k * ∑ i, ∑ j, ∑ r, R k i j r * u i * B j b * w r) =
        ∑ i, ∑ r, R k i k r * u i * w r := fun k => by
    have h1 : ∀ b : Coord,
        A b k * (∑ i, ∑ j, ∑ r, R k i j r * u i * B j b * w r) =
          ∑ i, ∑ r, ∑ j, (A b k * B j b) * (R k i j r * u i * w r) := fun b => by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hinv]
    simp
  rw [Finset.sum_comm]
  simp_rw [hk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => by simp only [Finset.sum_mul]

private lemma contDiff_deriv_top {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv F) :=
  (contDiff_infty_iff_deriv.mp hF).2

private lemma slice_scalC_eq_scalR {W : Set CVec} {gC : CVec → Matrix Coord Coord ℂ}
    {U : Set RVec} {φ : RVec → CVec}
    (hg : IsHolomorphicMetric W gC) (hφ : IsSmoothRealSlice W gC U φ) :
    ∀ x ∈ U, scalC gC (φ x) = (scalR (sliceMetric gC φ) x : ℂ) := by
  obtain ⟨hW, hsym, hdet, hdiff⟩ := hg
  obtain ⟨hU, hφsm, hmap, _, hJdet, hreal⟩ := hφ
  let J : RVec → Matrix Coord Coord ℂ := fun y => complexifyDeriv (fderiv ℝ φ y)
  let h : RVec → Matrix Coord Coord ℝ := sliceMetric gC φ
  let hC : RVec → Matrix Coord Coord ℂ := fun y => (h y).map Complex.ofReal
  let H : RVec → Coord → Coord → Coord → ℂ := fun y i a b => dR (fun z => J z i b) y a
  -- Smoothness of J and H on U
  have hJ_sm : ∀ i a : Coord, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => J y i a) U := by
    intro i a
    have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ φ) U :=
      hφsm.fderiv_of_isOpen hU (by simp)
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun L : RVec →L[ℝ] CVec => L (Pi.single a 1) i) := by
      let ev : (RVec →L[ℝ] CVec) →L[ℝ] ℂ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord => ℂ) i).comp
          (ContinuousLinearMap.apply ℝ CVec (Pi.single a 1))
      exact ev.contDiff
    exact h1.comp_contDiffOn hdf
  have hH_sm : ∀ i a b : Coord, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => H y i a b) U := by
    intro i a b
    have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fun z => J z i b)) U :=
      (hJ_sm i b).fderiv_of_isOpen hU (by simp)
    exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single a 1)).contDiff.comp_contDiffOn hdf
  have hH_sym : ∀ y ∈ U, ∀ i a b : Coord, H y i a b = H y i b a := by
    intro y hy i a b
    have hφi : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => φ z i) y := by
      let pr : CVec →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord => ℂ) i
      exact pr.contDiff.contDiffAt.comp y (hφsm.contDiffAt (hU.mem_nhds hy))
    have heq : ∀ c : Coord, (fun z => J z i c) =ᶠ[nhds y] (fun z => dR (fun w => φ w i) z c) := by
      intro c
      filter_upwards [hU.mem_nhds hy] with z hz
      unfold J complexifyDeriv dR
      rw [Matrix.of_apply]
      have hzφ : DifferentiableAt ℝ φ z := (hφsm.contDiffAt (hU.mem_nhds hz)).differentiableAt
        (by simp)
      let pr : CVec →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord => ℂ) i
      have hproj : HasFDerivAt (fun w => φ w i) (pr.comp (fderiv ℝ φ z)) z :=
        pr.hasFDerivAt.comp z hzφ.hasFDerivAt
      rw [hproj.fderiv]; rfl
    have h1 : H y i a b = dR (fun z => dR (fun w => φ w i) z b) y a := by
      show fderiv ℝ (fun z => J z i b) y (Pi.single a 1) =
        fderiv ℝ (fun z => dR (fun w => φ w i) z b) y (Pi.single a 1)
      rw [(heq b).fderiv_eq]
    have h2 : H y i b a = dR (fun z => dR (fun w => φ w i) z a) y b := by
      show fderiv ℝ (fun z => J z i a) y (Pi.single b 1) =
        fderiv ℝ (fun z => dR (fun w => φ w i) z a) y (Pi.single b 1)
      rw [(heq a).fderiv_eq]
    rw [h1, h2]
    exact dR_comm hφi a b
  have hH_dcomm : ∀ y ∈ U, ∀ i a b c : Coord,
      dR (fun z => H z i a c) y b = dR (fun z => H z i a b) y c := by
    intro y hy i a b c
    have h1 : (fun z => H z i a c) =ᶠ[nhds y] (fun z => H z i c a) := by
      filter_upwards [hU.mem_nhds hy] with z hz using hH_sym z hz i a c
    have h2 : (fun z => H z i a b) =ᶠ[nhds y] (fun z => H z i b a) := by
      filter_upwards [hU.mem_nhds hy] with z hz using hH_sym z hz i a b
    have e1 : dR (fun z => H z i a c) y b = dR (fun z => H z i c a) y b := by
      unfold dR; rw [h1.fderiv_eq]
    have e2 : dR (fun z => H z i a b) y c = dR (fun z => H z i b a) y c := by
      unfold dR; rw [h2.fderiv_eq]
    rw [e1, e2]
    exact dR_comm ((hJ_sm i a).contDiffAt (hU.mem_nhds hy)) b c
  -- Fundamental pullback matrix equation on U: hC y = (J y)ᵀ * gC (φ y) * J y
  have hhC_entry : ∀ y ∈ U, ∀ a b : Coord,
      hC y a b = ∑ i : Coord, ∑ j : Coord, gC (φ y) i j * J y i a * J y j b := by
    intro y hy a b
    have him := hreal y hy (Pi.single a 1) (Pi.single b 1)
    have hre : (hC y a b) =
        ((complexBilin (gC (φ y)) (fderiv ℝ φ y (Pi.single a 1))
          (fderiv ℝ φ y (Pi.single b 1))).re : ℂ) := rfl
    rw [hre]
    have hc : ∀ w : ℂ, w.im = 0 → (w.re : ℂ) = w := fun w hw => by
      apply Complex.ext <;> simp [hw]
    rw [hc _ him]; rfl
  have hhC_mat : ∀ y ∈ U, hC y = (J y)ᵀ * gC (φ y) * J y := by
    intro y hy; ext a b
    rw [hhC_entry y hy a b]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hhC_det : ∀ y ∈ U, IsUnit (hC y).det := by
    intro y hy
    rw [hhC_mat y hy, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact ((hJdet y hy).mul (hdet (φ y) (hmap hy))).mul (hJdet y hy)
  have hh_det : ∀ y ∈ U, IsUnit (h y).det := by
    intro y hy
    have h0 : ((h y).det : ℂ) ≠ 0 := by
      have hd : ((h y).det : ℂ) = (hC y).det :=
        RingHom.map_det Complex.ofRealHom (h y)
      rw [hd]; exact (hhC_det y hy).ne_zero
    exact isUnit_iff_ne_zero.mpr (fun hr => h0 (by simp [hr]))
  have hhC_inv : ∀ y ∈ U, ((h y)⁻¹).map Complex.ofReal = (hC y)⁻¹ := by
    intro y hy
    have hmul : hC y * ((h y)⁻¹).map Complex.ofReal = 1 := by
      have h1 : h y * (h y)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (hh_det y hy)
      have h2 := congrArg ((Complex.ofRealHom : ℝ →+* ℂ).mapMatrix) h1
      rw [map_mul, map_one] at h2
      exact h2
    exact (Matrix.inv_eq_right_inv hmul).symm
  -- Smoothness of h and gammaR h on U
  have hh_sm : ∀ a b : Coord, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => h y a b) U := by
    intro a b
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => hC y a b) U := by
      have hsum : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => ∑ i : Coord, ∑ j : Coord, gC (φ y) i j * J y i a * J y j b) U :=
        ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
          ((contDiffOn_comp_holo hW (hdiff i j) hφsm hmap).mul (hJ_sm i a)).mul (hJ_sm j b)
      exact hsum.congr (fun y hy => hhC_entry y hy a b)
    exact (Complex.reCLM.contDiff.comp_contDiffOn hc).congr fun y _ => by
      simp [hC]
  have hdetR_sm : ∀ {M : RVec → Matrix Coord Coord ℝ},
      (∀ p q : Coord, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => M y p q) U) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (M y).det) U := by
    intro M hM
    simp only [Matrix.det_apply', Fin.prod_univ_four]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))
  have hh_inv_sm : ∀ a b : Coord, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (h y)⁻¹ a b) U := by
    intro a b
    have hdet_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (h y).det) U := hdetR_sm hh_sm
    have hadj_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (h y).adjugate a b) U := by
      simp only [Matrix.adjugate_apply]
      refine hdetR_sm fun p q => ?_
      simp only [Matrix.updateRow_apply]
      by_cases hpb : p = b
      · simp only [if_pos hpb]; exact contDiffOn_const
      · simp only [if_neg hpb]; exact hh_sm p q
    have hinv_det : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ((h y).det)⁻¹) U :=
      hdet_sm.inv fun y hy => (hh_det y hy).ne_zero
    refine (hinv_det.mul hadj_sm).congr fun y _ => ?_
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  have hdRreal_sm : ∀ {F : RVec → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) F U → ∀ a : Coord,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => dRreal F y a) U := fun hF a =>
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single a 1)).contDiff.comp_contDiffOn
      (hF.fderiv_of_isOpen hU (by simp))
  have hγR_sm : ∀ d a b : Coord, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => gammaR h y d a b) U := by
    intro d a b; unfold gammaR
    refine contDiffOn_const.mul (ContDiffOn.sum fun n _ => (hh_inv_sm d n).mul ?_)
    exact ((hdRreal_sm (hh_sm n b) a).add (hdRreal_sm (hh_sm n a) b)).sub
      (hdRreal_sm (hh_sm a b) n)
  -- Derivative of hC on U
  have hd_hC : ∀ y ∈ U, ∀ a b c : Coord,
      (dRreal (fun z => h z a b) y c : ℂ) =
        (∑ i, ∑ j, ∑ k, dC (fun w => gC w i j) (φ y) k * J y k c * J y i a * J y j b) +
        (∑ i, ∑ j, gC (φ y) i j * H y i c a * J y j b) +
        (∑ i, ∑ j, gC (φ y) i j * J y i a * H y j c b) := by
    intro y hy a b c
    have hda : DifferentiableAt ℝ (fun z => h z a b) y :=
      ((hh_sm a b).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    rw [← dR_ofReal hda c]
    have hev : (fun z => (h z a b : ℂ)) =ᶠ[nhds y]
        (fun z => ∑ i, ∑ j, gC (φ z) i j * J z i a * J z j b) := by
      filter_upwards [hU.mem_nhds hy] with z hz using hhC_entry z hz a b
    have heq : dR (fun z => (h z a b : ℂ)) y c =
        dR (fun z => ∑ i, ∑ j, gC (φ z) i j * J z i a * J z j b) y c := by
      unfold dR; rw [hev.fderiv_eq]
    rw [heq]
    have hφd : DifferentiableAt ℝ φ y :=
      (hφsm.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hJd : ∀ i m, DifferentiableAt ℝ (fun z => J z i m) y := fun i m =>
      ((hJ_sm i m).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hgd : ∀ i j, DifferentiableAt ℂ (fun w => gC w i j) (φ y) := fun i j =>
      (hdiff i j).differentiableAt (hW.mem_nhds (hmap hy))
    have hgcd : ∀ i j, DifferentiableAt ℝ (fun z => gC (φ z) i j) y := fun i j =>
      ((hgd i j).restrictScalars ℝ).comp y hφd
    have h1 := dR_sum (Finset.univ : Finset Coord)
      (F := fun i z => ∑ j, gC (φ z) i j * J z i a * J z j b)
      (fun i _ => DifferentiableAt.fun_sum fun j _ =>
        ((hgcd i j).mul (hJd i a)).mul (hJd j b)) c
    rw [h1]
    have h2 : ∀ i : Coord,
        dR (fun z => ∑ j, gC (φ z) i j * J z i a * J z j b) y c =
          (∑ j, ∑ k, dC (fun w => gC w i j) (φ y) k * J y k c * J y i a * J y j b) +
          (∑ j, gC (φ y) i j * H y i c a * J y j b) +
          (∑ j, gC (φ y) i j * J y i a * H y j c b) := fun i => by
      have hs := dR_sum (Finset.univ : Finset Coord)
        (F := fun j z => gC (φ z) i j * J z i a * J z j b)
        (fun j _ => ((hgcd i j).mul (hJd i a)).mul (hJd j b)) c
      rw [hs]
      simp_rw [dR_mul3 (hgcd i _) (hJd i a) (hJd _ b) c, dR_comp_holo (hgd i _) hφd c]
      simp only [Finset.sum_add_distrib, Finset.sum_mul, H, J]
    simp_rw [h2, Finset.sum_add_distrib]
  -- Christoffel transformation law (*):
  --   ∑ d, J_{kd} ΓR^d_{ab} = ∑ i, j, ΓC^k_{ij} J_{ia} J_{jb} + H_{k,a,b}
  have hgamma_law : ∀ y ∈ U, ∀ k a b : Coord,
      ∑ d : Coord, J y k d * (gammaR h y d a b : ℂ) =
        (∑ i : Coord, ∑ j : Coord, gammaC gC (φ y) k i j * J y i a * J y j b) + H y k a b := by
    intro y hy k a b
    have hsym_y : ∀ i j, gC (φ y) i j = gC (φ y) j i := fun i j =>
      congrFun (congrFun (hsym (φ y) (hmap hy)) j) i
    -- First compute Koszul combination K n = d_a h_{nb} + d_b h_{na} - d_n h_{ab}
    have hkoszul : ∀ n : Coord,
        ((dRreal (fun z => h z n b) y a + dRreal (fun z => h z n a) y b -
          dRreal (fun z => h z a b) y n : ℝ) : ℂ) =
        (∑ p, J y p n * ∑ i, ∑ j,
          (dC (fun w => gC w p j) (φ y) i + dC (fun w => gC w p i) (φ y) j -
            dC (fun w => gC w i j) (φ y) p) * J y i a * J y j b) +
        2 * ∑ p, ∑ q, J y p n * gC (φ y) p q * H y q a b := by
      intro n
      push_cast
      rw [hd_hC y hy n b a, hd_hC y hy n a b, hd_hC y hy a b n]
      -- Match dg terms by index relabelling
      have hdg1 : (∑ i, ∑ j, ∑ r, dC (fun w => gC w i j) (φ y) r * J y r a * J y i n * J y j b) =
          ∑ p, ∑ i, ∑ j, J y p n * (dC (fun w => gC w p j) (φ y) i * J y i a * J y j b) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hdg2 : (∑ i, ∑ j, ∑ r, dC (fun w => gC w i j) (φ y) r * J y r b * J y i n * J y j a) =
          ∑ p, ∑ i, ∑ j, J y p n * (dC (fun w => gC w p i) (φ y) j * J y i a * J y j b) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
      have hdg3 : (∑ i, ∑ j, ∑ r, dC (fun w => gC w i j) (φ y) r * J y r n * J y i a * J y j b) =
          ∑ p, ∑ i, ∑ j, J y p n * (dC (fun w => gC w i j) (φ y) p * J y i a * J y j b) := by
        calc _ = ∑ i, ∑ p, ∑ j, dC (fun w => gC w i j) (φ y) p * J y p n * J y i a * J y j b :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ p, ∑ i, ∑ j, J y p n * (dC (fun w => gC w i j) (φ y) p * J y i a * J y j b) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ => by ring
      have hdg : (∑ i, ∑ j, ∑ r, dC (fun w => gC w i j) (φ y) r * J y r a * J y i n * J y j b) +
          (∑ i, ∑ j, ∑ r, dC (fun w => gC w i j) (φ y) r * J y r b * J y i n * J y j a) -
          (∑ i, ∑ j, ∑ r, dC (fun w => gC w i j) (φ y) r * J y r n * J y i a * J y j b) =
          ∑ p, J y p n * ∑ i, ∑ j,
            (dC (fun w => gC w p j) (φ y) i + dC (fun w => gC w p i) (φ y) j -
              dC (fun w => gC w i j) (φ y) p) * J y i a * J y j b := by
        rw [hdg1, hdg2, hdg3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      -- Cancel H terms using H symmetry and gC symmetry
      have hcA : (∑ i, ∑ j, gC (φ y) i j * H y i a n * J y j b) =
          (∑ i, ∑ j, gC (φ y) i j * H y i n a * J y j b) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [hH_sym y hy i a n]
      have hcB : (∑ i, ∑ j, gC (φ y) i j * H y i b n * J y j a) =
          (∑ i, ∑ j, gC (φ y) i j * J y i a * H y j n b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
          rw [hH_sym y hy i b n, hsym_y i j]; ring
      have hcC : (∑ i, ∑ j, gC (φ y) i j * J y i n * H y j b a) =
          (∑ p, ∑ q, J y p n * gC (φ y) p q * H y q a b) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
          rw [hH_sym y hy q b a]; ring
      have hcD : (∑ i, ∑ j, gC (φ y) i j * J y i n * H y j a b) =
          (∑ p, ∑ q, J y p n * gC (φ y) p q * H y q a b) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hcA, hcB, hcC, hcD, ← hdg]
      ring
    -- Contract with ∑ d, J y k d * (1/2) * hC⁻¹ d n using J * hC⁻¹ * Jᵀ = gC⁻¹!
    have hinv_id : ∀ p : Coord,
        ∑ d : Coord, ∑ n : Coord, J y k d * ((h y)⁻¹ d n : ℂ) * J y p n = (gC (φ y))⁻¹ k p := by
      intro p
      have hM : J y * (hC y)⁻¹ * (J y)ᵀ = (gC (φ y))⁻¹ := by
        have h1 : (J y * (hC y)⁻¹ * (J y)ᵀ) * gC (φ y) = 1 := by
          have hJinv : IsUnit (J y) := (Matrix.isUnit_iff_isUnit_det _).mpr (hJdet y hy)
          have hJTinv : IsUnit (J y)ᵀ :=
            (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Matrix.det_transpose]; exact hJdet y hy)
          have hmul : (hC y)⁻¹ * ((J y)ᵀ * gC (φ y) * J y) = 1 := by
            rw [← hhC_mat y hy]; exact Matrix.nonsing_inv_mul _ (hhC_det y hy)
          -- Multiply on left by J y and on right by (J y)⁻¹:
          calc J y * (hC y)⁻¹ * (J y)ᵀ * gC (φ y)
              = J y * ((hC y)⁻¹ * ((J y)ᵀ * gC (φ y) * J y)) * (J y)⁻¹ := by
                  simp only [Matrix.mul_assoc]
                  rw [Matrix.mul_nonsing_inv _ (hJdet y hy), Matrix.mul_one]
            _ = J y * 1 * (J y)⁻¹ := by rw [hmul]
            _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv _ (hJdet y hy)]
        exact (Matrix.inv_eq_left_inv h1).symm
      rw [← hM]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun d _ => ?_
      have hentry : ((h y)⁻¹ d n : ℂ) = (hC y)⁻¹ d n := by
        rw [← hhC_inv y hy]; rfl
      rw [hentry]
    have hg_inv_cancel : ∀ q : Coord,
        ∑ p : Coord, (gC (φ y))⁻¹ k p * gC (φ y) p q = if k = q then 1 else 0 := fun q => by
      have := congrFun (congrFun (Matrix.nonsing_inv_mul (gC (φ y)) (hdet (φ y) (hmap hy))) k) q
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    -- Assemble LHS
    have hlhs : ∑ d : Coord, J y k d * (gammaR h y d a b : ℂ) =
        (1 / 2 : ℂ) * ∑ d : Coord, ∑ n : Coord, J y k d * ((h y)⁻¹ d n : ℂ) *
          ((dRreal (fun z => h z n b) y a + dRreal (fun z => h z n a) y b -
            dRreal (fun z => h z a b) y n : ℝ) : ℂ) := by
      simp only [gammaR]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
    rw [hlhs]
    simp_rw [hkoszul]
    have hsplit : (1 / 2 : ℂ) * ∑ d : Coord, ∑ n : Coord, J y k d * ((h y)⁻¹ d n : ℂ) *
        ((∑ p, J y p n * ∑ i, ∑ j,
          (dC (fun w => gC w p j) (φ y) i + dC (fun w => gC w p i) (φ y) j -
            dC (fun w => gC w i j) (φ y) p) * J y i a * J y j b) +
          2 * ∑ p, ∑ q, J y p n * gC (φ y) p q * H y q a b) =
        (∑ p, (∑ d, ∑ n, J y k d * ((h y)⁻¹ d n : ℂ) * J y p n) *
          ((1 / 2 : ℂ) * ∑ i, ∑ j,
            (dC (fun w => gC w p j) (φ y) i + dC (fun w => gC w p i) (φ y) j -
              dC (fun w => gC w i j) (φ y) p) * J y i a * J y j b)) +
        ∑ q, (∑ p, (∑ d, ∑ n, J y k d * ((h y)⁻¹ d n : ℂ) * J y p n) * gC (φ y) p q) *
          H y q a b := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · exact sum3_rearrange (fun d n => J y k d * ((h y)⁻¹ d n : ℂ)) (fun p n => J y p n)
          (fun p => ∑ i, ∑ j, (dC (fun w => gC w p j) (φ y) i +
            dC (fun w => gC w p i) (φ y) j - dC (fun w => gC w i j) (φ y) p) *
            J y i a * J y j b)
      · simp only [Finset.mul_sum, Finset.sum_mul]
        -- Rearrange (d, n, p, q) -> (q, p, d, n)
        have h1 : ∀ d : Coord,
            (∑ n : Coord, ∑ p : Coord, ∑ q : Coord,
              (1 / 2 : ℂ) * (J y k d * ((h y)⁻¹ d n : ℂ) *
                (2 * (J y p n * gC (φ y) p q * H y q a b)))) =
            ∑ q : Coord, ∑ p : Coord, ∑ n : Coord,
              J y k d * ((h y)⁻¹ d n : ℂ) * J y p n * gC (φ y) p q * H y q a b := by
          intro d
          calc _ = ∑ p, ∑ n, ∑ q, J y k d * ((h y)⁻¹ d n : ℂ) * J y p n *
                gC (φ y) p q * H y q a b := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n _ =>
                  Finset.sum_congr rfl fun q _ => by ring
            _ = ∑ p, ∑ q, ∑ n, J y k d * ((h y)⁻¹ d n : ℂ) * J y p n *
                gC (φ y) p q * H y q a b :=
                Finset.sum_congr rfl fun p _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        rw [Finset.sum_congr rfl fun a _ => h1 a]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
    rw [hsplit]
    simp_rw [hinv_id, hg_inv_cancel]
    congr 1
    · simp only [gammaC, Finset.mul_sum, Finset.sum_mul]
      calc _ = ∑ p, ∑ i, ∑ j, (1 / 2 : ℂ) * ((gC (φ y))⁻¹ k p *
            (dC (fun w => gC w p j) (φ y) i + dC (fun w => gC w p i) (φ y) j -
              dC (fun w => gC w i j) (φ y) p) * J y i a * J y j b) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i, ∑ p, ∑ j, _ := Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ p, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun p _ => by ring
    · simp
  -- Riemann transformation law (**):
  --   ∑ d, J_{kd} R^d_{abc} = ∑ i, j, r, RC^k_{ijr} J_{ia} J_{jb} J_{rc}
  intro x hx
  have hγC_diff := diffOn_gammaC ⟨hW, hsym, hdet, hdiff⟩
  have hφd : DifferentiableAt ℝ φ x :=
    (hφsm.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hJd : ∀ i m, DifferentiableAt ℝ (fun z => J z i m) x := fun i m =>
    ((hJ_sm i m).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hHd : ∀ i a b, DifferentiableAt ℝ (fun z => H z i a b) x := fun i a b =>
    ((hH_sm i a b).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hγRd : ∀ d a b, DifferentiableAt ℝ (fun z => gammaR h z d a b) x := fun d a b =>
    ((hγR_sm d a b).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hγRcd : ∀ d a b, DifferentiableAt ℝ (fun z => (gammaR h z d a b : ℂ)) x := fun d a b =>
    (Complex.ofRealCLM.hasFDerivAt.comp x (hγRd d a b).hasFDerivAt).differentiableAt
  have hγCd : ∀ k i j, DifferentiableAt ℂ (fun w => gammaC gC w k i j) (φ x) := fun k i j =>
    (hγC_diff k i j).differentiableAt (hW.mem_nhds (hmap hx))
  have hγCcd : ∀ k i j, DifferentiableAt ℝ (fun z => gammaC gC (φ z) k i j) x := fun k i j =>
    ((hγCd k i j).restrictScalars ℝ).comp x hφd
  have hriem_law : ∀ k a b c : Coord,
      ∑ d : Coord, J x k d * (riemR h x d a b c : ℂ) =
        ∑ i : Coord, ∑ j : Coord, ∑ r : Coord,
          riemC gC (φ x) k i j r * J x i a * J x j b * J x r c := by
    intro k a b c
    -- Differentiate hgamma_law k a p in direction q at x
    have hdiff_law : ∀ p q : Coord,
        (∑ d, (H x k q d * (gammaR h x d a p : ℂ) +
          J x k d * (dRreal (fun z => gammaR h z d a p) x q : ℂ))) =
        (∑ i, ∑ r, ∑ j, dC (fun w => gammaC gC w k i r) (φ x) j *
          J x j q * J x i a * J x r p) +
        (∑ i, ∑ r, gammaC gC (φ x) k i r * H x i q a * J x r p) +
        (∑ i, ∑ r, gammaC gC (φ x) k i r * J x i a * H x r q p) +
        dR (fun z => H z k a p) x q := by
      intro p q
      have hev : (fun z => ∑ d, J z k d * (gammaR h z d a p : ℂ)) =ᶠ[nhds x]
          (fun z => (∑ i, ∑ r, gammaC gC (φ z) k i r * J z i a * J z r p) + H z k a p) := by
        filter_upwards [hU.mem_nhds hx] with z hz using hgamma_law z hz k a p
      have heq : dR (fun z => ∑ d, J z k d * (gammaR h z d a p : ℂ)) x q =
          dR (fun z => (∑ i, ∑ r, gammaC gC (φ z) k i r * J z i a * J z r p) + H z k a p) x q := by
        unfold dR; rw [hev.fderiv_eq]
      have hl : dR (fun z => ∑ d, J z k d * (gammaR h z d a p : ℂ)) x q =
          ∑ d, (H x k q d * (gammaR h x d a p : ℂ) +
            J x k d * (dRreal (fun z => gammaR h z d a p) x q : ℂ)) := by
        have hsL := dR_sum (Finset.univ : Finset Coord)
          (F := fun d z => J z k d * (gammaR h z d a p : ℂ))
          (fun d _ => (hJd k d).mul (hγRcd d a p)) q
        rw [hsL]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [dR_mul (hJd k d) (hγRcd d a p) q, dR_ofReal (hγRd d a p) q]
      have hr : dR (fun z => (∑ i, ∑ r, gammaC gC (φ z) k i r * J z i a * J z r p) +
            H z k a p) x q =
          (∑ i, ∑ r, ∑ j, dC (fun w => gammaC gC w k i r) (φ x) j *
            J x j q * J x i a * J x r p) +
          (∑ i, ∑ r, gammaC gC (φ x) k i r * H x i q a * J x r p) +
          (∑ i, ∑ r, gammaC gC (φ x) k i r * J x i a * H x r q p) +
          dR (fun z => H z k a p) x q := by
        have ha1 := dR_add (F := fun z => ∑ i, ∑ r, gammaC gC (φ z) k i r * J z i a * J z r p)
          (G := fun z => H z k a p)
          (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun r _ =>
            ((hγCcd k i r).mul (hJd i a)).mul (hJd r p)) (hHd k a p) q
        rw [ha1]
        congr 1
        have hs1 := dR_sum (Finset.univ : Finset Coord)
          (F := fun i z => ∑ r, gammaC gC (φ z) k i r * J z i a * J z r p)
          (fun i _ => DifferentiableAt.fun_sum fun r _ =>
            ((hγCcd k i r).mul (hJd i a)).mul (hJd r p)) q
        rw [hs1]
        have hinner : ∀ i : Coord,
            dR (fun z => ∑ r, gammaC gC (φ z) k i r * J z i a * J z r p) x q =
              (∑ r, ∑ j, dC (fun w => gammaC gC w k i r) (φ x) j * J x j q * J x i a * J x r p) +
              (∑ r, gammaC gC (φ x) k i r * H x i q a * J x r p) +
              (∑ r, gammaC gC (φ x) k i r * J x i a * H x r q p) := fun i => by
          have hs2 := dR_sum (Finset.univ : Finset Coord)
            (F := fun r z => gammaC gC (φ z) k i r * J z i a * J z r p)
            (fun r _ => ((hγCcd k i r).mul (hJd i a)).mul (hJd r p)) q
          rw [hs2]
          simp_rw [dR_mul3 (hγCcd k i _) (hJd i a) (hJd _ p) q, dR_comp_holo (hγCd k i _) hφd q]
          simp only [Finset.sum_add_distrib, Finset.sum_mul, H, J]
        simp_rw [hinner]
        simp only [Finset.sum_add_distrib]
      rw [← hl, heq, hr]
    -- Subtract (p=b, q=c) from (p=c, q=b) and substitute H from hgamma_law!
    have h1 := hdiff_law c b
    have h2 := hdiff_law b c
    have hdH := hH_dcomm x hx k a b c
    -- Note gammaC is symmetric in its lower two indices:
    have hγC_sym : ∀ l p q, gammaC gC (φ x) l p q = gammaC gC (φ x) l q p := by
      intro l p q; unfold gammaC; congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      have heq_pq : (fun w => gC w p q) =ᶠ[nhds (φ x)] (fun w => gC w q p) := by
        filter_upwards [hW.mem_nhds (hmap hx)] with w hw using
          congrFun (congrFun (hsym w hw) q) p
      have hd_pq : dC (fun w => gC w p q) (φ x) n = dC (fun w => gC w q p) (φ x) n := by
        unfold dC; rw [heq_pq.fderiv_eq]
      rw [hd_pq]; ring
    -- Cancel the cross H term using symmetry H_{r,b,c} = H_{r,c,b}
    have hHbc : (∑ i, ∑ r, gammaC gC (φ x) k i r * J x i a * H x r b c) =
        (∑ i, ∑ r, gammaC gC (φ x) k i r * J x i a * H x r c b) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by
        rw [hH_sym x hx r b c]
    -- Relate ∑ d, H_{k,q,d} ΓR^d_{ap} + ∑ d, J_{kd} (∑ e, ΓR^d_{qe} ΓR^e_{ap}) via hgamma_law!
    have hsubH : ∀ p q : Coord,
        (∑ d, J x k d * ∑ e, (gammaR h x d q e : ℂ) * (gammaR h x e a p : ℂ)) -
          (∑ d, H x k q d * (gammaR h x d a p : ℂ)) =
        (∑ i, ∑ r, gammaC gC (φ x) k i r * H x i a p * J x r q) +
        (∑ i, ∑ j, ∑ r, (∑ m, gammaC gC (φ x) k j m * gammaC gC (φ x) m i r) *
          J x i a * J x j q * J x r p) := by
      intro p q
      have hstep1 : (∑ d, J x k d * ∑ e, (gammaR h x d q e : ℂ) * (gammaR h x e a p : ℂ)) -
            (∑ d, H x k q d * (gammaR h x d a p : ℂ)) =
          ∑ e, ((∑ d, J x k d * (gammaR h x d q e : ℂ)) - H x k q e) *
            (gammaR h x e a p : ℂ) := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => by ring
      rw [hstep1]
      have hrep : ∀ e : Coord, (∑ d, J x k d * (gammaR h x d q e : ℂ)) - H x k q e =
          ∑ j, ∑ m, gammaC gC (φ x) k j m * J x j q * J x m e := fun e => by
        rw [hgamma_law x hx k q e]; ring
      simp_rw [hrep]
      have hstep2 : (∑ e, (∑ j, ∑ m, gammaC gC (φ x) k j m * J x j q * J x m e) *
            (gammaR h x e a p : ℂ)) =
          ∑ j, ∑ m, gammaC gC (φ x) k j m * J x j q *
            (∑ e, J x m e * (gammaR h x e a p : ℂ)) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        calc _ = ∑ j, ∑ e, ∑ m, _ := Finset.sum_comm
          _ = ∑ j, ∑ m, ∑ e, _ := Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ =>
              Finset.sum_congr rfl fun e _ => by ring
      rw [hstep2]
      have hexp_m : (∑ j, ∑ m, gammaC gC (φ x) k j m * J x j q *
            (∑ e, J x m e * (gammaR h x e a p : ℂ))) =
          (∑ j, ∑ m, gammaC gC (φ x) k j m * J x j q * H x m a p) +
          (∑ j, ∑ m, gammaC gC (φ x) k j m * J x j q *
            (∑ i, ∑ r, gammaC gC (φ x) m i r * J x i a * J x r p)) := by
        simp_rw [hgamma_law x hx _ a p, mul_add, Finset.sum_add_distrib]
        rw [add_comm]
      rw [hexp_m]
      congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by
          rw [hγC_sym k r i]; ring
      · exact sum4_rearrange (fun j m => gammaC gC (φ x) k j m)
          (fun m i r => gammaC gC (φ x) m i r) (fun i => J x i a)
          (fun j => J x j q) (fun r => J x r p)
    have hs1 := hsubH c b
    have hs2 := hsubH b c
    have hHsym1 : (∑ i, ∑ r, gammaC gC (φ x) k i r * H x i b a * J x r c) =
        (∑ i, ∑ r, gammaC gC (φ x) k i r * H x i a b * J x r c) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by rw [hH_sym x hx i b a]
    have hHsym2 : (∑ i, ∑ r, gammaC gC (φ x) k i r * H x i c a * J x r b) =
        (∑ i, ∑ r, gammaC gC (φ x) k i r * H x i a c * J x r b) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by rw [hH_sym x hx i c a]
    -- Rewrite LHS
    have hlhs : ∑ d, J x k d * (riemR h x d a b c : ℂ) =
        (∑ d, J x k d * (dRreal (fun z => gammaR h z d a c) x b : ℂ)) -
        (∑ d, J x k d * (dRreal (fun z => gammaR h z d a b) x c : ℂ)) +
        (∑ d, J x k d * ∑ e, (gammaR h x d b e : ℂ) * (gammaR h x e a c : ℂ)) -
        (∑ d, J x k d * ∑ e, (gammaR h x d c e : ℂ) * (gammaR h x e a b : ℂ)) := by
      simp only [riemR]; push_cast
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    -- Rewrite RHS
    have hrhs : (∑ i, ∑ j, ∑ r, riemC gC (φ x) k i j r * J x i a * J x j b * J x r c) =
        (∑ i, ∑ r, ∑ j, dC (fun w => gammaC gC w k i r) (φ x) j * J x j b * J x i a * J x r c) -
        (∑ i, ∑ r, ∑ j, dC (fun w => gammaC gC w k i r) (φ x) j * J x j c * J x i a * J x r b) +
        (∑ i, ∑ j, ∑ r, (∑ m, gammaC gC (φ x) k j m * gammaC gC (φ x) m i r) *
          J x i a * J x j b * J x r c) -
        (∑ i, ∑ j, ∑ r, (∑ m, gammaC gC (φ x) k j m * gammaC gC (φ x) m i r) *
          J x i a * J x j c * J x r b) :=
      riem_expand_rhs (fun i j r => dC (fun w => gammaC gC w k i r) (φ x) j)
        (fun j m => gammaC gC (φ x) k j m) (fun m i r => gammaC gC (φ x) m i r)
        (fun i => J x i a) (fun j => J x j b) (fun r => J x r c)
    rw [hlhs, hrhs]
    simp only [Finset.sum_add_distrib] at h1 h2
    rw [hHsym1] at h1; rw [hHsym2, ← hHbc, ← hdH] at h2
    linear_combination h1 - h2 + hs1 - hs2
  -- Contract hriem_law to get Ricci and scalar curvature!
  have hJ_invL : ∀ b d : Coord, ∑ k, (J x)⁻¹ b k * J x k d = if b = d then 1 else 0 := fun b d => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun (Matrix.nonsing_inv_mul (J x) (hJdet x hx)) b) d
  have hJ_invR : ∀ k j : Coord, ∑ b, (J x)⁻¹ b k * J x j b = if j = k then 1 else 0 := fun k j => by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv (J x) (hJdet x hx)) j) k
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]; exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hric_law : ∀ a c : Coord,
      (∑ d, (riemR h x d a d c : ℂ)) =
        ∑ i, ∑ r, (∑ k, riemC gC (φ x) k i k r) * J x i a * J x r c := by
    intro a c
    have hmul : ∀ b : Coord,
        ∑ k, (J x)⁻¹ b k * (∑ d, J x k d * (riemR h x d a b c : ℂ)) =
        ∑ k, (J x)⁻¹ b k * (∑ i, ∑ j, ∑ r,
          riemC gC (φ x) k i j r * J x i a * J x j b * J x r c) :=
      fun b => congrArg (fun f => ∑ k, (J x)⁻¹ b k * f k) (funext fun k => hriem_law k a b c)
    have hsum := congrArg (fun f => ∑ b : Coord, f b) (funext hmul)
    have hl : (∑ b, ∑ k, (J x)⁻¹ b k * ∑ d, J x k d * (riemR h x d a b c : ℂ)) =
        ∑ d, (riemR h x d a d c : ℂ) := by
      calc _ = ∑ b, ∑ d, (∑ k, (J x)⁻¹ b k * J x k d) * (riemR h x d a b c : ℂ) :=
            Finset.sum_congr rfl fun b _ => by
              simp only [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ d, (riemR h x d a d c : ℂ) := by simp [hJ_invL]
    have hr : (∑ b, ∑ k, (J x)⁻¹ b k * ∑ i, ∑ j, ∑ r,
          riemC gC (φ x) k i j r * J x i a * J x j b * J x r c) =
        ∑ i, ∑ r, (∑ k, riemC gC (φ x) k i k r) * J x i a * J x r c :=
      ric_contract_rhs (J x)⁻¹ (J x) (riemC gC (φ x)) (fun i => J x i a) (fun r => J x r c) hJ_invR
    dsimp only at hsum
    rw [← hl, hsum, hr]
  -- Finally contract with h⁻¹ to get scalR = scalC!
  have hinv_ir : ∀ i r : Coord,
      ∑ a, ∑ c, J x i a * ((h x)⁻¹ a c : ℂ) * J x r c = (gC (φ x))⁻¹ i r := by
    intro i r
    have hM : J x * (hC x)⁻¹ * (J x)ᵀ = (gC (φ x))⁻¹ := by
      refine (Matrix.inv_eq_left_inv ?_).symm
      have hmul : (hC x)⁻¹ * ((J x)ᵀ * gC (φ x) * J x) = 1 := by
        rw [← hhC_mat x hx]; exact Matrix.nonsing_inv_mul _ (hhC_det x hx)
      calc J x * (hC x)⁻¹ * (J x)ᵀ * gC (φ x)
          = J x * ((hC x)⁻¹ * ((J x)ᵀ * gC (φ x) * J x)) * (J x)⁻¹ := by
              simp only [Matrix.mul_assoc]
              rw [Matrix.mul_nonsing_inv _ (hJdet x hx), Matrix.mul_one]
        _ = 1 := by rw [hmul, Matrix.mul_one, Matrix.mul_nonsing_inv _ (hJdet x hx)]
    rw [← hM]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
    have hentry : ((h x)⁻¹ a c : ℂ) = (hC x)⁻¹ a c := by rw [← hhC_inv x hx]; rfl
    rw [hentry]
  symm
  have hcast : (scalR h x : ℂ) =
      ∑ a, ∑ c, ((h x)⁻¹ a c : ℂ) * (∑ d, (riemR h x d a d c : ℂ)) := by
    unfold scalR
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hcast]
  unfold scalC
  have hsub : (∑ a, ∑ c, ((h x)⁻¹ a c : ℂ) * (∑ d, (riemR h x d a d c : ℂ))) =
      ∑ a, ∑ c, ((h x)⁻¹ a c : ℂ) *
        (∑ i, ∑ r, (∑ l, riemC gC (φ x) l i l r) * J x i a * J x r c) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by rw [hric_law a c]
  rw [hsub]
  calc (∑ a, ∑ c, ((h x)⁻¹ a c : ℂ) *
        ∑ i, ∑ r, (∑ l, riemC gC (φ x) l i l r) * J x i a * J x r c)
      = ∑ i, ∑ r, (∑ a, ∑ c, J x i a * ((h x)⁻¹ a c : ℂ) * J x r c) *
          ∑ l, riemC gC (φ x) l i l r := by
        set Ric : Coord → Coord → ℂ := fun i r => ∑ l, riemC gC (φ x) l i l r
        have h1 : ∀ a : Coord,
            (∑ c, ((h x)⁻¹ a c : ℂ) * ∑ i, ∑ r, Ric i r * J x i a * J x r c) =
            ∑ i, ∑ r, ∑ c, (J x i a * ((h x)⁻¹ a c : ℂ) * J x r c) * Ric i r := fun a => by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
        rw [Finset.sum_congr rfl fun a _ => h1 a]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => by simp only [Finset.sum_mul]; rfl
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by rw [hinv_ir i r]

/-! ### Section 3: Exact scalar curvature `scalR = -2 · (sin(2f))''` of Minguzzi's metric -/

private noncomputable def minguzziMat (f : ℝ → ℝ) (x : RVec) : Matrix Coord Coord ℝ :=
  Matrix.of fun a b => minguzziMetric f x (Pi.single a 1) (Pi.single b 1)

private noncomputable def sinTwo (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sin (2 * f t)

private noncomputable def cosTwo (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.cos (2 * f t)

private lemma minguzzi_entries (f : ℝ → ℝ) (x : RVec) :
    minguzziMat f x 0 0 = sinTwo f (x 0) / 2 ∧
    minguzziMat f x 0 1 = cosTwo f (x 0) / 2 ∧
    minguzziMat f x 1 0 = cosTwo f (x 0) / 2 ∧
    minguzziMat f x 1 1 = -(sinTwo f (x 0) / 2) ∧
    minguzziMat f x 2 2 = -1 ∧
    minguzziMat f x 3 3 = -1 ∧
    minguzziMat f x 0 2 = 0 ∧ minguzziMat f x 0 3 = 0 ∧
    minguzziMat f x 1 2 = 0 ∧ minguzziMat f x 1 3 = 0 ∧
    minguzziMat f x 2 0 = 0 ∧ minguzziMat f x 2 1 = 0 ∧ minguzziMat f x 2 3 = 0 ∧
    minguzziMat f x 3 0 = 0 ∧ minguzziMat f x 3 1 = 0 ∧ minguzziMat f x 3 2 = 0 := by
  have hs : Real.sin (2 * f (x 0)) = 2 * Real.sin (f (x 0)) * Real.cos (f (x 0)) :=
    Real.sin_two_mul (f (x 0))
  have hc : Real.cos (2 * f (x 0)) = Real.cos (f (x 0)) ^ 2 - Real.sin (f (x 0)) ^ 2 :=
    Real.cos_two_mul' (f (x 0))
  simp only [minguzziMat, Matrix.of_apply, minguzziMetric, alphaForm, betaForm,
    sinTwo, cosTwo, hs, hc, Pi.single_apply, Fin.isValue]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp <;> ring

private noncomputable def minguzziInv (f : ℝ → ℝ) (t : ℝ) : Matrix Coord Coord ℝ :=
  !![2 * sinTwo f t, 2 * cosTwo f t, 0, 0;
     2 * cosTwo f t, -2 * sinTwo f t, 0, 0;
     0, 0, -1, 0;
     0, 0, 0, -1]

private lemma minguzziMat_inv (f : ℝ → ℝ) (x : RVec) :
    (minguzziMat f x)⁻¹ = minguzziInv f (x 0) := by
  refine Matrix.inv_eq_right_inv ?_
  obtain ⟨e00, e01, e10, e11, e22, e33, e02, e03, e12, e13, e20, e21, e23, e30, e31, e32⟩ :=
    minguzzi_entries f x
  have hsc : sinTwo f (x 0) ^ 2 + cosTwo f (x 0) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (2 * f (x 0))
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  fin_cases a <;> fin_cases b <;>
    simp [minguzziInv, e00, e01, e10, e11, e22, e33, e02, e03, e12, e13,
      e20, e21, e23, e30, e31, e32] <;>
    linarith

private lemma dRreal_comp_x0 {G : ℝ → ℝ} (x : RVec) (hG : DifferentiableAt ℝ G (x 0))
    (a : Coord) :
    dRreal (fun y : RVec => G (y 0)) x a = if a = 0 then deriv G (x 0) else 0 := by
  unfold dRreal
  let pr0 : RVec →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord => ℝ) (0 : Coord)
  have hproj : HasFDerivAt (fun y : RVec => y 0) pr0 x := pr0.hasFDerivAt
  have hcomp : HasFDerivAt (fun y : RVec => G (y 0))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv G (x 0))).comp pr0) x :=
    hG.hasDerivAt.hasFDerivAt.comp x hproj
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_eq_mul]
  have hpr : pr0 (Pi.single a 1) = if a = 0 then (1 : ℝ) else 0 := by
    change (Pi.single a (1 : ℝ) : RVec) 0 = _
    by_cases ha : a = 0
    · subst ha; simp
    · rw [if_neg ha, Pi.single_eq_of_ne (Ne.symm ha)]
  rw [hpr]; split_ifs <;> simp

private lemma dRreal_const (c : ℝ) (x : RVec) (a : Coord) :
    dRreal (fun _ : RVec => c) x a = 0 := by
  unfold dRreal; simp

private noncomputable def minguzziGammaFn (f : ℝ → ℝ) (d a b : Coord) (t : ℝ) : ℝ :=
  match d.1, a.1, b.1 with
  | 0, 0, 0 => cosTwo f t * deriv (cosTwo f) t / 2
  | 1, 0, 0 => (cosTwo f t * deriv (sinTwo f) t - 2 * sinTwo f t * deriv (cosTwo f) t) / 2
  | 0, 0, 1 => -(cosTwo f t * deriv (sinTwo f) t / 2)
  | 0, 1, 0 => -(cosTwo f t * deriv (sinTwo f) t / 2)
  | 1, 0, 1 => sinTwo f t * deriv (sinTwo f) t / 2
  | 1, 1, 0 => sinTwo f t * deriv (sinTwo f) t / 2
  | 0, 1, 1 => sinTwo f t * deriv (sinTwo f) t / 2
  | 1, 1, 1 => cosTwo f t * deriv (sinTwo f) t / 2
  | _, _, _ => 0

private lemma minguzzi_gammaR {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (y : RVec) (d a b : Coord) :
    gammaR (minguzziMat f) y d a b = minguzziGammaFn f d a b (y 0) := by
  let S := sinTwo f
  let C := cosTwo f
  have hS_sm : ContDiff ℝ (⊤ : ℕ∞) S := Real.contDiff_sin.comp (contDiff_const.mul hf)
  have hC_sm : ContDiff ℝ (⊤ : ℕ∞) C := Real.contDiff_cos.comp (contDiff_const.mul hf)
  have hSd : ∀ t, DifferentiableAt ℝ S t := fun t => hS_sm.contDiffAt.differentiableAt (by simp)
  have hCd : ∀ t, DifferentiableAt ℝ C t := fun t => hC_sm.contDiffAt.differentiableAt (by simp)
  have hS' : ∀ t, deriv S t = 2 * deriv f t * C t := fun t => by
    have hfd : DifferentiableAt ℝ f t := hf.contDiffAt.differentiableAt (by simp)
    have h2 : HasDerivAt S (Real.cos (2 * f t) * (2 * deriv f t)) t :=
      (Real.hasDerivAt_sin (2 * f t)).comp t (hfd.hasDerivAt.const_mul 2)
    rw [h2.deriv]; unfold C cosTwo; ring
  have hC' : ∀ t, deriv C t = -2 * deriv f t * S t := fun t => by
    have hfd : DifferentiableAt ℝ f t := hf.contDiffAt.differentiableAt (by simp)
    have h2 : HasDerivAt C (-Real.sin (2 * f t) * (2 * deriv f t)) t :=
      (Real.hasDerivAt_cos (2 * f t)).comp t (hfd.hasDerivAt.const_mul 2)
    rw [h2.deriv]; unfold S sinTwo; ring
  have horth : S (y 0) * deriv S (y 0) + C (y 0) * deriv C (y 0) = 0 := by
    rw [hS', hC']; ring
  let gFn := minguzziGammaFn f
  change gammaR (minguzziMat f) y d a b = gFn d a b (y 0)
  have hd_mat : ∀ p q r : Coord,
      dRreal (fun z => minguzziMat f z p q) y r =
        if r = 0 then
          (if p = 0 ∧ q = 0 then deriv S (y 0) / 2
           else if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) then deriv C (y 0) / 2
           else if p = 1 ∧ q = 1 then -(deriv S (y 0) / 2)
           else 0)
        else 0 := by
    intro p q r
    have hfn : ∀ (G : ℝ → ℝ), (∀ z, minguzziMat f z p q = G (z 0)) →
        DifferentiableAt ℝ G (y 0) →
        dRreal (fun z => minguzziMat f z p q) y r = if r = 0 then deriv G (y 0) else 0 := by
      intro G hG hGd
      have : (fun z => minguzziMat f z p q) = (fun z => G (z 0)) := funext hG
      rw [this]; exact dRreal_comp_x0 y hGd r
    fin_cases p <;> fin_cases q
    · rw [hfn (fun t => S t / 2) (fun z => (minguzzi_entries f z).1) ((hSd _).div_const 2)]
      simp [deriv_div_const]
    · rw [hfn (fun t => C t / 2) (fun z => (minguzzi_entries f z).2.1) ((hCd _).div_const 2)]
      simp [deriv_div_const]
    · rw [hfn (fun _ => 0) (fun z => (minguzzi_entries f z).2.2.2.2.2.2.1)
        (differentiableAt_const _)]; simp
    · rw [hfn (fun _ => 0) (fun z => (minguzzi_entries f z).2.2.2.2.2.2.2.1)
        (differentiableAt_const _)]; simp
    · rw [hfn (fun t => C t / 2) (fun z => (minguzzi_entries f z).2.2.1) ((hCd _).div_const 2)]
      simp [deriv_div_const]
    · rw [hfn (fun t => -(S t / 2)) (fun z => (minguzzi_entries f z).2.2.2.1)
        ((hSd _).div_const 2).neg]
      simp [deriv_div_const]
    · rw [hfn (fun _ => 0) (fun z => (minguzzi_entries f z).2.2.2.2.2.2.2.2.1)
        (differentiableAt_const _)]; simp
    · rw [hfn (fun _ => 0) (fun z => (minguzzi_entries f z).2.2.2.2.2.2.2.2.2.1)
        (differentiableAt_const _)]; simp
    · rw [hfn (fun _ => 0) (fun z => (minguzzi_entries f z).2.2.2.2.2.2.2.2.2.2.1)
        (differentiableAt_const _)]; simp
    · rw [hfn (fun _ => 0) (fun z => (minguzzi_entries f z).2.2.2.2.2.2.2.2.2.2.2.1)
        (differentiableAt_const _)]; simp
    · rw [hfn (fun _ => -1) (fun z => (minguzzi_entries f z).2.2.2.2.1)
        (differentiableAt_const _)]; simp
    · rw [hfn (fun _ => 0) (fun z => (minguzzi_entries f z).2.2.2.2.2.2.2.2.2.2.2.2.1)
        (differentiableAt_const _)]; simp
    · rw [hfn (fun _ => 0) (fun z => (minguzzi_entries f z).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (differentiableAt_const _)]; simp
    · rw [hfn (fun _ => 0) (fun z => (minguzzi_entries f z).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (differentiableAt_const _)]; simp
    · rw [hfn (fun _ => 0) (fun z => (minguzzi_entries f z).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
        (differentiableAt_const _)]; simp
    · rw [hfn (fun _ => -1) (fun z => (minguzzi_entries f z).2.2.2.2.2.1)
        (differentiableAt_const _)]; simp
  have hm00 : minguzziInv f (y 0) 0 0 = 2 * S (y 0) := rfl
  have hm01 : minguzziInv f (y 0) 0 1 = 2 * C (y 0) := rfl
  have hm02 : minguzziInv f (y 0) 0 2 = 0 := rfl
  have hm03 : minguzziInv f (y 0) 0 3 = 0 := rfl
  have hm10 : minguzziInv f (y 0) 1 0 = 2 * C (y 0) := rfl
  have hm11 : minguzziInv f (y 0) 1 1 = -2 * S (y 0) := rfl
  have hm12 : minguzziInv f (y 0) 1 2 = 0 := rfl
  have hm13 : minguzziInv f (y 0) 1 3 = 0 := rfl
  have hm2 : ∀ n : Coord, minguzziInv f (y 0) 2 n = if n = 2 then -1 else 0 := fun n => by
    fin_cases n <;> rfl
  have hm3 : ∀ n : Coord, minguzziInv f (y 0) 3 n = if n = 3 then -1 else 0 := fun n => by
    fin_cases n <;> rfl
  unfold gammaR
  rw [minguzziMat_inv, Fin.sum_univ_four]
  simp only [hd_mat]
  fin_cases d
  · change (1 / 2 : ℝ) * (minguzziInv f (y 0) 0 0 * _ + minguzziInv f (y 0) 0 1 * _ +
        minguzziInv f (y 0) 0 2 * _ + minguzziInv f (y 0) 0 3 * _) = gFn 0 a b (y 0)
    rw [hm00, hm01, hm02, hm03]
    fin_cases a <;> fin_cases b <;> simp only [Fin.isValue, gFn, minguzziGammaFn, S, C] <;>
      norm_num <;> linarith
  · change (1 / 2 : ℝ) * (minguzziInv f (y 0) 1 0 * _ + minguzziInv f (y 0) 1 1 * _ +
        minguzziInv f (y 0) 1 2 * _ + minguzziInv f (y 0) 1 3 * _) = gFn 1 a b (y 0)
    rw [hm10, hm11, hm12, hm13]
    fin_cases a <;> fin_cases b <;> simp only [Fin.isValue, gFn, minguzziGammaFn, S, C] <;>
      norm_num <;> linarith
  · change (1 / 2 : ℝ) * (minguzziInv f (y 0) 2 0 * _ + minguzziInv f (y 0) 2 1 * _ +
        minguzziInv f (y 0) 2 2 * _ + minguzziInv f (y 0) 2 3 * _) = gFn 2 a b (y 0)
    rw [hm2 0, hm2 1, hm2 2, hm2 3]
    fin_cases a <;> fin_cases b <;>
      simp [gFn, minguzziGammaFn]
  · change (1 / 2 : ℝ) * (minguzziInv f (y 0) 3 0 * _ + minguzziInv f (y 0) 3 1 * _ +
        minguzziInv f (y 0) 3 2 * _ + minguzziInv f (y 0) 3 3 * _) = gFn 3 a b (y 0)
    rw [hm3 0, hm3 1, hm3 2, hm3 3]
    fin_cases a <;> fin_cases b <;>
      simp [gFn, minguzziGammaFn]

private lemma minguzzi_scalR {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : RVec) :
    scalR (minguzziMat f) x = -2 * deriv (deriv (sinTwo f)) (x 0) := by
  let S := sinTwo f
  let C := cosTwo f
  let gFn := minguzziGammaFn f
  have hgamma_eq : ∀ y : RVec, ∀ d a b : Coord,
      gammaR (minguzziMat f) y d a b = gFn d a b (y 0) :=
    fun y d a b => minguzzi_gammaR hf y d a b
  have hS_sm : ContDiff ℝ (⊤ : ℕ∞) S := Real.contDiff_sin.comp (contDiff_const.mul hf)
  have hC_sm : ContDiff ℝ (⊤ : ℕ∞) C := Real.contDiff_cos.comp (contDiff_const.mul hf)
  have hSd : ∀ t, DifferentiableAt ℝ S t := fun t => hS_sm.contDiffAt.differentiableAt (by simp)
  have hCd : ∀ t, DifferentiableAt ℝ C t := fun t => hC_sm.contDiffAt.differentiableAt (by simp)
  have hS' : ∀ t, deriv S t = 2 * deriv f t * C t := fun t => by
    have hfd : DifferentiableAt ℝ f t := hf.contDiffAt.differentiableAt (by simp)
    have h2 : HasDerivAt S (Real.cos (2 * f t) * (2 * deriv f t)) t :=
      (Real.hasDerivAt_sin (2 * f t)).comp t (hfd.hasDerivAt.const_mul 2)
    rw [h2.deriv]; unfold C cosTwo; ring
  have hC' : ∀ t, deriv C t = -2 * deriv f t * S t := fun t => by
    have hfd : DifferentiableAt ℝ f t := hf.contDiffAt.differentiableAt (by simp)
    have h2 : HasDerivAt C (-Real.sin (2 * f t) * (2 * deriv f t)) t :=
      (Real.hasDerivAt_cos (2 * f t)).comp t (hfd.hasDerivAt.const_mul 2)
    rw [h2.deriv]; unfold S sinTwo; ring
  have hS_d1 : ContDiff ℝ (⊤ : ℕ∞) (deriv S) := contDiff_deriv_top hS_sm
  have hC_d1 : ContDiff ℝ (⊤ : ℕ∞) (deriv C) := contDiff_deriv_top hC_sm
  have hS'd : DifferentiableAt ℝ (deriv S) (x 0) := hS_d1.contDiffAt.differentiableAt (by simp)
  have hC'd : DifferentiableAt ℝ (deriv C) (x 0) := hC_d1.contDiffAt.differentiableAt (by simp)
  have hgFn_diff : ∀ d a b : Coord, DifferentiableAt ℝ (gFn d a b) (x 0) := by
    intro d a b
    fin_cases d <;> fin_cases a <;> fin_cases b
    all_goals dsimp only [gFn, minguzziGammaFn]
    all_goals first
      | exact differentiableAt_const _
      | exact ((hCd _).mul hC'd).div_const 2
      | exact (((hCd _).mul hS'd).sub (((hSd _).const_mul 2).mul hC'd)).div_const 2
      | exact (((hCd _).mul hS'd).div_const 2).neg
      | exact ((hSd _).mul hS'd).div_const 2
      | exact ((hCd _).mul hS'd).div_const 2
  have hd_gamma : ∀ d a b c : Coord,
      dRreal (fun y => gammaR (minguzziMat f) y d a b) x c =
        if c = 0 then deriv (gFn d a b) (x 0) else 0 := by
    intro d a b c
    have : (fun y => gammaR (minguzziMat f) y d a b) = (fun y => gFn d a b (y 0)) :=
      funext fun y => hgamma_eq y d a b
    rw [this]; exact dRreal_comp_x0 x (hgFn_diff d a b) c
  -- Compute the needed derivatives of gFn at t = x 0:
  set t := x 0
  have hd_011 : deriv (gFn 0 1 1) t = (deriv S t ^ 2 + S t * deriv (deriv S) t) / 2 := by
    have h1 : HasDerivAt (gFn 0 1 1) ((deriv S t * deriv S t + S t * deriv (deriv S) t) / 2) t :=
      (((hSd t).hasDerivAt.mul hS'd.hasDerivAt).div_const 2)
    rw [h1.deriv]; ring
  have hd_111 : deriv (gFn 1 1 1) t = (deriv C t * deriv S t + C t * deriv (deriv S) t) / 2 := by
    have h1 : HasDerivAt (gFn 1 1 1) ((deriv C t * deriv S t + C t * deriv (deriv S) t) / 2) t :=
      (((hCd t).hasDerivAt.mul hS'd.hasDerivAt).div_const 2)
    rw [h1.deriv]
  have hd_001 : deriv (gFn 0 0 1) t = -((deriv C t * deriv S t + C t * deriv (deriv S) t) / 2) := by
    have h1 : HasDerivAt (gFn 0 0 1)
        (-((deriv C t * deriv S t + C t * deriv (deriv S) t) / 2)) t :=
      (((hCd t).hasDerivAt.mul hS'd.hasDerivAt).div_const 2).neg
    rw [h1.deriv]
  have hf'd : DifferentiableAt ℝ (deriv f) t :=
    (contDiff_deriv_top hf).contDiffAt.differentiableAt (by simp)
  have hS'' : deriv (deriv S) t = 2 * deriv (deriv f) t * C t - 4 * deriv f t ^ 2 * S t := by
    have h1 : deriv S = fun s => 2 * deriv f s * C s := funext hS'
    have h2 : HasDerivAt (fun s => 2 * deriv f s * C s)
        (2 * deriv (deriv f) t * C t + 2 * deriv f t * deriv C t) t :=
      (hf'd.hasDerivAt.const_mul 2).mul (hCd t).hasDerivAt
    rw [h1, h2.deriv, hC' t]; ring
  have hsc : S t ^ 2 + C t ^ 2 = 1 := Real.sin_sq_add_cos_sq (2 * f t)
  have hd_010 : deriv (gFn 0 1 0) t =
      -((deriv C t * deriv S t + C t * deriv (deriv S) t) / 2) := hd_001
  have hd_101 : deriv (gFn 1 0 1) t = (deriv S t ^ 2 + S t * deriv (deriv S) t) / 2 := hd_011
  have hd_zero : deriv (fun _ : ℝ => (0 : ℝ)) t = 0 := deriv_const t (0 : ℝ)
  have hterm : ∀ d a c : Coord, riemR (minguzziMat f) x d a d c =
      (if d = 0 then deriv (gFn d a c) t else 0) -
      (if c = 0 then deriv (gFn d a d) t else 0) +
      ((gFn d d 0 t * gFn 0 a c t - gFn d c 0 t * gFn 0 a d t) +
       (gFn d d 1 t * gFn 1 a c t - gFn d c 1 t * gFn 1 a d t)) := fun d a c => by
    unfold riemR
    rw [hd_gamma d a c d, hd_gamma d a d c, Fin.sum_univ_four]
    simp only [Fin.isValue, hgamma_eq, show t = x 0 from rfl]
    have hz2 : ∀ p q : Coord, gFn 2 p q (x 0) = 0 := fun p q => by
      fin_cases p <;> fin_cases q <;> rfl
    have hz3 : ∀ p q : Coord, gFn 3 p q (x 0) = 0 := fun p q => by
      fin_cases p <;> fin_cases q <;> rfl
    simp only [hz2, hz3, mul_zero, sub_zero, add_zero]
  -- On the 2D (t, θ)-block Ric_{ac} = -S''(t) * g_{ac}, and all other Ricci entries vanish.
  have hd_g0 : ∀ d a b : Coord, (∀ s, gFn d a b s = 0) → deriv (gFn d a b) t = 0 :=
    fun d a b hz => by rw [show gFn d a b = fun _ => 0 from funext hz]; exact hd_zero
  have hric : ∀ a c : Coord, (∑ d : Coord, riemR (minguzziMat f) x d a d c) =
      match a.1, c.1 with
      | 0, 0 => -S t * deriv (deriv S) t / 2
      | 0, 1 => -C t * deriv (deriv S) t / 2
      | 1, 0 => -C t * deriv (deriv S) t / 2
      | 1, 1 => S t * deriv (deriv S) t / 2
      | _, _ => 0 := by
    intro a c
    rw [Fin.sum_univ_four, hterm 0 a c, hterm 1 a c, hterm 2 a c, hterm 3 a c]
    fin_cases a <;> fin_cases c
    · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hd_101, hd_g0 2 0 2 (fun _ => rfl), hd_g0 3 0 3 (fun _ => rfl)]
      simp only [gFn, minguzziGammaFn, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Coord).1 = 3 from rfl]
      simp only [S, C] at hS'' hS' hC' hsc ⊢
      rw [hS'', hS' t, hC' t]
      linear_combination (2 * deriv f t ^ 2 * cosTwo f t ^ 2) * hsc
    · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hd_001]
      simp only [gFn, minguzziGammaFn, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Coord).1 = 3 from rfl]
      simp only [S, C] at hS'' hS' hC' hsc ⊢
      rw [hS'', hS' t, hC' t]
      linear_combination (-2 * deriv f t ^ 2 * sinTwo f t * cosTwo f t) * hsc
    · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hd_g0 0 0 2 (fun _ => rfl)]
      simp only [gFn, minguzziGammaFn, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Coord).1 = 3 from rfl]
      ring
    · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hd_g0 0 0 3 (fun _ => rfl)]
      simp only [gFn, minguzziGammaFn, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Coord).1 = 3 from rfl]
      ring
    · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hd_111, hd_g0 2 1 2 (fun _ => rfl), hd_g0 3 1 3 (fun _ => rfl)]
      simp only [gFn, minguzziGammaFn, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Coord).1 = 3 from rfl]
      simp only [S, C] at hS'' hS' hC' hsc ⊢
      rw [hS'', hS' t, hC' t]
      linear_combination (-2 * deriv f t ^ 2 * sinTwo f t * cosTwo f t) * hsc
    · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hd_011]
      simp only [gFn, minguzziGammaFn, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Coord).1 = 3 from rfl]
      simp only [S, C] at hS'' hS' hC' hsc ⊢
      rw [hS'', hS' t, hC' t]
      linear_combination (-2 * deriv f t ^ 2 * cosTwo f t ^ 2) * hsc
    · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hd_g0 0 1 2 (fun _ => rfl)]
      simp only [gFn, minguzziGammaFn, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Coord).1 = 3 from rfl]
      ring
    · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hd_g0 0 1 3 (fun _ => rfl)]
      simp only [gFn, minguzziGammaFn, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Coord).1 = 3 from rfl]
      ring
    · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hd_g0 1 2 1 (fun _ => rfl), hd_g0 2 2 2 (fun _ => rfl), hd_g0 3 2 3 (fun _ => rfl)]
      simp only [gFn, minguzziGammaFn, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Coord).1 = 3 from rfl]
      ring
    · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hd_g0 0 2 1 (fun _ => rfl)]
      simp only [gFn, minguzziGammaFn, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Coord).1 = 3 from rfl]
      ring
    · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hd_g0 0 2 2 (fun _ => rfl)]
      simp only [gFn, minguzziGammaFn, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Coord).1 = 3 from rfl]
      ring
    · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hd_g0 0 2 3 (fun _ => rfl)]
      simp only [gFn, minguzziGammaFn, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Coord).1 = 3 from rfl]
      ring
    · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hd_g0 1 3 1 (fun _ => rfl), hd_g0 2 3 2 (fun _ => rfl), hd_g0 3 3 3 (fun _ => rfl)]
      simp only [gFn, minguzziGammaFn, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Coord).1 = 3 from rfl]
      ring
    · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hd_g0 0 3 1 (fun _ => rfl)]
      simp only [gFn, minguzziGammaFn, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Coord).1 = 3 from rfl]
      ring
    · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hd_g0 0 3 2 (fun _ => rfl)]
      simp only [gFn, minguzziGammaFn, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Coord).1 = 3 from rfl]
      ring
    · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hd_g0 0 3 3 (fun _ => rfl)]
      simp only [gFn, minguzziGammaFn, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Coord).1 = 3 from rfl]
      ring
  unfold scalR
  rw [minguzziMat_inv]
  simp only [hric, Fin.sum_univ_four, Fin.isValue]
  change (2 * S t * (-S t * deriv (deriv S) t / 2) + 2 * C t * (-C t * deriv (deriv S) t / 2) +
      0 * 0 + 0 * 0) +
    (2 * C t * (-C t * deriv (deriv S) t / 2) + (-2 * S t) * (S t * deriv (deriv S) t / 2) +
      0 * 0 + 0 * 0) +
    (0 * 0 + 0 * 0 + (-1) * 0 + 0 * 0) + (0 * 0 + 0 * 0 + 0 * 0 + (-1) * 0) =
    -2 * deriv (deriv S) t
  linear_combination -2 * deriv (deriv S) t * hsc

/-! ### Section 4: Every admissible profile has a point `t₀ < 0` with `(sin(2f))'''(t₀) ≠ 0` -/

private lemma exists_neg_third_deriv_ne_zero {f : ℝ → ℝ} (hf : IsAdmissibleProfile f) :
    ∃ t₀ : ℝ, t₀ < 0 ∧ deriv (deriv (deriv (sinTwo f))) t₀ ≠ 0 := by
  obtain ⟨hsm, hpos, hneg⟩ := hf
  have hcont : Continuous f := hsm.continuous
  -- Step 1: f 0 = 0
  have hf0 : f 0 = 0 := by
    have hge : 0 ≤ f 0 := by
      have hseq : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact ge_of_tendsto ((hcont.tendsto 0).comp hseq)
        (Filter.Eventually.of_forall fun n => le_of_lt (hpos _ (by positivity)).1)
    have hle : f 0 ≤ 0 := by
      have hseq : Filter.Tendsto (fun n : ℕ => -((1 : ℝ) / ((n : ℝ) + 1)))
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      exact le_of_tendsto ((hcont.tendsto 0).comp hseq)
        (Filter.Eventually.of_forall fun n => le_of_lt (hneg _ (by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith)).2)
    linarith
  -- Step 2: Suppose (sinTwo f)''' = 0 on (-∞, 0); integrate 3 times to get a bounded quadratic.
  by_contra hall
  push Not at hall
  let S := sinTwo f
  have hS_sm : ContDiff ℝ (⊤ : ℕ∞) S := Real.contDiff_sin.comp (contDiff_const.mul hsm)
  have hS_d1 : ContDiff ℝ (⊤ : ℕ∞) (deriv S) := contDiff_deriv_top hS_sm
  have hS_d2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv S)) := contDiff_deriv_top hS_d1
  have hSd0 : Differentiable ℝ S := hS_sm.differentiable (by simp)
  have hSd1 : Differentiable ℝ (deriv S) := hS_d1.differentiable (by simp)
  have hSd2 : Differentiable ℝ (deriv (deriv S)) := hS_d2.differentiable (by simp)
  have hconst_Iio : ∀ {G : ℝ → ℝ}, (∀ s < (0 : ℝ), HasDerivAt G 0 s) →
      ∀ t < (0 : ℝ), G t = G (-1) := by
    intro G hG t ht
    have hd : DifferentiableOn ℝ G (Set.Iio 0) := fun s hs =>
      (hG s (Set.mem_Iio.mp hs)).differentiableAt.differentiableWithinAt
    refine (convex_Iio (0 : ℝ)).is_const_of_fderivWithin_eq_zero hd ?_ ht (by norm_num)
    intro s hs
    rw [fderivWithin_eq_fderiv (isOpen_Iio.uniqueDiffOn s hs)
        (hG s (Set.mem_Iio.mp hs)).differentiableAt,
      (hG s (Set.mem_Iio.mp hs)).hasFDerivAt.fderiv]
    ext; simp
  have h2_const : ∀ t < (0 : ℝ), deriv (deriv S) t = deriv (deriv S) (-1) :=
    hconst_Iio fun s hs => by
      have hd := (hSd2 s).hasDerivAt
      rwa [hall s hs] at hd
  set a : ℝ := deriv (deriv S) (-1) / 2
  let g1 : ℝ → ℝ := fun t => deriv S t - 2 * a * t
  have hg1_d : ∀ s < (0 : ℝ), HasDerivAt g1 0 s := fun s hs => by
    have h1 : HasDerivAt (fun t : ℝ => 2 * a * t) (2 * a * 1) s :=
      (hasDerivAt_id s).const_mul (2 * a)
    have h : HasDerivAt g1 (deriv (deriv S) s - 2 * a * 1) s := (hSd1 s).hasDerivAt.sub h1
    have hval : deriv (deriv S) s - 2 * a * 1 = 0 := by
      rw [h2_const s hs]; simp only [a]; ring
    rwa [hval] at h
  have hg1_const : ∀ t < (0 : ℝ), g1 t = g1 (-1) := hconst_Iio hg1_d
  set b : ℝ := g1 (-1)
  let g0 : ℝ → ℝ := fun t => S t - (a * t ^ 2 + b * t)
  have hg0_d : ∀ s < (0 : ℝ), HasDerivAt g0 0 s := fun s hs => by
    have h1 : HasDerivAt (fun t : ℝ => a * t ^ 2) (a * (2 * s ^ (2 - 1))) s :=
      (hasDerivAt_pow 2 s).const_mul a
    have h2 : HasDerivAt (fun t : ℝ => b * t) (b * 1) s := (hasDerivAt_id s).const_mul b
    have h : HasDerivAt g0 (deriv S s - (a * (2 * s ^ (2 - 1)) + b * 1)) s :=
      (hSd0 s).hasDerivAt.sub (h1.add h2)
    have hval : deriv S s - (a * (2 * s ^ (2 - 1)) + b * 1) = 0 := by
      have hc : deriv S s - 2 * a * s = b := hg1_const s hs
      norm_num; linarith
    rwa [hval] at h
  have hg0_const : ∀ t < (0 : ℝ), g0 t = g0 (-1) := hconst_Iio hg0_d
  set c : ℝ := g0 (-1)
  have hS_poly : ∀ t < (0 : ℝ), S t = a * t ^ 2 + b * t + c := fun t ht => by
    have := hg0_const t ht; simp only [g0, c] at this; linarith
  -- Boundedness |S t| ≤ 1 for all t < 0 forces a = 0, b = 0, and limit t → 0⁻ forces c = 0!
  have hS_bdd : ∀ t < (0 : ℝ), |a * t ^ 2 + b * t + c| ≤ 1 := fun t ht => by
    rw [← hS_poly t ht]; exact Real.abs_sin_le_one (2 * f t)
  have hc0 : c = 0 := by
    have hS0 : S 0 = 0 := by simp [S, sinTwo, hf0]
    have hg0_cont : Continuous g0 := hSd0.continuous.sub
      (((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id)))
    have hseq : Filter.Tendsto (fun n : ℕ => -((1 : ℝ) / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    have hlim1 : Filter.Tendsto (g0 ∘ fun n : ℕ => -((1 : ℝ) / ((n : ℝ) + 1)))
        Filter.atTop (nhds (g0 0)) := (hg0_cont.tendsto 0).comp hseq
    have hlim2 : Filter.Tendsto (g0 ∘ fun n : ℕ => -((1 : ℝ) / ((n : ℝ) + 1)))
        Filter.atTop (nhds c) := by
      refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => (hg0_const _ ?_).symm)
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have heq := tendsto_nhds_unique hlim2 hlim1
    simpa [g0, hS0] using heq
  have ha0 : a = 0 := by
    by_contra hna
    let M : ℝ := max 1 ((|b| + 2) / |a|) + 1
    have hMpos : 0 < M := by positivity
    have hMgt : (|b| + 2) / |a| < M := by
      have : (|b| + 2) / |a| ≤ max 1 ((|b| + 2) / |a|) := le_max_right _ _
      linarith
    have hM1 : 1 < M := by
      have : (1 : ℝ) ≤ max 1 ((|b| + 2) / |a|) := le_max_left _ _
      linarith
    have hapos : 0 < |a| := abs_pos.mpr hna
    have hmul : |b| + 2 < M * |a| := (div_lt_iff₀ hapos).mp hMgt
    have hb1 := hS_bdd (-M) (by linarith)
    rw [hc0, add_zero] at hb1
    have htri : |a| * M ^ 2 - |b| * M ≤ |a * (-M) ^ 2 + b * (-M)| := by
      have h1 : |a * M ^ 2| - |b * M| ≤ |a * M ^ 2 - b * M| :=
        abs_sub_abs_le_abs_sub (a * M ^ 2) (b * M)
      rw [abs_mul, abs_of_nonneg (sq_nonneg M), abs_mul, abs_of_pos hMpos] at h1
      have heq : a * (-M) ^ 2 + b * (-M) = a * M ^ 2 - b * M := by ring
      rw [heq]; exact h1
    nlinarith
  have hb0 : b = 0 := by
    by_contra hnb
    have hbpos : 0 < |b| := abs_pos.mpr hnb
    let M : ℝ := 2 / |b|
    have hMpos : 0 < M := by positivity
    have hb1 := hS_bdd (-M) (by linarith)
    rw [ha0, hc0] at hb1
    have hval : |0 * (-M) ^ 2 + b * (-M) + 0| = 2 := by
      have : 0 * (-M) ^ 2 + b * (-M) + 0 = -(b * M) := by ring
      rw [this, abs_neg, abs_mul, abs_of_pos hMpos]
      exact mul_div_cancel₀ 2 (ne_of_gt hbpos)
    linarith
  -- Thus sin(2 * f t) = 0 for all t < 0; with f t ∈ [-π/2, 0) this forces f t = -π/2!
  have hf_const : ∀ t < (0 : ℝ), f t = -(Real.pi / 2) := by
    intro t ht
    obtain ⟨hlo, hhi⟩ := hneg t ht
    have hsin0 : Real.sin (2 * f t) = 0 := by
      have := hS_poly t ht; rw [ha0, hb0, hc0] at this; simpa [S, sinTwo] using this
    by_contra hne
    have hgt : -(Real.pi / 2) < f t := lt_of_le_of_ne hlo (Ne.symm hne)
    have hpos_sin : 0 < Real.sin (-(2 * f t)) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at hpos_sin
    linarith
  -- Taking t → 0⁻ gives f 0 = -π/2, contradicting f 0 = 0!
  have hseq : Filter.Tendsto (fun n : ℕ => -((1 : ℝ) / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hlim1 := (hcont.tendsto 0).comp hseq
  have hlim2 : Filter.Tendsto (f ∘ fun n : ℕ => -((1 : ℝ) / ((n : ℝ) + 1)))
      Filter.atTop (nhds (-(Real.pi / 2))) := by
    refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => (hf_const _ ?_).symm)
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have heq := tendsto_nhds_unique hlim1 hlim2
  linarith [Real.pi_pos]

/-! ### Section 5: Curvature-gradient and linear-algebra obstruction at `t₀ < 0` -/

private lemma complexBilin_add_left (A : Matrix Coord Coord ℂ) (u₁ u₂ w : CVec) :
    complexBilin A (u₁ + u₂) w = complexBilin A u₁ w + complexBilin A u₂ w := by
  simp only [complexBilin, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma complexBilin_add_right (A : Matrix Coord Coord ℂ) (u w₁ w₂ : CVec) :
    complexBilin A u (w₁ + w₂) = complexBilin A u w₁ + complexBilin A u w₂ := by
  simp only [complexBilin, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma complexBilin_smul_left (A : Matrix Coord Coord ℂ) (c : ℂ) (u w : CVec) :
    complexBilin A (c • u) w = c * complexBilin A u w := by
  simp only [complexBilin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma complexBilin_smul_right (A : Matrix Coord Coord ℂ) (c : ℂ) (u w : CVec) :
    complexBilin A u (c • w) = c * complexBilin A u w := by
  simp only [complexBilin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma complexBilin_sum (A : Matrix Coord Coord ℂ) (c : Coord → ℂ) (v : Coord → CVec) :
    complexBilin A (∑ a : Coord, c a • v a) (∑ b : Coord, c b • v b) =
      ∑ a : Coord, ∑ b : Coord, c a * c b * complexBilin A (v a) (v b) := by
  have hl : ∀ (s : Finset Coord) (w : CVec),
      complexBilin A (∑ a ∈ s, c a • v a) w = ∑ a ∈ s, c a * complexBilin A (v a) w := by
    intro s w
    induction s using Finset.cons_induction with
    | empty => simp [complexBilin]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, complexBilin_add_left, complexBilin_smul_left, ih]
  have hr : ∀ (u : CVec) (s : Finset Coord),
      complexBilin A u (∑ b ∈ s, c b • v b) = ∑ b ∈ s, c b * complexBilin A u (v b) := by
    intro u s
    induction s using Finset.cons_induction with
    | empty => simp [complexBilin]
    | cons b s hb ih =>
      rw [Finset.sum_cons, Finset.sum_cons, complexBilin_add_right, complexBilin_smul_right, ih]
  rw [hl]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hr, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

private theorem disproof_main : ¬ (∃ f : ℝ → ℝ, IsAdmissibleProfile f ∧
    ∀ p : RVec, IsPosDefWickRotatableAt f p) := by
  rintro ⟨f, hf, hwick⟩
  obtain ⟨t₀, ht₀, hS3⟩ := exists_neg_third_deriv_ne_zero hf
  let p : RVec := fun a => if a = 0 then t₀ else 0
  have hp0 : p 0 = t₀ := rfl
  obtain ⟨W, gC, UL, UE, φL, φE, q, hg, hφL, hφE, hpUL, hqUE, hpq, hiso, hposE⟩ := hwick p
  have hW : IsOpen W := hg.1
  have hz0W : φL p ∈ W := hφL.2.2.1 hpUL
  have hscal_diff : DifferentiableAt ℂ (scalC gC) (φL p) :=
    (diffOn_scalC hg).differentiableAt (hW.mem_nhds hz0W)
  -- Step 1: On UL, sliceMetric gC φL = minguzziMat f, so scalC gC (φL x) = -2 * S'' (x 0).
  have hsliceL : ∀ x ∈ UL, sliceMetric gC φL x = minguzziMat f x := by
    intro x hx; ext a b
    simp only [sliceMetric, minguzziMat, Matrix.of_apply]
    exact hiso x hx (Pi.single a 1) (Pi.single b 1)
  let S := sinTwo f
  have hS_sm : ContDiff ℝ (⊤ : ℕ∞) S := Real.contDiff_sin.comp (contDiff_const.mul hf.1)
  have hscalL : ∀ x ∈ UL, scalC gC (φL x) = ((-2 * deriv (deriv S) (x 0) : ℝ) : ℂ) := by
    intro x hx
    rw [slice_scalC_eq_scalR hg hφL x hx]
    have hev : sliceMetric gC φL =ᶠ[nhds x] minguzziMat f := by
      filter_upwards [hφL.1.mem_nhds hx] with y hy using hsliceL y hy
    have hgamma_ev : ∀ d a b,
        (fun y => gammaR (sliceMetric gC φL) y d a b) =ᶠ[nhds x]
          (fun y => gammaR (minguzziMat f) y d a b) := by
      intro d a b
      filter_upwards [hφL.1.mem_nhds hx] with y hy
      have hy' : sliceMetric gC φL =ᶠ[nhds y] minguzziMat f := by
        filter_upwards [hφL.1.mem_nhds hy] with z hz using hsliceL z hz
      have hfd : ∀ r s, (fun z => sliceMetric gC φL z r s) =ᶠ[nhds y]
          (fun z => minguzziMat f z r s) := fun r s =>
        hy'.mono fun z hz => congrFun (congrFun hz r) s
      unfold gammaR dRreal
      rw [hsliceL y hy]
      refine congrArg _ (Finset.sum_congr rfl fun n _ => congrArg _ ?_)
      rw [(hfd n b).fderiv_eq, (hfd n a).fderiv_eq, (hfd a b).fderiv_eq]
    have hscal_eq : scalR (sliceMetric gC φL) x = scalR (minguzziMat f) x := by
      unfold scalR riemR dRreal
      rw [hsliceL x hx]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => congrArg _
        (Finset.sum_congr rfl fun d _ => ?_)
      rw [(hgamma_ev d a c).fderiv_eq, (hgamma_ev d a d).fderiv_eq]
      exact congrArg _ (Finset.sum_congr rfl fun e _ => by
        have h1 : gammaR (sliceMetric gC φL) x d d e = gammaR (minguzziMat f) x d d e :=
          (hgamma_ev d d e).self_of_nhds
        have h2 : gammaR (sliceMetric gC φL) x e a c = gammaR (minguzziMat f) x e a c :=
          (hgamma_ev e a c).self_of_nhds
        have h3 : gammaR (sliceMetric gC φL) x d c e = gammaR (minguzziMat f) x d c e :=
          (hgamma_ev d c e).self_of_nhds
        have h4 : gammaR (sliceMetric gC φL) x e a d = gammaR (minguzziMat f) x e a d :=
          (hgamma_ev e a d).self_of_nhds
        rw [h1, h2, h3, h4])
    rw [hscal_eq, minguzzi_scalR hf.1 x]
  -- Step 2: Compute fderiv ℂ (scalC gC) (φL p) on the ℂ-basis v_a = fderiv ℝ φL p (Pi.single a 1).
  let Dscal : CVec →L[ℂ] ℂ := fderiv ℂ (scalC gC) (φL p)
  have hφLd : DifferentiableAt ℝ φL p :=
    (hφL.2.1.contDiffAt (hφL.1.mem_nhds hpUL)).differentiableAt (by simp)
  have hDscal_basis : ∀ a : Coord,
      Dscal (fderiv ℝ φL p (Pi.single a 1)) =
        if a = 0 then ((-2 * deriv (deriv (deriv S)) t₀ : ℝ) : ℂ) else 0 := by
    intro a
    have hcomp : HasFDerivAt (fun x => scalC gC (φL x))
        ((Dscal.restrictScalars ℝ).comp (fderiv ℝ φL p)) p :=
      (hscal_diff.hasFDerivAt.restrictScalars ℝ).comp p hφLd.hasFDerivAt
    have hev : (fun x => scalC gC (φL x)) =ᶠ[nhds p]
        (fun x => ((-2 * deriv (deriv S) (x 0) : ℝ) : ℂ)) := by
      filter_upwards [hφL.1.mem_nhds hpUL] with x hx using hscalL x hx
    have hlhs : dR (fun x => scalC gC (φL x)) p a = Dscal (fderiv ℝ φL p (Pi.single a 1)) := by
      unfold dR; rw [hcomp.fderiv]; rfl
    have hS_d1 : ContDiff ℝ (⊤ : ℕ∞) (deriv S) := contDiff_deriv_top hS_sm
    have hS_d2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv S)) := contDiff_deriv_top hS_d1
    have hSd2 : DifferentiableAt ℝ (deriv (deriv S)) t₀ :=
      hS_d2.contDiffAt.differentiableAt (by simp)
    have hG : DifferentiableAt ℝ (fun s => -2 * deriv (deriv S) s) t₀ := hSd2.const_mul (-2)
    have hG_deriv : deriv (fun s => -2 * deriv (deriv S) s) t₀ =
        -2 * deriv (deriv (deriv S)) t₀ := (hSd2.hasDerivAt.const_mul (-2)).deriv
    have hrhs : dR (fun x : RVec => ((-2 * deriv (deriv S) (x 0) : ℝ) : ℂ)) p a =
        if a = 0 then ((-2 * deriv (deriv (deriv S)) t₀ : ℝ) : ℂ) else 0 := by
      have hp_d : DifferentiableAt ℝ (fun x : RVec => x 0) p :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord => ℝ) (0 : Coord)).differentiableAt
      have hG' : DifferentiableAt ℝ (fun s => -2 * deriv (deriv S) s) (p 0) := by
        rw [hp0]; exact hG
      have hd : DifferentiableAt ℝ (fun x : RVec => -2 * deriv (deriv S) (x 0)) p := by
        change DifferentiableAt ℝ ((fun s => -2 * deriv (deriv S) s) ∘ fun x : RVec => x 0) p
        exact hG'.comp p hp_d
      rw [dR_ofReal hd a, dRreal_comp_x0 p hG' a, hp0, hG_deriv]
      split_ifs <;> simp
    rw [← hlhs, ← hrhs]; unfold dR; rw [hev.fderiv_eq]
  -- Step 3: On UE, (scalC gC (φE y)).im = 0, so (Dscal (fderiv ℝ φE q u)).im = 0 for all u!
  have hDscal_E : ∀ u : RVec, (Dscal (fderiv ℝ φE q u)).im = 0 := by
    intro u
    have hφEd : DifferentiableAt ℝ φE q :=
      (hφE.2.1.contDiffAt (hφE.1.mem_nhds hqUE)).differentiableAt (by simp)
    have hscal_q : DifferentiableAt ℂ (scalC gC) (φE q) := hpq ▸ hscal_diff
    have hcomp : HasFDerivAt (fun y => (scalC gC (φE y)).im)
        (Complex.imCLM.comp (((fderiv ℂ (scalC gC) (φE q)).restrictScalars ℝ).comp
          (fderiv ℝ φE q))) q :=
      Complex.imCLM.hasFDerivAt.comp q
        ((hscal_q.hasFDerivAt.restrictScalars ℝ).comp q hφEd.hasFDerivAt)
    have hev : (fun y => (scalC gC (φE y)).im) =ᶠ[nhds q] (fun _ => (0 : ℝ)) := by
      filter_upwards [hφE.1.mem_nhds hqUE] with y hy
      rw [slice_scalC_eq_scalR hg hφE y hy, Complex.ofReal_im]
    have h0 : fderiv ℝ (fun y => (scalC gC (φE y)).im) q u = 0 := by
      rw [hev.fderiv_eq]; simp
    rw [hcomp.fderiv] at h0
    simpa [Dscal, hpq] using h0
  -- Step 4: Expand fderiv ℝ φE q u in the ℂ-basis {fderiv ℝ φL p (Pi.single a 1)}.
  let JL : Matrix Coord Coord ℂ := complexifyDeriv (fderiv ℝ φL p)
  have hJL : IsUnit JL.det := hφL.2.2.2.2.1 p hpUL
  let cMap : RVec →ₗ[ℝ] CVec :=
    { toFun := fun u => JL⁻¹.mulVec (fderiv ℝ φE q u)
      map_add' := fun u v => by rw [map_add, Matrix.mulVec_add]
      map_smul' := fun r u => by
        rw [(fderiv ℝ φE q).map_smul, RingHom.id_apply]
        ext a; simp [Matrix.mulVec, dotProduct, Complex.real_smul, Finset.mul_sum, mul_left_comm] }
  have hexpand : ∀ u : RVec,
      fderiv ℝ φE q u = ∑ a : Coord, cMap u a • fderiv ℝ φL p (Pi.single a 1) := by
    intro u
    have hmv : JL.mulVec (cMap u) = fderiv ℝ φE q u := by
      simp only [cMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv JL hJL, Matrix.one_mulVec]
    ext i
    rw [← hmv]
    simp [Matrix.mulVec, dotProduct, JL, complexifyDeriv, mul_comm]
  have hc0_im : ∀ u : RVec, (cMap u 0).im = 0 := by
    intro u
    have h := hDscal_E u
    rw [hexpand u, map_sum] at h
    have hsum : (∑ a : Coord, Dscal (cMap u a • fderiv ℝ φL p (Pi.single a 1))) =
        cMap u 0 * ((-2 * deriv (deriv (deriv S)) t₀ : ℝ) : ℂ) := by
      simp_rw [Dscal.map_smul, smul_eq_mul, hDscal_basis, mul_ite, mul_zero]
      simp
    rw [hsum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at h
    have hnz : -2 * deriv (deriv (deriv S)) t₀ ≠ 0 := mul_ne_zero (by norm_num) hS3
    exact (mul_eq_zero.mp h).resolve_right hnz
  -- Step 5: Compute complexBilin (gC (φE q)) (dφE u) (dφE u) in coordinates cMap u!
  have hbilin_L : ∀ a b : Coord,
      complexBilin (gC (φL p)) (fderiv ℝ φL p (Pi.single a 1)) (fderiv ℝ φL p (Pi.single b 1)) =
        (minguzziMat f p a b : ℂ) := by
    intro a b
    apply Complex.ext
    · simp only [minguzziMat, Matrix.of_apply, Complex.ofReal_re]
      exact hiso p hpUL (Pi.single a 1) (Pi.single b 1)
    · simp only [Complex.ofReal_im]
      exact hφL.2.2.2.2.2 p hpUL (Pi.single a 1) (Pi.single b 1)
  have hquad : ∀ u : RVec,
      complexBilin (gC (φE q)) (fderiv ℝ φE q u) (fderiv ℝ φE q u) =
        (sinTwo f t₀ / 2 : ℂ) * (cMap u 0) ^ 2 +
        (cosTwo f t₀ : ℂ) * (cMap u 0) * (cMap u 1) -
        (sinTwo f t₀ / 2 : ℂ) * (cMap u 1) ^ 2 -
        (cMap u 2) ^ 2 - (cMap u 3) ^ 2 := by
    intro u
    rw [← hpq, hexpand u]
    have hexp : complexBilin (gC (φL p))
        (∑ a : Coord, cMap u a • fderiv ℝ φL p (Pi.single a 1))
        (∑ b : Coord, cMap u b • fderiv ℝ φL p (Pi.single b 1)) =
        ∑ a : Coord, ∑ b : Coord, cMap u a * cMap u b *
          complexBilin (gC (φL p)) (fderiv ℝ φL p (Pi.single a 1))
            (fderiv ℝ φL p (Pi.single b 1)) :=
      complexBilin_sum (gC (φL p)) (cMap u) (fun a => fderiv ℝ φL p (Pi.single a 1))
    rw [hexp]
    have hsum_eq : (∑ a : Coord, ∑ b : Coord, cMap u a * cMap u b *
          complexBilin (gC (φL p)) (fderiv ℝ φL p (Pi.single a 1))
            (fderiv ℝ φL p (Pi.single b 1))) =
        ∑ a : Coord, ∑ b : Coord, cMap u a * cMap u b * ((minguzziMat f p a b : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hbilin_L a b]
    rw [hsum_eq]
    obtain ⟨e00, e01, e10, e11, e22, e33, e02, e03, e12, e13, e20, e21, e23, e30, e31, e32⟩ :=
      minguzzi_entries f p
    simp only [Fin.sum_univ_four, Fin.isValue, e00, e01, e10, e11, e22, e33, e02, e03, e12, e13,
      e20, e21, e23, e30, e31, e32, hp0]
    push_cast; ring
  -- Step 6: Since t₀ < 0, sinTwo f t₀ ≤ 0; build an injective ℝ-linear map ℝ⁴ → ℝ³, contradiction!
  have hSle0 : sinTwo f t₀ ≤ 0 := by
    obtain ⟨hlo, hhi⟩ := hf.2.2 t₀ ht₀
    have hnn : 0 ≤ Real.sin (-(2 * f t₀)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at hnn
    unfold sinTwo; linarith
  have hsq_re : ∀ z : ℂ, (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := fun z => by
    simp [sq, Complex.mul_re]
  have hno_inj : ∀ Λ : RVec →ₗ[ℝ] (Fin 3 → ℝ), (∀ u : RVec, Λ u = 0 → u = 0) → False := by
    intro Λ hker
    have hinj : Function.Injective Λ := fun u v huv =>
      sub_eq_zero.mp (hker (u - v) (by rw [map_sub, huv, sub_self]))
    have hfr := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_fin] at hfr
    omega
  set s0 := sinTwo f t₀
  set c0 := cosTwo f t₀
  have hre_quad : ∀ u : RVec,
      (complexBilin (gC (φE q)) (fderiv ℝ φE q u) (fderiv ℝ φE q u)).re =
        (s0 / 2) * (cMap u 0).re ^ 2 + c0 * (cMap u 0).re * (cMap u 1).re -
        (s0 / 2) * ((cMap u 1).re ^ 2 - (cMap u 1).im ^ 2) -
        ((cMap u 2).re ^ 2 - (cMap u 2).im ^ 2) -
        ((cMap u 3).re ^ 2 - (cMap u 3).im ^ 2) := by
    intro u
    have h0 : cMap u 0 = ((cMap u 0).re : ℂ) := by
      apply Complex.ext <;> simp [hc0_im u]
    have hs0c : (sinTwo f t₀ / 2 : ℂ) = ((s0 / 2 : ℝ) : ℂ) := by push_cast; rfl
    have hc0c : (cosTwo f t₀ : ℂ) = (c0 : ℂ) := rfl
    rw [hquad u, hs0c, hc0c, h0]
    simp only [Complex.sub_re, Complex.add_re, hsq_re, mul_assoc, Complex.re_ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rcases eq_or_lt_of_le hSle0 with hs0_eq | hs0_lt
  · -- Subcase sin(2 f(t₀)) = 0: Λ u = ![(cMap u 0).re, (cMap u 2).im, (cMap u 3).im]
    let Λ : RVec →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun u => ![(cMap u 0).re, (cMap u 2).im, (cMap u 3).im]
        map_add' := fun u v => by ext i; fin_cases i <;> simp
        map_smul' := fun r u => by ext i; fin_cases i <;> simp [Complex.real_smul] }
    refine hno_inj Λ fun u hu => ?_
    by_contra hne
    have hpos := hposE q hqUE u hne
    have h0 : (cMap u 0).re = 0 := congrFun hu 0
    have h2 : (cMap u 2).im = 0 := congrFun hu 1
    have h3 : (cMap u 3).im = 0 := congrFun hu 2
    rw [hre_quad u, hs0_eq, h0, h2, h3] at hpos
    nlinarith [sq_nonneg (cMap u 2).re, sq_nonneg (cMap u 3).re]
  · -- Subcase sin(2 f(t₀)) < 0: complete the square in (cMap u 1).re!
    let Λ : RVec →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun u =>
          ![(cMap u 1).re - (c0 / s0) * (cMap u 0).re, (cMap u 2).im, (cMap u 3).im]
        map_add' := fun u v => by ext i; fin_cases i <;> (simp; try ring)
        map_smul' := fun r u => by ext i; fin_cases i <;> (simp [Complex.real_smul]; try ring) }
    refine hno_inj Λ fun u hu => ?_
    by_contra hne
    have hpos := hposE q hqUE u hne
    have h1 : (cMap u 1).re = (c0 / s0) * (cMap u 0).re := sub_eq_zero.mp (congrFun hu 0)
    have h2 : (cMap u 2).im = 0 := congrFun hu 1
    have h3 : (cMap u 3).im = 0 := congrFun hu 2
    have hsc : s0 ^ 2 + c0 ^ 2 = 1 := Real.sin_sq_add_cos_sq (2 * f t₀)
    have hs0_ne : s0 ≠ 0 := ne_of_lt hs0_lt
    have hcsq : (s0 / 2) * (cMap u 0).re ^ 2 + c0 * (cMap u 0).re * ((c0 / s0) * (cMap u 0).re) -
        (s0 / 2) * ((c0 / s0) * (cMap u 0).re) ^ 2 = ((cMap u 0).re ^ 2) / (2 * s0) := by
      field_simp [hs0_ne]
      nlinarith [sq_nonneg (cMap u 0).re]
    have hneg1 : ((cMap u 0).re ^ 2) / (2 * s0) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    have hneg2 : (s0 / 2) * (cMap u 1).im ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    rw [hre_quad u, h1, h2, h3] at hpos
    nlinarith [sq_nonneg (cMap u 2).re, sq_nonneg (cMap u 3).re]

end Mo492636Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492636.main) :=
  Mo492636Proof.disproof_main
