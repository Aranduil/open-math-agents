import OMAStatements.S_gromov_conjugate_radius_scalar_curvature_bound

-- Reduction gromov-conjugate-radius-scalar-curvature-bound.R1 of Gromov’s conjugate-radius bound from scalar curvature alone
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_gromov_conjugate_radius_scalar_curvature_bound_R1

open OMA.S_gromov_conjugate_radius_scalar_curvature_bound Bundle
open scoped Manifold ContDiff ENNReal
open MeasureTheory

/- The unproved geometric inputs are the interval index lemma and an
   estimate restricted to metrics with a uniform strict bound on the
   whole-line index forms. The second input is conjectural.

   For any T below the conjugate radius, integrate the first input on
   translates of [0,T] after multiplying a field by the first Dirichlet
   sine. The mixed term cancels, giving the whole-line estimate with
   shift (pi/T)^2. If this is strictly below n/(n-2), the second input
   supplies a single finite test. Its unit direction may turn, at the
   expense of the squared norm of its covariant derivative.

   Background: Green's index averaging and C. Li, arXiv:2612.16340,
   Section 3. Here the averaging is over base times on an individual
   geodesic. No sign of the Ricci tensor is used. -/

-- The classical endpoint index inequality for one segment.
def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
      ∀ (M : Type) [EMetricSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
        [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
        [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)]
        [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M] [ConnectedSpace M] [NoncompactSpace M],
    ∀ L : ℝ, 0 < L → (∀ t : ℝ, 0 < t → t ≤ L → ¬ HasConjugateSegment n M t) →
    ∀ γ : ℝ → M, IsUnitSpeedGeodesicOn n γ Set.univ →
    ∀ (a : ℝ) (Y : (s : ℝ) → TangentSpace (𝓡 n) (γ s)),
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun s => (⟨γ s, Y s⟩ : TangentBundle (𝓡 n) M)) →
      Y a = 0 → Y (a + L) = 0 →
      0 ≤ ∫ s in a..(a + L), ‖covDeriv γ Y s‖ ^ 2 -
        inner ℝ (curvature (γ s) (Y s) (velocity n γ s) (velocity n γ s)) (Y s)

-- Under a common subcritical shift c on complete geodesics, find a
-- finite interval and a unit direction with positive curvature excess.
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
      ∀ (M : Type) [EMetricSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
        [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
        [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)]
        [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M] [ConnectedSpace M] [NoncompactSpace M],
    (∀ p : M, (n : ℝ) * (n - 1) ≤ scalarCurvature n p) →
    ∀ c : ℝ, 0 < c → c * (n - 2 : ℝ) < n →
     (∀ (γ : ℝ → M), IsUnitSpeedGeodesicOn n γ Set.univ →
       ∀ V : (s : ℝ) → TangentSpace (𝓡 n) (γ s),
       ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun s => (⟨γ s, V s⟩ : TangentBundle (𝓡 n) M)) →
       let A := fun s => ‖V s‖ ^ 2
       let B := fun s => inner ℝ (V s) (covDeriv γ V s)
       let C := fun s => ‖covDeriv γ V s‖ ^ 2 -
         inner ℝ (curvature (γ s) (V s) (velocity n γ s) (velocity n γ s)) (V s)
       Continuous A → Continuous B → Continuous C →
       Integrable A → Integrable B → Integrable C →
       0 ≤ c * (∫ s : ℝ, A s) + ∫ s : ℝ, C s) →
    ∃ L : ℝ, 0 < L ∧ c * L ^ 2 ≤ Real.pi ^ 2 ∧
    ∃ (γ : ℝ → M) (V : (s : ℝ) → TangentSpace (𝓡 n) (γ s)),
      IsUnitSpeedGeodesicOn n γ Set.univ ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun s => (⟨γ s, V s⟩ : TangentBundle (𝓡 n) M)) ∧
      (∀ s, ‖V s‖ = 1 ∧ inner ℝ (V s) (covDeriv γ V s) = 0) ∧
      let K := fun s => inner ℝ (curvature (γ s) (V s) (velocity n γ s) (velocity n γ s)) (V s) -
        ‖covDeriv γ V s‖ ^ 2
      Continuous K ∧
      (Real.pi / L) ^ 2 * (L / 2) < ∫ s in (0:ℝ)..L, Real.sin (Real.pi / L * s) ^ 2 * K s

lemma sharp_length {d L : ℝ} (hd : 2 < d)
    (h : d * (d - 1) * L ^ 2 ≤ (d - 1) * (d - 2) * Real.pi ^ 2) :
    L ≤ Real.pi * √((d - 2) / d) := by
  have d0 : 0 < d := by linarith
  have p : 0 < d * (d - 1) := mul_pos d0 (by linarith)
  have r : 0 ≤ (d - 2) / d := div_nonneg (by linarith) d0.le
  have e : d * (d - 1) * (Real.pi * √((d - 2) / d)) ^ 2 =
      (d - 1) * (d - 2) * Real.pi ^ 2 := by
    rw [mul_pow, Real.sq_sqrt r]
    field_simp
  rw [← e] at h
  exact le_of_sq_le_sq (le_of_mul_le_mul_left h p) (by positivity)

lemma sharp_inf {d : ℝ} (hd : 2 < d) {R : ℝ≥0∞}
    (h : ∀ L : ℝ, 0 < L → ENNReal.ofReal L < R →
      d * (d - 1) * L ^ 2 ≤ (d - 1) * (d - 2) * Real.pi ^ 2) :
    R ≤ ENNReal.ofReal (Real.pi * √((d - 2) / d)) := by
  by_contra! bad
  obtain ⟨r, hr, hrR⟩ := exists_between bad
  have fin : r ≠ ⊤ := ne_of_lt (hrR.trans_le le_top)
  have pos : 0 < r.toReal := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt bot_le hr)) fin
  have l := sharp_length hd (h r.toReal pos (by rwa [ENNReal.ofReal_toReal fin]))
  have := ENNReal.ofReal_le_ofReal l
  rw [ENNReal.ofReal_toReal fin] at this
  exact hr.not_ge this

lemma sine_mass {L : ℝ} (hL : 0 < L) :
    (∫ t in (0 : ℝ)..L, Real.sin (Real.pi / L * t) ^ 2) = L / 2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.sin t ^ 2)
        (div_pos Real.pi_pos hL).ne', integral_sin_sq,
      div_mul_cancel₀ _ hL.ne', mul_zero, Real.sin_zero, Real.sin_pi, smul_eq_mul]
  field_simp
  ring

lemma sine_gradient {L : ℝ} (hL : 0 < L) :
    (∫ t in (0 : ℝ)..L, (deriv (fun s => Real.sin (Real.pi / L * s)) t) ^ 2) =
      (Real.pi / L) ^ 2 * (L / 2) := by
  have hh (x : ℝ) : deriv (fun s => Real.sin (Real.pi / L * s)) x =
      Real.pi / L * Real.cos (Real.pi / L * x) := by
    simp [mul_comm]
  simp_rw [hh, mul_pow]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t ^ 2)
        (div_pos Real.pi_pos hL).ne', integral_cos_sq,
      div_mul_cancel₀ _ hL.ne', mul_zero, Real.sin_zero, Real.sin_pi, smul_eq_mul]
  field_simp
  ring

lemma sine_mix {L : ℝ} (hL : 0 < L) :
    (∫ t in (0 : ℝ)..L,
      2 * Real.sin (Real.pi / L * t) * (Real.pi / L * Real.cos (Real.pi / L * t))) = 0 := by
  have e (t : ℝ) : 2 * Real.sin (Real.pi / L * t) *
      (Real.pi / L * Real.cos (Real.pi / L * t)) =
      Real.pi / L * Real.sin (2 * (Real.pi / L) * t) := by
    rw [mul_assoc 2 (Real.pi / L) t, Real.sin_two_mul]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.sin
      (mul_pos (by norm_num : (0:ℝ) < 2) (div_pos Real.pi_pos hL)).ne',
    integral_sin, mul_assoc 2 (Real.pi / L) L, div_mul_cancel₀ _ hL.ne', mul_zero, Real.cos_zero,
    Real.cos_two_pi]
  simp

-- Integrate absolute values in the translation variable first. This
-- needs no integrability assumptions on the geodesic flow as a whole.
lemma slide_integrable {L : ℝ} (hL : 0 < L) {w f : ℝ → ℝ}
    (hw : Continuous w) (hf : Continuous f) (hi : Integrable f) :
    Integrable (fun p : ℝ × ℝ => w p.2 * f (p.1 + p.2))
      (volume.prod (volume.restrict (Set.Ioc 0 L))) := by
  have hc : Continuous (fun p : ℝ × ℝ => w p.2 * f (p.1 + p.2)) := by fun_prop
  refine (integrable_prod_iff' hc.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · exact Filter.Eventually.of_forall fun t =>
      ((measurePreserving_add_right volume t).integrable_comp_of_integrable hi).const_mul (w t)
  · have h (t : ℝ) : (∫ a : ℝ, ‖w t * f (a + t)‖) = ‖w t‖ * ∫ a : ℝ, ‖f a‖ := by
      simp_rw [norm_mul, integral_const_mul]
      rw [integral_add_right_eq_self (fun a => ‖f a‖) t]
    simp only [h]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp
      ((hw.norm.mul continuous_const).intervalIntegrable 0 L)

lemma slide_pair {L : ℝ} (hL : 0 < L) {w f : ℝ → ℝ}
    (hw : Continuous w) (hf : Continuous f) (hi : Integrable f) :
    Integrable (fun a : ℝ => ∫ t in (0 : ℝ)..L, w t * f (a + t)) ∧
    (∫ a : ℝ, ∫ t in (0 : ℝ)..L, w t * f (a + t)) =
      (∫ t in (0 : ℝ)..L, w t) * ∫ a : ℝ, f a := by
  have hij := slide_integrable hL hw hf hi
  simp_rw [intervalIntegral.integral_of_le hL.le]
  refine ⟨hij.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun a t => w t * f (a + t)) hij]
  simp_rw [integral_const_mul, integral_add_right_eq_self f, integral_mul_const]

-- A, B and C will be the squared norm, cross term and index density.
lemma global_index {A B C : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (ha : Continuous A) (hb : Continuous B) (hc : Continuous C)
    (ia : Integrable A) (ib : Integrable B) (ic : Integrable C)
    (h : ∀ a : ℝ, 0 ≤ ∫ t in (0 : ℝ)..L,
      (Real.pi / L * Real.cos (Real.pi / L * t)) ^ 2 * A (a + t) +
      2 * Real.sin (Real.pi / L * t) * (Real.pi / L * Real.cos (Real.pi / L * t)) * B (a + t) +
      Real.sin (Real.pi / L * t) ^ 2 * C (a + t)) :
    0 ≤ (Real.pi / L) ^ 2 * (∫ t : ℝ, A t) + ∫ t : ℝ, C t := by
  let f := fun t : ℝ => (Real.pi / L * Real.cos (Real.pi / L * t)) ^ 2
  let g := fun t : ℝ => 2 * Real.sin (Real.pi / L * t) * (Real.pi / L * Real.cos (Real.pi / L * t))
  let k := fun t : ℝ => Real.sin (Real.pi / L * t) ^ 2
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have ck : Continuous k := by unfold k; fun_prop
  obtain ⟨ifA, efA⟩ := slide_pair hL cf ha ia
  obtain ⟨igB, egB⟩ := slide_pair hL cg hb ib
  obtain ⟨ikC, ekC⟩ := slide_pair hL ck hc ic
  have sum (a : ℝ) : 0 ≤ (∫ t in (0 : ℝ)..L, f t * A (a + t)) +
      (∫ t in (0 : ℝ)..L, g t * B (a + t)) + ∫ t in (0 : ℝ)..L, k t * C (a + t) := by
    have u : IntervalIntegrable (fun t => f t * A (a + t)) volume 0 L :=
      (cf.mul (ha.comp (continuous_const.add continuous_id'))).intervalIntegrable 0 L
    have v : IntervalIntegrable (fun t => g t * B (a + t)) volume 0 L :=
      (cg.mul (hb.comp (continuous_const.add continuous_id'))).intervalIntegrable 0 L
    have w : IntervalIntegrable (fun t => k t * C (a + t)) volume 0 L :=
      (ck.mul (hc.comp (continuous_const.add continuous_id'))).intervalIntegrable 0 L
    rw [← intervalIntegral.integral_add u v, ← intervalIntegral.integral_add (u.add v) w]
    exact h a
  have s := integral_nonneg (μ := volume) (f := fun a =>
      (∫ t in (0 : ℝ)..L, f t * A (a + t)) + (∫ t in (0 : ℝ)..L, g t * B (a + t)) +
      ∫ t in (0 : ℝ)..L, k t * C (a + t)) sum
  have ef : (∫ t in (0 : ℝ)..L, f t) = (Real.pi / L) ^ 2 * (L / 2) := by
    have hh (t : ℝ) : deriv (fun x => Real.sin (Real.pi / L * x)) t =
        Real.pi / L * Real.cos (Real.pi / L * t) := by
      simp [mul_comm]
    simpa only [hh] using sine_gradient hL
  have eg : (∫ t in (0 : ℝ)..L, g t) = 0 := sine_mix hL
  have ek : (∫ t in (0 : ℝ)..L, k t) = L / 2 := sine_mass hL
  have iAB : Integrable (fun a : ℝ => (∫ t in (0 : ℝ)..L, f t * A (a + t)) +
      (∫ t in (0 : ℝ)..L, g t * B (a + t))) := ifA.add igB
  rw [integral_add iAB ikC, integral_add ifA igB, efA, egB, ekC, ef, eg, ek] at s
  apply nonneg_of_mul_nonneg_right _ (half_pos hL)
  linarith

section Manifold

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)] in
lemma coords_scale (p q : M) (v : TangentSpace (𝓡 n) q) (c : ℝ) (i : Fin n) :
    coords p q (c • v) i = c * coords p q v i := by
  have e := map_smul (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) q) c v
  exact congrArg (fun z : Model n => z i) e

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)] in
lemma ofCoords_scale (p : M) (v : Fin n → ℝ) (c : ℝ) :
    ofCoords p (fun i => c * v i) = c • ofCoords p v := by
  exact map_smul (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm
    (extChartAt (𝓡 n) p p)) c (WithLp.toLp 2 v)

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)] in
lemma ofCoords_add (p : M) (v w : Fin n → ℝ) :
    ofCoords p (fun i => v i + w i) = ofCoords p v + ofCoords p w := by
  exact map_add (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm
    (extChartAt (𝓡 n) p p)) (WithLp.toLp 2 v) (WithLp.toLp 2 w)

omit [IsManifold (𝓡 n) ∞ M] in
lemma curvature_scale (p : M) (u v w : TangentSpace (𝓡 n) p) (c : ℝ) :
    curvature p (c • u) v w = c • curvature p u v w := by
  unfold curvature
  rw [← ofCoords_scale]
  congr 1
  funext a
  simp only [coords_scale, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

-- Product rule in the preferred chart from the statement.
lemma cov_scale (γ : ℝ → M) (V : (s : ℝ) → TangentSpace (𝓡 n) (γ s))
    {f : ℝ → ℝ} {s d : ℝ} (hf : HasDerivAt f d s)
    (hV : ∀ i, DifferentiableAt ℝ (fun r => coords (γ s) (γ r) (V r) i) s) :
    covDeriv γ (fun t => f t • V t) s = d • V s + f s • covDeriv γ V s := by
  have hV' : ofCoords (γ s) (fun i => coords (γ s) (γ s) (V s) i) = V s := by
    have e := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
      (I := 𝓡 n) (mem_extChartAt_source (γ s))
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at e
    exact DFunLike.congr_fun e (V s)
  conv_rhs => lhs; rhs; rw [← hV']
  unfold covDeriv
  rw [← ofCoords_scale, ← ofCoords_scale, ← ofCoords_add]
  congr 1
  funext k
  simp only [coords_scale]
  have hprod : deriv (fun r => f r * coords (γ s) (γ r) (V r) k) s =
      d * coords (γ s) (γ s) (V s) k + f s * deriv (fun r => coords (γ s) (γ r) (V r) k) s :=
    (hf.mul (hV k).hasDerivAt).deriv
  rw [hprod, mul_add, ← add_assoc]
  simp only [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)] in
lemma smooth_scale (γ : ℝ → M) (V : (s : ℝ) → TangentSpace (𝓡 n) (γ s))
    (hV : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun s => (⟨γ s, V s⟩ : TangentBundle (𝓡 n) M)))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun s => (⟨γ s, f s • V s⟩ : TangentBundle (𝓡 n) M)) := by
  intro s
  obtain ⟨hγ, h⟩ := contMDiffAt_totalSpace.mp (hV s)
  refine contMDiffAt_totalSpace.mpr ⟨hγ, ?_⟩
  simp only [TangentBundle.trivializationAt_apply] at h ⊢
  apply ((contMDiffAt_iff_contDiffAt.mpr hf.contDiffAt).smul h).congr_of_eventuallyEq
  filter_upwards with x
  exact map_smul (fderivWithin ℝ
    ((chartAt (Model n) (γ s)).extend (𝓡 n) ∘ ((chartAt (Model n) (γ x)).extend (𝓡 n)).symm)
    (Set.range (𝓡 n)) ((chartAt (Model n) (γ x)).extend (𝓡 n) (γ x))) (f x) (V x)

open scoped Topology

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)] in
lemma coords_smooth (γ : ℝ → M) (V : (s : ℝ) → TangentSpace (𝓡 n) (γ s))
    (hV : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun s => (⟨γ s, V s⟩ : TangentBundle (𝓡 n) M)))
    (s : ℝ) (i : Fin n) :
    DifferentiableAt ℝ (fun r => coords (γ s) (γ r) (V r) i) s := by
  obtain ⟨hγ, h⟩ := contMDiffAt_totalSpace.mp (hV s)
  have hsrc : ∀ᶠ t in 𝓝 s, γ t ∈ (chartAt (Model n) (γ s)).source :=
    (show ContinuousAt γ s from hγ.continuousAt).eventually
      ((chartAt (Model n) (γ s)).open_source.eventually_mem (mem_chart_source (Model n) (γ s)))
  have hx : ContDiffAt ℝ ∞ (fun r => coords (γ s) (γ r) (V r)) s := by
    apply contMDiffAt_iff_contDiffAt.mp
    apply h.congr_of_eventuallyEq
    filter_upwards [hsrc] with t ht
    have eq : mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (γ s)) (γ t) =
        tangentCoordChange (𝓡 n) (γ t) (γ s) (γ t) :=
      mfderiv_chartAt_eq_tangentCoordChange (I := 𝓡 n) ht
    simp only [coords, eq, TangentBundle.trivializationAt_apply, tangentCoordChange_def]
    rfl
  exact (EuclideanSpace.proj i).differentiableAt.comp s (hx.differentiableAt (by simp))

lemma field_energy {γ : ℝ → M} (V : (s : ℝ) → TangentSpace (𝓡 n) (γ s))
    (hV : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun s => (⟨γ s, V s⟩ : TangentBundle (𝓡 n) M)))
    {f : ℝ → ℝ} {s d : ℝ} (hf : HasDerivAt f d s) :
    ‖covDeriv γ (fun r => f r • V r) s‖ ^ 2 -
      inner ℝ (curvature (γ s) (f s • V s) (velocity n γ s) (velocity n γ s)) (f s • V s) =
    d ^ 2 * ‖V s‖ ^ 2 + 2 * f s * d * inner ℝ (V s) (covDeriv γ V s) +
    f s ^ 2 * (‖covDeriv γ V s‖ ^ 2 -
      inner ℝ (curvature (γ s) (V s) (velocity n γ s) (velocity n γ s)) (V s)) := by
  rw [cov_scale γ V hf (coords_smooth γ V hV s), curvature_scale, norm_add_sq_real]
  simp only [real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  ring

-- Apply the interval inequality to all translates of the same cutoff.
lemma whole_line_index {γ : ℝ → M} {L : ℝ} (hL : 0 < L)
    (hI : ∀ (a : ℝ) (Y : (s : ℝ) → TangentSpace (𝓡 n) (γ s)),
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun s => (⟨γ s, Y s⟩ : TangentBundle (𝓡 n) M)) →
      Y a = 0 → Y (a + L) = 0 →
      0 ≤ ∫ s in a..(a + L), ‖covDeriv γ Y s‖ ^ 2 -
        inner ℝ (curvature (γ s) (Y s) (velocity n γ s) (velocity n γ s)) (Y s))
    (V : (s : ℝ) → TangentSpace (𝓡 n) (γ s))
    (hV : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun s => (⟨γ s, V s⟩ : TangentBundle (𝓡 n) M))) :
    let A := fun s => ‖V s‖ ^ 2
    let B := fun s => inner ℝ (V s) (covDeriv γ V s)
    let C := fun s => ‖covDeriv γ V s‖ ^ 2 -
      inner ℝ (curvature (γ s) (V s) (velocity n γ s) (velocity n γ s)) (V s)
    Continuous A → Continuous B → Continuous C →
    Integrable A → Integrable B → Integrable C →
    0 ≤ (Real.pi / L) ^ 2 * (∫ s : ℝ, A s) + ∫ s : ℝ, C s := by
  intro A B C hA hB hC iA iB iC
  refine global_index hL hA hB hC iA iB iC ?_
  intro a
  let cut := fun s : ℝ => Real.sin (Real.pi / L * (s - a))
  let Y := fun s : ℝ => cut s • V s
  have ih := hI a Y (smooth_scale γ V hV (f := cut) (by unfold cut; fun_prop))
    (by simp [Y, cut]) (by simp [Y, cut, div_mul_cancel₀ _ hL.ne'])
  let Q := fun s => ‖covDeriv γ Y s‖ ^ 2 -
        inner ℝ (curvature (γ s) (Y s) (velocity n γ s) (velocity n γ s)) (Y s)
  have jh : 0 ≤ ∫ t in (0 : ℝ)..L, Q (a + t) := by
    rw [intervalIntegral.integral_comp_add_left Q a, add_zero]
    exact ih
  refine jh.trans_eq (intervalIntegral.integral_congr ?_)
  intro t _
  have d : HasDerivAt cut (Real.pi / L * Real.cos (Real.pi / L * t)) (a + t) := by
    simpa [cut, mul_comm] using
      ((((hasDerivAt_id' (a+t)).sub_const a).const_mul (Real.pi / L)).sin)
  have e := field_energy V hV d
  rw [show cut (a + t) = Real.sin (Real.pi / L * t) by simp [cut]] at e
  simpa only [Q, Y, A, B, C, show cut (a + t) = Real.sin (Real.pi / L * t) by simp [cut]] using e

-- A moving unit field on a single interval. Orthogonality eliminates
-- the cross term pointwise, so the position of this interval matters.
lemma sine_comparison {γ : ℝ → M} {L : ℝ} (hL : 0 < L)
    (hI : ∀ (a : ℝ) (Y : (s : ℝ) → TangentSpace (𝓡 n) (γ s)),
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun s => (⟨γ s, Y s⟩ : TangentBundle (𝓡 n) M)) →
      Y a = 0 → Y (a + L) = 0 →
      0 ≤ ∫ s in a..(a + L), ‖covDeriv γ Y s‖ ^ 2 -
        inner ℝ (curvature (γ s) (Y s) (velocity n γ s) (velocity n γ s)) (Y s))
    (V : (s : ℝ) → TangentSpace (𝓡 n) (γ s))
    (hV : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun s => (⟨γ s, V s⟩ : TangentBundle (𝓡 n) M)))
    (hp : ∀ s, ‖V s‖ = 1 ∧ inner ℝ (V s) (covDeriv γ V s) = 0) :
    let K := fun s => inner ℝ (curvature (γ s) (V s) (velocity n γ s) (velocity n γ s)) (V s) -
        ‖covDeriv γ V s‖ ^ 2
    Continuous K →
    (∫ s in (0:ℝ)..L, Real.sin (Real.pi / L * s) ^ 2 * K s) ≤ (Real.pi / L) ^ 2 * (L / 2) := by
  intro K hK
  let f := fun s : ℝ => Real.sin (Real.pi / L * s)
  let Y := fun s : ℝ => f s • V s
  have ih := hI 0 Y (smooth_scale γ V hV (f := f) (by unfold f; fun_prop))
    (by simp [Y, f]) (by simp [Y, f, div_mul_cancel₀ _ hL.ne'])
  rw [zero_add] at ih
  have hd (s : ℝ) : HasDerivAt f (Real.pi / L * Real.cos (Real.pi / L * s)) s := by
    simpa [f, mul_comm] using ((hasDerivAt_id' s).const_mul (Real.pi / L)).sin
  have ht : Continuous (fun s : ℝ => (deriv f s) ^ 2) := by
    simp_rw [fun s => (hd s).deriv]
    fun_prop
  have he : Continuous (fun s : ℝ => f s ^ 2 * K s) := by unfold f; fun_prop
  rw [← sine_gradient hL]
  apply sub_nonneg.mp
  rw [← intervalIntegral.integral_sub (ht.intervalIntegrable _ _) (he.intervalIntegrable _ _)]
  refine ih.trans_eq (intervalIntegral.integral_congr ?_)
  intro s _
  change ‖covDeriv γ (fun r => f r • V r) s‖ ^ 2 -
      inner ℝ (curvature (γ s) (f s • V s) (velocity n γ s) (velocity n γ s)) (f s • V s) =
      (deriv f s) ^ 2 - f s ^ 2 * K s
  rw [field_energy V hV (hd s), (hd s).deriv, (hp s).1, (hp s).2]
  unfold K
  ring

lemma radius_le_of_segment {t : ℝ} (ht : 0 < t) (hs : HasConjugateSegment n M t) :
    conjugateRadius n M ≤ ENNReal.ofReal t := by
  exact sInf_le (s := {r | ∃ u : ℝ, 0 < u ∧ HasConjugateSegment n M u ∧ r = ENNReal.ofReal u})
    ⟨t, ht, hs, rfl⟩

end Manifold

theorem main : H1 → H2 → type_of% @OMA.S_gromov_conjugate_radius_scalar_curvature_bound.main := by
  intro h1 h2 n hn M em ch man rb sm rm comp conn nc hs
  have nn : (3 : ℝ) ≤ n := by exact_mod_cast hn
  apply sharp_inf (show 2 < (n : ℝ) by linarith)
  intro T hT hr
  have free : ∀ t : ℝ, 0 < t → t ≤ T → ¬ HasConjugateSegment n M t := by
    intro t ht hle hh
    exact hr.not_ge ((radius_le_of_segment ht hh).trans (ENNReal.ofReal_le_ofReal hle))
  let c := (Real.pi / T) ^ 2
  have hc : 0 < c := by unfold c; positivity
  have hct : c * T ^ 2 = Real.pi ^ 2 := by unfold c; rw [div_pow, div_mul_cancel₀ _ (by positivity)]
  have bound : (n : ℝ) ≤ c * (n - 2 : ℝ) := by
    by_contra! hbad
    obtain ⟨L, hL, hsize, γ, V, hγ, hV, hp, hk, hgt⟩ := h2 n hn M hs c hc hbad (by
      intro η hη W hW
      exact whole_line_index hT (h1 n hn M T hT free η hη) W hW)
    have hle : L ≤ T := by
      apply le_of_sq_le_sq _ hT.le
      exact le_of_mul_le_mul_left (hsize.trans_eq hct.symm) hc
    have hI := h1 n hn M L hL (fun t ht htL => free t ht (htL.trans hle)) γ hγ
    exact hgt.not_ge (sine_comparison hL hI V hV hp hk)
  rw [← hct]
  have h0 : 0 ≤ ((n : ℝ) - 1) * T ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right bound h0]

end OMA.R_gromov_conjugate_radius_scalar_curvature_bound_R1
