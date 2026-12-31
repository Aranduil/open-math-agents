import OMAStatements.S_mo_337959

/-!
# The translated twist construction

Rotation preserves radius, so reversing the angle inverts the twist.
The twist is the identity outside the unit disc about its center.
Consequently its Euclidean pullback metric is smooth and positive
definite, and the twist carries each geodesic to a Euclidean line.
Composing the line with the inverse twist gives the complete geodesic.
For an elementary evaluation of the initial velocity, put z=x−a and
let J be counterclockwise rotation through π/2. With θ=angle z,
the derivative applied to v is R_θ(v + (Dθ_z v) Jz), where
Dθ_z v = −2 smoothTransition′(1−z·z) (z·v). The transition is the
quotient E(s)/(E(s)+E(1−s)), with E(s)=exp(−1/s) for s>0 and
zero otherwise. Its derivative follows from the ordinary quotient
rule and E′(s)=E(s)/s² for s>0, zero otherwise. This formula also
covers the edge of the support because the transition is smooth.

For the family metric use the Ebin pairing integral of
tr(g⁻¹ h g⁻¹ k) against the Riemannian volume density. The vectors in
the definition of frame are the inverse differential applied to the
two Euclidean coordinate vectors, so they form a g-orthonormal frame.
In that frame the trace is exactly the sum in traceDensity. The factor
density is the absolute Jacobian of the twist because g is its Euclidean
pullback. The variations vanish off a compact set, so the integrals exist.
Letting x run over the plane and translating x by the center shows that
the induced pairing is independent of the center.

For nondegeneracy, the radial line through the origin exhibits a nonzero
metric defect. The angle starts at 1 and ends at 0 on the unit segment,
so its derivative is nonzero at some interior radius. The squared speed
of the twisted radial line there is 1 plus the squared angular contribution.
For any nonzero translation direction, a line in that direction starting
at a defect eventually leaves the support. Its metric coefficient therefore
varies, and the directional derivative of a coefficient is nonzero somewhere.
In the orthonormal frame at that point the squared variation is positive.
Continuity makes its integral strictly positive. The constant positive
pairing has the usual affine geodesics in the parameter plane.

The pointwise metric map is an embedding: a repeated center would yield a
nonzero period of a nonzero compactly supported defect. Near each fixed
metric, one evaluation at a defect confines possible centers to a compact
disk, so the inverse on the image is continuous. In the compact-support
smooth-section model, near a fixed center all the variations have support
in a single compact disk. Joint smoothness of the tensor coefficients
there gives a smooth map to that fixed-support Fréchet space. The
directional detection proved below makes this an immersion. At a fixed
center, two evaluations of coefficients have independent differentials:
otherwise the common kernel of all evaluations on the two-dimensional
tangent space would contain a nonzero vector. The inverse function theorem
on these two evaluations makes the map locally a graph over a
two-dimensional complemented subspace. This supplies the embedded
submanifold interpretation in the Gil-Medrano–Michor model.

Ebin pairing reference: Gil-Medrano and Michor, The Riemannian Manifold
of All Riemannian Metrics, §2.2, https://arxiv.org/abs/math/9201259 .
-/

open Set Filter MeasureTheory Function
open scoped Topology ContDiff

namespace OMA.S_mo_337959

noncomputable section

theorem dot_rot_same (θ : ℝ) (x : Plane) : dot (rot θ x) (rot θ x) = dot x x := by
  unfold dot rot
  dsimp
  nlinarith only [Real.sin_sq_add_cos_sq θ,
    congrArg (fun z : ℝ => z * (x.1 ^ 2 + x.2 ^ 2)) (Real.sin_sq_add_cos_sq θ)]

theorem rot_neg_left (θ : ℝ) (x : Plane) : rot (-θ) (rot θ x) = x := by
  apply Prod.ext <;> simp only [rot, Real.sin_neg, Real.cos_neg]
  · nlinarith only [congrArg (fun z : ℝ => z * x.1) (Real.sin_sq_add_cos_sq θ)]
  · nlinarith only [congrArg (fun z : ℝ => z * x.2) (Real.sin_sq_add_cos_sq θ)]

theorem inv_twist (σ : ℝ) (x : Plane) : twist (-σ) (twist σ x) = x := by
  have h : angle (twist σ x) = angle x := by
    simp only [angle, twist, dot_rot_same]
  change rot (-σ * angle (twist σ x)) (twist σ x) = x
  rw [h, neg_mul]
  exact rot_neg_left _ _

theorem smooth_twist (σ : ℝ) : ContDiff ℝ ∞ (twist σ) := by
  have hd : ContDiff ℝ ∞ (fun x : Plane => 1 - dot x x) := by unfold dot; fun_prop
  have ha : ContDiff ℝ ∞ angle := Real.smoothTransition.contDiff.comp hd
  unfold twist rot
  fun_prop

theorem smooth_center (σ : ℝ) (a : Plane) : ContDiff ℝ ∞ (center σ a) := by
  unfold center
  have hh := smooth_twist σ
  fun_prop

theorem inv_center (σ : ℝ) (a x : Plane) : center (-σ) a (center σ a x) = x := by
  simp only [center, add_sub_cancel_left, inv_twist, add_sub_cancel]

theorem center_translation (σ : ℝ) (a x : Plane) : center σ a x = a + center σ 0 (x - a) := by
  simp [center]

theorem fderiv_center_translation (σ : ℝ) (a x : Plane) :
    fderiv ℝ (center σ a) x = fderiv ℝ (center σ 0) (x - a) := by
  have hh := (smooth_center σ 0).differentiable (by simp) (x - a)
  have hs : HasFDerivAt (fun z : Plane => z - a) (ContinuousLinearMap.id ℝ Plane) x := by
    simpa using (hasFDerivAt_id x).sub_const a
  have ht := (hh.hasFDerivAt.comp x hs).const_add a
  have he : (fun z => a + center σ 0 (z - a)) = center σ a :=
    funext fun z => (center_translation σ a z).symm
  simp only [Function.comp_apply] at ht
  rw [he, ContinuousLinearMap.comp_id] at ht
  exact ht.fderiv

theorem inverse_fderiv (σ : ℝ) (a x : Plane) :
    (fderiv ℝ (center (-σ) a) (center σ a x)).comp (fderiv ℝ (center σ a) x) =
      ContinuousLinearMap.id ℝ Plane := by
  have hh := (smooth_center σ a).differentiable (by simp) x
  have hi := (smooth_center (-σ) a).differentiable (by simp) (center σ a x)
  have he : center (-σ) a ∘ center σ a = id := funext (inv_center σ a)
  have hh' := (hi.hasFDerivAt.comp x hh.hasFDerivAt).fderiv
  rw [he, fderiv_id] at hh'
  exact hh'.symm

theorem center_identity_outside (σ : ℝ) (a x : Plane)
    (hx : 1 ≤ dot (x - a) (x - a)) : center σ a x = x := by
  have hθ : angle (x - a) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have he : rot 0 (x - a) = x - a := by
    ext <;> simp [rot]
  rw [center, twist, hθ, mul_zero, he, add_sub_cancel]

theorem coeff_translation (a x v w : Plane) :
    coeff a x v w = coeff 0 (x - a) v w := by
  rw [coeff, fderiv_center_translation]
  rfl

theorem curve_image (a x v : Plane) (t : ℝ) :
    center 1 a (curve a x v t) = center 1 a x + t • fderiv ℝ (center 1 a) x v := by
  unfold curve
  simpa only [neg_neg] using inv_center (-1) a _

theorem curve_initial (a x v : Plane) :
    curve a x v 0 = x ∧ HasDerivAt (curve a x v) v 0 := by
  constructor
  · simp [curve, inv_center]
  · have hp : HasDerivAt (fun t : ℝ => center 1 a x + t • fderiv ℝ (center 1 a) x v)
        (fderiv ℝ (center 1 a) x v) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ (center 1 a) x v)).const_add (center 1 a x))
    have hd := (smooth_center (-1) a).differentiable (by simp) (center 1 a x)
    have hd' : HasFDerivAt (center (-1) a) (fderiv ℝ (center (-1) a) (center 1 a x))
        (center 1 a x + (0 : ℝ) • fderiv ℝ (center 1 a) x v) := by simpa using hd.hasFDerivAt
    have hg := hd'.comp_hasDerivAt (0 : ℝ) hp
    have he := congrArg (fun f : Plane →L[ℝ] Plane => f v) (inverse_fderiv 1 a x)
    exact (show HasDerivAt (curve a x v) (fderiv ℝ (center (-1) a) (center 1 a x)
      (fderiv ℝ (center 1 a) x v)) 0 from hg).congr_deriv (by simpa using he)


theorem continuous_dot_self : Continuous (fun x : Plane => dot x x) := by
  unfold dot
  fun_prop

theorem fderiv_center_outside (σ : ℝ) (a x : Plane)
    (hx : 1 < dot (x - a) (x - a)) :
    fderiv ℝ (center σ a) x = ContinuousLinearMap.id ℝ Plane := by
  have hc : Continuous (fun z : Plane => dot (z - a) (z - a)) :=
    continuous_dot_self.comp (continuous_id.sub continuous_const)
  have hh : center σ a =ᶠ[𝓝 x] id :=
    ((continuousAt_const.eventually_lt hc.continuousAt hx)).mono
      (fun z hz => center_identity_outside σ a z hz.le)
  rw [hh.fderiv_eq, fderiv_id]

theorem coeff_outside (a x v w : Plane) (hx : 1 < dot (x - a) (x - a)) :
    coeff a x v w = dot v w := by
  rw [coeff, fderiv_center_outside _ _ _ hx]
  rfl

theorem smooth_coeff : ContDiff ℝ ∞ (fun p : Plane × (Plane × Plane) =>
    coeff 0 p.1 p.2.1 p.2.2) := by
  have hd : ContDiff ℝ ∞ (fun x : Plane => fderiv ℝ (center 1 0) x) :=
    (smooth_center 1 0).fderiv_right (by simp)
  have h₁ : ContDiff ℝ ∞ (fun p : Plane × (Plane × Plane) =>
      fderiv ℝ (center 1 0) p.1 p.2.1) := by fun_prop
  have h₂ : ContDiff ℝ ∞ (fun p : Plane × (Plane × Plane) =>
      fderiv ℝ (center 1 0) p.1 p.2.2) := by fun_prop
  unfold coeff dot
  fun_prop

theorem variation_formula (a x u v w : Plane) :
    variation a x u v w =
      fderiv ℝ (fun p : Plane × (Plane × Plane) => coeff 0 p.1 p.2.1 p.2.2)
        (x - a, (v, w)) (-u, (0, 0)) := by
  let g : Plane × (Plane × Plane) → ℝ := fun p => coeff 0 p.1 p.2.1 p.2.2
  have hg := (smooth_coeff.differentiable (by simp) (x - a, (v, w))).hasFDerivAt
  have hlin : HasDerivAt (fun t : ℝ => (x - a - t • u, (v, w))) (-u, (0, 0)) 0 := by
    have ha : HasDerivAt (fun t : ℝ => x - a - t • u) (-u) 0 := by
      have hh := (hasDerivAt_const (0 : ℝ) (x - a)).sub ((hasDerivAt_id (0 : ℝ)).smul_const u)
      change HasDerivAt (fun t : ℝ => x - a - t • u) (0 - (1 : ℝ) • u) 0 at hh
      rwa [one_smul, zero_sub] at hh
    exact ha.prodMk (hasDerivAt_const (0 : ℝ) (v, w))
  have hh : HasFDerivAt g (fderiv ℝ g (x - a, (v, w))) (x - a - (0 : ℝ) • u, (v, w)) := by
    simpa [g] using hg
  have hcomp := hh.comp_hasDerivAt (0 : ℝ) hlin
  have he : (fun t : ℝ => coeff (a + t • u) x v w) =
      g ∘ (fun t : ℝ => (x - a - t • u, (v, w))) := by
    funext t
    rw [coeff_translation]
    simp only [g, Function.comp_apply]
    congr 1
    abel
  unfold variation
  rw [he]
  exact hcomp.deriv

theorem variation_translation (a x u v w : Plane) :
    variation a x u v w = variation 0 (x - a) u v w := by
  rw [variation_formula, variation_formula, sub_zero]

theorem frame_translation (a x : Plane) (i : Fin 2) :
    frame a x i = frame 0 (x - a) i := by
  rw [frame, fderiv_center_translation, center_translation, add_sub_cancel_left]
  rfl

theorem density_translation (a x : Plane) : density a x = density 0 (x - a) := by
  rw [density, fderiv_center_translation]
  rfl

theorem induced_translation (a u v : Plane) : induced a u v = induced 0 u v := by
  unfold induced
  have hh (x : Plane) : traceDensity a x u v = traceDensity 0 (x - a) u v := by
    unfold traceDensity
    simp only [frame_translation a x, density_translation a x, variation_translation a x]
  simp_rw [hh]
  exact integral_sub_right_eq_self (μ := (volume : Measure Plane)) (fun x => traceDensity 0 x u v) a

theorem variation_outside (x u v w : Plane) (hx : 1 < dot x x) :
    variation 0 x u v w = 0 := by
  have hc : Continuous (fun t : ℝ => dot (x - (0 + t • u)) (x - (0 + t • u))) :=
    continuous_dot_self.comp (by fun_prop)
  have hzero : (1 : ℝ) < (fun t : ℝ => dot (x - (0 + t • u)) (x - (0 + t • u))) 0 := by simpa
  have hfun : (fun t : ℝ => coeff (0 + t • u) x v w) =ᶠ[𝓝 0] (fun _ : ℝ => dot v w) :=
    (continuousAt_const.eventually_lt hc.continuousAt hzero).mono
      (fun t ht => coeff_outside _ _ _ _ ht)
  rw [variation, hfun.deriv_eq, deriv_const]


theorem frame_right_inverse (a x : Plane) (i : Fin 2) :
    fderiv ℝ (center 1 a) x (frame a x i) = axis i := by
  have hh := inverse_fderiv (-1) a (center 1 a x)
  simp only [neg_neg, show center (-1) a (center 1 a x) = x from inv_center 1 a x] at hh
  exact congrArg (fun f : Plane →L[ℝ] Plane => f (axis i)) hh

theorem cross_map (L : Plane →L[ℝ] Plane) (v w : Plane) :
    cross (L v) (L w) = cross v w * cross (L (axis 0)) (L (axis 1)) := by
  have hr (z : Plane) : z = z.1 • axis 0 + z.2 • axis 1 := by
    apply Prod.ext <;> simp [axis]
  have hm (z : Plane) : L z = z.1 • L (axis 0) + z.2 • L (axis 1) :=
    (congrArg L (hr z)).trans (by simp)
  rw [hm v, hm w]
  unfold cross
  simp only [Prod.fst_add, Prod.snd_add]
  change (v.1 * (L (axis 0)).1 + v.2 * (L (axis 1)).1) *
      (w.1 * (L (axis 0)).2 + w.2 * (L (axis 1)).2) -
      (v.1 * (L (axis 0)).2 + v.2 * (L (axis 1)).2) *
      (w.1 * (L (axis 0)).1 + w.2 * (L (axis 1)).1) = _
  ring

theorem density_positive (a x : Plane) : 0 < density a x := by
  apply abs_pos.mpr
  have hh := cross_map (fderiv ℝ (center 1 a) x) (frame a x 0) (frame a x 1)
  rw [frame_right_inverse, frame_right_inverse] at hh
  intro hn
  rw [hn, mul_zero] at hh
  norm_num [axis, cross] at hh

theorem ball_of_dot (x : Plane) (hx : dot x x ≤ 1) : ‖x‖ ≤ 1 := by
  rw [Prod.norm_def, max_le_iff]
  change |x.1| ≤ 1 ∧ |x.2| ≤ 1
  unfold dot at hx
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]

theorem traceDensity_continuous (u v : Plane) : Continuous (fun x => traceDensity 0 x u v) := by
  have hd (σ : ℝ) : Continuous (fun x => fderiv ℝ (center σ 0) x) :=
    (smooth_center σ 0).continuous_fderiv (by simp)
  have hf (i : Fin 2) : Continuous (fun x => frame 0 x i) := by
    unfold frame
    have hc := (smooth_center 1 0).continuous
    fun_prop
  have hv (w : Plane) (i j : Fin 2) :
      Continuous (fun x => variation 0 x w (frame 0 x i) (frame 0 x j)) := by
    simp_rw [variation_formula, sub_zero]
    have hh := smooth_coeff.continuous_fderiv (by simp)
    fun_prop
  have hρ : Continuous (density 0) := by
    unfold density cross
    fun_prop
  unfold traceDensity
  exact (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (hv u i j).mul (hv v i j)).mul hρ

theorem traceDensity_support (u v : Plane) : HasCompactSupport (fun x => traceDensity 0 x u v) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) 1)
  intro x hx
  apply Metric.mem_closedBall.mpr
  rw [dist_zero_right]
  by_contra! hn
  have hh : 1 < dot x x := lt_of_not_ge (fun h => not_le_of_gt hn (ball_of_dot x h))
  exact hx (by simp [traceDensity, variation_outside _ _ _ _ hh])

theorem traceDensity_integrable (u v : Plane) : Integrable (fun x => traceDensity 0 x u v) volume :=
  (traceDensity_continuous u v).integrable_of_hasCompactSupport (traceDensity_support u v)


theorem nontrivial_coeff : ∃ x : Plane, 1 < coeff 0 x (axis 0) (axis 0) := by
  let θ : ℝ → ℝ := fun r => angle (r, 0)
  have hs : ContDiff ℝ ∞ θ := by
    have hd : ContDiff ℝ ∞ (fun p : Plane => 1 - dot p p) := by unfold dot; fun_prop
    have hh : ContDiff ℝ ∞ angle := Real.smoothTransition.contDiff.comp hd
    exact hh.comp (by fun_prop)
  have hzero : θ 0 = 1 := by
    simp [θ, angle, dot, Real.smoothTransition.one_of_one_le]
  have hone : θ 1 = 0 := by
    simp [θ, angle, dot, Real.smoothTransition.zero_of_nonpos]
  have hθ := hs.differentiable (by simp)
  obtain ⟨r, hr, hderiv⟩ := exists_deriv_eq_slope θ (show (0 : ℝ) < 1 by norm_num)
    hs.continuous.continuousOn hθ.differentiableOn
  have hdr : deriv θ r = -1 := by simpa [hzero, hone] using hderiv
  have hrd : HasDerivAt θ (-1) r := hdr ▸ (hθ r).hasDerivAt
  have hp : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) (axis 0) r := by
    simpa [axis] using (hasDerivAt_id r).prodMk (hasDerivAt_const r (0 : ℝ))
  have hlin := ((smooth_center 1 0).differentiable (by simp) (r, 0)).hasFDerivAt.comp_hasDerivAt r hp
  have he : (center 1 0 ∘ (fun s : ℝ => (s, (0 : ℝ)))) =
      (fun s => (Real.cos (θ s) * s, Real.sin (θ s) * s)) := by
    funext s
    simp [center, twist, rot, θ]
  have htrig : HasDerivAt (fun s : ℝ => (Real.cos (θ s) * s, Real.sin (θ s) * s))
      (Real.cos (θ r) + r * Real.sin (θ r), Real.sin (θ r) - r * Real.cos (θ r)) r := by
    convert ((hrd.cos.mul (hasDerivAt_id r)).prodMk (hrd.sin.mul (hasDerivAt_id r))) using 1
    · rfl
    · apply Prod.ext <;> simp <;> ring
  rw [he] at hlin
  have hh := hlin.unique htrig
  refine ⟨(r, 0), ?_⟩
  rw [coeff, hh]
  unfold dot
  dsimp
  have hrpos : (0 : ℝ) < r := hr.1
  nlinarith only [Real.sin_sq_add_cos_sq (θ r), sq_pos_of_pos hrpos,
    congrArg (fun z : ℝ => z * r ^ 2) (Real.sin_sq_add_cos_sq (θ r))]

theorem variation_nonzero (u : Plane) (hu : u ≠ 0) :
    ∃ x : Plane, variation 0 x u (axis 0) (axis 0) ≠ 0 := by
  obtain ⟨x, hx⟩ := nontrivial_coeff
  let s : ℝ := (2 + ‖x‖) / ‖u‖
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hs : 0 < s := by dsimp [s]; positivity
  have hnorm : ‖s • u‖ = 2 + ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    exact div_mul_cancel₀ _ hupos.ne'
  have htriangle : ‖s • u‖ ≤ ‖x‖ + ‖x - s • u‖ := by
    have hh := norm_sub_le x (x - s • u)
    rwa [sub_sub_cancel] at hh
  have hsfar : 1 < dot (x - s • u) (x - s • u) := by
    by_contra! hb
    have hball := ball_of_dot _ hb
    linarith
  let f : ℝ → ℝ := fun t => coeff 0 (x - t • u) (axis 0) (axis 0)
  have hlin : ContDiff ℝ ∞ (fun t : ℝ => (x - t • u, (axis 0, axis 0))) := by fun_prop
  have hf : ContDiff ℝ ∞ f := smooth_coeff.comp hlin
  have hf₀ : 1 < f 0 := by simpa [f] using hx
  have hfs : f s = 1 := by
    change coeff 0 (x - s • u) (axis 0) (axis 0) = 1
    rw [coeff_outside 0 _ _ _ (by simpa using hsfar)]
    norm_num [dot, axis]
  obtain ⟨t, ht, hd⟩ := exists_deriv_eq_slope f hs hf.continuous.continuousOn
    (hf.differentiable (by simp)).differentiableOn
  refine ⟨x - t • u, ?_⟩
  have hcalc : variation 0 (x - t • u) u (axis 0) (axis 0) = deriv f t := by
    unfold variation
    have he : (fun r : ℝ => coeff (0 + r • u) (x - t • u) (axis 0) (axis 0)) =
        fun r => f (t + r) := by
      funext r
      rw [coeff_translation]
      dsimp [f]
      congr 1
      rw [add_smul]
      abel
    rw [he]
    have hh := ((hf.differentiable (by simp)) t).hasDerivAt
    have hh' : HasDerivAt f (deriv f t) (t + 0) := by simpa using hh
    have hc := (hh'.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add t))
    change HasDerivAt (fun r => f (t + r)) (deriv f t * 1) 0 at hc
    rw [mul_one] at hc
    exact hc.deriv
  rw [hcalc, hd, hfs]
  exact div_ne_zero (by linarith) (by simpa using hs.ne')


theorem coeff_smooth_center (x u v w : Plane) :
    ContDiff ℝ ∞ (fun t : ℝ => coeff (0 + t • u) x v w) := by
  have hh : (fun t : ℝ => coeff (0 + t • u) x v w) =
      (fun t => coeff 0 (x - (0 + t • u)) v w) :=
    funext (fun t => coeff_translation _ _ _ _)
  rw [hh]
  have h : ContDiff ℝ ∞ (fun t : ℝ => (x - (0 + t • u), (v, w))) := by fun_prop
  exact smooth_coeff.comp h

theorem traceDensity_nonneg (a x u : Plane) : 0 ≤ traceDensity a x u u := by
  apply mul_nonneg _ (density_positive a x).le
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

theorem traceDensity_pos_of_variation (x u : Plane)
    (hn : variation 0 x u (axis 0) (axis 0) ≠ 0) : 0 < traceDensity 0 x u u := by
  have hsome : ∃ i j : Fin 2, variation 0 x u (frame 0 x i) (frame 0 x j) ≠ 0 := by
    by_contra! hall
    let L := fderiv ℝ (center 1 0) x
    let p := (L (axis 0)).1
    let q := (L (axis 0)).2
    let e := frame 0 x 0
    let f := frame 0 x 1
    have hL : Function.Injective L := by
      have hh := inverse_fderiv 1 0 x
      have hi : LeftInverse (fderiv ℝ (center (-1) 0) (center 1 0 x)) L := fun v =>
        congrArg (fun g : Plane →L[ℝ] Plane => g v) hh
      exact hi.injective
    have hv : axis 0 = p • e + q • f := by
      apply hL
      rw [map_add, map_smul, map_smul]
      have h₁ : L e = axis 0 := frame_right_inverse 0 x 0
      have h₂ : L f = axis 1 := frame_right_inverse 0 x 1
      rw [h₁, h₂]
      apply Prod.ext <;> simp [axis, p, q]
    have hfun : (fun t : ℝ => coeff (0 + t • u) x (axis 0) (axis 0)) =
        fun t : ℝ =>
          p*p*coeff (0 + t • u) x e e + p*q*coeff (0 + t • u) x e f +
          q*p*coeff (0 + t • u) x f e + q*q*coeff (0 + t • u) x f f := by
      funext t
      nth_rw 1 2 [hv]
      simp only [coeff, map_add, map_smul, dot, Prod.fst_add, Prod.snd_add]
      dsimp
      ring
    have hh (v w : Plane) : HasDerivAt (fun t : ℝ => coeff (0 + t • u) x v w)
        (variation 0 x u v w) 0 :=
      ((coeff_smooth_center x u v w).differentiable (by simp) 0).hasDerivAt
    have hsum := ((((hh e e).const_mul (p*p)).add ((hh e f).const_mul (p*q))).add
      ((hh f e).const_mul (q*p))).add ((hh f f).const_mul (q*q))
    have hval : HasDerivAt (fun t : ℝ => coeff (0 + t • u) x (axis 0) (axis 0)) 0 0 := by
      rw [hfun]
      change HasDerivAt
        (fun t : ℝ => p*p*coeff (0 + t • u) x e e + p*q*coeff (0 + t • u) x e f +
          q*p*coeff (0 + t • u) x f e + q*q*coeff (0 + t • u) x f f) _ 0 at hsum
      simpa only [e, f, hall, mul_zero, add_zero] using hsum
    exact hn hval.deriv
  obtain ⟨i, j, hij⟩ := hsome
  apply mul_pos _ (density_positive 0 x)
  have hinner : 0 < ∑ k : Fin 2, variation 0 x u (frame 0 x i) (frame 0 x k) *
      variation 0 x u (frame 0 x i) (frame 0 x k) :=
    Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨j, Finset.mem_univ _, mul_self_pos.mpr hij⟩
  exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    ⟨i, Finset.mem_univ _, hinner⟩

theorem induced_positive (a u : Plane) (hu : u ≠ 0) :
    0 < induced a u u := by
  rw [induced_translation, induced]
  obtain ⟨x, hx⟩ := variation_nonzero u hu
  exact integral_pos_of_integrable_nonneg_nonzero (traceDensity_continuous _ _)
    (traceDensity_integrable _ _) (traceDensity_nonneg 0 · u)
    (traceDensity_pos_of_variation x u hx).ne'


theorem coeff_positive (a x v : Plane) (hv : v ≠ 0) : 0 < coeff a x v v := by
  unfold coeff
  let L := fderiv ℝ (center 1 a) x
  have hL : Function.Injective L := by
    have hh := inverse_fderiv 1 a x
    have hi : LeftInverse (fderiv ℝ (center (-1) a) (center 1 a x)) L := fun v =>
      congrArg (fun g : Plane →L[ℝ] Plane => g v) hh
    exact hi.injective
  have hn : L v ≠ 0 := fun he => hv (hL (he.trans L.map_zero.symm))
  change 0 < dot (L v) (L v)
  unfold dot
  by_contra! hh
  have h₁ : (L v).1 = 0 := by nlinarith [sq_nonneg (L v).1, sq_nonneg (L v).2]
  have h₂ : (L v).2 = 0 := by nlinarith [sq_nonneg (L v).1, sq_nonneg (L v).2]
  exact hn (Prod.ext h₁ h₂)

theorem metricFamily_injective : Function.Injective coeff := by
  intro a b hab
  by_contra hne
  let u := a - b
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨x, hx⟩ := nontrivial_coeff
  let h : Plane → ℝ := fun z => coeff 0 z (axis 0) (axis 0)
  have hperiod (z : Plane) : h z = h (z + u) := by
    have he := congrArg (fun m : Plane → Plane → Plane → ℝ =>
      m (z + a) (axis 0) (axis 0)) hab
    simp only [coeff_translation a (z + a), coeff_translation b (z + a)] at he
    dsimp only [h]
    simpa only [add_sub_cancel_right, u, add_sub_assoc] using he
  have hn (n : ℕ) : h x = h (x + (n : ℝ) • u) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, hperiod (x + (n : ℝ) • u)]
      congr 1
      push_cast
      rw [add_smul, one_smul, add_assoc]
  obtain ⟨n, hnlarge⟩ := exists_nat_gt ((1 + ‖x‖) / ‖u‖)
  let y := x + (n : ℝ) • u
  have hy : 1 < ‖y‖ := by
    have ht := norm_sub_le y x
    have he : y - x = (n : ℝ) • u := by dsimp [y]; abel
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)] at ht
    have hh := (div_lt_iff₀ hu).mp hnlarge
    linarith
  have hfar : 1 < dot y y := lt_of_not_ge (fun hh => (not_le_of_gt hy) (ball_of_dot y hh))
  have hone : h y = 1 := by
    change coeff 0 y (axis 0) (axis 0) = 1
    rw [coeff_outside 0 y _ _ (by simpa using hfar)]
    norm_num [dot, axis]
  have hcontr := (hn n).trans hone
  exact (ne_of_gt hx) hcontr


theorem metricFamily_continuous : Continuous coeff := by
  apply continuous_pi
  intro x
  apply continuous_pi
  intro v
  apply continuous_pi
  intro w
  have hh : (fun a : Plane => coeff a x v w) =
      (fun a => coeff 0 (x - a) v w) := funext (fun _ => coeff_translation _ _ _ _)
  rw [hh]
  have h : Continuous (fun a : Plane => (x - a, (v, w))) := by fun_prop
  exact smooth_coeff.continuous.comp h

theorem metricFamily_embedding : Topology.IsEmbedding coeff := by
  refine ⟨Topology.isInducing_iff_nhds.2 (fun a => ?_), metricFamily_injective⟩
  apply le_antisymm (Filter.map_le_iff_le_comap.mp metricFamily_continuous.continuousAt)
  intro s hs
  obtain ⟨O, hOs, hOo, ha⟩ := mem_nhds_iff.mp hs
  obtain ⟨x, hx⟩ := nontrivial_coeff
  let q := x + a
  let K := Metric.closedBall q 1
  let V : Set (Plane → Plane → Plane → ℝ) := {g | 1 < g q (axis 0) (axis 0)}
  have hVo : IsOpen V := by
    have hc : Continuous (fun g : Plane → Plane → Plane → ℝ => g q (axis 0) (axis 0)) := by fun_prop
    exact isOpen_lt continuous_const hc
  have hVa : coeff a ∈ V := by
    change 1 < coeff a q (axis 0) (axis 0)
    rwa [coeff_translation, show q - a = x by simp [q]]
  have hVK : ∀ b : Plane, coeff b ∈ V → b ∈ K := by
    intro b hb
    change 1 < coeff b q (axis 0) (axis 0) at hb
    apply Metric.mem_closedBall.mpr
    by_contra! hd
    have hh : 1 < dot (q - b) (q - b) := by
      by_contra! hc
      have hn := ball_of_dot (q - b) hc
      rw [dist_eq_norm, norm_sub_rev] at hd
      linarith
    rw [coeff_outside _ _ _ _ hh] at hb
    norm_num [dot, axis] at hb
  have hclosed : IsClosed (coeff '' (K \ O)) :=
    ((isCompact_closedBall q 1).diff hOo).image metricFamily_continuous |>.isClosed
  have hou : IsOpen (V \ coeff '' (K \ O)) := IsOpen.sdiff hVo hclosed
  have hau : coeff a ∈ V \ coeff '' (K \ O) := by
    refine ⟨hVa, ?_⟩
    rintro ⟨b, hb, he⟩
    exact hb.2 (metricFamily_injective he ▸ ha)
  refine Filter.mem_comap.mpr ⟨_, hou.mem_nhds hau, ?_⟩
  intro b hb
  change coeff b ∈ V \ coeff '' (K \ O) at hb
  apply hOs
  by_contra hnot
  exact hb.2 ⟨b, ⟨hVK b hb.1, hnot⟩, rfl⟩

theorem variation_detects_center (a u : Plane) (hu : u ≠ 0) :
    ∃ x : Plane, variation a x u (axis 0) (axis 0) ≠ 0 := by
  obtain ⟨x, hx⟩ := variation_nonzero u hu
  refine ⟨x + a, ?_⟩
  rwa [variation_translation, add_sub_cancel_right]

theorem induced_add (a u v w : Plane) :
    induced a (u + v) w = induced a u w + induced a v w := by
  simp only [induced_translation a]
  unfold induced
  have he (x p q : Plane) :
      variation 0 x (u + v) p q = variation 0 x u p q + variation 0 x v p q := by
    simp only [variation_formula]
    have h : (-(u + v), ((0 : Plane), (0 : Plane))) =
        (-u, ((0 : Plane), (0 : Plane))) + (-v, ((0 : Plane), (0 : Plane))) := by
      simp [add_comm]
    rw [h, map_add]
  have hsum : (fun x : Plane => traceDensity 0 x (u + v) w) =
      (fun x => traceDensity 0 x u w + traceDensity 0 x v w) := by
    funext x
    simp [traceDensity, he, add_mul, Finset.sum_add_distrib]
  rw [hsum, integral_add (traceDensity_integrable u w) (traceDensity_integrable v w)]

theorem induced_smul (a u v : Plane) (c : ℝ) :
    induced a (c • u) v = c * induced a u v := by
  simp only [induced_translation a]
  unfold induced
  have he (x p q : Plane) :
      variation 0 x (c • u) p q = c * variation 0 x u p q := by
    simp only [variation_formula]
    have h : (-(c • u), ((0 : Plane), (0 : Plane))) =
        c • (-u, ((0 : Plane), (0 : Plane))) := by
      simp [smul_neg]
    rw [h, map_smul, smul_eq_mul]
  have hsum : (fun x : Plane => traceDensity 0 x (c • u) v) =
      (fun x => c * traceDensity 0 x u v) := by
    funext x
    simp [traceDensity, he, mul_assoc, ← mul_add]
  rw [hsum, integral_const_mul]

theorem induced_symm (a u v : Plane) : induced a u v = induced a v u := by
  unfold induced
  congr 1
  funext x
  simp only [traceDensity, mul_comm (variation a x u _ _) (variation a x v _ _)]


theorem line_derivative (a u : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ => a + s • u) u t := by
  simpa using ((hasDerivAt_id t).smul_const u).const_add a

theorem line_unique (a u : Plane) (γ : ℝ → Plane) (h₀ : γ 0 = a)
    (hderiv : ∀ t : ℝ, HasDerivAt γ u t) :
    γ = fun t : ℝ => a + t • u := by
  exact eq_of_fderiv_eq (fun t => (hderiv t).differentiableAt)
    (fun t => (line_derivative a u t).differentiableAt)
    (fun t => (hderiv t).hasFDerivAt.fderiv.trans (line_derivative a u t).hasFDerivAt.fderiv.symm)
    0 (by simpa using h₀)

theorem curve_geodesic (a x v : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ => center 1 a (curve a x v s))
      (fderiv ℝ (center 1 a) x v) t := by
  simp only [curve_image]
  exact line_derivative _ _ _

theorem curve_unique (a x v : Plane) (γ : ℝ → Plane) (h₀ : γ 0 = x)
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => center 1 a (γ s))
      (fderiv ℝ (center 1 a) x v) t) : γ = curve a x v := by
  have hh := line_unique (center 1 a x) (fderiv ℝ (center 1 a) x v)
    (fun s : ℝ => center 1 a (γ s)) (congrArg (center 1 a) h₀) hderiv
  funext t
  have ht := congrFun hh t
  unfold curve
  rw [← ht, show center (-1) a (center 1 a (γ t)) = γ t from inv_center 1 a _]

theorem main_proof :
    (∀ (a : Plane) (σ : ℝ), ContDiff ℝ ∞ (center σ a) ∧
      ∀ x : Plane, center (-σ) a (center σ a x) = x ∧
        (1 ≤ dot (x - a) (x - a) → center σ a x = x)) ∧
    (ContDiff ℝ ∞ (fun p : Plane × (Plane × (Plane × Plane)) =>
      coeff p.1 p.2.1 p.2.2.1 p.2.2.2)) ∧
    Topology.IsEmbedding coeff ∧
    (∀ a x v : Plane, v ≠ 0 → 0 < coeff a x v v) ∧
    (∀ a u : Plane, u ≠ 0 → ∃ x : Plane, variation a x u (axis 0) (axis 0) ≠ 0) ∧
    (∀ a u v w : Plane, ∀ c : ℝ,
      induced a u v = induced 0 u v ∧
      induced a u v = induced a v u ∧
      induced a (u + v) w = induced a u w + induced a v w ∧
      induced a (c • u) v = c * induced a u v ∧
      (u ≠ 0 → 0 < induced a u u)) ∧
    (∀ a u : Plane,
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => a + s • u) u t) ∧
      ∀ γ : ℝ → Plane, γ 0 = a → (∀ t : ℝ, HasDerivAt γ u t) →
        γ = fun t : ℝ => a + t • u) ∧
    ∀ a x v : Plane,
      curve a x v 0 = x ∧ HasDerivAt (curve a x v) v 0 ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => center 1 a (curve a x v s))
        (fderiv ℝ (center 1 a) x v) t) ∧
      ∀ γ : ℝ → Plane, γ 0 = x →
        (∀ t : ℝ, HasDerivAt (fun s : ℝ => center 1 a (γ s))
          (fderiv ℝ (center 1 a) x v) t) → γ = curve a x v := by
  refine ⟨?_, ?_, metricFamily_embedding, coeff_positive, variation_detects_center, ?_, ?_, ?_⟩
  · intro a σ
    exact ⟨smooth_center σ a, fun x => ⟨inv_center σ a x, center_identity_outside σ a x⟩⟩
  · have h : ContDiff ℝ ∞ (fun p : Plane × (Plane × (Plane × Plane)) =>
        (p.2.1 - p.1, p.2.2)) := by fun_prop
    have he : (fun p : Plane × (Plane × (Plane × Plane)) => coeff p.1 p.2.1 p.2.2.1 p.2.2.2) =
        fun p => coeff 0 (p.2.1 - p.1) p.2.2.1 p.2.2.2 :=
      funext (fun p => coeff_translation p.1 p.2.1 p.2.2.1 p.2.2.2)
    rw [he]
    exact smooth_coeff.comp h
  · intro a u v w c
    exact ⟨induced_translation a u v, induced_symm a u v, induced_add a u v w,
      induced_smul a u v c, induced_positive a u⟩
  · intro a u
    exact ⟨line_derivative a u, line_unique a u⟩
  · intro a x v
    exact ⟨(curve_initial a x v).1, (curve_initial a x v).2,
      curve_geodesic a x v, curve_unique a x v⟩

end
end OMA.S_mo_337959

theorem OMA.solution : type_of% @OMA.S_mo_337959.main :=
  OMA.S_mo_337959.main_proof
