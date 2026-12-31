import OMAReductions.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1
import Mathlib

-- Step wp-hodge-conjecture.R3.H2.R3.H1.R1.H1.R1.H4: hypothesis H4 of reduction wp-hodge-conjecture.R3.H2.R3.H1.R1.H1.R1
-- Credit: @Zihanbubu
/-!
Smooth neighborhood retraction, H4 of #405135. Original statement #36594.

We use finite composition instead of constructing a normal bundle.
First obtain smoothness of the charts from the one-variable Cauchy
formula. Continuity of the directional derivatives gives C¹, then
differentiation under the integral makes the induction repeatable.

Compose each immersion with a linear splitting at the center to get a
square inverse function problem. Extend that local retraction by the
identity using a bump. Each such extension fixes X, so composing a
finite subcover gives the required map near the whole compact set.

Compactness proof adapted from #327251. Projective coordinates adapted
from #399891 and #110080. The chart return lemma and scaling calculations
are shared with my local proofs for H3 and H2 of #405115.
-/

open OMA.S_wp_hodge_conjecture
open Set Filter Topology Metric MeasureTheory Real

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

set_option maxHeartbeats 900000 in
private lemma paramDiff {a : E} {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (F : E → ℝ → ℂ) (G : E → ℝ → E →L[ℂ] ℂ)
    (c : ContinuousOn F.uncurry (closedBall a r ×ˢ univ))
    (d : ContinuousOn G.uncurry (closedBall a r ×ˢ univ))
    (h : ∀ y ∈ closedBall a r, ∀ t, HasFDerivAt (F · t) (G y t) y) :
    DifferentiableAt ℂ (fun x => ∫ t in 0..b, F x t) a := by
  have cf : ∀ y ∈ closedBall a r, Continuous (F y) := fun y hy =>
    c.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hy,trivial⟩)
  have cg : Continuous (G a) :=
    d.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨mem_closedBall_self hr.le,trivial⟩)
  have k := (isCompact_closedBall a r).prod (isCompact_Icc (a := (0:ℝ)) (b := b))
  obtain ⟨M,hm⟩ := k.exists_bound_of_continuousOn
    (d.mono (fun _ h => ⟨h.1,trivial⟩))
  simp_rw [intervalIntegral.integral_of_le hb.le]
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (Ioc 0 b)) (F := F) (F' := G) (bound := fun _ => M)
    (closedBall_mem_nhds a hr) ?_ ?_ cg.aestronglyMeasurable ?_ (integrable_const M) ?_).differentiableAt
  · exact (eventually_mem_set.mpr (closedBall_mem_nhds a hr)).mono fun y hy =>
      (cf y hy).aestronglyMeasurable
  · exact (cf a (mem_closedBall_self hr.le)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
    exact hm (y,t) ⟨hy,Ioc_subset_Icc_self ht⟩
  · exact Eventually.of_forall fun t y hy => h y hy t


omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
private lemma paramCont {a : E} {r b : ℝ} (hr : 0 < r)
    (F : E → ℝ → ℂ) (c : ContinuousOn F.uncurry (closedBall a r ×ˢ univ)) :
    ContinuousAt (fun x => ∫ t in 0..b, F x t) a := by
  let K := closedBall a r
  have cf' : Continuous (fun p : K × ℝ => F p.1.val p.2) := by
    let g : K × ℝ → E × ℝ := fun p => (p.1.val,p.2)
    have cg : Continuous g := by unfold g; fun_prop
    exact c.comp_continuous (f := g) cg (fun p => ⟨p.1.property,trivial⟩)
  have cr : ContinuousOn (fun x => ∫ t in 0..b, F x t) K :=
    continuousOn_iff_continuous_domRestrict.mpr
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (x : K) (t : ℝ) => F x.val t) cf' 0 b)
  exact cr.continuousAt (closedBall_mem_nhds a hr)

open Complex in
set_option maxHeartbeats 670000 in
private lemma dirCauchy {U : Set E} (ho : IsOpen U) {f : E → ℂ}
    (hf : DifferentiableOn ℂ f U) (v : E) (a : E) (ha : a ∈ U) :
    ContinuousAt (fun y => fderiv ℂ f y v) a ∧
    (ContinuousOn (fderiv ℂ f) U → DifferentiableAt ℂ (fun y => fderiv ℂ f y v) a) := by
  let P : E × ℂ → E := fun p => p.1 + p.2 • v
  have cp : Continuous P := by unfold P; fun_prop
  have nb : P ⁻¹' U ∈ 𝓝 (a,0) := cp.continuousAt.preimage_mem_nhds
    (ho.mem_nhds (show P (a,0) ∈ U by simpa [P] using ha))
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nb
  have inside : ∀ y ∈ closedBall a r, ∀ z ∈ closedBall (0:ℂ) r, y + z • v ∈ U := by
    intro y hy z hz
    change P (y,z) ∈ U
    apply sub (a := (y,z))
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le hy hz
  let M := circleMap 0 r
  let w := fun t : ℝ => (M t * I) * (1 / (M t)^2)
  let T : E × ℝ → E := fun p => p.1 + M p.2 • v
  have cm : Continuous M := by unfold M; fun_prop
  have cw : Continuous w := by
    have nz : ∀ t, M t ^ 2 ≠ 0 := fun _ => pow_ne_zero _ (circleMap_ne_center hr.ne')
    exact (cm.mul continuous_const).mul (continuous_const.div (cm.pow 2) nz)
  have ct : Continuous T := by exact continuous_fst.add ((cm.comp continuous_snd).smul continuous_const)
  have tm : MapsTo T (closedBall a r ×ˢ univ) U :=
    fun p h => inside _ h.1 _ (sphere_subset_closedBall (circleMap_mem_sphere 0 hr.le _))
  let F := fun (y : E) t => w t • f (T (y,t))
  have cf : ContinuousOn F.uncurry (closedBall a r ×ˢ univ) :=
    (cw.comp continuous_snd).continuousOn.smul (hf.continuousOn.comp ct.continuousOn tm)
  let J := fun y => ∫ t in (0:ℝ)..2*Real.pi, F y t
  have eq : (fun y => fderiv ℂ f y v) =ᶠ[𝓝 a]
      fun y => (2 * Real.pi * I)⁻¹ • J y := by
    filter_upwards [closedBall_mem_nhds a hr] with y hy
    let l : ℂ → E := fun z => y + z • v
    have dl : Differentiable ℂ l := by unfold l; fun_prop
    have onl : DifferentiableOn ℂ (f ∘ l) (closedBall 0 r) :=
      hf.comp dl.differentiableOn (fun z hz => inside y hy z hz)
    have jy : J y = (2 * Real.pi * I) • deriv (f ∘ l) 0 := by
      rw [← onl.deriv_eq_smul_circleIntegral hr]
      simp only [J,F,w,T,M,l,Function.comp_apply,circleIntegral,deriv_circleMap,
        sub_zero,smul_smul]
    have dl0 : HasDerivAt l v 0 := by
      simpa only [l,one_smul] using (((hasDerivAt_id' (𝕜 := ℂ) 0).smul_const v).const_add y)
    have d := hf.differentiableAt (ho.mem_nhds (inside y hy 0 (mem_closedBall_self hr.le)))
    have dd := (show DifferentiableAt ℂ f (l 0) from d).hasFDerivAt.comp_hasDerivAt 0 dl0
    rw [jy,inv_smul_smul₀ (by exact mul_ne_zero (mul_ne_zero two_ne_zero
      (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero),dd.deriv]
    simp [l]
  have cJ : ContinuousAt J a := paramCont (b := 2*Real.pi) hr F cf
  refine ⟨((continuousAt_const (y := (2 * Real.pi * I)⁻¹)).smul cJ).congr eq.symm,?_⟩
  intro cd
  let G := fun (y : E) t => w t • fderiv ℂ f (T (y,t))
  have cg : ContinuousOn G.uncurry (closedBall a r ×ˢ univ) :=
    (cw.comp continuous_snd).continuousOn.smul (cd.comp ct.continuousOn tm)
  have dj : DifferentiableAt ℂ J a := by
    refine paramDiff hr (by positivity) F G cf cg ?_
    intro y hy t
    have dy := hf.differentiableAt (ho.mem_nhds (@tm (y,t) ⟨hy,trivial⟩))
    have d : HasFDerivAt (fun x => T (x,t)) (ContinuousLinearMap.id ℂ E) y :=
      (hasFDerivAt_id y).add_const (M t • v)
    exact (dy.hasFDerivAt.comp y d).const_smul (w t)
  exact (dj.const_smul ((2 * Real.pi * I)⁻¹)).congr_of_eventuallyEq eq

private lemma holoC1 {U : Set E} (ho : IsOpen U) {f : E → ℂ}
    (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ 1 f U := by
  rw [show (1 : WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen ho]
  refine ⟨hf,by simp,contDiffOn_clm_apply.mpr ?_⟩
  intro v
  exact contDiffOn_zero.mpr fun a ha => (dirCauchy ho hf v a ha).1.continuousWithinAt

private lemma holoCk {U : Set E} (ho : IsOpen U) (k : ℕ) {f : E → ℂ}
    (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ k f U := by
  induction k generalizing f with
  | zero => exact contDiffOn_zero.mpr hf.continuousOn
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨hf,by simp,contDiffOn_clm_apply.mpr ?_⟩
    intro v
    have cd := (holoC1 ho hf).continuousOn_fderiv_of_isOpen ho le_rfl
    exact ih fun a ha => ((dirCauchy ho hf v a ha).2 cd).differentiableWithinAt


open scoped ContDiff
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

-- A fixed splitting of the differential at a gives an ordinary square
-- inverse function problem. Invertibility remains open on a full patch.
set_option maxHeartbeats 850000 in
private lemma retractGerm {U : Set E} {a : E} (ou : IsOpen U) (ha : a ∈ U)
    (g : E → F) (hg : ContDiffOn ℝ ∞ g U)
    (hi : Function.Injective (fderiv ℝ g a))
    (X : Set F) (gx : MapsTo g U X)
    (near : ∀ S ∈ 𝓝 a, ∀ᶠ y in 𝓝 (g a), y ∈ X → ∃ u ∈ S, g u = y) :
    ∃ p : F → F, ∀ᶠ y in 𝓝 (g a), ContDiffAt ℝ ∞ p y ∧ p y ∈ X ∧ (y ∈ X → p y = y) := by
  obtain ⟨L,hL⟩ := (fderiv ℝ g a).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let l := L.toContinuousLinearMap
  let f := l ∘ g
  have hf : ContDiffOn ℝ ∞ f U := l.contDiff.comp_contDiffOn hg
  have fa := hf.contDiffAt (ou.mem_nhds ha)
  have one : (1 : WithTop ℕ∞) ≤ ∞ := by exact WithTop.coe_le_coe.mpr le_top
  have nz : (∞ : WithTop ℕ∞) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one one)
  have hd : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) a := by
    have dd := ((hg.contDiffAt (ou.mem_nhds ha)).differentiableAt nz).hasFDerivAt
    have comp := (l.hasFDerivAt.comp a dd)
    have eq : l.comp (fderiv ℝ g a) = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) := by
      ext x
      exact DFunLike.congr_fun hL x
    rwa [eq] at comp
  let e := fa.toOpenPartialHomeomorph f hd nz
  have ae : a ∈ e.source := fa.mem_toOpenPartialHomeomorph_source hd nz
  have atg : f a ∈ e.target := e.map_source ae
  have cf := (hf.continuousOn_fderiv_of_isOpen ou one).continuousAt (ou.mem_nhds ha)
  have iv : ∀ᶠ z in 𝓝 a, fderiv ℝ f z ∈ range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E) :=
    cf.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨_,hd.fderiv.symm⟩)
  have tend : Tendsto (fun y => e.symm (l y)) (𝓝 (g a)) (𝓝 a) := by
    have ce := (e.symm.continuousAt atg).tendsto.comp (l.continuous.tendsto (g a))
    change Tendsto _ _ (𝓝 (e.symm (e a))) at ce
    rwa [e.left_inv ae] at ce
  refine ⟨fun y => g (e.symm (l y)),?_⟩
  filter_upwards [near e.source (e.open_source.mem_nhds ae),
    tend.eventually iv,tend (ou.mem_nhds ha),
    l.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds atg)] with y ny inv uy ty
  refine ⟨?_,gx uy,?_⟩
  · obtain ⟨A,hA⟩ := inv
    have df := hf.contDiffAt (ou.mem_nhds uy)
    have d : HasFDerivAt e (A : E →L[ℝ] E) (e.symm (l y)) := by
      rw [hA]; exact (df.differentiableAt nz).hasFDerivAt
    have ds : ContDiffAt ℝ ∞ e.symm (l y) := e.contDiffAt_symm ty d df
    exact (hg.contDiffAt (ou.mem_nhds uy)).comp y (ds.comp y l.contDiff.contDiffAt)
  intro hy
  obtain ⟨z,hz,rfl⟩ := ny hy
  exact congrArg g (e.left_inv hz)
end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

-- Extend one local retraction by the identity outside a compact ball.
private lemma extendPatch {X : Set E} {a : E} (p : E → E)
    (h : ∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞ p y ∧ p y ∈ X ∧ (y ∈ X → p y = y)) :
    ∃ R : E → E, ContDiff ℝ ∞ R ∧ (∀ y ∈ X, R y = y) ∧
      ∀ᶠ z in 𝓝 a, R z ∈ X := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let b : ContDiffBump a := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let R := fun y => y + b y • (p y - y)
  refine ⟨R,?_,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ closedBall a r
    · exact contDiffAt_id.add (b.contDiffAt.smul ((hs hy).1.sub contDiffAt_id))
    · apply (contDiffAt_id (𝕜 := ℝ) (x := y)).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
      have le : r ≤ dist z a := le_of_not_ge (show ¬dist z a ≤ r from hz)
      simp [R,b.zero_of_le_dist (show b.rOut ≤ dist z a from le)]
  · intro y hy
    by_cases hb : y ∈ closedBall a r
    · simp [R,(hs hb).2.2 hy]
    · have le : r ≤ dist y a := le_of_not_ge (show ¬dist y a ≤ r from hb)
      simp [R,b.zero_of_le_dist (show b.rOut ≤ dist y a from le)]
  · filter_upwards [b.eventuallyEq_one,h] with y hy hpy
    simpa [R,show b y = 1 from hy] using hpy.2.1

-- Composition preserves exact retraction on every earlier patch.
private lemma patchCover {X : Set E} (c : IsCompact X)
    (h : ∀ a ∈ X, ∃ p : E → E,
      ∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞ p y ∧ p y ∈ X ∧ (y ∈ X → p y = y)) :
    ∃ (R : C(E,E)) (r : ℝ), 0 < r ∧
      (∀ m : ℕ, ContDiff ℝ m R) ∧ (∀ x ∈ X, R x = x) ∧
      (∀ x ∈ X, ∀ y, dist y x < 4*r → R y ∈ X) ∧
    ∃ (m : ℕ) (u : Fin m → E),
      (∀ i, u i ∈ X) ∧ (∀ x ∈ X, ∃ i, dist (u i) x < r) := by
  classical
  have hh : ∀ x : X, ∃ R : E → E, ContDiff ℝ ∞ R ∧ (∀ y ∈ X, R y = y) ∧
      ∀ᶠ z in 𝓝 x.val, R z ∈ X := by
    intro x
    obtain ⟨p,hp⟩ := h _ x.property
    exact extendPatch p hp
  choose R hr fix nbr using hh
  let V := fun x => interior (R x ⁻¹' X)
  obtain ⟨T,hT⟩ := c.elim_finite_subcover V (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (nbr ⟨x,hx⟩)⟩)
  have all : ∀ t : Finset X, ∃ f : E → E, ContDiff ℝ ∞ f ∧ (∀ x ∈ X, f x = x) ∧
      ∀ x ∈ X, x ∈ ⋃ i ∈ t, V i → ∀ᶠ y in 𝓝 x, f y ∈ X := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨id,contDiff_id,fun _ _ => rfl,by simp⟩
    | @insert a t _ ih =>
      obtain ⟨f,df,hf,loc⟩ := ih
      refine ⟨f ∘ R a,df.comp (hr a),fun x hx => by simp [fix a x hx,hf x hx],?_⟩
      intro x hx hxx
      rw [Finset.set_biUnion_insert] at hxx
      rcases hxx with ha | ht
      · filter_upwards [isOpen_interior.mem_nhds ha] with y hy
        have hy' : R a y ∈ X := interior_subset (s := R a ⁻¹' X) hy
        rw [Function.comp_apply,hf _ hy']; exact hy'
      · have ct : Tendsto (R a) (𝓝 x) (𝓝 x) := by
          simpa only [fix a x hx] using ((hr a).continuous.tendsto x)
        exact ct.eventually (loc x hx ht)
  obtain ⟨f,df,fx,hf⟩ := all T
  obtain ⟨δ,hδ,sub⟩ := c.exists_thickening_subset_open
    (isOpen_interior (s := f ⁻¹' X))
    (fun x hx => mem_interior_iff_mem_nhds.mpr (hf x hx (hT hx)))
  have hr' : 0 < δ / 4 := by positivity
  refine ⟨⟨f,df.continuous⟩,δ/4,hr',fun m => df.of_le (WithTop.coe_le_coe.mpr le_top),fx,?_,?_⟩
  · intro x hx y hxy
    exact interior_subset (s := f ⁻¹' X) (sub (mem_thickening_iff.mpr ⟨x,hx,by linarith⟩))
  obtain ⟨T,tX,ft,cov⟩ := c.finite_cover_balls hr'
  let _ := ft.fintype
  let e := (Fintype.equivFin T).symm
  refine ⟨_,fun i => (e i).val,fun i => tX (e i).property,?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (cov hx)
  obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
  refine ⟨i,?_⟩
  change dist (e i).val x < δ / 4
  rw [hi,dist_comm]
  exact hxy
end


private lemma normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

private lemma eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

private lemma cont_proj {n : ℕ} {z : Fin (n+1) → ℂ} (nz : z ≠ 0) : ContinuousAt projPt z := by
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

private lemma projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']



-- Compactness argument from the R2.H3.R1.H2.R1 reduction.
private lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  exact (cont_proj nz).continuousWithinAt

variable {n m : ℕ}
private lemma returnsToChart {D V : Set (HSpace n)} {U : Set (HChartSpace m)}
    {g : HChartSpace m → HSpace n} {h : HSpace n → HChartSpace m}
    (hv : IsOpen V) (hg : g '' U = D ∩ V)
    (hh : ContinuousOn h (D ∩ V)) (hi : ∀ u ∈ U, h (g u) = u)
    {a : HChartSpace m} (ha : a ∈ U)
    {R : Set (HChartSpace m)} (hr : R ∈ 𝓝 a) :
    ∀ᶠ y in 𝓝 (g a), y ∈ D → ∃ u ∈ R, g u = y := by
  have he : g a ∈ D ∩ V := hg ▸ mem_image_of_mem g ha
  have hh' : ∀ᶠ y in 𝓝[D ∩ V] (g a), h y ∈ R :=
    (hh _ he).eventually (show R ∈ 𝓝 (h (g a)) by rwa [hi a ha])
  rw [eventually_nhdsWithin_iff] at hh'
  filter_upwards [hh',hv.mem_nhds he.2] with y hy hy' hd
  have e : y ∈ D ∩ V := ⟨hd,hy'⟩
  have r := hy e
  rw [← hg] at e
  obtain ⟨u,hu,rfl⟩ := e
  rw [hi u hu] at r
  exact ⟨u,r,rfl⟩


private lemma projSmooth {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ projPt z := by
  apply contDiffAt_pi.mpr
  intro ij
  have d (j : Fin (n+1)) : ContDiffAt ℝ ∞ (fun x : Fin (n+1) → ℂ => x j) z := by fun_prop
  have e (j : Fin (n+1)) : ContDiffAt ℝ ∞ (fun x : Fin (n+1) → ℂ => star (x j)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z (d j)
  have ds : ContDiffAt ℝ ∞ (fun x : Fin (n+1) → ℂ => ∑ i, x i * star (x i)) z :=
    ContDiffAt.sum (f := fun i (x : Fin (n+1) → ℂ) => x i * star (x i))
      fun i _ => (d i).mul (e i)
  simp only [projPt,div_eq_mul_inv]
  exact ((d ij.1).mul (e ij.2)).mul (ds.inv (normSum_ne_zero' hz))

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1.H4 := by
  intro n d X sm
  refine patchCover (projective_compact sm.1) ?_
  intro x hx
  obtain ⟨U,V,g,h,⟨ou,dg,hg⟩,ov,hv,he,hh,hi,di⟩ := sm.2.2 x hx
  obtain ⟨a,ha,rfl⟩ : ∃ a ∈ U, projPt (g a) = x := by
    change x ∈ (fun u => projPt (g u)) '' U
    rw [he]; exact ⟨hx,hv⟩
  have hol : ContDiffOn ℂ ∞ g U := by
    refine contDiffOn_pi.mpr fun j => contDiffOn_infty.mpr fun k => ?_
    exact holoCk ou k (differentiableOn_pi.mp dg j)
  have smooth : ContDiffOn ℝ ∞ (fun u => projPt (g u)) U := by
    intro u hu
    exact ((projSmooth (hg u hu).1).comp u
      ((hol.restrict_scalars ℝ).contDiffAt (ou.mem_nhds hu))).contDiffWithinAt
  exact retractGerm ou ha _ smooth (di a ha) X (fun u hu => (hg u hu).2)
    (fun _ hS => returnsToChart ov he hh hi ha hS)
