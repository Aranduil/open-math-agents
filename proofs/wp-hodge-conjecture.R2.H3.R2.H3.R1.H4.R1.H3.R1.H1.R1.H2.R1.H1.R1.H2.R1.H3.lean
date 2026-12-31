import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# A single submersion chart suffices for target containment

Use the algebraic analytic section over the base with i adjoined. The
allowed shifts then contain Gaussian rationals, dense in the complex
plane. Pull back through a local submersion and use the regular formulas
to propagate containment throughout the connected smooth source.

The section and conjugate tuple arguments are adapted from @drdedge.
Source: https://github.com/drdedge/open-math-agents/blob/2eea21bb0a7de00af343fead67a60ac43301018c/proofs/wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H1.lean
-/
section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
open scoped ContDiff
namespace Orbit
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H3. Credit: @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R2.H1.R1.H1.R2.H2.lean#L1447-L1475
-- Denominator and rescaling calculations from @chrisneeley.
-- Compactness and projection use @AnilAlapati, @matthewalbert-tech,
-- @tharunekam and @Baseball6438, as adapted in @William7743's R3.H2.R3.
-- Source: https://github.com/William7743/open-math-agents/blob/eea7a592933f874ddfc030b5a67373a6abb65e52/reductions/wp-hodge-conjecture.R3.H2.R3.lean
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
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

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

variable {n d : ℕ}
noncomputable def coord (k : Fin (n+1)) (x : HSpace n) (i : Fin (n+1)) : ℂ :=
  x (i,k) / x (k,k)

lemma diagonal {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    projPt z (k,k) ≠ 0 := by
  have nz : z ≠ 0 := fun h => hk (congrFun h k)
  exact div_ne_zero (mul_ne_zero hk (star_ne_zero.mpr hk)) (normSum_ne_zero' nz)

lemma normalize {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    coord k (projPt z) = (z k)⁻¹ • z := by
  have nz : z ≠ 0 := fun h => hk (congrFun h k)
  have nd := normSum_ne_zero' nz
  have ns := star_ne_zero.mpr hk
  funext i
  change (z i * star (z k) / _) / (z k * star (z k) / _) = (z k)⁻¹ * z i
  field_simp

lemma normalize_point {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    projPt (coord k (projPt z)) = projPt z := by
  rw [normalize hk,projPt_smul _ (inv_ne_zero hk)]

lemma nonzero_at {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (h : projPt z (k,k) ≠ 0) :
    z k ≠ 0 := by
  intro e
  apply h
  simp [projPt,e]

-- Real differentiability uses the coordinate calculation in
-- RouteEight.TaylorRead.projective_analytic.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R3.H2.R2.H2.R2.H2.lean#L1325-L1339
lemma projector_diff {z : Fin (n+1) → ℂ} (nz : z ≠ 0) :
    DifferentiableAt ℝ projPt z := by
  apply differentiableAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j) z :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) j).differentiableAt
  have h (j k : Fin (n+1)) :
      DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j * star (a k)) z :=
    (e j).mul (Complex.conjCLE.differentiableAt.comp z (e k))
  have d : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => ∑ j, a j * star (a j)) z :=
    DifferentiableAt.fun_sum fun j _ => h j j
  simp only [projPt,div_eq_mul_inv]
  exact (h i.1 i.2).mul (d.inv (normSum_ne_zero' nz))

lemma chart_proj {g : HChartSpace d → Fin (n+1) → ℂ}
    {x : HChartSpace d} (hg : DifferentiableAt ℂ g x) (nz : g x ≠ 0) :
    DifferentiableAt ℝ (projPt ∘ g) x :=
  (projector_diff nz).comp x (hg.restrictScalars ℝ)

-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2. Credit: @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R2.H1.R1.H1.R2.H2.lean#L1447-L1532
-- Compactness and scaling proof from @chrisneeley.
variable {m n a : ℕ}
-- Compactness and projection use @AnilAlapati, @matthewalbert-tech,
-- @tharunekam and @Baseball6438, as adapted in @William7743's R3.H2.R3.
-- Source: https://github.com/William7743/open-math-agents/blob/eea7a592933f874ddfc030b5a67373a6abb65e52/reductions/wp-hodge-conjecture.R3.H2.R3.lean

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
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
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

/-- All nonzero representatives in the same projector fibre are proportional. -/
lemma proportional {z w : Fin (n+1) → ℂ} (_hz : z ≠ 0) (hw : w ≠ 0)
    (eq : projPt z = projPt w) : ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨k,hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have nk : z k ≠ 0 := nonzero_at (eq.symm ▸ diagonal hk)
  have e := congrArg (coord k) eq
  rw [normalize nk,normalize hk] at e
  exact ⟨z k * (w k)⁻¹,mul_ne_zero nk (inv_ne_zero hk),by
    rw [mul_smul,← e,smul_inv_smul₀ nk]⟩

open Filter Topology Metric Set OMA.S_wp_hodge_conjecture MvPolynomial
section
variable {a m : ℕ} {X : Set (HSpace m)}

def cone (X : Set (HSpace m)) : Set (Fin (m+1) → ℂ) := {x | x ≠ 0 ∧ projPt x ∈ X}

lemma chart (sx : SmoothProj m a X) {z : HSpace m} (hz : z ∈ X) :
    ∃ (u : HChartSpace a) (ε : ℝ) (g : HChartSpace a → Fin (m+1) → ℂ),
      HolLiftInto X (ball u ε) g ∧
      ∀ᶠ y in 𝓝 z, y ∈ X → ∃ t ∈ ball u ε, projPt (g t) = y := by
  obtain ⟨W,V,g,h,hg,op,hv,im,inv,e,_⟩ := sx.2.2 z hz
  have hw : h z ∈ W := by
    obtain ⟨x,hx,rfl⟩ := (show z ∈ (fun x => projPt (g x)) '' W by rw [im]; exact ⟨hz,hv⟩)
    rwa [e x hx]
  obtain ⟨ε,hε,sub⟩ := isOpen_iff.mp hg.1 _ hw
  have ret := eventually_nhdsWithin_iff.mp
    ((inv z ⟨hz,hv⟩).tendsto.eventually (show ∀ᶠ y in 𝓝 (h z), y ∈ ball (h z) ε from ball_mem_nhds _ hε))
  refine ⟨h z,ε,g,⟨isOpen_ball,hg.2.1.mono sub,fun x hx => hg.2.2 x (sub hx)⟩,?_⟩
  filter_upwards [ret,op.mem_nhds hv] with y hy vy xy
  obtain ⟨u,hu,eu⟩ := (show y ∈ (fun x => projPt (g x)) '' W by rw [im]; exact ⟨xy,vy⟩)
  refine ⟨u,?_,eu⟩
  have hh := hy ⟨xy,vy⟩
  rwa [← eu,e u hu] at hh

lemma diff_eval (B : MvPolynomial (Fin (m+1)) ℂ) :
    Differentiable ℂ (fun x => eval x B) := by
  induction B using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiable_const _
  | add x y dx dy => simp only [map_add]; exact dx.add dy
  | mul_X x i dx => simp only [map_mul,eval_X]; exact dx.mul (differentiable_apply i)

lemma continue_ball {u v y : HChartSpace a} {ε : ℝ}
    {f : HChartSpace a → ℂ} (df : DifferentiableOn ℂ f (ball u ε))
    (hv : v ∈ ball u ε) (hy : y ∈ ball u ε) (h : ∀ᶠ x in 𝓝 v, f x = 0) :
    f y = 0 := by
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight (y-v)
  let l := fun t => v + L t
  let U := l ⁻¹' ball u ε
  have dl : Differentiable ℂ l := (differentiable_const v).add L.differentiable
  have o : IsOpen U := isOpen_ball.preimage dl.continuous
  have cv : Convex ℝ U := by
    let A : ℂ →ᵃ[ℝ] HChartSpace a :=
      (AffineMap.const ℝ ℂ v) + ((L.restrictScalars ℝ).toLinearMap.toAffineMap)
    exact (convex_ball u ε).affine_preimage A
  have e : l 0 = v := by simp [l]
  have r : l 1 = y := by simp [l,L]
  have hu : (0 : ℂ) ∈ U := show l 0 ∈ ball u ε by rwa [e]
  have hy' : (1 : ℂ) ∈ U := show l 1 ∈ ball u ε by rwa [r]
  have d : DifferentiableOn ℂ (f ∘ l) U := df.comp dl.differentiableOn (fun _ h => h)
  have b : (f ∘ l) =ᶠ[𝓝 0] fun _ => 0 :=
    (dl.continuous.tendsto 0).eventually (show ∀ᶠ y in 𝓝 (l 0), f y = 0 by rwa [e])
  have z := (d.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      cv.isPreconnected hu b hy'
  simpa only [Function.comp_apply,r] using z

def vanishes (B : MvPolynomial (Fin (m+1)) ℂ) (x : HSpace m) : Prop :=
  ∀ z, z ≠ 0 → projPt z = x → eval z B = 0

lemma unique_chart {u v : HChartSpace a} {ε : ℝ} {g : HChartSpace a → Fin (m+1) → ℂ}
    (hg : HolLiftInto X (ball u ε) g)
    {B : MvPolynomial (Fin (m+1)) ℂ} (hv : v ∈ ball u ε)
    (h : ∀ᶠ t in 𝓝 v, vanishes B (projPt (g t))) :
    ∀ y ∈ ball u ε, vanishes B (projPt (g y)) := by
  intro y hy z nz ez
  obtain ⟨c,nc,rfl⟩ := proportional nz (hg.2.2 y hy).1 ez
  have d : DifferentiableOn ℂ (fun t => eval (c • g t) B) (ball u ε) :=
    (diff_eval B).comp_differentiableOn (hg.2.1.const_smul c)
  apply continue_ball d hv hy
  filter_upwards [h,hg.1.mem_nhds hv] with t ht htm
  exact ht _ (smul_ne_zero nc (hg.2.2 t htm).1) (projPt_smul _ nc)

def region (X : Set (HSpace m)) (B : MvPolynomial (Fin (m+1)) ℂ) :=
  {x | ∀ᶠ y in 𝓝 x, y ∈ X → vanishes B y}

lemma region_all (sx : SmoothProj m a X) {B : MvPolynomial (Fin (m+1)) ℂ}
    (non : (X ∩ region X B).Nonempty) : X ⊆ region X B := by
  have op : IsOpen (region X B) := isOpen_setOfPred_eventually_nhds
  have closed : X ∩ closure (X ∩ region X B) ⊆ region X B := by
    rintro x ⟨hx,cl⟩
    obtain ⟨u,ε,g,hg,near⟩ := chart sx hx
    obtain ⟨y,hy,xy,ry⟩ := mem_closure_iff_nhds.mp cl _ near
    obtain ⟨v,hv,ev⟩ := hy xy
    have cv := (chart_proj (hg.2.1.differentiableAt (hg.1.mem_nhds hv)) (hg.2.2 v hv).1).continuousAt
    have loc : ∀ᶠ t in 𝓝 v, vanishes B (projPt (g t)) := by
      have rv : projPt (g v) ∈ region X B := ev.symm ▸ ry
      filter_upwards [cv.eventually (show ∀ᶠ z in 𝓝 (projPt (g v)), z ∈ X → vanishes B z from rv),
        hg.1.mem_nhds hv] with t ht hu
      exact ht (hg.2.2 t hu).2
    change ∀ᶠ y in 𝓝 x, y ∈ X → vanishes B y
    filter_upwards [near] with w hw xw
    obtain ⟨t,ht,rfl⟩ := hw xw
    exact unique_chart hg hv loc t ht
  intro x hx
  by_contra nh
  let V := (closure (X ∩ region X B))ᶜ
  have sub : X ⊆ region X B ∪ V := fun y hy => or_iff_not_imp_right.mpr
    (fun ny => closed ⟨hy,not_not.mp ny⟩)
  obtain ⟨y,hy,ry,ny⟩ := sx.2.1.2 _ _ op isClosed_closure.isOpen_compl sub non
    ⟨x,hx,fun h => nh (closed ⟨hx,h⟩)⟩
  exact ny (subset_closure ⟨hy,ry⟩)

lemma lift_vanish {z : Fin (m+1) → ℂ} (hz : z ∈ cone X)
    {B : MvPolynomial (Fin (m+1)) ℂ} (h : ∀ᶠ w in 𝓝 z, w ∈ cone X → eval w B = 0) :
    vanishes B (projPt z) := by
  intro w nw ew
  obtain ⟨c,_,rfl⟩ := proportional nw hz.1 ew
  let L := fun t : ℂ => t • z
  have d : Differentiable ℂ L := ((ContinuousLinearMap.id ℂ ℂ).smulRight z).differentiable
  have e : L 1 = z := one_smul _ _
  have zero : (fun t => eval (L t) B) =ᶠ[𝓝 1] fun _ => 0 := by
    have loc : ∀ᶠ w in 𝓝 (L 1), w ∈ cone X → eval w B = 0 := by rwa [e]
    filter_upwards [(d.continuous.tendsto 1).eventually loc,
      (continuousAt_id (x := (1 : ℂ))).eventually_ne one_ne_zero] with t ht nt
    exact ht ⟨smul_ne_zero nt hz.1,(projPt_smul z nt).symm ▸ hz.2⟩
  have a := (((diff_eval B).comp d).differentiableOn.analyticOnNhd isOpen_univ)
  exact a.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
    (mem_univ 1) zero (mem_univ c)

lemma propagate (sx : SmoothProj m a X) {z : Fin (m+1) → ℂ} (hz : z ∈ cone X)
    {B : MvPolynomial (Fin (m+1)) ℂ} (h : ∀ᶠ w in 𝓝 z, w ∈ cone X → eval w B = 0) :
    ∀ w ∈ cone X, eval w B = 0 := by
  obtain ⟨u,ε,g,hg,near⟩ := chart sx hz.2
  obtain ⟨v,hv,ev⟩ := near.self_of_nhds hz.2
  obtain ⟨c,nc,ec⟩ := proportional hz.1 (hg.2.2 v hv).1 ev.symm
  have cg : ContinuousAt (fun y => c • g y) v :=
    (hg.2.1.differentiableAt (hg.1.mem_nhds hv)).continuousAt.const_smul c
  have loc : ∀ᶠ t in 𝓝 v, vanishes B (projPt (g t)) := by
    have ss := h.eventually_nhds
    rw [ec] at ss
    filter_upwards [cg.eventually ss,hg.1.mem_nhds hv] with t ht hu
    rw [← projPt_smul (g t) nc]
    exact lift_vanish ⟨smul_ne_zero nc (hg.2.2 t hu).1,(projPt_smul _ nc).symm ▸ (hg.2.2 t hu).2⟩ ht
  have mem : projPt z ∈ region X B := by
    change ∀ᶠ y in 𝓝 (projPt z), y ∈ X → vanishes B y
    filter_upwards [near] with w hw xw
    obtain ⟨t,ht,rfl⟩ := hw xw
    exact unique_chart hg hv loc t ht
  intro w hw
  have r : ∀ᶠ y in 𝓝 (projPt w), y ∈ X → vanishes B y := region_all sx ⟨_,hz.2,mem⟩ hw.2
  exact r.self_of_nhds hw.2 w hw.1 rfl

end
open MvPolynomial

theorem mapsTo {m n d : ℕ} {M : Set (HSpace m)} {F : C(HSpace m,HSpace n)}
    {X : Set (HSpace n)} {z : HSpace m} (sm : SmoothProj m d M)
    (hx : ProjAlg n X)
    (reg : ∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ M →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
      (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
      ∀ w, w ≠ 0 → projPt w ∈ M → (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
        projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w))
    (hz : z ∈ M) (h : ∀ᶠ y in 𝓝 z, y ∈ M → F y ∈ X) : MapsTo F M X := by
  obtain ⟨S,hom,desc⟩ := hx
  obtain ⟨_,_,src⟩ := sm.1
  obtain ⟨u,nu,rfl,_⟩ := (src _).mp hz
  intro y hy
  obtain ⟨v,nv,rfl,_⟩ := (src _).mp hy
  obtain ⟨e,P,_,np,eq⟩ := reg _ nv hy
  obtain ⟨i,ni⟩ : ∃ i, eval v (P i) ≠ 0 := by
    by_contra! n
    exact np (funext n)
  refine (desc _).mpr ⟨_,np,eq v nv hy np,?_⟩
  intro Q hQ
  let B := P i * MvPolynomial.bind₁ P Q
  have ev (w) : eval w B = eval w (P i) * eval (fun i => eval w (P i)) Q := by
    unfold B; rw [map_mul]; exact congrArg (eval w (P i) * ·) (eval₂Hom_bind₁ (RingHom.id ℂ) w P Q)
  have loc : ∀ᶠ w in 𝓝 u, w ∈ cone M → eval w B = 0 := by
    filter_upwards [(projector_diff nu).continuousAt.eventually h] with w hw wm
    rw [ev]
    by_cases n : (fun i => eval w (P i)) = 0
    · exact mul_eq_zero_of_left (congrFun n i) _
    obtain ⟨t,nt,et,van⟩ := (desc _).mp (hw wm.2)
    obtain ⟨c,_,ec⟩ := proportional n nt ((eq w wm.1 wm.2 n).trans et.symm)
    obtain ⟨k,hk⟩ := hom Q hQ
    rw [ec,eval_smul hk,van Q hQ,mul_zero,mul_zero]
  have hv := propagate sm (show u ∈ cone M from ⟨nu,hz⟩) loc v ⟨nv,hy⟩
  rw [ev] at hv
  exact (mul_eq_zero.mp hv).resolve_left ni

end Orbit
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
open scoped ContDiff
namespace Orbit
variable {m d n : ℕ}
/-- Apply Schwarz to the first order remainder, on balls centered
at a moving point. This argument works in several variables. -/
lemma strict {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : E → F} {x : E}
    {U : Set E} (hg : DifferentiableOn ℂ g U) (hu : U ∈ 𝓝 x) :
    HasStrictFDerivAt g (fderiv ℂ g x) x := by
  let L := fderiv ℂ g x
  let r := fun y => g y - g x - L (y-x)
  have dr : DifferentiableOn ℂ r U :=
    (hg.sub_const (g x)).sub (L.differentiable.comp_differentiableOn
      (differentiableOn_id.sub_const x))
  have diff := (hg.differentiableAt hu).hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at diff
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨δ,hd,h⟩ := Metric.eventually_nhds_iff.mp ((diff (show 0 < ε/4 by positivity)).and
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hu))
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ/5,by positivity,?_⟩
  rintro ⟨y,z⟩ hyz
  rw [Prod.dist_eq,max_lt_iff] at hyz
  change dist y x < δ / 5 ∧ dist z x < δ / 5 at hyz
  have bound (w : E) (hw : dist w x < δ) : ‖r w‖ ≤ ε/4 * δ := by
    have b : ‖r w‖ ≤ ε/4 * ‖w-x‖ := (h hw).1
    rw [← dist_eq_norm_sub w x] at b
    exact b.trans (mul_le_mul_of_nonneg_left hw.le (by positivity))
  have near (w : E) (hw : w ∈ ball z (δ/2)) : dist w x < δ := by
    rw [mem_ball] at hw
    linarith [dist_triangle w z x]
  have all : ball z (δ/2) ⊆ U := fun w hw => (h (near w hw)).2
  have maps : MapsTo r (ball z (δ/2)) (closedBall (r z) (ε*(δ/2))) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans (by linarith [bound w (near w hw), bound z (by linarith)])
  have mem : y ∈ ball z (δ/2) := by
    rw [mem_ball]
    linarith [dist_triangle y x z,dist_comm x z]
  have d := Complex.dist_le_div_mul_dist_of_mapsTo_ball (dr.mono all) maps mem
  have eq : r y - r z = g y - g z - L (y-z) := by
    simp only [r,map_sub]
    abel
  rw [mul_div_cancel_right₀ _ (show δ/2 ≠ 0 by positivity),dist_eq_norm_sub,
    dist_eq_norm_sub,eq] at d
  exact d

lemma projector_smooth {z : Fin (n+1) → ℂ} (nz : z ≠ 0) :
    ContDiffAt ℝ 1 projPt z := by
  apply contDiffAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : ContDiffAt ℝ 1 (fun a : Fin (n+1) → ℂ => a j) z :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) j).contDiff.contDiffAt
  have h (j k : Fin (n+1)) :
      ContDiffAt ℝ 1 (fun a : Fin (n+1) → ℂ => a j * star (a k)) z :=
    (e j).mul (Complex.conjCLE.contDiff.contDiffAt.comp z (e k))
  have d : ContDiffAt ℝ 1 (fun a : Fin (n+1) → ℂ => ∑ j, a j * star (a j)) z :=
    ContDiffAt.sum fun j _ => h j j
  simp only [projPt,div_eq_mul_inv]
  exact (h i.1 i.2).mul (d.inv (normSum_ne_zero' nz))

lemma patch_of_immersion {M : Set (HSpace m)} (sm : SmoothProj m d M)
    {z : HSpace m} {g : HChartSpace d → HSpace m} {a : HChartSpace d}
    (center : g a = z) (smooth : ContDiffAt ℝ ω g a)
    (inj : Function.Injective (fderiv ℝ g a))
    (near : ∀ᶠ w in 𝓝 a, g w ∈ M) (P : HSpace m → Prop)
    (loc : ∀ᶠ w in 𝓝 a, P (g w)) :
    ∀ᶠ y in 𝓝 z, y ∈ M → P y := by
  subst z
  obtain ⟨W,V,u,h,hu,op,hV,im,inv,e,imm⟩ := sm.2.2 _ near.self_of_nhds
  let k := h ∘ g
  let f := projPt ∘ u
  have mem : ∀ᶠ w in 𝓝 a, g w ∈ M ∩ V :=
    near.and (smooth.continuousAt.eventually (op.mem_nhds hV))
  have ck : ContinuousAt k a :=
    (inv _ mem.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨smooth.continuousAt.tendsto,mem⟩)
  have solve (y) (hy : y ∈ M ∩ V) : h y ∈ W ∧ f (h y) = y := by
    obtain ⟨x,hx,rfl⟩ := (show y ∈ f '' W from im.symm ▸ hy)
    change h (projPt (u x)) ∈ W ∧ f (h (projPt (u x))) = f x
    rw [e x hx]
    exact ⟨hx,rfl⟩
  have comp : f ∘ k =ᶠ[𝓝 a] g := mem.mono fun _ h => (solve _ h).2
  have hw : k a ∈ W := (solve _ mem.self_of_nhds).1
  have df : HasStrictFDerivAt f (fderiv ℝ f (k a)) (k a) := by
    have D := ((projector_smooth (hu.2.2 _ hw).1).hasStrictFDerivAt one_ne_zero).comp (k a)
      ((strict hu.2.1 (hu.1.mem_nhds hw)).restrictScalars ℝ)
    rw [show fderiv ℝ f (k a) = _ from D.hasFDerivAt.fderiv]
    exact D
  obtain ⟨v,hv⟩ := (fderiv ℝ f (k a)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (imm _ hw))
  let L := v.toContinuousLinearMap
  have li : Function.LeftInverse L (fderiv ℝ f (k a)) := fun w => LinearMap.congr_fun hv w
  have dk := HasStrictFDerivAt.of_comp_of_leftInverse ck df
      (smooth.hasStrictFDerivAt (by simp)) comp li
  have deq := ((df.comp a dk).congr_of_eventuallyEq comp).hasFDerivAt.fderiv
  have ik : Function.Injective (L ∘L fderiv ℝ g a) := by
    intro x y eq
    apply inj
    rw [deq]
    exact congrArg (fderiv ℝ f (k a)) eq
  have sk := (LinearMap.injective_iff_surjective
    (f := (L ∘L fderiv ℝ g a).toLinearMap)).mp ik
  have hp : ∀ᶠ t in 𝓝 (k a), P (f t) := by
    rw [← dk.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr sk),Filter.eventually_map]
    filter_upwards [loc,comp] with t ht et
    exact (show f (k t) = g t from et).symm ▸ ht
  have ret := eventually_nhdsWithin_iff.mp ((inv _ mem.self_of_nhds).tendsto.eventually hp)
  filter_upwards [ret,op.mem_nhds hV] with y hy vy my
  rw [← (solve _ ⟨my,vy⟩).2]
  exact hy ⟨my,vy⟩
end Orbit
end

section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture
open scoped ContDiff
namespace Orbit
variable {d : ℕ}

theorem submersion {f : HChartSpace d → ℂ} {a : HChartSpace d}
    (hf : ContDiffAt ℝ ω f a) (sur : Function.Surjective (fderiv ℝ f a)) :
    ∀ᶠ w in 𝓝 a, Filter.map f (𝓝 w) = 𝓝 (f w) := by
  obtain ⟨g,e⟩ := (fderiv ℝ f a).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr sur)
  let L := g.toContinuousLinearMap
  have c : ContinuousAt (fun w => fderiv ℝ f w ∘L L) a :=
    (hf.continuousAt_fderiv (by simp)).clm_comp continuousAt_const
  have eq : ∀ v, (fderiv ℝ f a ∘L L) v = v := fun v => LinearMap.congr_fun e v
  have h : Function.Injective (fderiv ℝ f a ∘L L) := fun u v huv =>
    (eq u).symm.trans (huv.trans (eq v))
  filter_upwards [hf.eventually (by simp),c.eventually
    (ContinuousLinearMap.isOpen_injective.mem_nhds h)] with w hw inj
  apply (hw.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
  apply LinearMap.range_eq_top.mpr
  have su := (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ f w ∘L L).toLinearMap)).mp inj
  intro v
  obtain ⟨u,hu⟩ := su v
  exact ⟨L u,hu⟩

theorem dense_near {f : HChartSpace d → ℂ} {a : HChartSpace d}
    {D : Set ℂ} {B : Set (HChartSpace d)}
    (hf : ContDiffAt ℝ ω f a) (sur : Function.Surjective (fderiv ℝ f a))
    (dense : Dense D) (h : ∀ᶠ w in 𝓝 a, f w ∈ D → w ∈ B) :
    ∀ᶠ w in 𝓝 a, w ∈ closure B := by
  filter_upwards [submersion hf sur,h.eventually_nhds] with w op loc
  apply mem_closure_iff_nhds.mpr
  intro W hW
  have hw : f '' (W ∩ {u | f u ∈ D → u ∈ B}) ∈ 𝓝 (f w) := by
    rw [← op]
    exact image_mem_map (inter_mem hW loc)
  obtain ⟨_,fd,u,⟨hu,bu⟩,rfl⟩ := dense.inter_nhds_nonempty hw
  exact ⟨u,hu,bu fd⟩
end Orbit
end

section
open Filter Topology Set OMA.S_wp_hodge_conjecture
open scoped ContDiff
namespace Orbit

theorem patch {m n d : ℕ} {M : Set (HSpace m)}
    {F : C(HSpace m,HSpace n)} {X : Set (HSpace n)}
    {N : Set (HSpace m)} {p : HSpace m → ℂ} {z : HSpace m}
    {D : Set ℂ} {t : ℂ} {g : HChartSpace d → HSpace m} {a : HChartSpace d}
    (sm : SmoothProj m d M) (alg : ProjAlg n X) (sub : N ⊆ M)
    (center : g a = z) (pz : p z = t) (smooth : ContDiffAt ℝ ω g a)
    (near : ∀ᶠ w in 𝓝 a,g w ∈ N)
    (inj : Function.Injective (fderiv ℝ g a))
    (cp : ContDiffAt ℝ ω (p ∘ g) a)
    (sur : Function.Surjective (fderiv ℝ (p ∘ g) a))
    (dense : Dense D)
    (h : ∀ᶠ u in 𝓝 t, u ∈ D → ∀ y ∈ N, p y = u → F y ∈ X) :
    ∀ᶠ y in 𝓝 z, y ∈ M → F y ∈ X := by
  have eq : (p ∘ g) a = t := congrArg p center |>.trans pz
  rw [← eq] at h
  let B := (F ∘ g) ⁻¹' X
  have good : ∀ᶠ w in 𝓝 a, (p ∘ g) w ∈ D → w ∈ B := by
    filter_upwards [near,cp.continuousAt.eventually h] with w hw e dw
    exact e dw _ hw rfl
  apply patch_of_immersion sm center smooth inj (near.mono fun _ hw => sub hw) (fun y => F y ∈ X)
  filter_upwards [smooth.eventually (by simp),dense_near cp sur dense good] with w cw hw
  have c : ContinuousAt (F ∘ g) w := F.continuous.continuousAt.comp cw.continuousAt
  by_contra n
  have op : ∀ᶠ u in 𝓝 w, (F ∘ g) u ∈ Xᶜ :=
    c.eventually ((projective_compact alg).isClosed.isOpen_compl.mem_nhds n)
  obtain ⟨u,hu,bu⟩ := mem_closure_iff_nhds.mp hw _ op
  exact hu bu

end Orbit
end

-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H1. Credit: @drdedge.
/-!
Choose a transcendence basis through the parameter and freeze all
other basis elements. Lift complex numbers to analytic germs using
maximality of an injective evaluation subring and the implicit function
theorem for a minimal relation. Noetherianity gives simultaneous
relations on a neighborhood for each finite list. At frozen shifts the
kernels coincide by algebraicity. An isomorphism of the two evaluation
rings extends to an automorphism of their common algebraic closure.
-/

noncomputable section
open Filter Polynomial Topology
namespace PencilArc
abbrev G (t : ℂ) := Germ (𝓝 t) ℂ
variable {t : ℂ}
abbrev valAt (t : ℂ) : G t →+* ℂ := Germ.valueRingHom
abbrev germ (t : ℂ) : (ℂ → ℂ) →+* G t := Germ.coeRingHom _
def Reg (u : G t) : Prop := ∃ f : ℂ → ℂ, germ t f = u ∧ ContDiffAt ℂ 1 f t

lemma reg_const (c : ℂ) : Reg (germ t (fun _ => c)) :=
  ⟨_,rfl,contDiffAt_const⟩

lemma reg_unit {u : G t} (h : Reg u) (ne : valAt t u ≠ 0) : IsUnit u := by
  obtain ⟨f,rfl,hf⟩ := h
  change f t ≠ 0 at ne
  refine .of_mul_eq_one (germ t (fun x => (f x)⁻¹)) ?_
  rw [← map_mul, ← map_one (germ t)]
  apply Germ.coe_eq.mpr
  filter_upwards [hf.continuousAt.eventually_ne ne] with x hx
  exact mul_inv_cancel₀ hx

variable {R : Type} [CommRing R] (a : R →+* G t)
def atPt : R →+* ℂ := (valAt t).comp a

lemma implicit_root (h : ∀ r, Reg (a r)) (p : R[X]) (c : ℂ)
    (hc : (p.map (atPt a)).eval c = 0)
    (hd : ((p.map (atPt a)).derivative).eval c ≠ 0) :
    ∃ u : G t, Reg u ∧ valAt t u = c ∧ p.eval₂ a u = 0 := by
  choose f hf df using h
  let F := fun z : ℂ × ℂ =>
    ∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) z.1 * z.2 ^ i
  have ft (r : R) : f r t = atPt a r := congrArg (valAt t) (hf r)
  have eq (y : ℂ) : F (t,y) = (p.map (atPt a)).eval y := by
    rw [← eval₂_eq_eval_map, eval₂_eq_sum_range]
    simp only [F,ft]
  have dc : ContDiffAt ℂ 1 F (t,c) := by
    apply ContDiffAt.sum
    intro i _
    exact ((df _).comp (t,c) contDiffAt_fst).mul (contDiffAt_snd.pow _)
  let u := ((p.map (atPt a)).derivative).eval c
  have ds : fderiv ℂ F (t,c) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ =
      ContinuousLinearMap.toSpanSingleton ℂ u := by
    have e : HasFDerivAt (fun w => F (t,w))
        (ContinuousLinearMap.toSpanSingleton ℂ u) c := by
      simp_rw [eq]
      exact ((p.map (atPt a)).hasDerivAt c).hasFDerivAt
    exact (((dc.differentiableAt one_ne_zero).hasFDerivAt).comp c
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) t c)).unique e
  have inv : (fderiv ℂ F (t,c) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [ds]
    refine ⟨ContinuousLinearEquiv.ofBijective (ContinuousLinearMap.toSpanSingleton ℂ u) (LinearMap.ker_eq_bot.mpr ?_)
      (LinearMap.range_eq_top.mpr ?_), rfl⟩
    · exact fun x y hxy => mul_right_cancel₀ hd hxy
    · exact fun y => ⟨y / u, div_mul_cancel₀ y hd⟩
  let g := dc.implicitFunction one_ne_zero inv
  refine ⟨germ t g, ⟨g,rfl,dc.contDiffAt_implicitFunction one_ne_zero inv⟩,
    dc.implicitFunction_apply_self one_ne_zero inv, ?_⟩
  have vanish : germ t (fun x => F (x,g x)) = 0 := by
    rw [← map_zero (germ t)]
    apply Germ.coe_eq.mpr
    filter_upwards [dc.eventually_apply_implicitFunction one_ne_zero inv] with x hx
    exact hx.trans ((eq c).trans hc)
  rw [eval₂_eq_sum_range]
  have aux : (fun x => F (x,g x)) = ∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) * g ^ i := by
    funext x
    simp only [F,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]
  rw [aux] at vanish
  simpa only [map_sum,map_mul,map_pow,hf] using vanish
end PencilArc
end

noncomputable section
open Filter Polynomial Topology
namespace PencilArc
variable {R : Type} [CommRing R] [IsDomain R]
lemma pseudo_step {p q : R[X]} (hp : p ≠ 0) (hq : q ≠ 0) (le : p.natDegree ≤ q.natDegree) :
    (C p.leadingCoeff * q - C q.leadingCoeff * p * X ^ (q.natDegree-p.natDegree)).degree <
      q.degree := by
  have pc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have qc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have f : (C p.leadingCoeff * q).degree = q.degree := by
    rw [degree_mul,degree_C pc,zero_add]
  conv_rhs => rw [← f]
  refine degree_sub_lt_left ?_ (mul_ne_zero (C_ne_zero.mpr pc) hq) ?_
  · rw [f,degree_mul_X_pow,degree_mul,degree_C qc,zero_add,
      degree_eq_natDegree hq,degree_eq_natDegree hp,← Nat.cast_add,Nat.add_sub_of_le le]
  · rw [leadingCoeff_mul_X_pow,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,mul_comm]

variable {t : ℂ} (a : R →+* G t)

lemma lift_all (ha : Function.Injective (atPt a)) (reg : ∀ x, Reg (a x))
    (c : ℂ) (p : R[X]) (hp : p ≠ 0) (root : p.eval₂ (atPt a) c = 0)
    (low : ∀ q : R[X], q ≠ 0 → q.eval₂ (atPt a) c = 0 → p.natDegree ≤ q.natDegree)
    (u : G t) (hu : p.eval₂ a u = 0) (q : R[X]) (hq : q.eval₂ (atPt a) c = 0) :
    q.eval₂ a u = 0 := by
  by_cases z : q = 0
  · simp [z]
  let r := C p.leadingCoeff * q - C q.leadingCoeff * p * X ^ (q.natDegree-p.natDegree)
  have small : r.degree < q.degree := pseudo_step hp z (low q z hq)
  have hr : r.eval₂ (atPt a) c = 0 := by simp [r,eval₂_mul,root,hq]
  have van : r.eval₂ a u = 0 := by
    by_cases hz : r = 0
    · simp [hz]
    have size : r.natDegree < q.natDegree := (natDegree_lt_natDegree_iff hz).mpr small
    exact lift_all ha reg c p hp root low u hu r hr
  have unit : IsUnit (a p.leadingCoeff) :=
    reg_unit (reg _) (fun h => leadingCoeff_ne_zero.mpr hp (ha (h.trans (map_zero (atPt a)).symm)))
  apply unit.mul_right_inj.mp
  simpa [r,eval₂_mul,hu] using van
termination_by q.natDegree

omit [IsDomain R] in
lemma extension (ha : Function.Injective (atPt a)) (reg : ∀ x, Reg (a x)) (c : ℂ) :
    ∃ u : G t, Reg u ∧ valAt t u = c ∧
      ∀ p : R[X], p.eval₂ (atPt a) c = 0 → p.eval₂ a u = 0 := by
  classical
  let := ha.isDomain (atPt a)
  let P := fun n : ℕ => ∃ p : R[X], p ≠ 0 ∧ p.eval₂ (atPt a) c = 0 ∧ p.natDegree = n
  by_cases h : ∃ n, P n
  · obtain ⟨p,hp,hc,deg⟩ := Nat.find_spec h
    have low (q : R[X]) (hq : q ≠ 0) (qz : q.eval₂ (atPt a) c = 0) : p.natDegree ≤ q.natDegree :=
      deg.trans_le (Nat.find_min' h ⟨q,hq,qz,rfl⟩)
    have pos : p.natDegree ≠ 0 := by
      intro h0
      have eq := eq_C_of_natDegree_eq_zero h0
      rw [eq,eval₂_C] at hc
      exact hp (eq.trans (by rw [ha (hc.trans (map_zero (atPt a)).symm),map_zero]))
    have hd : ((p.map (atPt a)).derivative).eval c ≠ 0 := by
      have nz : p.derivative ≠ 0 := by
        intro bad
        have ne : (p.map (atPt a)).derivative ≠ 0 :=
          derivative_ne_zero.mpr (by rwa [natDegree_map_eq_of_injective ha])
        exact ne (by rw [derivative_map,bad,Polynomial.map_zero])
      rw [derivative_map,← eval₂_eq_eval_map]
      exact fun hz => (natDegree_derivative_lt pos).not_ge (low _ nz hz)
    obtain ⟨u,hu,uc,up⟩ := implicit_root a reg p c (by rwa [← eval₂_eq_eval_map]) hd
    exact ⟨u,hu,uc,lift_all a ha reg c p hp hc low u up⟩
  · refine ⟨_,reg_const c,rfl,?_⟩
    intro p hp
    have z : p = 0 := by
      by_contra hn
      exact h ⟨_,p,hn,hp,rfl⟩
    simp [z]
end PencilArc
end

noncomputable section
open Filter Polynomial Topology
namespace PencilArc
variable {t : ℂ}

def Good (S : Subring (G t)) : Prop := ∀ u ∈ S, Reg u ∧ (valAt t u = 0 → u = 0)

lemma good_extend {R : Type} [CommRing R] (a : R →+* G t) (reg : ∀ r, Reg (a r))
    (u : G t) (hu : Reg u)
    (all : ∀ p : R[X], p.eval₂ (atPt a) (valAt t u) = 0 → p.eval₂ a u = 0) :
    Good (eval₂RingHom a u).range := by
  rintro _ ⟨p,rfl⟩
  change Reg (p.eval₂ a u) ∧ (valAt t (p.eval₂ a u) = 0 → p.eval₂ a u = 0)
  rw [hom_eval₂]
  refine ⟨?_,all p⟩
  obtain ⟨g,rfl,dg⟩ := hu
  choose f hf df using reg
  refine ⟨∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) * g^i, ?_, ?_⟩
  · simp only [map_sum,map_mul,map_pow,hf,eval₂_eq_sum_range]
  · simp only [show (∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) * g^i) =
        fun z => ∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) z * g z ^ i from by
          funext z; simp only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]]
    exact ContDiffAt.sum (fun i _ => (df _).mul (dg.pow i))

lemma good_inj {S : Subring (G t)} (h : Good S) : Function.Injective (atPt S.subtype) := by
  intro x y he
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact (h _ (S.sub_mem x.2 y.2)).2 (by rw [map_sub]; exact sub_eq_zero.mpr he)

lemma good_max (S : Subring (G t)) (h : Good S) :
    ∃ T : Subring (G t), S ≤ T ∧ Maximal Good T := by
  refine zorn_le_nonempty₀ {A : Subring (G t) | Good A} ?_ S h
  intro c hc ch y hy
  let : Nonempty c := ⟨⟨y,hy⟩⟩
  refine ⟨⨆ i : c, i.val,?_,fun z hz => le_iSup (fun i : c => i.val) ⟨z,hz⟩⟩
  intro x hx
  obtain ⟨i,hi⟩ := (Subring.mem_iSup_of_directed
    (directedOn_iff_directed.mp ch.directedOn)).mp hx
  exact (show Good i.val from hc i.property) x hi

lemma good_surj {S : Subring (G t)} (maxi : Maximal Good S) :
    Function.Surjective (atPt S.subtype) := by
  intro c
  have reg : ∀ r : S, Reg (S.subtype r) := fun r => (maxi.1 _ r.property).1
  obtain ⟨u,hu,uc,up⟩ := extension S.subtype (good_inj maxi.1) reg c
  rw [← uc] at up
  have inc : S ≤ (eval₂RingHom S.subtype u).range := by
    intro r hr
    exact ⟨C (⟨r,hr⟩ : S), eval₂_C _ _⟩
  have back := maxi.2 (good_extend S.subtype reg u hu up) inc
  exact ⟨⟨u,back ⟨X,eval₂_X _ _⟩⟩, uc⟩

abbrev kConst (t : ℂ) : ℂ →+* G t := (germ t).comp (Pi.constRingHom ℂ ℂ)

theorem section_at {K : Type} [CommRing K] [Algebra K ℂ] (ht : Transcendental K t) :
    ∃ σ : ℂ →+* G t, σ t = germ t id ∧
      (∀ x : K, σ (algebraMap K ℂ x) = kConst t (algebraMap K ℂ x)) ∧
      ∀ c : ℂ, Reg (σ c) ∧ valAt t (σ c) = c := by
  let a := (kConst t).comp (algebraMap K ℂ)
  let u := germ t id
  let S := (eval₂RingHom a u).range
  have hs : Good S := by
    apply good_extend a (fun r => reg_const _) u ⟨id,rfl,contDiffAt_id⟩
    intro p hp
    have z : p = 0 := by
      by_contra hn
      exact ht ⟨p,hn,hp⟩
    simp [z]
  obtain ⟨T,le,mx⟩ := good_max S hs
  let e := RingEquiv.ofBijective (atPt T.subtype) ⟨good_inj mx.1,good_surj mx⟩
  let σ := T.subtype.comp e.symm.toRingHom
  have keep (x : G t) (hx : x ∈ S) : σ (valAt t x) = x :=
    congrArg T.subtype (e.symm_apply_apply ⟨x,le hx⟩)
  refine ⟨σ,keep u ⟨X,eval₂_X _ _⟩,fun x => keep (a x) ⟨C x,eval₂_C _ _⟩,?_⟩
  intro c
  exact ⟨(mx.1 _ (e.symm c).property).1,e.apply_symm_apply c⟩
end PencilArc
end

noncomputable section
open Filter Topology Set MvPolynomial
namespace PencilArc
variable {R ι : Type} [CommRing R] {t : ℂ}
lemma uniform_zero [Finite ι] (P : Set (MvPolynomial ι ℂ)) (v : ℂ → ι → ℂ)
    (ev : ∀ p ∈ P, ∀ᶠ u in 𝓝 t, eval (v u) p = 0) :
    ∀ᶠ u in 𝓝 t, ∀ p ∈ P, eval (v u) p = 0 := by
  obtain ⟨s,sub,eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := MvPolynomial ι ℂ) P).mp (Ideal.fg_of_isNoetherianRing (Ideal.span P))
  have ev' : ∀ᶠ u in 𝓝 t, ∀ p ∈ s, eval (v u) p = 0 :=
    (eventually_all_finset s).mpr fun p hp => ev p (sub hp)
  filter_upwards [ev'] with u hu
  have le : Ideal.span P ≤ RingHom.ker (eval (v u)) := by
    change Ideal.span P = Ideal.span (s : Set (MvPolynomial ι ℂ)) at eq
    rw [eq,Ideal.span_le]
    exact fun p hp => hu p hp
  exact fun p hp => le (Ideal.subset_span hp)

lemma uniform_relations [Finite ι] (a : R →+* ℂ) (σ : ℂ →+* G t)
    (fix : ∀ r : R, σ (a r) = kConst t (a r))
    (x : ι → ℂ) (v : ℂ → ι → ℂ)
    (eq : ∀ i, germ t (fun u => v u i) = σ (x i)) :
    ∀ᶠ u in 𝓝 t, ∀ p : MvPolynomial ι R, eval₂ a x p = 0 → eval₂ a (v u) p = 0 := by
  let P := MvPolynomial.map a '' {p : MvPolynomial ι R | eval₂ a x p = 0}
  have ev (p : MvPolynomial ι ℂ) (hp : p ∈ P) : ∀ᶠ u in 𝓝 t, eval (v u) p = 0 := by
    obtain ⟨q,hq,rfl⟩ := hp
    change eval₂ a x q = 0 at hq
    let b : R →+* (ℂ → ℂ) := (Pi.constRingHom ℂ ℂ).comp a
    let y := fun i u => v u i
    have val (u : ℂ) : eval₂ b y q u = eval (v u) (MvPolynomial.map a q) := by
      rw [eval_map]
      exact hom_eval₂ q b (Pi.evalRingHom _ u) y
    have gz : germ t (eval₂ b y q) = germ t 0 := by
      have coef : (germ t).comp b = σ.comp a := RingHom.ext fun r => (fix r).symm
      rw [hom_eval₂,coef,show (fun i => germ t (y i)) = (fun i => σ (x i)) from funext eq,
        ← hom_eval₂,hq,map_zero,map_zero]
    filter_upwards [Germ.coe_eq.mp gz] with u hu
    exact (val u).symm.trans hu
  filter_upwards [uniform_zero P v ev] with u hu p hp
  rw [← eval_map]
  exact hu _ ⟨p,hp,rfl⟩
end PencilArc
end

noncomputable section
open Filter Topology Set Polynomial
namespace PencilArc
variable {R L : Type} [CommRing R] [CommRing L] [Algebra L ℂ]

lemma reverse_zero {t u : ℂ} (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (hu : Transcendental L u) (e f : R →+* ℂ) (a : L →+* R)
    (ea : e.comp a = algebraMap L ℂ) (fa : f.comp a = algebraMap L ℂ)
    (T : R) (et : e T = t) (ft : f T = u)
    (he : ∀ p : R, e p = 0 → f p = 0) {p : R} (hz : f p = 0) : e p = 0 := by
  by_contra hp
  let S := Algebra.adjoin L ({t} : Set ℂ)
  have base (r : S) : ∃ b : R, e b = r.val ∧ (f b = 0 → r = 0) := by
    obtain ⟨q,hq⟩ := Algebra.adjoin_mem_exists_aeval L t r.property
    refine ⟨q.eval₂ a T,?_,?_⟩
    · rw [hom_eval₂,ea,et]
      exact hq
    · rw [hom_eval₂,fa,ft]
      intro hv
      have z : q = 0 := by
        by_contra hn
        exact hu ⟨q,hn,hv⟩
      apply Subtype.ext
      rw [← hq,z,map_zero]
      rfl
  have alg : IsAlgebraic S (e p) := ha.1 _
  obtain ⟨z,zmem,r,rne,eq⟩ :=
    alg.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_iff_ne_zero.mpr hp)
  have zin : z ∈ e.range := by
    clear eq
    induction zmem using Algebra.adjoin_induction with
    | mem x hx => exact ⟨p,Eq.symm hx⟩
    | algebraMap x =>
      obtain ⟨b,hb,_⟩ := base x
      exact ⟨b,hb⟩
    | add _ _ _ _ hx hy => exact e.range.add_mem hx hy
    | mul _ _ _ _ hx hy => exact e.range.mul_mem hx hy
  obtain ⟨w,rfl⟩ := zin
  obtain ⟨b,hb,nz⟩ := base r
  have zero := he (p*w-b) (by rw [map_sub,map_mul,hb]; exact sub_eq_zero.mpr eq)
  apply rne
  apply nz
  simpa only [map_sub,map_mul,hz,zero_mul,zero_sub,neg_eq_zero] using zero
end PencilArc
end

noncomputable section
open Filter Topology Set
namespace PencilArc
variable {R L : Type} [CommRing R] [CommRing L] [Algebra L ℂ]

lemma alg_range {t : ℂ} (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (e : R →+* ℂ) (he : t ∈ e.range) (hc : ∀ r : L, algebraMap L ℂ r ∈ e.range) :
    IsAlgClosure e.range ℂ := by
  let S := Algebra.adjoin L ({t} : Set ℂ)
  have le : S.toSubring ≤ e.range := by
    intro z hz
    change z ∈ Algebra.adjoin L ({t} : Set ℂ) at hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx => exact (show x = t from hx).symm ▸ he
    | algebraMap x => exact hc x
    | add _ _ _ _ hx hy => exact e.range.add_mem hx hy
    | mul _ _ _ _ hx hy => exact e.range.mul_mem hx hy
  let i : S →+* e.range := Subring.inclusion le
  let : Algebra S e.range := i.toAlgebra
  let : IsScalarTower S e.range ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have inj : Function.Injective (algebraMap S e.range) :=
    fun _ _ h => Subtype.ext (congrArg (fun x : e.range => x.val) h)
  exact ⟨inferInstance,Algebra.IsAlgebraic.extendScalars inj⟩

lemma lift_to_auto (e f : R →+* ℂ) (he : IsAlgClosure e.range ℂ)
    (hf : IsAlgClosure f.range ℂ) (same : RingHom.ker e = RingHom.ker f) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : R, σ (e x) = f x := by
  let g := e.quotientKerEquivRange.symm.trans
    ((Ideal.quotEquivOfEq same).trans f.quotientKerEquivRange)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ g,fun x => ?_⟩
  let z := Ideal.Quotient.mk (RingHom.ker e) x
  change IsAlgClosure.equivOfEquiv ℂ ℂ g
    (algebraMap e.range ℂ (e.quotientKerEquivRange z)) = f x
  rw [IsAlgClosure.equivOfEquiv_algebraMap]
  simp only [g,RingEquiv.trans_apply,RingEquiv.symm_apply_apply,z,Ideal.quotEquivOfEq_mk]
  rfl

lemma conjugate {t : ℂ} [NoZeroDivisors L] [Nontrivial L]
    (ht : Transcendental L t) (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (e f : R →+* ℂ) (a : L →+* R) (ea : e.comp a = algebraMap L ℂ)
    (fa : f.comp a = algebraMap L ℂ) (T : R) (et : e T = t)
    (q : L) (ft : f T = t + algebraMap L ℂ q)
    (he : ∀ p : R, e p = 0 → f p = 0) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : R, σ (e x) = f x := by
  have hu : Transcendental L (t + algebraMap L ℂ q) := by
    intro h
    exact ht (by simpa only [add_sub_cancel_right] using h.sub (isAlgebraic_algebraMap q))
  have hca (r : L) : e (a r) = algebraMap L ℂ r := DFunLike.congr_fun ea r
  have hcb (r : L) : f (a r) = algebraMap L ℂ r := DFunLike.congr_fun fa r
  have hft : t ∈ f.range := ⟨T - a q,by rw [map_sub,ft,hcb,add_sub_cancel_right]⟩
  refine lift_to_auto e f (alg_range ha e ⟨T,et⟩ (fun r => ⟨_,hca r⟩))
    (alg_range ha f hft (fun r => ⟨_,hcb r⟩)) ?_
  exact SetLike.ext fun p =>
    ⟨he p,reverse_zero ha hu e f a ea fa T et ft he⟩
end PencilArc
end

noncomputable section
open Filter Topology Set
namespace PencilArc
open MvPolynomial
variable {L : Type} [CommRing L] [IsDomain L] [Algebra L ℂ] {t : ℂ}

lemma conjugate_tuple (ht : Transcendental L t)
    (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (σ : ℂ →+* G t) (σt : σ t = germ t id)
    (fix : ∀ r : L, σ (algebraMap L ℂ r) = kConst t (algebraMap L ℂ r))
    (v : ℂ → ℂ → ℂ) (eq : ∀ c, germ t (fun u => v u c) = σ c)
    (ι : Type) [Finite ι] (x : ι → ℂ) :
    ∀ᶠ u in 𝓝 t, (∀ p : MvPolynomial ι L, eval₂ (algebraMap L ℂ) x p = 0 →
       eval₂ (algebraMap L ℂ) (v u ∘ x) p = 0) ∧
      ∀ q : L, u = t + algebraMap L ℂ q →
        ∃ τ : ℂ ≃+* ℂ, τ t = u ∧
          (∀ z : L, τ (algebraMap L ℂ z) = algebraMap L ℂ z) ∧ ∀ i, τ (x i) = v u (x i) := by
  let a := algebraMap L ℂ
  let Xs : Option ι → ℂ := fun i => i.elim t x
  have one := uniform_relations a σ fix x (fun u => v u ∘ x) (fun i => eq (x i))
  have two := uniform_relations a σ fix Xs (fun u => v u ∘ Xs) (fun i => eq (Xs i))
  have coord : ∀ᶠ u in 𝓝 t, v u t = u := Germ.coe_eq.mp ((eq t).trans σt)
  filter_upwards [one,two,coord] with u hu hv hcoord
  refine ⟨hu,?_⟩
  intro q hq
  let e := eval₂Hom a Xs
  let f := eval₂Hom a (v u ∘ Xs)
  have et : e (X none) = t := eval₂Hom_X' _ _ _
  have ft : f (X none) = u := (eval₂Hom_X' _ _ _).trans hcoord
  have ea : e.comp C = a := RingHom.ext (eval₂Hom_C _ _)
  have fa : f.comp C = a := RingHom.ext (eval₂Hom_C _ _)
  obtain ⟨τ,hτ⟩ := conjugate ht ha e f C ea fa (X none) et q (ft.trans hq) hv
  refine ⟨τ,by rw [← et,hτ,ft],?_,?_⟩
  · intro z
    simpa only [e,f,a,eval₂Hom_C] using hτ (C z)
  · intro i
    simpa only [e,f,eval₂Hom_X',Xs,Function.comp_apply,Option.elim] using hτ (X (some i))

end PencilArc
end

open Set Filter Topology
namespace Orbit
variable {K : IntermediateField ℚ ℂ} {L : Subalgebra K ℂ} {t : ℂ}
lemma transfer_alg {R B : Type} [CommRing R] [CommRing B] [Algebra R ℂ] [Algebra B ℂ]
    [Algebra R B] [IsScalarTower R B ℂ]
    (ha : Algebra.IsAlgebraic (Algebra.adjoin R {t}) ℂ) :
    Algebra.IsAlgebraic (Algebra.adjoin B {t}) ℂ := by
  let C := (Algebra.adjoin B ({t} : Set ℂ)).restrictScalars R
  have sub : Algebra.adjoin R ({t} : Set ℂ) ≤ C :=
    Algebra.adjoin_le (fun x hx => show x ∈ Algebra.adjoin B ({t} : Set ℂ) from Algebra.subset_adjoin (R := B) hx)
  exact ⟨fun x => (ha.isAlgebraic x).tower_top_of_subalgebra_le sub⟩

lemma dense_aux (B : Subalgebra L ℂ) [Algebra.IsIntegral L B] (hi : Complex.I ∈ B)
     (ht : Transcendental L t)
    (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    {a : ℂ} {W : Set ℂ} (hw : W ∈ 𝓝 a) :
    ∃ D : Set ℂ, Dense D ∧ ∀ᶠ u in 𝓝 t, u ∈ D →
      ∃ τ : ℂ ≃+* ℂ, τ t = u ∧ (∀ z : L, τ z = z.val) ∧ τ a ∈ W := by
  have htB : Transcendental B t := fun h => ht (h.restrictScalars L)
  have haB := transfer_alg (B := B) ha
  obtain ⟨σ,σt,fix,sec⟩ := PencilArc.section_at htB
  choose f hf df using fun c => (sec c).1
  let v := fun u c => f c u
  have mov := PencilArc.conjugate_tuple htB haB σ σt fix v hf Unit (fun _ => a)
  have cv : ContinuousAt (f a) t := (df a).continuousAt
  have eq : f a t = a := (congrArg (PencilArc.valAt t) (hf a)).trans (sec a).2
  refine ⟨{u | u - t ∈ B},?_,?_⟩
  · let g : ℝ × ℝ → ℂ := fun z => t + Complex.equivRealProdCLM.symm z
    have hg : DenseRange g := Function.Surjective.denseRange
      (fun z => ⟨Complex.equivRealProdCLM (z-t), by unfold g; rw [ContinuousLinearEquiv.symm_apply_apply]; abel⟩)
    have hq : DenseRange (Prod.map (Rat.cast : ℚ → ℝ) (Rat.cast : ℚ → ℝ)) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    apply (hg.comp hq (by unfold g; fun_prop)).mono
    rintro _ ⟨⟨r,s⟩,rfl⟩
    have rat (q : ℚ) : (q : ℂ) ∈ B := by
      have h : (q : ℂ) ∈ L := by
        have mem := L.algebraMap_mem (algebraMap ℚ K q)
        rw [← IsScalarTower.algebraMap_apply] at mem
        exact mem
      exact B.algebraMap_mem ⟨_,h⟩
    change g _ - t ∈ B
    simp only [g,add_sub_cancel_left,Complex.equivRealProdCLM_symm_apply,
      Prod.map_fst,Prod.map_snd,Complex.ofReal_ratCast]
    exact B.add_mem (rat _) (B.mul_mem (rat _) hi)
  · rw [← eq] at hw
    filter_upwards [mov,cv.preimage_mem_nhds hw] with u hu h' h
    obtain ⟨τ,hτ,fix',vτ⟩ := hu.2 ⟨u-t,h⟩ (by change u = t + (u - t); abel)
    refine ⟨τ,hτ,fun z => fix' (algebraMap L B z),?_⟩
    exact (show τ a = f a u from vτ ()).symm ▸ (show f a u ∈ W from h')
theorem dense_conjugates (ht : Transcendental L t)
    (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    {a : ℂ} {W : Set ℂ} (hw : W ∈ 𝓝 a) :
    ∃ D : Set ℂ, Dense D ∧ ∀ᶠ u in 𝓝 t, u ∈ D →
      ∃ τ : ℂ ≃+* ℂ, τ t = u ∧ (∀ z : L, τ z = z.val) ∧ τ a ∈ W := by
  let B : Subalgebra L ℂ := Algebra.adjoin L ({Complex.I} : Set ℂ)
  let : Algebra.IsIntegral L B := Algebra.IsIntegral.adjoin (by
    rintro x (rfl : x = Complex.I)
    exact ⟨Polynomial.X ^ 2 + Polynomial.C (1 : L),
      Polynomial.monic_X_pow_add_C _ two_ne_zero, by simp⟩)
  exact dense_aux B (Algebra.subset_adjoin (by simp)) ht ha hw
end Orbit

open Filter Topology Set
theorem OMA.solution :
    OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro m n d M F X sm alg reg t a K L tr al N p u g sub base dg inj near dp sur conj
  let W := {b | ∀ y ∈ N, ∀ τ : ℂ ≃+* ℂ,
    (∀ z : L, τ z = z.val) → τ t = p y → τ a = b → F y ∈ X}
  obtain ⟨D,dense,shifts⟩ := Orbit.dense_conjugates tr al (show W ∈ 𝓝 a from conj)
  apply Orbit.mapsTo sm alg reg (sub near.self_of_nhds)
  apply Orbit.patch sm alg sub rfl base dg near inj dp sur dense
  filter_upwards [shifts] with v hv mem y hy eq
  obtain ⟨τ,et,fix,ha⟩ := hv mem
  exact ha y hy τ fix (et.trans eq.symm) rfl
