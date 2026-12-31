import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H3. Credit: @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R2.H1.R1.H1.R2.H2.lean#L1447-L1475
-- Denominator and rescaling calculations from @chrisneeley.
/-!
# Recognition of holomorphic maps in projector coordinates

Use a nonzero diagonal entry to normalize the target. A tangent
witness gives complex linearity after this normalization, although
the projector itself is only real differentiable. Conversely the
normalized target chart is an immersion. A continuous local inverse
along the image is differentiable by the left inverse rule. Neither
a holomorphic ambient map nor a smoothly varying tangent witness
is required.
-/

open Filter Topology Set OMA.S_wp_hodge_conjecture
open scoped ContDiff
namespace ProjectiveLift

variable {n d a b m : ℕ} {X : Set (HSpace m)} {Y : Set (HSpace n)}
  {F : C(HSpace m,HSpace n)}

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

lemma coord_diff {k : Fin (n+1)} {x : HSpace n} (nk : x (k,k) ≠ 0) :
    DifferentiableAt ℝ (coord k) x := by
  apply differentiableAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : DifferentiableAt ℝ (fun a : HSpace n => a (j,k)) x :=
    (ContinuousLinearMap.proj (R:=ℝ)
      (φ:=fun _ : Fin (n+1) × Fin (n+1) => ℂ) (j,k)).differentiableAt
  simp only [coord,div_eq_mul_inv]
  exact (e i).mul ((e k).inv nk)

lemma chart_coord {k : Fin (n+1)} {g : HChartSpace d → Fin (n+1) → ℂ}
    {x : HChartSpace d} (hg : DifferentiableAt ℂ g x) (hk : g x k ≠ 0) :
    DifferentiableAt ℂ (coord k ∘ (projPt ∘ g)) x := by
  have e : DifferentiableAt ℂ (fun t => g t k) x := (differentiableAt_pi.mp hg) k
  refine (e.inv hk |>.smul hg).congr_of_eventuallyEq ?_
  filter_upwards [e.continuousAt.eventually_ne hk] with y hy
  exact normalize hy

lemma chart_proj {g : HChartSpace d → Fin (n+1) → ℂ}
    {x : HChartSpace d} (hg : DifferentiableAt ℂ g x) (nz : g x ≠ 0) :
    DifferentiableAt ℝ (projPt ∘ g) x :=
  (projector_diff nz).comp x (hg.restrictScalars ℝ)

lemma complex_deriv {f : HChartSpace d → Fin (n+1) → ℂ} {x : HChartSpace d}
    (df : DifferentiableAt ℝ f x)
    (lin : ∀ (v : HChartSpace d) (z : ℂ), fderiv ℝ f x (z • v) = z • fderiv ℝ f x v) :
    DifferentiableAt ℂ f x := by
  let L : HChartSpace d →L[ℂ] (Fin (n+1) → ℂ) :=
    { toFun := fderiv ℝ f x
      map_add' := map_add _
      map_smul' := fun z v => lin v z
      cont := (fderiv ℝ f x).continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ df.hasFDerivAt
    (show L.restrictScalars ℝ = fderiv ℝ f x from rfl)).differentiableAt

lemma chart_linear {k : Fin (n+1)} {g : HChartSpace d → Fin (n+1) → ℂ}
    {x : HChartSpace d} (hg : DifferentiableAt ℂ g x) (hk : g x k ≠ 0)
    (w : HChartSpace d) (z : ℂ) :
    fderiv ℝ (coord k) (projPt (g x)) (fderiv ℝ (projPt ∘ g) x (z • w)) =
      z • fderiv ℝ (coord k) (projPt (g x)) (fderiv ℝ (projPt ∘ g) x w) := by
  have nz : g x ≠ 0 := fun e => hk (congrFun e k)
  have dc := chart_coord hg hk
  have dp := chart_proj hg nz
  have e := (coord_diff (diagonal hk)).hasFDerivAt.comp x dp.hasFDerivAt
  have h := e.fderiv
  rw [dc.fderiv_restrictScalars ℝ] at h
  change (fderiv ℝ (coord k) (projPt (g x)) ∘L fderiv ℝ (projPt ∘ g) x) (z • w) =
    z • (fderiv ℝ (coord k) (projPt (g x)) ∘L fderiv ℝ (projPt ∘ g) x) w
  rw [← h]
  exact map_smul (fderiv ℂ (coord k ∘ (projPt ∘ g)) x) z w

lemma local_lift {g : HChartSpace a → Fin (m+1) → ℂ} {x : HChartSpace a}
    {W : Set (HChartSpace a)} (hg : HolLiftInto X W g) (hx : x ∈ W)
    (alg : ProjAlg n Y) (into : MapsTo F X Y) (df : Differentiable ℝ F)
    {D : Set (HChartSpace b)} {p : HChartSpace b → Fin (n+1) → ℂ} {u : HChartSpace b}
    (hp : HolLiftInto Y D p) (hu : u ∈ D) (eq : F (projPt (g x)) = projPt (p u))
    (tan : ∀ v : HChartSpace a, ∃ w : HChartSpace b, ∀ z : ℂ,
      fderiv ℝ F (projPt (g x)) (fderiv ℝ (projPt ∘ g) x (z • v)) =
        fderiv ℝ (projPt ∘ p) u (z • w)) :
    ∃ f : HChartSpace a → Fin (n+1) → ℂ, DifferentiableAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ projPt (f y) = F (projPt (g y)) := by
  obtain ⟨k,hk⟩ : ∃ k, p u k ≠ 0 := by
    by_contra! he
    exact (hp.2.2 u hu).1 (funext he)
  let A := F ∘ (projPt ∘ g)
  have he : A x = projPt (p u) := eq
  have nz : A x (k,k) ≠ 0 := he.symm ▸ diagonal hk
  have dg := chart_proj (hg.2.1.differentiableAt (hg.1.mem_nhds hx)) (hg.2.2 x hx).1
  have dp := hp.2.1.differentiableAt (hp.1.mem_nhds hu)
  have da : DifferentiableAt ℝ A x := (df _).comp x dg
  refine ⟨coord k ∘ A,complex_deriv ((coord_diff nz).comp x da) ?_,?_⟩
  · intro v z
    obtain ⟨w,hw⟩ := tan v
    have h0 := hw 1
    simp only [one_smul] at h0
    rw [fderiv_comp x (coord_diff nz) da,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,he]
    dsimp only [A]
    rw [fderiv_comp x (df _) dg,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
        Function.comp_apply,hw z,h0]
    exact chart_linear dp hk w z
  · obtain ⟨_,_,describe⟩ := alg
    have cont : ContinuousAt (fun y => A y (k,k)) x :=
      (continuous_apply (k,k)).continuousAt.comp da.continuousAt
    filter_upwards [cont.eventually_ne nz,hg.1.mem_nhds hx] with y hy hyW
    obtain ⟨z,hz,ez,_⟩ := (describe (A y)).mp (into (hg.2.2 y hyW).2)
    change coord k (A y) ≠ 0 ∧ projPt (coord k (A y)) = A y
    rw [← ez] at hy ⊢
    have h := nonzero_at hy
    exact ⟨by rw [normalize h];exact smul_ne_zero (inv_ne_zero h) hz,normalize_point h⟩

lemma normalized_immersion {p : HChartSpace b → Fin (n+1) → ℂ} {u : HChartSpace b}
    {k : Fin (n+1)} (hp : DifferentiableAt ℂ p u) (hk : p u k ≠ 0)
    (inj : Function.Injective (fderiv ℝ (projPt ∘ p) u)) :
    Function.Injective (fderiv ℂ (coord k ∘ (projPt ∘ p)) u) := by
  let f := coord k ∘ (projPt ∘ p)
  have nz : p u ≠ 0 := fun e => hk (congrFun e k)
  have nf : f u ≠ 0 := by
    change coord k (projPt (p u)) ≠ 0
    rw [normalize hk]
    exact smul_ne_zero (inv_ne_zero hk) nz
  have cf : DifferentiableAt ℂ f u := chart_coord hp hk
  have eq : projPt ∘ p =ᶠ[𝓝 u] projPt ∘ f := by
    filter_upwards [((differentiableAt_pi.mp hp) k).continuousAt.eventually_ne hk] with y hy
    exact (normalize_point hy).symm
  have e := (((projector_diff nf).hasFDerivAt.comp u
    (cf.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq eq).fderiv
  intro v w h
  apply inj
  rw [e, ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ projPt (f u)) h

lemma tangent {g : HChartSpace a → Fin (m+1) → ℂ} {x : HChartSpace a}
    (dg : DifferentiableAt ℂ g x) (ng : g x ≠ 0)
    (df : Differentiable ℝ F) (sy : SmoothProj n b Y)
    (near : ∀ᶠ y in 𝓝 x, F (projPt (g y)) ∈ Y)
    {f : HChartSpace a → Fin (n+1) → ℂ} (cf : DifferentiableAt ℂ f x)
    (law : ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ projPt (f y) = F (projPt (g y))) :
    ∃ D p u, HolLiftInto Y (d := b) D p ∧ u ∈ D ∧ F (projPt (g x)) = projPt (p u) ∧
      ∀ v : HChartSpace a, ∃ w : HChartSpace b, ∀ z : ℂ,
        fderiv ℝ F (projPt (g x)) (fderiv ℝ (projPt ∘ g) x (z • v)) =
          fderiv ℝ (projPt ∘ p) u (z • w) := by
  let A := F ∘ (projPt ∘ g)
  have dA : DifferentiableAt ℝ A x := (df _).comp x (chart_proj dg ng)
  obtain ⟨D,V,p,h,hp,op,hx,im,cont,inv,inj⟩ := sy.2.2 (A x) near.self_of_nhds
  have hit : ∀ᶠ y in 𝓝 x, A y ∈ Y ∩ V := near.and (dA.continuousAt (op.mem_nhds hx))
  let η := h ∘ A
  have ch : ContinuousAt η x :=
    (cont _ hit.self_of_nhds).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨dA.continuousAt,hit⟩)
  have rep : ∀ᶠ y in 𝓝 x, η y ∈ D ∧ projPt (p (η y)) = A y := by
    filter_upwards [hit] with y hy
    rw [← im] at hy
    obtain ⟨w,hw,e⟩ := hy
    have id : η y = w := by rw [show η y = h (A y) from rfl,← e,inv w hw]
    rw [id]
    exact ⟨hw,e⟩
  obtain ⟨hu,eq⟩ := rep.self_of_nhds
  obtain ⟨k,hk⟩ : ∃ k, p (η x) k ≠ 0 := by
    by_contra! he
    exact (hp.2.2 _ hu).1 (funext he)
  have nk : f x k ≠ 0 := by
    apply nonzero_at
    rw [law.self_of_nhds.2,show F (projPt (g x)) = projPt (p (η x)) from eq.symm]
    exact diagonal hk
  have dp := hp.2.1.differentiableAt (hp.1.mem_nhds hu)
  let C := coord k ∘ (projPt ∘ p)
  have dC : DifferentiableAt ℂ C (η x) := chart_coord dp hk
  have ic : Function.Injective (fderiv ℂ C (η x)) := normalized_immersion dp hk (inj _ hu)
  obtain ⟨L,hL⟩ := (fderiv ℂ C (η x)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ic)
  have l : Function.LeftInverse L.toContinuousLinearMap (fderiv ℂ C (η x)) :=
    fun w => DFunLike.congr_fun hL w
  have e : C ∘ η =ᶠ[𝓝 x] coord k ∘ (projPt ∘ f) := by
    filter_upwards [rep,law] with y hy h
    exact congrArg (coord k) (hy.2.trans h.2.symm)
  have dη : DifferentiableAt ℂ η x := (HasFDerivAt.of_comp_of_leftInverse ch
    dC.hasFDerivAt (chart_coord cf nk).hasFDerivAt e l).differentiableAt
  have same : A =ᶠ[𝓝 x] (projPt ∘ p) ∘ η := rep.mono fun _ y => y.2.symm
  have deriv := (((chart_proj dp (hp.2.2 _ hu).1).hasFDerivAt.comp x
    (dη.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq same).fderiv
  have eA := ((df _).hasFDerivAt.comp x (chart_proj dg ng).hasFDerivAt).fderiv
  refine ⟨D,p,η x,hp,hu,eq.symm,fun v => ⟨fderiv ℂ η x v,fun z => ?_⟩⟩
  change (fderiv ℝ F ((projPt ∘ g) x) ∘L fderiv ℝ (projPt ∘ g) x) (z • v) = _
  rw [← eA,deriv,ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ (projPt ∘ p) (η x)) (map_smul (fderiv ℂ η x) z v)

end ProjectiveLift

open ProjectiveLift

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro m n a b X Y F sy into df
  constructor
  · intro hol W g hg x hx
    obtain ⟨D,p,u,hp,hu,eq,tan⟩ := hol W g hg x hx
    exact local_lift hg hx sy.1 into df hp hu eq tan
  · intro lift W g hg x hx
    obtain ⟨f,cf,law⟩ := lift W g hg x hx
    exact tangent (hg.2.1.differentiableAt (hg.1.mem_nhds hx)) (hg.2.2 x hx).1 df sy
      (mem_of_superset (hg.1.mem_nhds hx) fun y hy => into (hg.2.2 y hy).2) cf law
