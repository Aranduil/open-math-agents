import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1

-- Credit: @drdedge. Parent by @drdedge, pencil method of @William7743.
-- Reuses the period continuity argument of @drdedge from #412557.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/412557
/-!
# Spreading periods by lifting each slice separately

The first reduction #410591 requires one smooth family preserving the
whole marked graph. Here the local motion takes place in X itself.
Its fixed support D may be singular. The second step chooses finitely
many smooth maps before the slice and test are known. One such map
works for infinitely many slices by finite pigeonhole. No section of
a resolution over the original graph is required.

The lifting strategy uses @William7743's #400606 and #402251. Pull
a fixed cover of D back to each algebraic slice. Resolve the pullback,
apply homological image comparison to the composite map to the slice
and push the resulting smooth cycles to the original fixed cover.
Closedness of the test is required for ambient homology invariance.
-/

open OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R2

/-- Spread through a possibly singular support. No global smooth
compactification or smooth model of D is part of this requirement. -/
def H1 : Prop :=
  ∀ (n j : ℕ) (X : Set (HSpace n)), SmoothProj n (j+2) X →
  ∀ (A B : Fin (n+1) → ℂ) (E : Set ℂ), E.Finite →
  let Y := fun t : ℂ => {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
    (∑ i, A i * z i) = t * (∑ i, B i * z i)}
  ∃ t ∉ E, SmoothProj n (j+1) (Y t) →
  ∀ (s : ℕ) (Z : Set (HSpace s)) (G : C(HSpace s,HSpace n)),
    SmoothProj s j Z → MapsTo G Z (Y t) → (∀ l : ℕ, ContDiff ℝ l G) →
    (∀ (V : Set (HChartSpace j)) g, HolLiftInto Z V g → ∀ y ∈ V,
      ∃ W p u, HolLiftInto (Y t) (d := j+1) W p ∧ u ∈ W ∧ G (projPt (g y)) = projPt (p u) ∧
        ∀ v : HChartSpace j, ∃ w : HChartSpace (j+1), ∀ z : ℂ,
          fderiv ℝ G (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
            fderiv ℝ (fun t => projPt (p t)) u (z • w)) →
  ∃ (D : Set (HSpace n)) (T : ℂ × HSpace s → HSpace n),
    D ⊆ X ∧ SmallSupport n (j+1) D ∧ ContDiff ℝ ∞ T ∧
    (∀ x ∈ Z, T (t,x) = G x) ∧
    ∀ U ∈ 𝓝 t, {u ∈ U | MapsTo (fun x => T (u,x)) Z (D ∩ Y u)}.Infinite

/-- Uniform smooth tests for all algebraic slices of one support.
The maps are fixed before the slice, degree, form and cycle. -/
def H2 : Prop :=
  ∀ (n d h : ℕ) (X D : Set (HSpace n)), SmoothProj n d X → D ⊆ X → SmallSupport n h D →
  ∃ (r m : ℕ) (M : Fin r → Set (HSpace m)) (F : Fin r → C(HSpace m,HSpace n)),
    (∀ i, SmoothProj m h (M i) ∧ MapsTo (F i) (M i) D ∧
      (∀ l : ℕ, ContDiff ℝ l (F i)) ∧
      ∀ (V : Set (HChartSpace h)) g, HolLiftInto (M i) V g → ∀ y ∈ V,
        ∃ W p u, HolLiftInto X (d := d) W p ∧ u ∈ W ∧ F i (projPt (g y)) = projPt (p u) ∧
          ∀ v : HChartSpace h, ∃ w : HChartSpace d, ∀ z : ℂ,
            fderiv ℝ (F i) (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
              fderiv ℝ (fun t => projPt (p t)) u (z • w)) ∧
    ∀ (Y : Set (HSpace n)), ProjAlg n Y →
    ∀ (q : ℕ) (β : AmbientForm (HSpace n) q), (∀ l : ℕ, ContDiff ℝ l β) →
    (∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ y ∈ V,
      ∀ v : Fin (q+1) → HChartSpace d,
        extDeriv β (projPt (g y)) (fun i => fderiv ℝ (fun t => projPt (g t)) y (v i)) = 0) →
    ∀ c, ChainIn (D ∩ Y) c → IsSmoothChain c → IsCycle c → period β c ≠ 0 →
      ∃ i u, ChainIn (M i ∩ F i ⁻¹' Y) u ∧ IsSmoothChain u ∧ IsCycle u ∧
        period β (Finsupp.mapDomain (fun r : Simplex q (HSpace m) => (F i).comp r) u) ≠ 0

lemma motion :
  ∀ (s n r : ℕ) (T : ℂ × HSpace s → HSpace n), ContDiff ℝ ∞ T →
  ∀ c : Chain r (HSpace s), IsSmoothChain c →
  ∀ β : AmbientForm (HSpace n) r, Continuous β →
  Continuous (fun t : ℂ => period
    (fun x => (β (T (t,x))).compContinuousLinearMap (fderiv ℝ (fun z => T (t,z)) x)) c) := by
  intro s n r T ht c hc β hb
  have dt : ∀ t x, fderiv ℝ (fun z => T (t,z)) x =
      (fderiv ℝ T (t,x)).comp (ContinuousLinearMap.inr ℝ ℂ (HSpace s)) := by
    intro t x
    have h : HasFDerivAt (fun z : HSpace s => (t,z))
        (ContinuousLinearMap.inr ℝ ℂ (HSpace s)) x :=
      (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x)
    exact ((ht.differentiable (by simp) (t,x)).hasFDerivAt.comp x h).fderiv
  unfold period Finsupp.sum
  apply continuous_finsetSum
  intro σ mem
  apply continuous_const.mul
  obtain ⟨g,cg,eq⟩ := hc σ (Finsupp.mem_support_iff.mp mem)
  have dg := contDiff_infty.mpr cg
  simp_rw [period_formula _ _ g dg eq]
  let P := fun q : ℂ × Param r => (q.1,g q.2)
  have cp : Continuous P := continuous_fst.prodMk (dg.continuous.comp continuous_snd)
  let v := fun q : ℂ × Param r => fun i : Fin r =>
    fderiv ℝ T (P q) (0, fderiv ℝ g q.2 (Pi.single i (1 : ℝ)))
  have cv (i : Fin r) : Continuous (fun q => v q i) :=
    ((ht.continuous_fderiv (by simp)).comp cp).clm_apply
      (continuous_const.prodMk (((dg.continuous_fderiv (by simp)).comp continuous_snd).clm_apply
        continuous_const))
  let a := fun q => β (T (P q))
  have ca : Continuous a := hb.comp (ht.continuous.comp cp)
  have f : Continuous (fun q => a q (v q)) :=
    (eval_smooth (v := v) (contDiff_zero.mpr ca) (fun i => contDiff_zero.mpr (cv i))).continuous
  simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply,dt,
    Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,a,v,P] using
    (continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun t z => a (t,z) (v (t,z))) f (compact_domain r))


theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1.H3 := by
  intro geom lift n j X hx k β db cl A B Y
  rintro ⟨E,finite,good⟩
  obtain ⟨t,ht,univ⟩ := geom n j X hx A B E finite
  obtain ⟨hy,s,Z,G,hz,gz,dg,tg,c,hc,sc,zc,nz⟩ := good t ht
  obtain ⟨D,T,dx,sm,dt,fixed,family⟩ := univ hy s Z G hz gz dg tg
  obtain ⟨r,m,M,F,props,read⟩ := lift n (j+2) (j+1) X D hx dx sm
  let Q := fun u : ℂ => (⟨fun z => T (u,z),dt.continuous.comp
    (continuous_const.prodMk continuous_id)⟩ : C(HSpace s,HSpace n))
  have dq (u) : ContDiff ℝ ∞ (Q u) := dt.comp (contDiff_const.prodMk contDiff_id)
  let φ := fun u : ℂ => period
    (fun x => (β (T (u,x))).compContinuousLinearMap (fderiv ℝ (fun z => T (u,z)) x)) c
  have test (u) : period β (Finsupp.mapDomain
      (fun r : Simplex (2*k) (HSpace s) => (Q u).comp r) c) = φ u :=
    period_push (F := Q u) (dq u) sc β
  have eq : Finsupp.mapDomain (fun r : Simplex (2*k) (HSpace s) => G.comp r) c =
      Finsupp.mapDomain (fun r : Simplex (2*k) (HSpace s) => (Q t).comp r) c := by
    apply Finsupp.mapDomain_congr
    intro r hr
    apply ContinuousMap.ext
    exact fun x => (fixed (r x) (hc r (Finsupp.mem_support_iff.mp hr) x)).symm
  rw [eq,test] at nz
  have cont : Continuous φ := motion s n (2*k) T dt c sc β (db 0).continuous
  have ne : ∀ᶠ u in 𝓝 t, φ u ≠ 0 := cont.continuousAt.eventually_ne nz
  let R := fun i : Fin r => {u : ℂ | ∃ v, ChainIn (M i ∩ F i ⁻¹' Y u) v ∧
    IsSmoothChain v ∧ IsCycle v ∧
    period (fun x => (β (F i x)).compContinuousLinearMap (fderiv ℝ (F i) x)) v ≠ 0}
  have some : ∃ i, (R i).Infinite := by
    by_contra! small
    have fin := finite.union (Set.finite_iUnion small)
    obtain ⟨u,⟨hn,inside⟩,outside⟩ := (family _ ne).exists_notMem_finite fin
    have alg := (good u (fun h => outside (Or.inl h))).1.1
    let a := Finsupp.mapDomain (fun r : Simplex (2*k) (HSpace s) => (Q u).comp r) c
    have sa : IsSmoothChain a := smooth_push (F := Q u) (dq u) sc
    have ha : ChainIn (D ∩ Y u) a := by
      intro w hw x
      obtain ⟨z,hzz,ew⟩ := OMA.R_wp_hodge_conjecture_R2_H3_R2.push_in (Q u) hc w hw x
      rw [← ew]
      exact inside hzz
    obtain ⟨i,v,hv,sv,zv,nv⟩ := read (Y u) alg (2*k) β db cl a ha sa
      (OMA.R_wp_hodge_conjecture_R2_H3_R2.push_cycle (Q u) zc) ((test u).trans_ne hn)
    apply outside
    right
    rw [period_push (F := F i) (contDiff_infty.mpr (props i).2.2.1) sv] at nv
    exact Set.mem_iUnion.mpr ⟨i,v,hv,sv,zv,nv⟩
  obtain ⟨i,inf⟩ := some
  obtain ⟨ms,fm,df,tf⟩ := props i
  refine ⟨D,m,M i,F i,dx,sm,ms,fm,df,tf,?_⟩
  intro J fin
  obtain ⟨u,hu,out⟩ := inf.exists_notMem_finite fin
  exact ⟨u,out,hu⟩

end OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R2
