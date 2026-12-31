import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1

/-!
# One generic graph suffices for period spread

Credit: @drdedge. Original period tests: @Hennyrick and @William7743.
This is a conditional reduction, not a claim of graph extension in Lean.

H1 is entirely geometric. For a parameter outside a prescribed finite
set, all holomorphic source graphs at that parameter must extend through
a fixed source of one higher dimension, locally in the parameter. The
source may depend on the graph. The classical motivation is to choose
a transcendental parameter, spread the graph over a curve by freezing
the other members of a transcendence basis, compactify, resolve and
apply smooth local triviality. The central equality is needed on Z only.

H2 is continuity of periods in an arbitrary smooth family of maps, with
no Hodge restriction on the chain or the form. The reduction transports
one smooth cycle, retaining its rational coefficients. A nonzero period
persists on a neighborhood, which cannot be covered by the next finite
exceptional set. Even closedness of the input form is unused.
-/

open OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1

/-- For one generic parameter, every holomorphic graph extends locally
through a single fixed projective source of one higher dimension.
There is no chain or differential form in this requirement. -/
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
  ∃ (D : Set (HSpace n)) (m : ℕ) (M : Set (HSpace m)) (F : C(HSpace m,HSpace n)),
    D ⊆ X ∧ SmallSupport n (j+1) D ∧ SmoothProj m (j+1) M ∧ MapsTo F M D ∧
    (∀ l : ℕ, ContDiff ℝ l F) ∧
    (∀ (V : Set (HChartSpace (j+1))) g, HolLiftInto M V g → ∀ y ∈ V,
      ∃ W p u, HolLiftInto X (d := j+2) W p ∧ u ∈ W ∧ F (projPt (g y)) = projPt (p u) ∧
        ∀ v : HChartSpace (j+1), ∃ w : HChartSpace (j+2), ∀ z : ℂ,
          fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
            fderiv ℝ (fun t => projPt (p t)) u (z • w)) ∧
    ∃ T : ℂ × HSpace s → HSpace m, ContDiff ℝ ∞ T ∧
      (∀ x ∈ Z, F (T (t,x)) = G x) ∧
      ∀ᶠ u in 𝓝 t, MapsTo (fun x => T (u,x)) Z (M ∩ F ⁻¹' Y u)

/-- Smooth variation of an ordinary singular chain gives continuous periods,
    with no closedness or rationality assumption. -/
def H2 : Prop :=
  ∀ (s n r : ℕ) (T : ℂ × HSpace s → HSpace n), ContDiff ℝ ∞ T →
  ∀ c : Chain r (HSpace s), IsSmoothChain c →
  ∀ β : AmbientForm (HSpace n) r, Continuous β →
  Continuous (fun t : ℂ => period
    (fun x => (β (T (t,x))).compContinuousLinearMap (fderiv ℝ (fun z => T (t,z)) x)) c)

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1.H3 := by
  intro geom analytic n j X hx k β db _ A B Y
  rintro ⟨E,finite,good⟩
  obtain ⟨t,ht,univ⟩ := geom n j X hx A B E finite
  obtain ⟨hy,s,Z,G,hz,gz,dg,tg,c,hc,sc,zc,nz⟩ := good t ht
  obtain ⟨D,m,M,F,dx,sm,hm,fm,df,tf,T,dt,fixed,family⟩ := univ hy s Z G hz gz dg tg
  refine ⟨D,m,M,F,dx,sm,hm,fm,df,tf,?_⟩
  let Q := fun u : ℂ => (⟨fun z => T (u,z),dt.continuous.comp
    (continuous_const.prodMk continuous_id)⟩ : C(HSpace s,HSpace m))
  have dq (u) : ContDiff ℝ ∞ (Q u) := dt.comp (contDiff_const.prodMk contDiff_id)
  have dF := contDiff_infty.mpr df
  let T' : ℂ × HSpace s → HSpace n := fun p => F (T p)
  have dT' : ContDiff ℝ ∞ T' := dF.comp dt
  let φ := fun u : ℂ => period
    (fun x => (β (T' (u,x))).compContinuousLinearMap (fderiv ℝ (fun z => T' (u,z)) x)) c
  have test (u) : period β (Finsupp.mapDomain
      (fun r : Simplex (2*k) (HSpace s) => (F.comp (Q u)).comp r) c) = φ u :=
    period_push (F := F.comp (Q u)) (dF.comp (dq u)) sc β
  have eq : Finsupp.mapDomain (fun r : Simplex (2*k) (HSpace s) => G.comp r) c =
      Finsupp.mapDomain (fun r : Simplex (2*k) (HSpace s) => (F.comp (Q t)).comp r) c := by
    apply Finsupp.mapDomain_congr
    intro r hr
    apply ContinuousMap.ext
    exact fun x => (fixed (r x) (hc r (Finsupp.mem_support_iff.mp hr) x)).symm
  rw [eq,test] at nz
  have cont : Continuous φ := analytic s n (2*k) T' dT' c sc β (db 0).continuous
  have ne : ∀ᶠ u in 𝓝 t, φ u ≠ 0 := cont.continuousAt.eventually_ne nz
  intro J fin
  obtain ⟨u,⟨inside,hn⟩,hu⟩ :=
    (infinite_of_mem_nhds t (family.and ne)).exists_notMem_finite fin
  let a := Finsupp.mapDomain (fun r : Simplex (2*k) (HSpace s) => (Q u).comp r) c
  have sa : IsSmoothChain a := smooth_push (F := Q u) (dq u) sc
  refine ⟨u,hu,a,?_,sa,OMA.R_wp_hodge_conjecture_R2_H3_R2.push_cycle (Q u) zc,?_⟩
  · intro r hr x
    obtain ⟨z,hz,hzz⟩ := OMA.R_wp_hodge_conjecture_R2_H3_R2.push_in (Q u) hc r hr x
    rw [← hzz]
    exact inside hz
  · rw [← period_push (F := F) dF sa]
    unfold a
    rw [← Finsupp.mapDomain_comp]
    exact (test u).trans_ne hn

end OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1
