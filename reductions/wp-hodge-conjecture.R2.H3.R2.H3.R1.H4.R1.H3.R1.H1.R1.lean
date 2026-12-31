import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1
import Mathlib

/-!
# Dense conjugates for a projective pencil
Credit: @drdedge. Parent graph target from the pencil argument
of @William7743 and the graph formulation of @drdedge.

H1 is purely algebraic and analytic. H2 has to compactify and lift
one graph using finitely many coefficients. Its image condition is
tested only on a countable dense set of conjugates. Automorphisms
act on homogeneous coordinates, never on Hermitian projector entries.
The passage from dense shifts to all nearby parameters uses the
closed pencil equation on projector columns.
-/

open Filter Topology Set OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open scoped ContDiff
namespace OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1

/-- Choose one parameter and a frozen ring. Each finite tuple moves
analytically there. Its polynomial identities persist together and on
a dense set of shifts the tuple moves by a field automorphism. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Set (HSpace n)), ProjAlg n X →
  ∀ (A B : Fin (n+1) → ℂ) (E : Set ℂ), E.Countable →
  ∃ t ∉ E, ∃ (K : IntermediateField ℚ ℂ) (L : Subalgebra K ℂ),
    Countable K ∧ Dense (K : Set ℂ) ∧ Transcendental L t ∧
    Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ ∧
    (∀ i, A i ∈ K ∧ B i ∈ K) ∧
    (∀ τ : ℂ ≃+* ℂ, (∀ z : L, τ z = z.val) →
      ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ X → projPt (τ ∘ z) ∈ X) ∧
    ∀ (r : ℕ) (x : Fin (r+1) → ℂ), x 0 = t → ∃ v : ℂ → Fin (r+1) → ℂ,
      (∀ i, AnalyticAt ℂ (fun u => v u i) t ∧ v t i = x i) ∧
      ∀ᶠ u in 𝓝 t, v u 0 = u ∧
        (∀ p : MvPolynomial (Fin (r+1)) L, MvPolynomial.eval₂ (algebraMap L ℂ) x p = 0 →
          MvPolynomial.eval₂ (algebraMap L ℂ) (v u) p = 0) ∧
        (u - t ∈ K → ∃ τ : ℂ ≃+* ℂ, τ t = u ∧
          (∀ z : L, τ z = z.val) ∧ ∀ i, τ (x i) = v u i)

/-- Compactify and lift a single graph. The finite tuple may encode
equations for the graph, its source and auxiliary projective models.
Only the conjugate images at frozen shifts need to be interpolated. -/
def H2 : Prop :=
  ∀ (n j : ℕ) (X : Set (HSpace n)), SmoothProj n (j+2) X →
  ∀ (A B : Fin (n+1) → ℂ) (t : ℂ) (K : IntermediateField ℚ ℂ) (L : Subalgebra K ℂ),
     Transcendental L t → Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ →
    (∀ i, A i ∈ K ∧ B i ∈ K) →
    (∀ τ : ℂ ≃+* ℂ, (∀ z : L, τ z = z.val) →
      ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ X → projPt (τ ∘ z) ∈ X) →
  let Y := fun t : ℂ => {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
    (∑ i, A i * z i) = t * (∑ i, B i * z i)}
  let Hol := fun a b m (U : Set (HSpace m)) (V : Set (HSpace n)) (F : C(HSpace m,HSpace n)) =>
    ∀ (W : Set (HChartSpace a)) g, HolLiftInto U W g → ∀ y ∈ W,
    ∃ D p u, HolLiftInto V (d := b) D p ∧ u ∈ D ∧ F (projPt (g y)) = projPt (p u) ∧
      ∀ v : HChartSpace a, ∃ w : HChartSpace b, ∀ z : ℂ,
        fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
          fderiv ℝ (fun t => projPt (p t)) u (z • w)
  SmoothProj n (j+1) (Y t) →
  ∀ (s : ℕ) (Z : Set (HSpace s)) (G : C(HSpace s,HSpace n)),
    SmoothProj s j Z → MapsTo G Z (Y t) → (∀ l : ℕ, ContDiff ℝ l G) →
    Hol j (j+1) s Z (Y t) G →
  ∃ (r : ℕ) (x : Fin (r+1) → ℂ), x 0 = t ∧
  ∀ v : ℂ → Fin (r+1) → ℂ, (∀ i, AnalyticAt ℂ (fun u => v u i) t ∧ v t i = x i) →
    (∀ᶠ u in 𝓝 t, v u 0 = u ∧ ∀ p : MvPolynomial (Fin (r+1)) L,
      MvPolynomial.eval₂ (algebraMap L ℂ) x p = 0 →
      MvPolynomial.eval₂ (algebraMap L ℂ) (v u) p = 0) →
  ∃ (D : Set (HSpace n)) (m : ℕ) (M : Set (HSpace m)) (F : C(HSpace m,HSpace n)),
    D ⊆ X ∧ SmallSupport n (j+1) D ∧ SmoothProj m (j+1) M ∧ MapsTo F M D ∧
    (∀ l : ℕ, ContDiff ℝ l F) ∧
    Hol (j+1) (j+2) m M X F ∧
    ∃ T : ℂ × HSpace s → HSpace m, ContDiff ℝ ∞ T ∧
      (∀ x ∈ Z, F (T (t,x)) = G x) ∧
      ∀ᶠ u in 𝓝 t, MapsTo (fun y => T (u,y)) Z M ∧
        (u - t ∈ K → ∀ τ : ℂ ≃+* ℂ, τ t = u →
          (∀ z : L, τ z = z.val) → (∀ i, τ (x i) = v u i) →
          ∀ y ∈ Z, ∃ z, z ≠ 0 ∧
            projPt z ∈ G '' Z ∧ F (T (u,y)) = projPt (τ ∘ z))

lemma dense_shift {K : IntermediateField ℚ ℂ} (dense : Dense (K : Set ℂ))
    {t : ℂ} {U C : Set ℂ} (op : IsOpen U) (cl : IsClosed C)
    (h : ∀ u ∈ U, u - t ∈ K → u ∈ C) : U ⊆ C := by
  intro u hu
  by_contra bad
  let f := fun q : ℂ => t+q
  have co : Continuous f := continuous_const.add continuous_id
  obtain ⟨q,⟨mem,miss⟩,hq⟩ := dense.inter_open_nonempty
    (f ⁻¹' (U ∩ Cᶜ)) ((op.inter cl.isOpen_compl).preimage co)
    ⟨u-t,by simpa only [Set.mem_preimage,f,add_sub_cancel] using
      (show t+(u-t) ∈ U ∩ Cᶜ from by simpa using And.intro hu bad)⟩
  exact miss (h (t+q) mem (by simpa using hq))

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1.H1 := by
  intro motions lift n j X hx A B E finite Y
  obtain ⟨t,te,K,L,_,dense,ht,ha,fixed,model,move⟩ :=
    motions n X hx.1 A B E finite.countable
  refine ⟨t,te,?_⟩
  intro hy s Z G hz gz dg tg
  obtain ⟨r,x,x0,step⟩ := lift n j X hx A B t K L ht ha fixed model
    hy s Z G hz gz dg tg
  obtain ⟨v,dv,ev⟩ := move r x x0
  obtain ⟨D,m,M,F,dx,sm,hm,fm,df,tf,T,dt,central,near⟩ :=
    step v dv (ev.mono fun _ h => ⟨h.1,h.2.1⟩)
  refine ⟨D,m,M,F,dx,sm,hm,fm,df,tf,T,dt,central,?_⟩
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp (near.and ev)
  have fixes (τ : ℂ ≃+* ℂ) (hτ : ∀ z : L, τ z = z.val) (c : ℂ) (hc : c ∈ K) :
      τ c = c := hτ (algebraMap K L ⟨c,hc⟩)
  filter_upwards [op.mem_nhds mem] with u hu y hyz
  have tm := (sub hu).1.1 hyz
  have fx := dx (fm tm)
  refine ⟨tm,fx,?_⟩
  let P := fun a : ℂ => F (T (a,y))
  obtain ⟨_,_,rep⟩ := hx.1
  obtain ⟨z,hz0,zp,_⟩ := (rep _).mp fx
  refine ⟨z,hz0,zp,?_⟩
  obtain ⟨k,hk⟩ : ∃ k, z k ≠ 0 := Function.ne_iff.mp hz0
  let J := fun (a : ℂ) (b : Fin (n+1) → ℂ) => ∑ i, b i * P a (i,k)
  have cont (b) : Continuous (fun a => J a b) := by
    have cp : Continuous P := F.continuous.comp
      (dt.continuous.comp (continuous_id.prodMk continuous_const))
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_apply (i,k)).comp cp)
  have eq : J u A = u * J u B := by
    refine dense_shift (t := t) dense op (isClosed_eq (cont A) (continuous_id.mul (cont B))) ?_ hu
    intro a hU shift
    obtain ⟨τ,tt,fix,trans⟩ := (sub hU).2.2.2 shift
    obtain ⟨w,hw,⟨b,hb,wb⟩,val⟩ := (sub hU).1.2 shift τ tt fix trans y hyz
    obtain ⟨l,_,pl,linear⟩ := (gz hb).2
    have shifted := dot_eq_zero_of_projPt_eq hw (pl.trans wb)
      (fun i => A i - t * B i) (by
        simp only [sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,
          linear,sub_self])
    simp only [sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,
      sub_eq_zero] at shifted
    have lin := congrArg τ shifted
    simp only [map_sum,map_mul,tt,show ∀ i, τ (A i) = A i from fun i =>
      fixes τ fix _ (fixed i).1,show ∀ i, τ (B i) = B i from fun i =>
      fixes τ fix _ (fixed i).2] at lin
    change J a A = a * J a B
    have pa : P a = projPt (τ ∘ w) := val
    unfold J
    rw [pa,dot_projPt_col,dot_projPt_col]
    simp only [Function.comp_apply,lin,mul_assoc,mul_div_assoc]
  have pu : P u = projPt z := zp.symm
  unfold J at eq
  rw [pu,dot_projPt_col,dot_projPt_col,← mul_div_assoc,← mul_assoc] at eq
  exact mul_right_cancel₀ (star_ne_zero.mpr hk)
    ((div_left_inj' (normSum_ne_zero' hz0)).mp eq)

end OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1
