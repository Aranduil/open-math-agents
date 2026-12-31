import OMAReductions.R_wp_hodge_conjecture_R3_H2_R3_H1_R1

-- Reduction wp-hodge-conjecture.R3.H2.R3.H1.R1.H1.R1 of step wp-hodge-conjecture.R3.H2.R3.H1.R1.H1
-- Credit: @William7743

/-!
# Detecting a rational Hodge period by finite linear systems

This is a conditional reduction. H1 is open. The remaining ingredients
are a strict dimension inequality H2, a topological realization H3 and a
smooth retraction with a finite covering H4.

Fix a small cover of X by balls and a smooth neighborhood retraction R.
For each ordered tuple of centers take the simplex obtained by affine
interpolation and apply R. Its real period is projected linearly to the
rationals. The resulting finite table stays fixed throughout the test.

H1 asks for a bounded family of coefficients of one fixed degree, with
one fixed point of normalization. At each precision we can use different
coefficients and finitely many unit lifts where the polynomial is small.
Assign a covering label to each lift. On tuples of sufficiently close
projective points, test whether the pulled-back rational table is an
alternating coboundary on ordered faces. The requirement is that this
finite system has no rational solution. No equation is required to
vanish on the samples. No cycle on a singular support is given.

Bounded coefficients have a convergent subsequence. The normalization
keeps its limit nonzero on X. Outside any neighborhood of the resulting
proper section, the norm of the limit polynomial on unit lifts has a
positive lower bound. Thus all the samples eventually lie inside the
neighborhood from H3. Finite dimensional obstruction gives a cycle,
and an ambient prism compares the coarse simplices with retracted fine
ones. Both the interpolation and the finite cover are held fixed.

For @Hennyrick's original statement, @zxcipo753's dual formulation and
the singular support step in #401449 after #327251 by @William7743.
Apache-2.0.
-/

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1
open OMA.S_wp_hodge_conjecture Set Filter
open MvPolynomial (eval)
open scoped Classical BigOperators Topology

/-- Failure of exactness in a finite linear system at arbitrary accuracy. -/
def H1 : Prop :=
  ∀ n s k X, 1 ≤ k → k ≤ s → SmoothProj n (s+1) X →
    ∀ c, ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω, OffDiagonalTest X (s+1) k ω → period ω c = 0) →
    ∀ η : AmbientForm (HSpace n) (2*k),
    ((∀ r : ℕ, ContDiff ℝ r η) ∧
      ∀ (U : Set (HChartSpace (s+1))) g,
        HolLiftInto X U g → ∀ u ∈ U,
          let f := fun t => projPt (g t)
          let D := fderiv ℝ f u
          (∀ v : Fin (2*k+1) → HChartSpace (s+1),
            extDeriv η (f u) (D ∘ v) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace (s+1),
            η (f u) (fun j => D (z • v j)) =
              (z^k * (star z)^k) * η (f u) (D ∘ v)) →
    (∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → ∃ q : ℚ, (q : ℝ) = (period η v).re) →
    0 < (period η c).re →
    (∀ Y ⊆ X, SmoothProj n s Y →
      ∀ v, ChainIn Y v → IsSmoothChain v → IsCycle v → (period η v).re = 0) →
    ∀ (R : C(HSpace n,HSpace n)) r, 0 < r →
      (∀ m : ℕ, ContDiff ℝ m R) → (∀ x ∈ X, R x = x) →
      (∀ x ∈ X, ∀ y, dist y x < 4*r → R y ∈ X) →
    ∀ (m : ℕ) (u : Fin m → HSpace n), (∀ i, u i ∈ X) →
      (∀ x ∈ X, ∃ i, dist (u i) x < r) →
    ∀ D : (Fin (2*k+1) → Fin m) → Simplex (2*k) (HSpace n),
      (∀ v t, D v t = R (∑ i, t.val i • u (v i))) →
    ∀ L : ℝ →ₗ[ℚ] ℚ, L 1 = 1 →
    ∃ (e a : ℕ) (P : Fin a → MvPolynomial (Fin (n+1)) ℂ)
      (w : Fin (n+1) → ℂ) (B : ℝ),
      (∀ j, (P j).IsHomogeneous e) ∧ w ≠ 0 ∧ projPt w ∈ X ∧
    ∀ ε : ℝ, 0 < ε →
    ∃ (b : Fin a → ℂ) (l : ℕ) (z : Fin l → (Fin (n+1) → ℂ)) (h : Fin l → Fin m),
      ‖b‖ ≤ B ∧ (∑ j, b j * eval w (P j)) = 1 ∧
      (∀ i, ‖z i‖ = 1 ∧ projPt (z i) ∈ X ∧
        ‖∑ j, b j * eval (z i) (P j)‖ < ε) ∧
      (∀ i, dist (u (h i)) (projPt (z i)) < r) ∧
      ¬ ∃ A : (Fin (2*k) → Fin l) → ℚ,
        ∀ v : Fin (2*k+1) → Fin l,
        (∀ i j, dist (projPt (z (v i))) (projPt (z (v j))) < ε) →
          (∑ i : Fin (2*k+1), (-1:ℚ)^i.val * A (v ∘ i.succAbove)) =
            L (simplexPeriod η (D (h ∘ v))).re

/-- Algebraic dimension drop for a proper subset of a connected manifold. -/
def H2 : Prop :=
  ∀ n s X, SmoothProj n (s+1) X →
    ∀ Z, ProjAlg n Z → Z ⊆ X → (∃ x ∈ X, x ∉ Z) → SmallSupport n s Z

/-- A finite inconsistent system in a sufficiently small neighborhood
yields an ordinary cycle on the exact support with nonzero ambient period. -/
def H3 : Prop :=
  ∀ n (X Z : Set (HSpace n)), Z ⊆ X → ProjAlg n Z →
    ∀ (k : ℕ), 0 < k → ∀ η : AmbientForm (HSpace n) k,
    ∀ (R : C(HSpace n,HSpace n)) (r : ℝ), 0 < r →
      (∀ m : ℕ, ContDiff ℝ m R) → (∀ x ∈ X, R x = x) →
      (∀ x ∈ X, ∀ y, dist y x < 4*r → R y ∈ X) →
    ∀ (m : ℕ) (u : Fin m → HSpace n), (∀ i, u i ∈ X) →
      (∀ x ∈ X, ∃ i, dist (u i) x < r) →
    ∀ D : (Fin (k+1) → Fin m) → Simplex (k) (HSpace n),
      (∀ v (t : BarySimplex k), D v t = R (∑ i, t.val i • u (v i))) →
    ∀ L : ℝ →ₗ[ℚ] ℚ, L 1 = 1 →
    ∃ (U : Set (HSpace n)) (δ : ℝ), IsOpen U ∧ Z ⊆ U ∧ 0 < δ ∧
    ∀ (ε : ℝ), 0 < ε → ε < δ →
    ∀ (l : ℕ) (x : Fin l → HSpace n) (h : Fin l → Fin m),
      (∀ i, x i ∈ X ∩ U) →
      ((∀ i, dist (u (h i)) (x i) < r) ∧
      ¬ ∃ A : (Fin (k) → Fin l) → ℚ,
        ∀ v : Fin (k+1) → Fin l,
        (∀ i j, dist (x (v i)) (x (v j)) < ε) →
          (∑ i : Fin (k+1), (-1:ℚ)^i.val * A (v ∘ i.succAbove)) =
            L (simplexPeriod η (D (h ∘ v))).re) →
    ∃ c' : Chain k (HSpace n), ChainIn Z c' ∧ IsCycle c' ∧
      ∃ y : Chain k (HSpace n), ChainIn X y ∧ IsSmoothChain y ∧ IsCycle y ∧
        (period η y).re ≠ 0 ∧ ∃ b, ChainIn X b ∧ boundary k b = c' - y

/-- Smooth retraction and a finite cover by small balls. -/
def H4 : Prop :=
  ∀ n d X, SmoothProj n d X →
    ∃ (R : C(HSpace n,HSpace n)) (r : ℝ), 0 < r ∧
      (∀ m : ℕ, ContDiff ℝ m R) ∧ (∀ x ∈ X, R x = x) ∧
      (∀ x ∈ X, ∀ y, dist y x < 4*r → R y ∈ X) ∧
    ∃ (m : ℕ) (u : Fin m → HSpace n),
      (∀ i, u i ∈ X) ∧ (∀ x ∈ X, ∃ i, dist (u i) x < r)

open OMA.R_wp_hodge_conjecture_R3_H2_R3.ProjectiveImages (projPt_eq_iff eval_smul)
open OMA.R_wp_hodge_conjecture_R3_H2_R3.GeometricExtension
open MvPolynomial

lemma split_rat : ∃ L : ℝ →ₗ[ℚ] ℚ, L 1 = 1 := by
  let i : ℚ →ₗ[ℚ] ℝ := Algebra.linearMap ℚ ℝ
  have inj : Function.Injective i := by
    intro a b h
    exact Rat.cast_injective (α:=ℝ) h
  obtain ⟨L,h⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have z : i 1 = 1 := by change (↑(1:ℚ) : ℝ) = 1;exact Rat.cast_one
  exact ⟨L,by rw [← z];exact LinearMap.congr_fun h 1⟩

variable {n a e : ℕ} {X U : Set (HSpace n)}
    {P : Fin a → MvPolynomial (Fin (n+1)) ℂ}
    {b : Fin a → ℂ} {w : Fin (n+1) → ℂ}

lemma interpolate (u : Fin a → HSpace n) (R : C(HSpace n,HSpace n)) (k : ℕ) :
    ∃ D : (Fin (k+1) → Fin a) → Simplex k (HSpace n),
      ∀ v (t : BarySimplex k), D v t = R (∑ i, t.val i • u (v i)) := by
  have c (v : Fin (k+1) → Fin a) :
      Continuous (fun t : BarySimplex k => ∑ i, t.val i • u (v i)) :=
    continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp continuous_subtype_val).smul
      continuous_const)
  exact ⟨fun v => ⟨_,R.continuous.comp (c v)⟩,fun _ _ => rfl⟩

lemma closed_cut (h : ProjAlg n X) (hom : ∀ i, (P i).IsHomogeneous e)
    (b : Fin a → ℂ) :
    ProjAlg n {x ∈ X | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∑ i, b i * eval z (P i) = 0} := by
  obtain ⟨A,t,eq⟩ := h
  let f := ∑ i, C (b i) * P i
  have hf : f.IsHomogeneous e := IsHomogeneous.sum _ _ _ (fun i _ => (hom i).C_mul _)
  have ef (z) : eval z f = ∑ i, b i * eval z (P i) := by
    simp only [f,map_sum,map_mul,eval_C]
  refine ⟨insert f A,?_,?_⟩
  · rintro _ (rfl|m)
    · exact ⟨e,hf⟩
    exact t _ m
  intro x
  constructor
  · rintro ⟨hx,z,nz,rfl,g⟩
    obtain ⟨v,nv,k,hv⟩ := (eq _).mp hx
    obtain ⟨c,_,m⟩ := (projPt_eq_iff nz nv).mp k.symm
    refine ⟨z,nz,rfl,?_⟩
    rintro p (rfl|b)
    · exact (ef z).trans g
    obtain ⟨d,hd⟩ := t p b
    rw [show z = c • v from funext m,eval_smul hd,hv _ b,mul_zero]
  rintro ⟨z,nz,rfl,hz⟩
  exact ⟨(eq _).mpr ⟨z,nz,rfl,fun p hp => hz p (Or.inr hp)⟩,
    z,nz,rfl,(ef z).symm.trans (hz f (Or.inl rfl))⟩

lemma proper_cut (mx : projPt w ∈ X) (nw : w ≠ 0) (hom : ∀ i, (P i).IsHomogeneous e)
    (normed : ∑ i, b i * eval w (P i) = 1) :
    ∃ x ∈ X, x ∉ {x ∈ X | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∑ i, b i * eval z (P i) = 0} := by
  refine ⟨_,mx,?_⟩
  rintro ⟨_,z,nz,k,h⟩
  obtain ⟨c,nc,q⟩ := (projPt_eq_iff nz nw).mp k
  have join : ∑ i, b i * eval z (P i) = c^e * ∑ i, b i * eval w (P i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show z = c • w from funext q,eval_smul (hom i),mul_left_comm]
  rw [join,normed,mul_one] at h
  exact pow_ne_zero e nc h

set_option maxHeartbeats 800000 in
lemma eventually_in (hX : ProjAlg n X) (o : IsOpen U) (inc :
    {x ∈ X | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∑ i, b i * eval z (P i) = 0} ⊆ U) :
    ∀ᶠ q : ℝ × (Fin a → ℂ) in 𝓝 (0,b),
    ∀ z : Fin (n+1) → ℂ, ‖z‖ = 1 → projPt z ∈ X →
      ‖∑ i, q.2 i * eval z (P i)‖ < q.1 → projPt z ∈ U := by
  let S := Metric.sphere (0 : Fin (n+1) → ℂ) 1
  have kn : IsCompact S := isCompact_sphere _ _
  have nz {z} (hz : z ∈ S) : z ≠ 0 := by
    have z1 : ‖z‖ = 1 := by simpa only [S,Metric.mem_sphere,dist_zero_right] using hz
    rintro rfl
    simp at z1
  have cont : ContinuousOn projPt S :=
    fun z hz => (contDiffAt_projPt (nz hz) 1).continuousAt.continuousWithinAt
  let W := S ∩ projPt ⁻¹' (X \ U)
  have cl : IsClosed W :=
    cont.preimage_isClosed_of_isClosed kn.isClosed ((projective_compact hX).isClosed.sdiff o)
  have kw : IsCompact W := kn.of_isClosed_subset cl inter_subset_left
  have away : ∀ᶠ q : ℝ × (Fin a → ℂ) in 𝓝 (0,b),
      ∀ z ∈ W, q.1 < ‖∑ i, q.2 i * eval z (P i)‖ := by
    apply kw.eventually_forall_of_forall_eventually
    intro z hz
    have c : Continuous (fun p : (ℝ × (Fin a → ℂ)) × (Fin (n+1) → ℂ) =>
        ‖∑ i, p.1.2 i * eval p.2 (P i)‖) :=
      (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst.snd).mul
          ((P i).continuous_eval.comp continuous_snd)).norm
    apply continuous_fst.fst.continuousAt.eventually_lt c.continuousAt
    exact norm_pos_iff.mpr fun e => hz.2.2 (inc ⟨hz.2.1,z,nz hz.1,rfl,e⟩)
  filter_upwards [away] with q k z hz mz sm
  by_contra out
  have m : z ∈ W := ⟨by simpa only [S,Metric.mem_sphere,dist_zero_right] using hz,⟨mz,out⟩⟩
  exact (k z m).not_ge sm.le

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1.H1 := by
  intro obstruction strict realize tube
  intro n s k X hk ks sx c ic sc zc dc η hc ra po van
  obtain ⟨R,r,hr,reg,fix,land,m,u,mu,cover⟩ := tube n _ X sx
  obtain ⟨D,intp⟩ := interpolate u R (2*k)
  obtain ⟨L,one⟩ := split_rat
  obtain ⟨e,a,P,w,B,h,nw,mw,sample⟩ :=
    obstruction n s k X hk ks sx c ic sc zc dc η hc ra po van R r hr reg fix land
      m u mu cover D intp L one
  let ε := fun j : ℕ => 1 / ((j:ℝ)+1)
  have hp (j) : 0 < ε j := by unfold ε;positivity
  have lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose b l z t bound normed good near bad using fun j => sample _ (hp j)
  have mem (j) : b j ∈ Metric.closedBall 0 B := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact bound j
  obtain ⟨y,_,φ,mono,conv⟩ := (isCompact_closedBall _ _).tendsto_subseq mem
  have norm : ∑ i, y i * eval w (P i) = 1 := by
    have co : Continuous (fun y : Fin a → ℂ => ∑ i, y i * eval w (P i)) :=
      continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)
    exact tendsto_nhds_unique_of_eventuallyEq ((co.tendsto y).comp conv)
      tendsto_const_nhds (Eventually.of_forall fun j => normed (φ j))
  let Z := {x ∈ X | ∃ v : Fin (n+1) → ℂ, v ≠ 0 ∧ projPt v = x ∧
    ∑ i, y i * eval v (P i) = 0}
  have alg : ProjAlg n Z := closed_cut sx.1 h y
  have sub : Z ⊆ X := fun _ hx => hx.1
  have sz := strict n s X sx Z alg sub (proper_cut mw nw h norm)
  obtain ⟨U,δ,o,inc,pos,suff⟩ :=
    realize n X Z sub alg (2*k) (by omega) η R r hr reg fix land m u mu cover D intp L one
  have small := lim.comp mono.tendsto_atTop
  have ev := (small.prodMk_nhds conv).eventually (eventually_in sx.1 o inc)
  obtain ⟨j,all,lt⟩ := (ev.and (small.eventually (gt_mem_nhds pos))).exists
  refine ⟨Z,sub,sz,suff _ (hp (φ j)) lt _ (fun i => projPt (z (φ j) i))
    (t (φ j)) ?_ ⟨near (φ j),bad (φ j)⟩⟩
  intro i
  obtain ⟨g,mx,sm⟩ := good (φ j) i
  exact ⟨mx,all _ g mx sm⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1
end
