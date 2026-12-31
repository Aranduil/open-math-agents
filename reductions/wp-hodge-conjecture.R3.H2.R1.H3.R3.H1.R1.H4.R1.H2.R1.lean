import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1_H4_R1
import Mathlib

/-!
# Finite rational detection on a Segre cube

The starting point is the generation problem of @Zihanbubu in #404295,
after the cube construction of @William7743 and the original question
of @Hennyrick. This is a conditional reduction. The existence and
comparison assertions below remain open.

* H1 asks for a fixed finite list of smooth cycles. Each nonzero rational
  pure period vector gives weights on this list. For some projector the
  weighted sum of the images must be nonbounding in the idempotent locus.
  The choice of projector may depend on the vector. Polynomial columns
  generate its image on the cone. Conjugate-polynomial columns generate
  its kernel. No local differentiability data are requested.
* H2 asks for the reverse inclusion. Every rational cocycle on that
  locus, pulled back by such a projector, gives a rational combination
  of pure periods on smooth cycles. This comparison is motivated by
  Chern classes of the image bundle.

Solve the normal equations in the sampled image of the rational span
of the pullbacks. By H2 the residual remains a pure period vector. By
H1 and the supported-boundary separation lemma of Route04.Secant, a
nonzero residual would have nonzero scalar product with one pullback,
contradicting the normal equations. Thus the equality holds on every
smooth cycle. The sample may contain repetitions and we need no rank
or injectivity assumption.

For the regularity step, lift the columns of the projector and of its
complement separately. Near each base point their sum is a unit.
Right multiplication by its inverse gives the required smooth extension.
The holomorphic image lift supplies the second matrix of the local frame.
Constant polynomials then suffice for the twist periods. A final zero
reading fixes all values outside the tested cycles.
-/

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1_H4_R1_H2_R1
open OMA.S_wp_hodge_conjecture Filter
open scoped Topology

/-- The rational normal equations on a subspace of sampled vectors have
a solution over the base field, even for a redundant sampling family. -/
private lemma normal {m : ℕ} (V : Submodule ℚ (Fin m → ℚ)) (u : Fin m → ℚ) :
    ∃ v ∈ V, ∀ w ∈ V, (u - v) ⬝ᵥ w = 0 := by
  let G : V →ₗ[ℚ] Module.Dual ℚ V :=
    { toFun := fun v => ((dotProductBilin ℚ ℚ v.val).comp V.subtype)
      map_add' := by
        intro v w
        ext x
        exact add_dotProduct v.val w.val x.val
      map_smul' := by
        intro a v
        ext x
        exact smul_dotProduct a v.val x.val }
  have hG : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot]
    refine eq_bot_iff.mpr fun v hv => ?_
    have h : G v = 0 := hv
    have z : v.val ⬝ᵥ v.val = 0 := DFunLike.congr_fun h v
    exact (show v = 0 from Subtype.ext (dotProduct_self_eq_zero.mp z))
  have onto : Function.Surjective G :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hG
  obtain ⟨v,hv⟩ := onto ((dotProductBilin ℚ ℚ u).comp V.subtype)
  refine ⟨v.val,v.property,fun w hw => ?_⟩
  rw [sub_dotProduct, sub_eq_zero]
  exact (DFunLike.congr_fun hv ⟨w,hw⟩).symm

/-- A nonzero correlation on one fixed finite sample suffices. In
particular the conclusion is equality on the full, possibly infinite
domain. Neither injectivity of sampling nor a dimension bound is assumed. -/
private lemma descent {I : Type} (W : Submodule ℚ (I → ℚ)) (D : Set (I → ℚ))
    (hin : D ⊆ W) {m : ℕ} (e : Fin m → I)
    (h : ∀ f ∈ W, f ≠ 0 → ∃ g ∈ D,
      (∑ i, f (e i) * g (e i)) ≠ 0) :
    W ≤ Submodule.span ℚ D := by
  intro f hf
  let R := LinearMap.funLeft ℚ ℚ e
  let S := Submodule.span ℚ D
  obtain ⟨_,⟨g,hg,rfl⟩,hn⟩ := normal (S.map R) (R f)
  have le : S ≤ W := Submodule.span_le.mpr hin
  by_cases hz : f - g = 0
  · exact (sub_eq_zero.mp hz).symm ▸ hg
  obtain ⟨v,hv,hv0⟩ := h (f-g) (W.sub_mem hf (le hg)) hz
  exact (hv0 (hn (R v) ⟨v, Submodule.subset_span hv, rfl⟩)).elim

/-- Lifting the rational span needs equality only on the specified
cycles. All other values can be corrected at the end by a zero reading. -/
private lemma liftSpan {I C : Type} (a : I → C) (D : Set (I → ℚ))
    (T : Set (C → ℂ))
    (gen : ∀ g ∈ D, ∃ q ∈ T, ∀ i, q (a i) = (g i : ℂ))
    (off : ∀ q, (∀ i, q (a i) = 0) → q ∈ T)
    (f : I → ℚ) (hf : f ∈ Submodule.span ℚ D)
    (p : C → ℂ) (hp : ∀ i, (f i : ℂ) = p (a i)) :
    p ∈ Submodule.span ℂ T := by
  let A := Submodule.span ℂ T
  have ex : ∃ q ∈ A, ∀ i, q (a i) = (f i : ℂ) := by
    clear hp
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨q,hq,h⟩ := gen g hg
      exact ⟨q, Submodule.subset_span hq, h⟩
    | zero => exact ⟨0,A.zero_mem,by simp⟩
    | add f g _ _ h k =>
      obtain ⟨q,hq,eq⟩ := h
      obtain ⟨r,hr,er⟩ := k
      exact ⟨q+r,A.add_mem hq hr,by simp [eq,er]⟩
    | smul c f _ h =>
      obtain ⟨q,hq,eq⟩ := h
      exact ⟨(c : ℂ) • q,A.smul_mem _ hq,by simp [eq]⟩
  obtain ⟨q,hq,eq⟩ := ex
  have h : p-q ∈ A := Submodule.subset_span (off _ (by intro i; simp [eq,hp]))
  simpa only [sub_add_cancel] using A.add_mem h hq

private lemma smooth_eval {N : ℕ} (p : MvPolynomial (Fin (N+1)) ℂ) :
    ContDiff ℂ 2 (fun z : Fin (N+1) → ℂ => MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using
      (contDiff_const : ContDiff ℂ 2 (fun _ : Fin (N+1) → ℂ => a))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (by fun_prop)

/-- Polynomial generators for individual vectors give an operator-valued
lifting equal to the specified projection at a base point. -/
private lemma liftColumns {N r : ℕ} {D : Set (Fin (N+1) → ℂ)}
    {P : (Fin (N+1) → ℂ) → (Fin (r+1) → ℂ) →L[ℂ] (Fin (r+1) → ℂ)}
    {w : Fin (N+1) → ℂ} (a : (Fin (N+1) → ℂ) → (Fin (N+1) → ℂ))
    (col : ∀ v, ∃ p : Fin (r+1) → MvPolynomial (Fin (N+1)) ℂ,
      let u := fun z i => MvPolynomial.eval (a z) (p i)
      u w = P w v ∧ ∀ z ∈ D, P z (u z) = u z) :
    ∃ S : (Fin (N+1) → ℂ) → (Fin (r+1) → ℂ) →L[ℂ] (Fin (r+1) → ℂ),
      ContDiff ℂ 2 S ∧ S (a w) = P w ∧ ∀ z ∈ D, P z * S (a z) = S (a z) := by
  let L := Fin (r+1) → ℂ
  let W := Fin (N+1) → ℂ
  let b := Pi.basisFun ℂ (Fin (r+1))
  choose p hp using fun i => col (b i)
  let u := fun i (z : W) j => MvPolynomial.eval z (p i j)
  let c : Fin (r+1) → L →L[ℂ] ℂ := fun i => ContinuousLinearMap.proj i
  let S := fun z : W => ∑ i, (ContinuousLinearMap.smulRightL ℂ L L (c i)) (u i z)
  have act (z : W) (v : L) : S z v = ∑ i, v i • u i z := by
    dsimp only [S]
    rw [ContinuousLinearMap.sum_apply]
    rfl
  refine ⟨S, ?_, ?_, ?_⟩
  · refine ContDiff.sum fun i _ => ?_
    exact (ContinuousLinearMap.smulRightL ℂ L L (c i)).contDiff.comp
      (contDiff_pi.mpr fun j => smooth_eval (p i j))
  · apply ContinuousLinearMap.ext
    intro v
    rw [act]
    calc
      _ = ∑ i, ((b.repr v) i) • P w (b i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact congrArg (fun t => v i • t) (hp i).1
      _ = _ := by
        have g := congrArg (P w) (b.sum_repr v)
        simpa only [map_sum, map_smul] using g
  · intro z hz
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.mul_apply, act, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul]
      exact congrArg (fun t => v i • t) ((hp i).2 z hz)

set_option maxHeartbeats 1100000 in
/-- Combine polynomial columns in the image with conjugate-polynomial
columns in the kernel. Their sum is the identity at the base point.
This supplies the ambient smooth extension locally, without any
smoothness assumption on the continuous idempotent. -/
private lemma assemble {N r : ℕ} {D : Set (Fin (N+1) → ℂ)}
    {P : (Fin (N+1) → ℂ) → (Fin (r+1) → ℂ) →L[ℂ] (Fin (r+1) → ℂ)}
    {w : Fin (N+1) → ℂ} (hp : P w * P w = P w)
    (col : ∀ b : Bool,
      let Q := fun z => if b then 1 - P z else P z
      ∀ v, ∃ p : Fin (r+1) → MvPolynomial (Fin (N+1)) ℂ,
      let u := fun z i => MvPolynomial.eval (if b then star z else z) (p i)
      u w = Q w v ∧ ∀ z ∈ D, Q z (u z) = u z) :
    ∃ f S : (Fin (N+1) → ℂ) → (Fin (r+1) → ℂ) →L[ℂ] (Fin (r+1) → ℂ),
      ContDiffAt ℝ 2 f w ∧ ContDiffAt ℝ 2 S w ∧ DifferentiableAt ℂ S w ∧
      S w * P w = P w ∧ ∀ᶠ z in 𝓝 w, z ∈ D → f z = P z ∧ P z * S z = S z := by
  let W := Fin (N+1) → ℂ
  obtain ⟨S,dS,hS,eS⟩ := liftColumns (w:=w) (P:=P) (D:=D) id (col false)
  obtain ⟨T,dT,hT,eT⟩ := liftColumns (w:=w) (P:=fun z => 1 - P z) (D:=D)
    (fun z => star z) (col true)
  have dh : ContDiff ℝ 2 (fun z : Fin (N+1) → ℂ => star z) := by
    refine contDiff_pi.mpr fun i => ?_
    change ContDiff ℝ 2 (fun z : Fin (N+1) → ℂ => Complex.conjCLE (z i))
    exact Complex.conjCLE.contDiff.comp (by fun_prop)
  let B := fun z : W => S z + T (star z)
  have hw : B w = 1 := by
    change S w + T (star w) = 1
    change S w = P w at hS
    rw [hS,hT,add_sub_cancel]
  have dB : ContDiffAt ℝ 2 B w :=
    ((dS.restrict_scalars ℝ).add ((dT.restrict_scalars ℝ).comp dh)).contDiffAt
  have hi : IsUnit (B w) := hw.symm ▸ isUnit_one
  have inv : ContDiffAt ℝ 2 Ring.inverse (B w) := by
    rw [hw]
    exact contDiffAt_ringInverse ℝ 1
  refine ⟨fun z => S z * Ring.inverse (B z), S,
    (dS.restrict_scalars ℝ).contDiffAt.mul (inv.comp w dB),
    (dS.restrict_scalars ℝ).contDiffAt, dS.differentiable (by norm_num) w, ?_, ?_⟩
  · change S w = P w at hS
    rw [hS,hp]
  · filter_upwards [dB.continuousAt (Units.isOpen.mem_nhds hi)] with z hz
    intro zD
    have h : (1 - P z) * T (star z) = T (star z) := eT z zD
    have t : P z * T (star z) = 0 := by
      rw [sub_mul, one_mul, sub_eq_self] at h
      exact h
    have s : P z * S z = S z := eS z zD
    have a : P z * B z = S z := by
      dsimp only [B]
      rw [mul_add, s, t, add_zero]
    refine ⟨?_,s⟩
    rw [← a, mul_assoc, Ring.mul_inverse_cancel _ hz, mul_one]

set_option maxHeartbeats 2400000 in
/-- Detection of the weighted finite sum by one polynomially generated bundle. -/
def H1 : Prop :=
  ∀ n d (Z : Set (HSpace n)), SmoothProj n d Z → SimplyConnectedSpace (↥Z) → 0 < d → ∀ k, k≤d →
  let i := d+k
  let j := d+(d-k)
  let N := (n+1)^3-1
  let e : Fin (N+1) ≃ (Fin 3 → Fin (n+1)) := Fintype.equivOfCardEq
    (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow 3 (n+1) (by omega))])
  let V := HSpace N
  let X := {y : V | ∃ x : Fin 3 → HSpace n, (∀ t, x t∈Z) ∧
    ∀ a b, y (a,b)=∏ t, x t (e a t,e b t)}
  let Y := {y : Chain (2*j) V // ChainIn X y ∧ IsSmoothChain y ∧ IsCycle y}
  let W := Submodule.span ℚ {f : Y → ℚ | ∃ η : AmbientForm V (2*j),
    (∀ r : ℕ, ContDiff ℝ r η) ∧
    (∀ U g, HolLiftInto X (d:=i+j) U g → ∀ x∈U,
      let a := fun t => projPt (g t)
      let D := fderiv ℝ a x
      (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
        η (a x) (fun t => D (z • v t))=z^j*star z^j*η (a x) (D ∘ v)) ∧
    ∀ y : Y, (f y : ℂ)=period η y.val}
  ∃ (m : ℕ) (y : Fin m → Y), ∀ f∈W, f ≠ 0 → ∃ r : ℕ,
  let L := Fin (r+1) → ℂ
  let E := L →L[ℂ] L
  let D := {w : Fin (N+1) → ℂ | w≠0 ∧ projPt w∈X}
  ∃ F : C(V,E), (∀ x∈X, F x * F x=F x) ∧ (∃ B : ℝ, ∀ x∈X, ‖F x‖≤B) ∧
    (∀ b : Bool,
      let P := fun z => if b then 1 - F (projPt z) else F (projPt z)
      ∀ w∈D, ∀ v : L, ∃ p : Fin (r+1) → MvPolynomial (Fin (N+1)) ℂ,
      let u := fun z i => MvPolynomial.eval (if b then star z else z) (p i)
      u w=P w v ∧ ∀ z∈D, P z (u z)=u z) ∧
    ¬∃ c, ChainIn {a : E | a*a=a} c ∧ boundary (2*j) c =
      ∑ t, f (y t) • Finsupp.mapDomain (fun s : Simplex (2*j) V => F.comp s) (y t).val

set_option maxHeartbeats 2400000 in
/-- Purity of rational readings of the same class of idempotents. -/
def H2 : Prop :=
  ∀ n d (Z : Set (HSpace n)), SmoothProj n d Z → SimplyConnectedSpace (↥Z) → 0 < d → ∀ k, k≤d →
  let i := d+k
  let j := d+(d-k)
  let N := (n+1)^3-1
  let e : Fin (N+1) ≃ (Fin 3 → Fin (n+1)) := Fintype.equivOfCardEq
    (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow 3 (n+1) (by omega))])
  let V := HSpace N
  let X := {y : V | ∃ x : Fin 3 → HSpace n, (∀ t, x t∈Z) ∧
    ∀ a b, y (a,b)=∏ t, x t (e a t,e b t)}
  let Y := {y : Chain (2*j) V // ChainIn X y ∧ IsSmoothChain y ∧ IsCycle y}
  let W := Submodule.span ℚ {f : Y → ℚ | ∃ η : AmbientForm V (2*j),
    (∀ r : ℕ, ContDiff ℝ r η) ∧
    (∀ U g, HolLiftInto X (d:=i+j) U g → ∀ x∈U,
      let a := fun t => projPt (g t)
      let D := fderiv ℝ a x
      (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
        η (a x) (fun t => D (z • v t))=z^j*star z^j*η (a x) (D ∘ v)) ∧
    ∀ y : Y, (f y : ℂ)=period η y.val}
  ∀ r : ℕ,
  let L := Fin (r+1) → ℂ
  let E := L →L[ℂ] L
  let D := {w : Fin (N+1) → ℂ | w≠0 ∧ projPt w∈X}
  ∀ F : C(V,E), (∀ x∈X, F x * F x=F x) ∧ (∃ B : ℝ, ∀ x∈X, ‖F x‖≤B) ∧
    (∀ b : Bool,
      let P := fun z => if b then 1 - F (projPt z) else F (projPt z)
      ∀ w∈D, ∀ v : L, ∃ p : Fin (r+1) → MvPolynomial (Fin (N+1)) ℂ,
      let u := fun z i => MvPolynomial.eval (if b then star z else z) (p i)
      u w=P w v ∧ ∀ z∈D, P z (u z)=u z) →
  ∀ h : Chain (2*j) E →ₗ[ℚ] ℚ, (∀ c, ChainIn {a : E | a*a=a} c → h (boundary (2*j) c)=0) →
    (fun y : Y => h (Finsupp.mapDomain (fun s : Simplex (2*j) V => F.comp s) y.val)) ∈ W

set_option maxHeartbeats 4600000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1_H4_R1.H2 := by
  intro test pure n d Z hZ hsc hd k hk i j N e V X η hη hrat
  let Y := {y : Chain (2*j) V // ChainIn X y ∧ IsSmoothChain y ∧ IsCycle y}
  let W := Submodule.span ℚ {f : Y → ℚ | ∃ η : AmbientForm V (2*j),
    (∀ r : ℕ, ContDiff ℝ r η) ∧
    (∀ U g, HolLiftInto X (d:=i+j) U g → ∀ x∈U,
      let a := fun t => projPt (g t)
      let D := fderiv ℝ a x
      (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
        η (a x) (fun t => D (z • v t))=z^j*star z^j*η (a x) (D ∘ v)) ∧
    ∀ y : Y, (f y : ℂ)=period η y.val}
  let M : Set (Y → ℚ) := {v | ∃ r : ℕ,
    let L := Fin (r+1) → ℂ
    let E := L →L[ℂ] L
    let D := {w : Fin (N+1) → ℂ | w≠0 ∧ projPt w∈X}
    ∃ F : C(V,E), ((∀ x∈X, F x * F x=F x) ∧ (∃ B : ℝ, ∀ x∈X, ‖F x‖≤B) ∧
      (∀ b : Bool,
        let P := fun z => if b then 1 - F (projPt z) else F (projPt z)
        ∀ w∈D, ∀ v : L, ∃ p : Fin (r+1) → MvPolynomial (Fin (N+1)) ℂ,
        let u := fun z i => MvPolynomial.eval (if b then star z else z) (p i)
        u w=P w v ∧ ∀ z∈D, P z (u z)=u z)) ∧
    ∃ h : Chain (2*j) E →ₗ[ℚ] ℚ, (∀ c, ChainIn {a : E | a*a=a} c → h (boundary (2*j) c)=0) ∧
      v = fun y : Y => h (Finsupp.mapDomain (fun s : Simplex (2*j) V => F.comp s) y.val)}
  have hin : M ⊆ W := by
    rintro _ ⟨r,F,hF,h,hh,rfl⟩
    exact pure n d Z hZ hsc hd k hk r F hF h hh
  obtain ⟨m,y,hy⟩ := test n d Z hZ hsc hd k hk
  have gen : W ≤ Submodule.span ℚ M := by
    apply descent W M hin y
    intro f hf hn
    obtain ⟨r,F,hi,hb,hc,ne⟩ := hy f hf hn
    obtain ⟨h,hh,he⟩ := Route04.Secant.detect _ ne
    refine ⟨_, ⟨r,F,⟨hi,hb,hc⟩,h,hh,rfl⟩, ?_⟩
    simpa only [map_sum, map_smul, smul_eq_mul] using he
  choose f hf using fun y : Y => hrat y.val y.property.1 y.property.2.1 y.property.2.2
  have hW : f ∈ W := Submodule.subset_span ⟨η,hη.1,hη.2,hf⟩
  refine liftSpan (fun y : Y => y.val) M _ ?_ ?_ f (gen hW) (period η) hf
  · rintro _ ⟨r,F,⟨hi,hb,hc⟩,h,hh,rfl⟩
    let L := Fin (r+1) → ℂ
    let E := L →L[ℂ] L
    let H : Chain (2*j) E →ₗ[ℚ] ℂ := (Algebra.linearMap ℚ ℂ).comp h
    let q := fun u => H (Finsupp.mapDomain (fun s : Simplex (2*j) V => F.comp s) u)
    refine ⟨q, ⟨fun u => Polynomial.C (q u),0,?_,?_⟩,fun _ => rfl⟩
    · intro u _ _ _
      exact Polynomial.eval_C
    · intro t _
      refine ⟨r,F,⟨hi,hb,?_⟩,H,?_,?_⟩
      · intro w hw
        exact assemble (P := fun z => F (projPt z))
          (D := {z | z ≠ 0 ∧ projPt z ∈ X}) (hi _ hw.2) (fun b => hc b w hw)
      · intro c hmem
        change (Algebra.linearMap ℚ ℂ) (h (boundary (2*j) c)) = 0
        rw [hh c hmem, map_zero]
      · intro u _ _ _
        exact Polynomial.eval_C
  · intro q hq
    refine ⟨fun _ => 0,0,?_,?_⟩
    · intro u hu hs hz
      exact (Polynomial.eval_zero.trans (hq ⟨u,hu,hs,hz⟩).symm)
    · intro t _
      refine ⟨0,0,⟨?_,⟨0,?_⟩,?_⟩,0,?_,?_⟩
      · simp
      · simp
      · intro w _
        exact ⟨0,0,contDiffAt_const,contDiffAt_const,differentiableAt_const _,
          by simp,Eventually.of_forall fun z _ => by simp⟩
      · simp
      · simp

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1_H4_R1_H2_R1
