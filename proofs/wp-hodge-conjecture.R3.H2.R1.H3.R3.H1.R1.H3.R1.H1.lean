import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1_H3_R1
import Mathlib.Analysis.Complex.Tietze

-- Step wp-hodge-conjecture.R3.H2.R1.H3.R3.H1.R1.H3.R1.H1
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402894
-- Credit: @William7743 and @drdedge for the projective compactness proof.
namespace Solo396137
namespace PairCompact
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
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

end PairCompact
end Solo396137

open OMA.S_wp_hodge_conjecture
open Set Filter
open scoped Topology
noncomputable section
namespace ImageChange

abbrev Op (L : Type) [NormedAddCommGroup L] [NormedSpace Complex L] :=
  ContinuousLinearMap (RingHom.id Complex) L L

section
variable {L : Type} [NormedAddCommGroup L] [NormedSpace Complex L]
  [FiniteDimensional Complex L] [CompleteSpace L]

lemma unitOfKernel (A : Op L) (h : forall v, A v = 0 -> v = 0) : IsUnit A := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  have inj : Function.Injective A := (injective_iff_map_eq_zero _).mpr h
  exact And.intro inj ((LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp inj)

-- A sends the two complementary spaces of P into those of F.
-- The two injectivity assumptions make A a unit.
def glue (F S P : Op L) := F * S + (1 - F) * (1 - P)
def changeTo (F S P : Op L) := S * Ring.inverse (glue F S P) * F

lemma leftGlue (F S P : Op L) (ff : F * F = F) :
    F * glue F S P = F * S := by
  rw [glue, mul_add, <- mul_assoc, ff, <- mul_assoc, mul_sub F 1 F, mul_one, ff, sub_self,
    zero_mul, add_zero]

lemma unitGlue (F P : Op L) (ff : F * F = F) (pp : P * P = P)
    (a : forall v, P v = v -> F v = 0 -> v = 0)
    (b : forall v, F v = v -> P v = 0 -> v = 0) :
    IsUnit (glue F P P) := by
  apply unitOfKernel
  intro v hv
  have x : F (P v) = 0 := by
    change (F * P) v = 0
    rw [<- leftGlue F P P ff, mul_apply_eq_comp, hv, map_zero]
  have pv : P v = 0 := a _ (DFunLike.congr_fun pp v) x
  apply b v _ pv
  simp only [glue, add_apply, mul_apply_eq_comp,
    sub_apply, one_apply_eq_self, pv, map_zero, zero_add,
    sub_zero] at hv
  exact (sub_eq_zero.mp hv).symm

lemma leftChange (F S B : Op L) (ff : F * F = F) (u : IsUnit (glue F S B)) :
    F * changeTo F S B = F := by
  rw [changeTo, <- mul_assoc, <- mul_assoc, <- leftGlue F S B ff, mul_assoc F,
    Ring.mul_inverse_cancel _ u, mul_one, ff]

omit [FiniteDimensional Complex L] [CompleteSpace L] in
lemma fixChange (F S B P : Op L) (h : P * S = S) :
    P * changeTo F S B = changeTo F S B := by
  rw [changeTo, <- mul_assoc, <- mul_assoc, h]

omit [FiniteDimensional Complex L] [CompleteSpace L] in
lemma unique (F P A B : Op L) (inj : forall v, P v = v -> F v = 0 -> v = 0)
    (a : P * A = A) (b : P * B = B) (same : F * A = F * B) : A = B := by
  apply ContinuousLinearMap.ext
  intro x
  apply sub_eq_zero.mp
  apply inj
  . rw [map_sub, show P (A x) = A x from DFunLike.congr_fun a x,
      show P (B x) = B x from DFunLike.congr_fun b x]
  . rw [map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun same x)

lemma algebra (F P : Op L) (ff : F * F = F) (pp : P * P = P)
    (a : forall v, P v = v -> F v = 0 -> v = 0)
    (b : forall v, F v = v -> P v = 0 -> v = 0) :
    let Q := changeTo F P P
    And (Q * Q = Q) (And (F * Q = F) (And (Q * F = Q)
      (And (P * Q = Q) (Q * P = P)))) := by
  intro Q
  have fq : F * Q = F := leftChange F P P ff (unitGlue F P ff pp a b)
  have pq : P * Q = Q := fixChange F P P P pp
  have qp : Q * P = P :=
    unique F P _ _ a (by rw [<- mul_assoc, pq]) pp (by rw [<- mul_assoc, fq])
  have qq : Q * Q = Q := by
    calc
      Q * Q = Q * (P * Q) := by rw [pq]
      _ = Q := by rw [<- mul_assoc, qp, pq]
  exact And.intro qq (And.intro fq (And.intro
    (show Q * F = Q by unfold Q changeTo; rw [mul_assoc, ff]) (And.intro pq qp)))

end

lemma inverseAt {R : Type} [NormedRing R] [CompleteSpace R] {a : R} (u : IsUnit a) :
    ContinuousAt Ring.inverse a := by
  simpa only [u.unit_spec] using NormedRing.inverse_continuousAt u.unit

end ImageChange
end

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology
noncomputable section
namespace ImageChange

-- The auxiliary projector P need not vary continuously. Near x we
-- freeze P x and apply the local holomorphic projector to its image.
lemma continuousChange {n d : Nat} {X : Set (HSpace n)} (sx : SmoothProj n d X)
    {L : Type} [NormedAddCommGroup L] [NormedSpace Complex L]
    [FiniteDimensional Complex L] [CompleteSpace L]
    (P : HSpace n -> Op L) (F : ContinuousMap (HSpace n) (Op L))
    (rel : forall x, Membership.mem X x ->
      And (F x * F x = F x) (And (P x * P x = P x)
        (And (forall v, P x v = v -> F x v = 0 -> v = 0)
          (forall v, F x v = v -> P x v = 0 -> v = 0))))
    (localData : forall U g, HolLiftInto (d := d) X U g ->
      forall a, Membership.mem U a -> Exists fun W =>
        And (IsOpen W) (And (Membership.mem W a) (And (W <= U)
          (Exists fun S : HChartSpace d -> Op L =>
            And (DifferentiableOn Complex S W) (forall z, Membership.mem W z ->
              let p := P (projPt (g z))
              And (p * S z = S z) (S z * p = p)))))) :
    ContinuousOn (fun x => changeTo (F x) (P x) (P x)) X := by
  intro x hx
  refine (sx.2.2 x hx).elim fun U data => ?_
  refine data.elim fun V data => ?_
  refine data.elim fun g data => ?_
  refine data.elim fun h chart => ?_
  have mx : Membership.mem (Inter.inter X V) x := And.intro hx chart.2.2.1
  have inv (y) (hy : Membership.mem (Inter.inter X V) y) :
      And (Membership.mem U (h y)) (projPt (g (h y)) = y) := by
    rw [<- chart.2.2.2.1] at hy
    refine Exists.elim hy fun u hu => ?_
    rw [<- hu.2, chart.2.2.2.2.2.1 u hu.1]
    exact And.intro hu.1 rfl
  have xU := inv x mx
  refine (localData U g chart.1 (h x) xU.1).elim fun W hw => ?_
  refine hw.2.2.2.elim fun S hs => ?_
  have dom : Membership.mem (nhdsWithin x X) (Inter.inter X V) :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (chart.2.1.mem_nhds chart.2.2.1))
  have ch : ContinuousWithinAt h X x :=
    (chart.2.2.2.2.1 x mx).mono_of_mem_nhdsWithin dom
  have cS : ContinuousAt S (h x) :=
    hs.1.continuousOn.continuousAt (hw.1.mem_nhds hw.2.1)
  let B (y : HSpace n) := S (h y) * P x
  have cb : ContinuousWithinAt B X x :=
    (cS.comp_continuousWithinAt ch).mul continuousWithinAt_const
  have bx : B x = P x := by
    have e := (hs.2 _ hw.2.1).2
    rw [xU.2] at e
    exact e
  let A (y : HSpace n) := glue (F y) (B y) (P x)
  have cf : ContinuousWithinAt F X x := F.continuous.continuousWithinAt
  have ca : ContinuousWithinAt A X x := (cf.mul cb).add
    ((continuousWithinAt_const.sub cf).mul continuousWithinAt_const)
  have ax : IsUnit (A x) := by
    unfold A
    rw [bx]
    have e := rel x hx
    exact unitGlue _ _ e.1 e.2.1 e.2.2.1 e.2.2.2
  have c : ContinuousWithinAt (fun y => changeTo (F y) (B y) (P x)) X x :=
    (cb.mul ((inverseAt ax).comp_continuousWithinAt ca)).mul cf
  refine c.congr_of_eventuallyEq ?_ (by rw [bx])
  have near : Filter.Eventually (fun y => IsUnit (A y)) (nhdsWithin x X) :=
    ca (Units.isOpen.mem_nhds ax)
  have w : Filter.Eventually (fun y => Membership.mem W (h y)) (nhdsWithin x X) :=
    ch (hw.1.mem_nhds hw.2.1)
  filter_upwards [dom, w, near] with y hy wy uy
  have e := rel y hy.1
  have pb : P y * B y = B y := by
    have eq := (hs.2 (h y) wy).1
    rw [(inv y hy).2] at eq
    unfold B
    rw [<- mul_assoc, eq]
  apply unique (F y) (P y) _ _ e.2.2.1
  . exact fixChange _ _ _ _ e.2.1
  . exact fixChange _ _ _ _ pb
  . exact (leftChange _ _ _ e.1 (unitGlue _ _ e.1 e.2.1 e.2.2.1 e.2.2.2)).trans
      (leftChange _ _ _ e.1 uy).symm

lemma extendOp {M L : Type} [MetricSpace M] [NormedAddCommGroup L] [NormedSpace Complex L]
    [FiniteDimensional Complex L] {X : Set M} (closed : IsClosed X)
    {f : M -> Op L} (h : ContinuousOn f X) :
    Exists fun g : ContinuousMap M (Op L) => EqOn g f X := by
  let : TietzeExtension.{0,0} (Op L) :=
    TietzeExtension.of_homeo (Module.finBasis Real (Op L)).equivFun.toContinuousLinearEquiv.toHomeomorph
  let c : ContinuousMap X (Op L) :=
    ContinuousMap.mk _ (continuousOn_iff_continuous_domRestrict.mp h)
  refine (c.exists_restrict_eq closed).elim fun g eq => Exists.intro g ?_
  exact fun x hx => DFunLike.congr_fun eq (Subtype.mk x hx)

end ImageChange
end

open OMA.S_wp_hodge_conjecture Set
noncomputable section
namespace ImageChange

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace Complex H]
  [FiniteDimensional Complex H] [CompleteSpace H]

def bridge (q : Op H) := q + star q - 1
def ortho (q : Op H) := q * Ring.inverse (bridge q)

omit [FiniteDimensional Complex H] in
lemma adjointZero (a : Op H) (v : H) (h : star a (a v) = 0) : a v = 0 := by
  rw [ContinuousLinearMap.star_eq_adjoint] at h
  have z := ContinuousLinearMap.adjoint_inner_left a v (a v)
  rw [h, inner_zero_left] at z
  simpa only [inner_self_eq_zero] using z.symm

lemma bridgeUnit {q : Op H} (hq : q * q = q) : IsUnit (bridge q) := by
  have ss : star q * star q = star q := by rw [<- star_mul, hq]
  apply unitOfKernel
  intro v hv
  have eq : q v + star q v = v := by
    simpa only [bridge, sub_apply, add_apply, one_apply_eq_self, sub_eq_zero] using hv
  have hv1 : star q (q v) = 0 := by
    have a := congrArg (star q : Op H) eq
    rw [map_add, show star q (star q v) = star q v from DFunLike.congr_fun ss v] at a
    exact add_right_cancel (a.trans (zero_add _).symm)
  have hv2 : q (star q v) = 0 := by
    have a := congrArg q eq
    rw [map_add, show q (q v) = q v from DFunLike.congr_fun hq v] at a
    exact add_left_cancel (a.trans (add_zero _).symm)
  have hs := adjointZero (star q) v (by rw [star_star]; exact hv2)
  rw [adjointZero q v hv1, hs, zero_add] at eq
  exact eq.symm

lemma orthoSpec {q : Op H} (hq : q * q = q) :
    And (ortho q * ortho q = ortho q) (And (star (ortho q) = ortho q)
      (And (q * ortho q = ortho q) (ortho q * q = q))) := by
  have unit := bridgeUnit hq
  have ss : star q * star q = star q := by rw [<- star_mul, hq]
  have fixed : star (bridge q) = bridge q := by
    simp only [bridge, star_sub, star_add, star_star, star_one, add_comm (star q) q]
  have cross : bridge q * q = star q * q := by
    rw [bridge, sub_mul, add_mul, hq, one_mul, add_sub_cancel_left]
  have cross' : star q * bridge q = star q * q := by
    rw [bridge, mul_sub, mul_add, ss, mul_one, add_sub_cancel_right]
  have right : ortho q * bridge q = q := by
    rw [ortho, mul_assoc, Ring.inverse_mul_cancel _ unit, mul_one]
  have left : bridge q * ortho q = star q := by
    apply unit.mul_right_cancel
    rw [mul_assoc, right, cross, cross']
  have symm : star (ortho q) = ortho q := by
    apply unit.mul_left_cancel
    have eq := congrArg star right
    rw [star_mul, fixed] at eq
    exact eq.trans left.symm
  have qr : q * ortho q = ortho q := by rw [ortho, <- mul_assoc, hq]
  have rq : ortho q * q = q := by
    apply unit.mul_left_cancel
    rw [<- mul_assoc, left, cross]
  have rr : ortho q * ortho q = ortho q := by
    calc
      _ = ortho q * (q * ortho q) := by rw [qr]
      _ = ortho q := by rw [<- mul_assoc, rq, qr]
  exact And.intro rr (And.intro symm (And.intro qr rq))

lemma orthoContinuous {q : Op H} (hq : q * q = q) : ContinuousAt ortho q :=
  continuousAt_id.mul ((inverseAt (bridgeUnit hq)).comp
    ((continuousAt_id.add continuousAt_id.star).sub continuousAt_const))

end

end ImageChange
end

open OMA.S_wp_hodge_conjecture ImageChange

-- Transport the operator product to Euclidean space using precisely
-- the change of norm in the statement. The old local witnesses work
-- for the new orthogonal projector because the image is unchanged.
set_option maxHeartbeats 1400000 in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1_H3_R1.H1 := by
  classical
  intro n d X sx V r L E e D P F rel hol
  have closed := (Solo396137.PairCompact.projective_compact sx.1).isClosed
  refine (extendOp closed (continuousChange sx P F rel hol)).elim fun Q hQ => ?_
  have first (x : V) (hx : Membership.mem X x) :
      And (Q x * Q x = Q x) (And (F x * Q x = F x) (And (Q x * F x = Q x)
        (And (P x * Q x = Q x) (Q x * P x = P x)))) := by
    have g := rel x hx
    rw [hQ hx]
    exact algebra _ _ g.1 g.2.1 g.2.2.1 g.2.2.2
  have product (A B : E) : D (A * B) = D A * D B := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [D, ContinuousLinearEquiv.arrowCongr_apply, mul_apply_eq_comp,
      ContinuousLinearEquiv.symm_apply_apply]
  have square (x : V) (hx : Membership.mem X x) :
      D (Q x) * D (Q x) = D (Q x) := by
    rw [<- product, (first x hx).1]
  let R0 := fun x => D.symm (ortho (D (Q x)))
  have cr : ContinuousOn R0 X := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have step : ContinuousAt (fun z => ortho (D (Q z))) x :=
      (orthoContinuous (square x hx)).comp (f := fun z => D (Q z)) (x := x)
        (D.continuous.comp Q.continuous).continuousAt
    exact D.symm.continuous.continuousAt.comp (f := fun z => ortho (D (Q z))) step
  refine (extendOp closed cr).elim fun R hR => ?_
  have second (x : V) (hx : Membership.mem X x) :
      And (R x * R x = R x) (And (star (D (R x)) = D (R x))
        (And (Q x * R x = R x) (R x * Q x = Q x))) := by
    have dr : D (R x) = ortho (D (Q x)) := by
      rw [hR hx]
      exact D.apply_symm_apply _
    have orth := orthoSpec (square x hx)
    refine And.intro (D.injective ?_) (And.intro ?_ (And.intro (D.injective ?_) (D.injective ?_)))
    . rw [product, dr, orth.1]
    . rw [dr, orth.2.1]
    . rw [product, dr, orth.2.2.1]
    . rw [product, dr, orth.2.2.2]
  refine Exists.intro Q (Exists.intro R (And.intro ?_ ?_))
  . intro x hx
    have g := first x hx
    exact And.intro g.1 (And.intro g.2.1 (And.intro g.2.2.1 (second x hx)))
  intro U g lift a ha
  refine (hol U g lift a ha).elim fun W hw => Exists.intro W
    (And.intro hw.1 (And.intro hw.2.1 (And.intro hw.2.2.1 ?_)))
  refine hw.2.2.2.elim fun S hs => Exists.intro S (And.intro hs.1 ?_)
  intro z hz
  let x := projPt (g z)
  have hx : Membership.mem X x := (lift.2.2 z (hw.2.2.1 hz)).2
  have qp := (first x hx).2.2.2
  have qr := (second x hx).2.2
  have ps : And (P x * S z = S z) (S z * P x = P x) := hs.2 z hz
  have qs : Q x * S z = S z := by
    calc
      _ = Q x * (P x * S z) := by rw [ps.1]
      _ = S z := by rw [<- mul_assoc, qp.2, ps.1]
  have sq : S z * Q x = Q x := by
    calc
      _ = S z * (P x * Q x) := by rw [qp.1]
      _ = Q x := by rw [<- mul_assoc, ps.2, qp.1]
  change And (R x * S z = S z) (S z * R x = R x)
  constructor
  . calc
      _ = R x * (Q x * S z) := by rw [qs]
      _ = S z := by rw [<- mul_assoc, qr.2, qs]
  . calc
      _ = S z * (Q x * R x) := by rw [qr.1]
      _ = R x := by rw [<- mul_assoc, sq, qr.1]
