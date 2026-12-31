import OMAReductions.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H2_R1
import Mathlib.Analysis.Complex.AbsMax

-- Step wp-hodge-conjecture.R3.H2.R3.H1.R1.H2.R1.H3
-- Credit: @kimihiro64
-- Chart continuation adapted from the dimension drop argument in PR 415151.

open OMA.S_wp_hodge_conjecture Set Metric Filter MvPolynomial
open scoped Topology
namespace CrossingLocus

-- The radii make the whole complex disk of radius two admissible,
-- including both ends of the line joining x to y.
lemma continueBall {d : Nat} {U : Set (HChartSpace d)}
    {a x y : HChartSpace d} {r : Real} (pos : 0 < r) (sub : ball a r <= U)
    (hx : Membership.mem (ball a (r/8)) x) (hy : Membership.mem (ball a (r/8)) y)
    {f : HChartSpace d -> Complex} (df : DifferentiableOn Complex f U)
    (van : Filter.Eventually (fun u => f u = 0) (nhds x)) : f y = 0 := by
  let l (t : Complex) := x + HSMul.hSMul t (y - x)
  have dl : Differentiable Complex l := by
    have u : Differentiable Complex (fun t : Complex => t) := differentiable_id
    have v : Differentiable Complex (fun _ : Complex => y - x) := differentiable_const _
    exact (differentiable_const x).add (u.smul v)
  have maps : MapsTo l (ball (0:Complex) 2) U := by
    intro t ht
    apply sub
    apply mem_ball.mpr
    have nt : Norm.norm t < 2 := by simpa only [mem_ball, dist_zero_right] using ht
    have nx := mem_ball.mp hx
    have ny := mem_ball.mp hy
    have small : dist y x < r / 4 := by
      have h := dist_triangle_right y x a
      linarith
    have change : dist (l t) x = Norm.norm t * dist y x := by
      unfold l
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, <- dist_eq_norm]
    have h := dist_triangle (l t) x a
    rw [change] at h
    nlinarith [dist_nonneg (x := y) (y := x)]
  have regular := (df.comp dl.differentiableOn maps).analyticOnNhd isOpen_ball
  have z0 : Membership.mem (ball (0:Complex) 2) (0:Complex) := mem_ball_self (by norm_num)
  have z1 : Membership.mem (ball (0:Complex) 2) (1:Complex) := by
    simp only [mem_ball, dist_zero_right, norm_one]
    norm_num
  have tend : Tendsto l (nhds 0) (nhds x) := by
    have h := dl.continuous.continuousAt (x := 0)
    simpa only [ContinuousAt, l, zero_smul, add_zero] using h
  have eq : EqOn (Function.comp f l) (fun _ => 0) (ball (0:Complex) 2) :=
    regular.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected z0 (tend.eventually van)
  simpa [Function.comp, l] using eq z1

lemma diffEval {n d : Nat} {U : Set (HChartSpace d)}
    {g : HChartSpace d -> Fin (n+1) -> Complex} (dg : DifferentiableOn Complex g U)
    (p : MvPolynomial (Fin (n+1)) Complex) :
    DifferentiableOn Complex (fun u => eval (g u) p) U := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiableOn_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, eval_X]
    have pmap : Differentiable Complex (fun w : Fin (n+1) -> Complex => w j) :=
      differentiable_apply j
    exact hp.mul (pmap.comp_differentiableOn dg)

end CrossingLocus

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology
namespace CrossingLocus

lemma tube {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {a : A} {K : Set B} (hk : IsCompact K) {P : A -> B -> Prop}
    (h : forall t, Membership.mem K t ->
      Filter.Eventually (fun v : Prod A B => P v.1 v.2) (nhds (a,t))) :
    Filter.Eventually (fun x => forall t, Membership.mem K t -> P x t) (nhds a) := by
  let S := interior {v : Prod A B | P v.1 v.2}
  have sub : Set.prod ({a} : Set A) K <= S := by
    intro v hv
    have e : v.1 = a := hv.1
    apply mem_interior_iff_mem_nhds.mpr
    have w := h v.2 hv.2
    rw [<- e] at w
    exact w
  refine (generalized_tube_lemma isCompact_singleton hk isOpen_interior sub).elim
    fun U data => ?_
  refine data.elim fun V e => ?_
  filter_upwards [e.1.mem_nhds (e.2.2.1 (mem_singleton a))] with x hx
  intro t ht
  have ret := interior_subset (e.2.2.2.2 (show Membership.mem (Set.prod U V) (x,t) from
    And.intro hx (e.2.2.2.1 ht)))
  exact ret

lemma diskZero {r : Real} (hr : 0 < r) {g : Complex -> Complex}
    (dg : DifferentiableOn Complex g (closedBall (0:Complex) r))
    (edge : forall t, Membership.mem (sphere (0:Complex) r) t ->
      2 * Norm.norm (g 0) < Norm.norm (g t)) :
    Exists fun t => And (Membership.mem (closedBall (0:Complex) r) t) (g t = 0) := by
  by_contra no
  have nz (t) (ht : Membership.mem (closedBall (0:Complex) r) t) : Not (g t = 0) :=
    fun e => no (Exists.intro t (And.intro ht e))
  have pos := norm_pos_iff.mpr (nz _ (mem_closedBall_self hr.le))
  have lt : Norm.norm (g 0) < 2 * Norm.norm (g 0) := by linarith
  have di := (dg.inv nz).diffContOnCl_ball (Set.Subset.refl _)
  have test (t) (ht : Membership.mem (frontier (ball (0:Complex) r)) t) :
      Norm.norm (Inv.inv (g t)) <= 1 / (2 * Norm.norm (g 0)) := by
    have m : Membership.mem (sphere (0:Complex) r) t := by
      apply mem_sphere.mpr
      apply le_antisymm (mem_closedBall.mp (closure_ball_subset_closedBall ht.1))
      exact le_of_not_gt (fun h => ht.2 (isOpen_ball.interior_eq.symm.subset (mem_ball.mpr h)))
    rw [norm_inv, <- one_div]
    exact one_div_le_one_div_of_le (pos.trans lt) (edge t m).le
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (0:Complex)) (r := r)) di test
    (subset_closure (mem_ball_self hr))
  change Norm.norm (Inv.inv (g 0)) <= _ at h
  rw [norm_inv, <- one_div] at h
  exact (one_div_lt_one_div_of_lt pos lt).not_ge h

end CrossingLocus

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology
noncomputable section
namespace CrossingLocus

variable {d : Nat}

def shift (x : HChartSpace d) (t : Complex) : HChartSpace d := fun i => x i + t

lemma holShift (x : HChartSpace d) : Differentiable Complex (shift x) := by
  apply differentiable_pi.mpr
  intro i
  exact (differentiable_const (x i)).add differentiable_id

lemma cShift : Continuous (fun v : Prod (HChartSpace d) Complex => shift v.1 v.2) := by
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp continuous_fst).add continuous_snd

lemma shiftZero (x : HChartSpace d) : shift x 0 = x := by
  funext i
  exact add_zero _

-- A disk diagonal to the coordinate sheets has no boundary zero.
-- The reciprocal maximum principle keeps a zero on every nearby disk.
lemma displaced {U : Set (HChartSpace d)} {a : HChartSpace d} {I : Finset (Fin d)}
    {f : HChartSpace d -> Complex} (op : IsOpen U) (ha : Membership.mem U a)
    (df : DifferentiableOn Complex f U) (atA : f a = 0)
    (cover : forall u, Membership.mem U u -> f u = 0 ->
      Exists fun j => And (Membership.mem I j) (u j = a j)) :
    Filter.Eventually (fun x => Exists fun j => And (Membership.mem I j)
      (f (shift x (a j - x j)) = 0)) (nhds a) := by
  have around : Membership.mem (nhds (0:Complex)) (Set.preimage (shift a) U) :=
    (holShift a).continuous.continuousAt.preimage_mem_nhds
      (op.mem_nhds (by rw [shiftZero]; exact ha))
  refine (Metric.nhds_basis_closedBall.mem_iff.mp around).elim fun r hr => ?_
  have disk : Filter.Eventually (fun x => forall t,
      Membership.mem (closedBall (0:Complex) r) t -> Membership.mem U (shift x t))
      (nhds a) := by
    apply tube (isCompact_closedBall _ _)
    intro t ht
    exact cShift.continuousAt.preimage_mem_nhds (op.mem_nhds (hr.2 ht))
  have edge : Filter.Eventually (fun x => forall t,
      Membership.mem (sphere (0:Complex) r) t ->
      2 * Norm.norm (f x) < Norm.norm (f (shift x t))) (nhds a) := by
    apply tube (isCompact_sphere _ _)
    intro t ht
    have hit : Membership.mem U (shift a t) := hr.2 (sphere_subset_closedBall ht)
    have nz : Not (f (shift a t) = 0) := by
      intro eq
      refine (cover _ hit eq).elim fun j hj => ?_
      have z : t = 0 := add_left_cancel (show a j + t = a j + 0 by
        rw [add_zero]
        exact hj.2)
      have h : dist t 0 = r := mem_sphere.mp ht
      rw [z, dist_self] at h
      exact hr.1.ne h
    have low : ContinuousAt (fun v : Prod (HChartSpace d) Complex =>
        2 * Norm.norm (f v.1)) (a,t) :=
      continuousAt_const.mul ((df.continuousOn.continuousAt
        (op.mem_nhds ha)).comp continuous_fst.continuousAt).norm
    have high : ContinuousAt (fun v : Prod (HChartSpace d) Complex =>
        Norm.norm (f (shift v.1 v.2))) (a,t) :=
      ((df.continuousOn.continuousAt (op.mem_nhds hit)).comp
        (f := fun v : Prod (HChartSpace d) Complex => shift v.1 v.2)
        (cShift.continuousAt (x := (a,t)))).norm
    apply Filter.Tendsto.eventually_lt low high
    change 2 * Norm.norm (f a) < Norm.norm (f (shift a t))
    rw [atA, norm_zero, mul_zero]
    exact norm_pos_iff.mpr nz
  filter_upwards [disk, edge] with x hx he
  have dg := df.comp (holShift x).differentiableOn
    (show MapsTo (shift x) (closedBall (0:Complex) r) U from fun t ht => hx t ht)
  have root := diskZero hr.1 dg (by
    intro t ht
    simp only [Function.comp_apply, shiftZero]
    exact he t ht)
  refine root.elim fun t ht => ?_
  refine (cover _ (hx t ht.1) ht.2).elim fun j hj => ?_
  refine Exists.intro j (And.intro hj.1 ?_)
  have eq : a j - x j = t := sub_eq_iff_eq_add'.mpr hj.2.symm
  rw [eq]
  exact ht.2

end CrossingLocus
end

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology
namespace CrossingLocus

-- A finite family of holomorphic functions covering a neighborhood by
-- its zero sets must have one member vanishing on a neighborhood.
lemma pickSheet {d : Nat} {a : HChartSpace d} (I : Finset (Fin d))
    (F : Fin d -> HChartSpace d -> Complex)
    (reg : forall i, Exists fun U : Set (HChartSpace d) =>
      And (Membership.mem (nhds a) U) (DifferentiableOn Complex (F i) U))
    (cover : Filter.Eventually (fun x =>
      Exists fun i => And (Membership.mem I i) (F i x = 0)) (nhds a)) :
    Exists fun i => And (Membership.mem I i)
      (Filter.Eventually (fun x => F i x = 0) (nhds a)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine cover.exists.elim fun x hx => ?_
    refine hx.elim fun i hi => ?_
    exact False.elim (Finset.notMem_empty i hi.1)
  | @insert j I _ ih =>
    by_cases all : Filter.Eventually (fun x => F j x = 0) (nhds a)
    case pos => exact Exists.intro j (And.intro (Finset.mem_insert_self _ _) all)
    case neg =>
      have each : Filter.Eventually (fun x => forall i : Fin d,
          ContinuousAt (F i) x) (nhds a) := by
        apply Filter.eventually_all.mpr
        intro i
        refine (reg i).elim fun U hU => ?_
        filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU.1)]
          with x hx
        exact hU.2.continuousOn.continuousAt (mem_interior_iff_mem_nhds.mp hx)
      refine (reg j).elim fun U hU => ?_
      let W := {x | Exists fun i => And (Membership.mem (Insert.insert j I) i) (F i x = 0)}
      have wm : Membership.mem (nhds a) W := cover
      refine (Metric.mem_nhds_iff.mp (inter_mem hU.1 wm)).elim fun r hr => ?_
      have small : 0 < r/8 := div_pos hr.1 (by norm_num)
      have sub : ball a r <= U := fun x hx => (hr.2 hx).1
      have rest : Filter.Eventually (fun x => Exists fun i => And (Membership.mem I i)
          (F i x = 0)) (nhds a) := by
        filter_upwards [each, ball_mem_nhds a small] with x hx hball
        by_contra miss
        have nz : Filter.Eventually (fun y => forall i, Membership.mem I i ->
            Not (F i y = 0)) (nhds x) := by
          apply (Finset.eventually_all I).mpr
          intro i hi
          exact (hx i).eventually_ne (fun h => miss (Exists.intro i (And.intro hi h)))
        have large : Membership.mem (ball a r) x :=
          mem_ball.mpr (lt_trans (mem_ball.mp hball) (by linarith [hr.1]))
        have van : Filter.Eventually (fun y => F j y = 0) (nhds x) := by
          filter_upwards [nz, isOpen_ball.mem_nhds large] with y hn hy
          refine Exists.elim (hr.2 hy).2 fun i hi => ?_
          have e := (Finset.mem_insert.mp hi.1).resolve_right (fun h => hn i h hi.2)
          rw [<- e]
          exact hi.2
        apply all
        filter_upwards [ball_mem_nhds a small] with y hy
        exact continueBall hr.1 sub hball hy hU.2 van
      refine (ih rest).elim fun i hi => ?_
      exact Exists.intro i (And.intro (Finset.mem_insert_of_mem hi.1) hi.2)

end CrossingLocus

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology
namespace CrossingLocus

-- For fixed j, the only possible intersection of the translated
-- diagonal with sheet j occurs at the affine parameter a j - x j.
lemma oneSheet {d : Nat} {U : Set (HChartSpace d)} {a : HChartSpace d}
    {I : Finset (Fin d)} {f : HChartSpace d -> Complex}
    (op : IsOpen U) (ha : Membership.mem U a)
    (df : DifferentiableOn Complex f U) (atA : f a = 0)
    (cover : forall u, Membership.mem U u -> f u = 0 ->
      Exists fun j => And (Membership.mem I j) (u j = a j)) :
    Exists fun j => And (Membership.mem I j)
      (Filter.Eventually (fun u => u j = a j -> f u = 0) (nhds a)) := by
  let R (j : Fin d) (x : HChartSpace d) := shift x (a j - x j)
  let F (j : Fin d) (x : HChartSpace d) := f (R j x)
  have reg (j) : Exists fun V : Set (HChartSpace d) =>
      And (Membership.mem (nhds a) V) (DifferentiableOn Complex (F j) V) := by
    have dr : Differentiable Complex (R j) := by
      apply differentiable_pi.mpr
      intro i
      have ev (k : Fin d) : Differentiable Complex (fun x : HChartSpace d => x k) :=
        differentiable_apply k
      exact (ev i).add ((differentiable_const (a j)).sub (ev j))
    have fixed : R j a = a := by
      unfold R
      rw [sub_self, shiftZero]
    refine Exists.intro (Set.preimage (R j) U) (And.intro ?_ ?_)
    . exact dr.continuous.continuousAt.preimage_mem_nhds (op.mem_nhds (by rw [fixed]; exact ha))
    . exact df.comp dr.differentiableOn (fun _ h => h)
  refine (pickSheet I F reg (displaced op ha df atA cover)).elim fun j hj => ?_
  refine Exists.intro j (And.intro hj.1 ?_)
  filter_upwards [hj.2] with u hu
  intro e
  change f (shift u (a j - u j)) = 0 at hu
  rw [e, sub_self, shiftZero] at hu
  exact hu

end CrossingLocus

open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial
open OMA.R_wp_hodge_conjecture_R3_H2_R3.ProjectiveImages
open scoped Topology
namespace CrossingLocus

-- The projective point is continuous at every nonzero lift. The
-- sum-of-squares calculation follows William7743 (PR 405936).
lemma pointCont {n : Nat} : ContinuousOn (projPt (n := n))
    {z : Fin (n+1) -> Complex | Not (z = 0)} := by
  have nz (z : Fin (n+1) -> Complex) (hz : Not (z = 0)) :
      Not (Finset.univ.sum (fun j => z j * star (z j)) = 0) := by
    have eq : Finset.univ.sum (fun j => z j * star (z j)) =
        Complex.ofReal (Finset.univ.sum (fun j => Norm.norm (z j) ^ 2)) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have non : Exists fun j => Not (z j = 0) := by
      by_contra h
      apply hz
      funext j
      exact Classical.byContradiction (fun hj => h (Exists.intro j hj))
    refine non.elim fun j hj => ?_
    rw [eq]
    apply Complex.ofReal_ne_zero.mpr
    apply ne_of_gt
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj))
      (Finset.single_le_sum (fun i _ => sq_nonneg (Norm.norm (z i))) (Finset.mem_univ j))
  rw [continuousOn_pi]
  intro ij
  refine ContinuousOn.div ?_ ?_ (fun z hz => nz z hz)
  . exact ((continuous_apply ij.1).mul
      (continuous_star.comp (continuous_apply ij.2))).continuousOn
  . exact (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).mul (continuous_star.comp (continuous_apply j))).continuousOn

def LocallyCut {n : Nat} (T Z : Set (HSpace n)) : Prop :=
  forall (d : Nat) (U : Set (HChartSpace d)) (g : HChartSpace d -> Fin (n+1) -> Complex),
    HolLiftInto T U g -> forall a, Membership.mem U a ->
    Exists fun W : Set (HChartSpace d) => Exists fun f : HChartSpace d -> Complex =>
      And (IsOpen W) (And (Membership.mem W a) (And (W <= U)
        (And (DifferentiableOn Complex f W)
          (forall u, Membership.mem W u -> (f u = 0 <-> Membership.mem Z (projPt (g u)))))))

-- On a neighborhood where a regular presentation is nonzero, evaluate
-- q on that presentation. Homogeneity accounts for all other lifts.
lemma localEquation {n N : Nat} {T : Set (HSpace n)}
    {F : ContinuousMap (HSpace n) (HSpace N)}
    (reg : forall z : Fin (n+1) -> Complex, Not (z = 0) -> Membership.mem T (projPt z) ->
      Exists fun e : Nat => Exists fun P : Fin (N+1) -> MvPolynomial (Fin (n+1)) Complex =>
        And (forall i, (P i).IsHomogeneous e) (And (Not ((fun i => eval z (P i)) = 0))
          (forall w : Fin (n+1) -> Complex, Not (w = 0) -> Membership.mem T (projPt w) ->
            Not ((fun i => eval w (P i)) = 0) ->
            projPt (fun i => eval w (P i)) = F (projPt w))))
    {q : MvPolynomial (Fin (N+1)) Complex} {e : Nat} (hq : q.IsHomogeneous e) :
    LocallyCut T {x | forall v : Fin (N+1) -> Complex,
      Not (v = 0) -> projPt v = F x -> eval v q = 0} := by
  intro d U g lift a ha
  have h := lift.2.2 a ha
  refine (reg (g a) h.1 h.2).elim fun b data => ?_
  refine data.elim fun P eP => ?_
  let G (u : HChartSpace d) (i : Fin (N+1)) := eval (g u) (P i)
  have dg : DifferentiableOn Complex G U :=
    differentiableOn_pi.mpr (fun i => diffEval lift.2.1 (P i))
  let W := Inter.inter U {u | Not (G u = 0)}
  have op : IsOpen W :=
    dg.continuousOn.isOpen_inter_preimage lift.1 (isOpen_ne_fun continuous_id continuous_const)
  have sub : W <= U := fun _ hu => hu.1
  refine Exists.intro W (Exists.intro (fun u => eval (G u) q)
    (And.intro op (And.intro (And.intro ha eP.2.1) (And.intro sub
      (And.intro ((diffEval dg q).mono sub) ?_)))))
  intro u hu
  have w := lift.2.2 u hu.1
  have same : projPt (G u) = F (projPt (g u)) := eP.2.2 _ w.1 w.2 hu.2
  constructor
  . intro zero v nv hv
    refine ((projPt_eq_iff nv hu.2).mp (hv.trans same.symm)).elim fun c hc => ?_
    have eq : v = HSMul.hSMul c (G u) := funext hc.2
    change eval (G u) q = 0 at zero
    rw [eq, eval_smul hq, zero, mul_zero]
  . intro hz
    exact hz (G u) hu.2 same

end CrossingLocus

open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial
open scoped Topology
namespace CrossingLocus

-- A relatively open piece of an algebraic locus propagates through
-- the entire connected manifold. Use local equations on nonzero lifts.
lemma propagate {n d : Nat} {X Z T : Set (HSpace n)}
    (sx : SmoothProj n d X) (sub : X <= T) (az : LocallyCut T Z)
    (b : HSpace n) (bx : Membership.mem X b)
    (bz : Filter.Eventually (fun y => Membership.mem X y -> Membership.mem Z y) (nhds b)) :
    X <= Z := by
  let W := interior {y | Membership.mem X y -> Membership.mem Z y}
  let A := Inter.inter X W
  have ow : IsOpen W := isOpen_interior
  have inside (x : HSpace n) (hx : Membership.mem X x)
      (hc : Membership.mem (closure A) x) : Membership.mem W x := by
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
    have dom : Membership.mem (nhdsWithin x X) (Inter.inter X V) :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (chart.2.1.mem_nhds chart.2.2.1))
    have ch : ContinuousWithinAt h X x :=
      (chart.2.2.2.2.1 x mx).mono_of_mem_nhdsWithin dom
    have lift : HolLiftInto T U g :=
      And.intro chart.1.1 (And.intro chart.1.2.1 (fun u hu =>
        And.intro (chart.1.2.2 u hu).1 (sub (chart.1.2.2 u hu).2)))
    refine (az d U g lift (h x) xU.1).elim fun O data => ?_
    refine data.elim fun f spec => ?_
    refine (Metric.mem_nhds_iff.mp (spec.1.mem_nhds spec.2.1)).elim fun r hr => ?_
    have inner {z} (hz : Membership.mem (ball (h x) (r/8)) z) : Membership.mem O z :=
      hr.2 (mem_ball.mpr (lt_trans (mem_ball.mp hz) (by linarith [hr.1])))
    have small : 0 < r/8 := div_pos hr.1 (by norm_num)
    have near : Filter.Eventually (fun y => Membership.mem X y ->
        And (Membership.mem (Inter.inter X V) y)
          (Membership.mem (ball (h x) (r/8)) (h y))) (nhds x) := by
      apply eventually_nhdsWithin_iff.mp
      exact inter_mem dom (ch.preimage_mem_nhdsWithin (ball_mem_nhds _ small))
    refine ((mem_closure_iff_frequently.mp hc).and_eventually near).exists.elim fun a ha => ?_
    have aball := ha.2 ha.1.1
    have aU := inv a aball.1
    have cg : ContinuousAt g (h a) :=
      chart.1.2.1.continuousOn.continuousAt (chart.1.1.mem_nhds aU.1)
    have cp : ContinuousAt projPt (g (h a)) :=
      pointCont.continuousAt
        (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds (chart.1.2.2 _ aU.1).1)
    have cont : ContinuousAt (fun u => projPt (g u)) (h a) := cp.comp cg
    have maw : Membership.mem W (projPt (g (h a))) := by
      rw [aU.2]
      exact ha.1.2
    have w : Filter.Eventually (fun u => Membership.mem W (projPt (g u))) (nhds (h a)) :=
      cont.preimage_mem_nhds (ow.mem_nhds maw)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [near] with y hy
    intro hyX
    have yball := hy hyX
    have yU := inv y yball.1
    rw [<- yU.2]
    apply (spec.2.2.2.2 _ (inner yball.2)).mp
    apply continueBall hr.1 hr.2 aball.2 yball.2 spec.2.2.2.1
    filter_upwards [w, spec.1.mem_nhds (inner aball.2)] with u hw hu
    apply (spec.2.2.2.2 u hu).mpr
    exact interior_subset hw (chart.1.2.2 u (spec.2.2.1 hu)).2
  have cover : X <= Union.union W (compl (closure A)) := by
    intro x hx
    by_cases hc : Membership.mem (closure A) x
    case pos => exact Or.inl (inside x hx hc)
    case neg => exact Or.inr hc
  have dis : Inter.inter X (Inter.inter W (compl (closure A))) = ({} : Set (HSpace n)) := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact hy.2.2 (subset_closure (show Membership.mem A y from And.intro hy.1 hy.2.1))
  have wb : Membership.mem W b := mem_interior_iff_mem_nhds.mpr bz
  have all := (isPreconnected_iff_subset_of_disjoint.mp sx.2.1.2 W _
    ow isClosed_closure.isOpen_compl cover dis).resolve_right
    (fun h => h bx (subset_closure (show Membership.mem A b from And.intro bx wb)))
  intro x hx
  exact interior_subset (all hx) hx

end CrossingLocus

open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial CrossingLocus
open scoped Topology

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H2_R1.H3 := by
  unfold OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H2_R1.H3
  dsimp only
  intro n N r s T D F inc sd reg p q e t hq impl zero witness
  refine witness.elim fun U data => ?_
  refine data.elim fun V data => ?_
  refine data.elim fun g data => ?_
  refine data.elim fun h data => ?_
  refine data.elim fun a data => ?_
  refine data.elim fun I chart => ?_
  have lift := chart.1
  have ha := chart.2.2.1
  have base := chart.2.2.2.1
  have image := chart.2.2.2.2.1
  have inv := chart.2.2.2.2.2.2.1
  have hit := chart.2.2.2.2.2.2.2
  let Z := {x | forall v : Fin (N+1) -> Complex,
      Not (v = 0) -> projPt v = F x -> eval v q = 0}
  have cut : LocallyCut T Z := localEquation reg hq
  refine (cut _ U g lift a ha).elim fun W data => ?_
  refine data.elim fun f eqs => ?_
  have za : f a = 0 := by
    apply (eqs.2.2.2.2 a eqs.2.1).mpr
    rw [base]
    exact zero
  have sheet := oneSheet (I := I) eqs.1 eqs.2.1 eqs.2.2.2.1 za (by
    intro u hu zu
    exact hit.1 u (eqs.2.2.1 hu) (impl _ ((eqs.2.2.2.2 u hu).mp zu)))
  refine sheet.elim fun j hj => ?_
  refine (hit.2 j hj.1).elim fun i hi => ?_
  have ti : Membership.mem (D i) t := by
    rw [<- base]
    exact (hi a ha).mpr rfl
  refine Exists.intro i (And.intro ti ?_)
  have mt : Membership.mem (Inter.inter T V) t := by
    rw [<- image]
    exact Exists.intro a (And.intro ha base)
  have dom : Membership.mem (nhdsWithin t (D i)) (Inter.inter T V) :=
    inter_mem (mem_of_superset self_mem_nhdsWithin (inc i))
      (mem_nhdsWithin_of_mem_nhds (chart.2.1.mem_nhds mt.2))
  have ch : ContinuousWithinAt h (D i) t :=
    (chart.2.2.2.2.2.1 t mt).mono_of_mem_nhdsWithin dom
  have ht : h t = a := by rw [<- base, inv a ha]
  have tend : Tendsto h (nhdsWithin t (D i)) (nhds a) := by
    rw [<- ht]
    exact ch
  have near : Filter.Eventually (fun y => Membership.mem (D i) y ->
      Membership.mem Z y) (nhds t) := by
    apply eventually_nhdsWithin_iff.mp
    have hw : Filter.Eventually (fun y => Membership.mem W (h y)) (nhdsWithin t (D i)) :=
      tend (eqs.1.mem_nhds eqs.2.1)
    filter_upwards [dom, self_mem_nhdsWithin, hw, tend.eventually hj.2] with y hy dy wy fy
    rw [<- image] at hy
    refine Exists.elim hy fun u hu => ?_
    have key : projPt (g (h y)) = y := by rw [<- hu.2, inv u hu.1]
    rw [<- key]
    apply (eqs.2.2.2.2 _ wy).mp
    apply fy
    apply (hi _ (eqs.2.2.1 wy)).mp
    rw [key]
    exact dy
  exact fun _ hy => propagate (sd i) (inc i) cut t ti near hy
