import OMAReductions.R_wp_grand_riemann_hypothesis_R1

-- Reduction of wp-grand-riemann-hypothesis.R1.H2
-- Credit: @kimihiro64
/-!
Factor the local polynomials including multiplicities and zero parameters.
H1 is the rational-field assertion. H2 asks for a family of rational
cuspidal systems, disjoint blocks of places with matching local products,
convergence and the nonvanishing of the finite correction for Re(s)>1.
The proof regroups finite partial products along a cofinal family.
All finite corrections and pole shifts are kept during continuation.
This follows the strategy of crQ, isobaric_grand_riemann_hypothesis and
isob' in constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451,
AutomorphicForms/GeneralLinear/NumberFields/LFunctions/RiemannHypothesis/
GrandRiemannHypothesisStatement.lean. H2 is formulated in LTS coordinates.
The punctured half-plane argument adapts @kumagi's argument from
wp-grand-riemann-hypothesis.R1.H2.R1 (Apache-2.0).
-/

namespace OMA.R_wp_grand_riemann_hypothesis_R1_H2_R2
open OMA.S_wp_grand_riemann_hypothesis
open NumberField IsDedekindDomain Filter

def H1 : Prop :=
  forall (n : Nat), 0 < n ->
  forall (f : GLA Rat n -> Complex) (w : Units (Adeles Rat) -> Complex),
    IsUnitaryCuspForm f w ->
  forall (S : Finset (HeightOneSpectrum (RingOfIntegers Rat)))
    (c : HeightOneSpectrum (RingOfIntegers Rat) -> Nat -> Complex),
    (forall v, Not (Membership.mem S v) -> IsSphericalHeckeEigenformAt f v (c v)) ->
    Exists fun T : Multiset Real => Exists fun H : Complex -> Complex =>
      DifferentiableOn Complex H {z | 0 < z.re} /\
      (forall z : Complex, 0 < z.re -> H z = 0 -> z.re = 1 / 2) /\
      forall z : Complex, 1 < z.re ->
        HasProd (fun p : {p // Not (Membership.mem S p)} =>
          localFactor n (Ideal.absNorm p.val.asIdeal) (c p.val) z)
          (H z / (T.map (fun t : Real => z - 1 - (t : Complex) * Complex.I)).prod)

def H2 : Prop :=
  forall (K : Type) [Field K] [NumberField K] (n : Nat), 2 <= n ->
  forall (f : GLA K n -> Complex) (w : Units (Adeles K) -> Complex), IsUnitaryCuspForm f w ->
  forall (S : Finset (HeightOneSpectrum (RingOfIntegers K)))
    (c : HeightOneSpectrum (RingOfIntegers K) -> Nat -> Complex),
    (forall v, Not (Membership.mem S v) -> IsSphericalHeckeEigenformAt f v (c v)) ->
    forall A : {v // Not (Membership.mem S v)} -> Multiset Complex,
    (forall v, (A v).card = n /\ forall X : Complex,
      let q := Ideal.absNorm v.val.asIdeal
      (Finset.range (n + 1)).sum (fun k => (-1 : Complex) ^ k * c v.val k *
        (q : Complex) ^ (-(((k * (n - k) : Nat) : Complex) / 2)) * X ^ k) =
        ((A v).map (fun a => 1 - a * X)).prod) ->
    let V := {v // Not (Membership.mem S v)}
    let P (z : Complex) (v : V) := ((A v).map (fun a =>
      1 - a * (Ideal.absNorm v.val.asIdeal : Complex) ^ (-z))).prod
    let W := HeightOneSpectrum (RingOfIntegers Rat)
    Exists fun R : Finset V => Exists fun S0 : Finset W =>
    Exists fun m : Nat => Exists fun d : Fin m -> Nat =>
    Exists fun b : Fin m -> W -> Nat -> Complex =>
      (forall i, 0 < d i /\ Exists fun g : GLA Rat (d i) -> Complex =>
        Exists fun u : Units (Adeles Rat) -> Complex =>
          IsUnitaryCuspForm g u /\ forall p, Not (Membership.mem S0 p) ->
            IsSphericalHeckeEigenformAt g p (b i p)) /\
      Exists fun B : {p // Not (Membership.mem S0 p)} -> Finset V =>
        (forall p, Disjoint R (B p)) /\ (forall p q, Not (p = q) -> Disjoint (B p) (B q)) /\
        (forall v, Membership.mem R v \/ Exists fun p => Membership.mem (B p) v) /\
        forall z : Complex, 1 < z.re ->
          Multipliable (fun v => Inv.inv (P z v)) /\
          Not (R.prod (P z) = 0) /\ forall p,
            (B p).prod (fun v => Inv.inv (P z v)) =
            Finset.univ.prod (fun i => localFactor (d i) (Ideal.absNorm p.val.asIdeal) (b i p.val) z)

open Polynomial in
private theorem factor : forall (n : Nat) (b : Nat -> Complex), b 0 = 1 ->
    Exists fun A : Multiset Complex => A.card = n /\
      forall X : Complex, (Finset.range (n + 1)).sum (fun k => b k * X ^ k) =
        (A.map (fun a => 1 - a * X)).prod := by
  classical
  intro n b hb
  let p : Polynomial Complex :=
    (Finset.range (n + 1)).sum (fun k => C (b k) * X ^ k)
  have pe (x : Complex) :
      p.eval x = (Finset.range (n + 1)).sum (fun k => b k * x ^ k) := by
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  have p0 : p.eval 0 = 1 := by
    rw [pe, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ n))]
    . simp [hb]
    . intro k _ hk
      simp [zero_pow hk]
  have pn : Not (p = 0) := by
    intro h
    rw [h, eval_zero] at p0
    exact zero_ne_one p0
  have deg : p.natDegree <= n := by
    refine natDegree_sum_le_of_forall_le _ _ ?_
    intro k hk
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have size : p.roots.card <= n := (card_roots' p).trans deg
  let A := p.roots.map (fun r => Inv.inv r)
  refine Exists.intro (A + Multiset.replicate (n - p.roots.card) 0) (And.intro ?_ ?_)
  . simp only [A, Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
    exact Nat.add_sub_of_le size
  intro x
  have hsplit := IsAlgClosed.splits p
  have hf : p.roots.map (fun r => x - r) =
      p.roots.map (fun r => (0 - r) * (1 - Inv.inv r * x)) := by
    refine Multiset.map_congr rfl ?_
    intro r hr
    have hr0 : Not (r = 0) := by
      intro h
      have hz : p.eval r = 0 := (mem_roots pn).mp hr
      rw [h, p0] at hz
      exact one_ne_zero hz
    field_simp
    ring
  rw [<- pe, hsplit.eval_eq_prod_roots, hf, Multiset.prod_map_mul, <- mul_assoc,
    <- hsplit.eval_eq_prod_roots, p0, one_mul]
  simp only [A, Multiset.map_add, Multiset.map_map, Function.comp_def,
    Multiset.map_replicate, Multiset.prod_add, Multiset.prod_replicate,
    zero_mul, sub_zero, one_pow, mul_one]

theorem poles_diff (T : Multiset Real) : Differentiable Complex
    (fun z => (T.map (fun t : Real => z - 1 - (t : Complex) * Complex.I)).prod) := by
  induction T using Multiset.induction_on with
  | empty => exact differentiable_const _
  | cons t T ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact ((differentiable_id.sub_const _).sub_const _).mul ih

private theorem poles_nonzero (T : Multiset Real) (z : Complex) (hz : 1 < z.re) :
    Not ((T.map (fun t : Real => z - 1 - (t : Complex) * Complex.I)).prod = 0) := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons t T ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine mul_ne_zero ?_ ih
    intro e
    have er := congrArg Complex.re e
    simp at er
    linarith

private theorem domain_connected (E : Finset Complex) :
    IsPreconnected (Inter.inter {z : Complex | 0 < z.re} (compl (E : Set Complex))) := by
  let p (w : Complex) : Complex := Complex.mk (Real.exp w.re) w.im
  have hp : Continuous p := by
    have e (w : Complex) : p w = ((Real.exp w.re : Real) : Complex) +
        (w.im : Complex) * Complex.I := (Complex.re_add_im (p w)).symm
    simp_rw [funext e]
    fun_prop
  have hi : Function.Injective p := by
    intro x y h
    have hr := congrArg (fun z : Complex => z.re) h
    have hi' := congrArg (fun z : Complex => z.im) h
    change Real.exp x.re = Real.exp y.re at hr
    change x.im = y.im at hi'
    exact Complex.ext (Real.exp_injective hr) hi'
  have hf := E.finite_toSet.preimage hi.injOn
  have hc := (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) hf.countable).isPreconnected
  have he : Set.image p (compl (Set.preimage p (E : Set Complex))) =
      Inter.inter {z : Complex | 0 < z.re} (compl (E : Set Complex)) := by
    ext z
    constructor
    case mp =>
      intro h
      cases h with
      | intro w hw =>
        cases hw with
        | intro hw hwz =>
          subst z
          exact And.intro (Real.exp_pos _) hw
    case mpr =>
      intro hz
      let w := Complex.mk (Real.log z.re) z.im
      have h : p w = z := Complex.ext (Real.exp_log hz.1) rfl
      refine Exists.intro w (And.intro ?_ h)
      change Not (Membership.mem (E : Set Complex) (p w))
      rw [h]
      exact hz.2
  rw [<- he]
  exact hc.image _ hp.continuousOn

/-- The equality includes poles of the formal denominator that are outside E. -/
private theorem continue_product (E : Finset Complex) (F H : Complex -> Complex) (D : Complex -> Complex)
    (hd : Differentiable Complex D)
    (hF : DifferentiableOn Complex F (compl (E : Set Complex)))
    (hH : DifferentiableOn Complex H {z | 0 < z.re})
    (h : forall z : Complex, 1 < z.re -> F z * D z = H z)
    (s : Complex) (hs : 0 < s.re) (hsE : Not (Membership.mem E s)) :
    F s * D s = H s := by
  let U := Inter.inter {z : Complex | 0 < z.re} (compl (E : Set Complex))
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    E.finite_toSet.isClosed.isOpen_compl
  have ha : AnalyticOnNhd Complex (fun z => F z * D z) U :=
    ((hF.mono Set.inter_subset_right).mul hd.differentiableOn).analyticOnNhd ho
  have hb : AnalyticOnNhd Complex H U := (hH.mono Set.inter_subset_left).analyticOnNhd ho
  let M := E.sum (fun w => |w.re|)
  have hm : 0 <= M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let u := ((M + 2 : Real) : Complex)
  have hu : u.re = M + 2 := rfl
  have hu1 : 1 < u.re := by linarith
  have huU : Membership.mem U u := by
    refine And.intro (by change 0 < u.re; linarith) ?_
    intro e
    have huM : |u.re| <= M := Finset.single_le_sum (f := fun w : Complex => |w.re|)
      (fun _ _ => abs_nonneg _) (show Membership.mem E u from e)
    linarith [le_abs_self u.re]
  have hev : Filter.EventuallyEq (nhds u) (fun z => F z * D z) H :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hu1)
      (fun z hz => h z hz)
  exact ha.eqOn_of_preconnected_of_eventuallyEq hb (domain_connected E) huU hev
    (show Membership.mem U s from And.intro hs hsE)

private theorem block_product {V W : Type} (R : Finset V) (B : W -> Finset V)
    (sep : forall p, Disjoint R (B p))
    (disj : forall p q, Not (p = q) -> Disjoint (B p) (B q))
    (cover : forall v, Membership.mem R v \/ Exists fun p => Membership.mem (B p) v)
    (P : V -> Complex) (g : W -> Complex) (L : Complex)
    (conv : Multipliable (fun v => Inv.inv (P v)))
    (ne : Not (R.prod P = 0))
    (matchB : forall p, (B p).prod (fun v => Inv.inv (P v)) = g p)
    (prod : HasProd g L) :
    (tprod fun v => Inv.inv (P v)) * R.prod P = L := by
  classical
  let U (T : Finset W) := Union.union R (T.biUnion B)
  have cofinal : Tendsto U atTop atTop := by
    apply tendsto_atTop.mpr
    intro J
    change Filter.Eventually (fun T => forall v, Membership.mem J v ->
      Membership.mem (U T) v) atTop
    apply (Finset.eventually_all J).mpr
    intro v _
    rcases cover v with hv | hv
    . exact Filter.Eventually.of_forall fun _ => Finset.mem_union.mpr (Or.inl hv)
    . let p := hv.choose
      filter_upwards [eventually_ge_atTop ({p} : Finset W)] with T ht
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        (Exists.intro p (And.intro (ht (Finset.mem_singleton_self p)) hv.choose_spec))))
  let u (v : V) := Inv.inv (P v)
  have eq (T : Finset W) : (U T).prod u * R.prod P = T.prod g := by
    have h : Disjoint R (T.biUnion B) := by
      apply Finset.disjoint_left.mpr
      intro v hv hm
      have p := Finset.mem_biUnion.mp hm
      exact Finset.disjoint_left.mp (sep p.choose) hv p.choose_spec.2
    have hd : (T : Set W).PairwiseDisjoint B := fun i _ j _ hij => disj i j hij
    unfold U
    rw [Finset.prod_union h, Finset.prod_biUnion hd]
    have r : R.prod u = Inv.inv (R.prod P) := Finset.prod_inv_distrib P
    have e : T.prod (fun p => (B p).prod u) = T.prod g :=
      Finset.prod_congr rfl (fun p _ => matchB p)
    rw [r, e]
    field_simp
  have limit : Tendsto (fun T : Finset W => (U T).prod u * R.prod P)
      atTop (nhds ((tprod u) * R.prod P)) :=
    ((show Tendsto (fun I : Finset V => I.prod u) atTop (nhds (tprod u))
      from conv.hasProd).comp cofinal).mul_const _
  rw [funext eq] at limit
  exact tendsto_nhds_unique limit prod

private theorem poly_diff (q : Nat) (hq : Not ((q : Complex) = 0)) (A : Multiset Complex) :
    Differentiable Complex (fun z : Complex =>
      (A.map (fun a => 1 - a * (q : Complex) ^ (-z))).prod) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact ((differentiable_const _).sub
      ((differentiable_const _).mul (differentiable_id.neg.const_cpow (Or.inl hq)))).mul ih

theorem main : H1 → H2 → OMA.R_wp_grand_riemann_hypothesis_R1.H2 := by
  classical
  intro rational induction_data K _ _ n hn f w hf S c hc normed F E hF hp s hsE hs hzero _
  let V := {v // Not (Membership.mem S v)}
  let q (v : V) := Ideal.absNorm v.val.asIdeal
  let b (v : V) (k : Nat) := (-1 : Complex) ^ k * c v.val k *
    (q v : Complex) ^ (-(((k * (n - k) : Nat) : Complex) / 2))
  have b0 : forall v, b v 0 = 1 := by
    intro v
    simp [b, (normed v.val v.property).1]
  choose A hA using fun v => factor n (b v) (b0 v)
  let P (z : Complex) (v : V) :=
    ((A v).map (fun a => 1 - a * (q v : Complex) ^ (-z))).prod
  have family := induction_data K n hn f w hf S c hc A hA
  let R := family.choose
  let S0 := family.choose_spec.choose
  let m := family.choose_spec.choose_spec.choose
  let d := family.choose_spec.choose_spec.choose_spec.choose
  have sys := family.choose_spec.choose_spec.choose_spec.choose_spec
  let y := sys.choose
  let W := {p // Not (Membership.mem S0 p)}
  let l (i : Fin m) (z : Complex) (p : W) :=
    localFactor (d i) (Ideal.absNorm p.val.asIdeal) (y i p.val) z
  have rq (i : Fin m) :
      Exists fun T : Multiset Real => Exists fun H : Complex -> Complex =>
        DifferentiableOn Complex H {z | 0 < z.re} /\
        (forall z : Complex, 0 < z.re -> H z = 0 -> z.re = 1 / 2) /\
        forall z : Complex, 1 < z.re -> HasProd (l i z)
          (H z / (T.map (fun t : Real => z - 1 - (t : Complex) * Complex.I)).prod) := by
    have dat := sys.choose_spec.1 i
    have g := dat.2
    have u := g.choose_spec
    exact rational (d i) dat.1 g.choose u.choose u.choose_spec.1 S0 (y i) u.choose_spec.2
  choose T H spec using rq
  let D (i : Fin m) (z : Complex) :=
    ((T i).map (fun t : Real => z - 1 - (t : Complex) * Complex.I)).prod
  let num (z : Complex) := Finset.univ.prod (fun i => H i z)
  let den (z : Complex) := R.prod (P z) * Finset.univ.prod (fun i => D i z)
  have hn : DifferentiableOn Complex num {z | 0 < z.re} :=
    DifferentiableOn.fun_finsetProd (f := H) (fun i _ => (spec i).1)
  have dd : Differentiable Complex den := by
    apply Differentiable.mul
    . apply Differentiable.fun_finsetProd (f := fun v z => P z v)
      intro v _
      exact poly_diff (q v) (Nat.cast_ne_zero.mpr
        ((Ideal.absNorm_eq_zero_iff (I := v.val.asIdeal)).not.mpr v.val.ne_bot)) (A v)
    . exact Differentiable.fun_finsetProd (f := D) (fun i _ => poles_diff (T i))
  have partial_eq (z : Complex) :
      partialLFunction K n S c z = tprod (fun v => Inv.inv (P z v)) := by
    unfold partialLFunction
    apply tprod_congr
    intro v
    change localFactor n (q v) (c v.val) z =
      Inv.inv ((A v).map (fun a => 1 - a * (q v : Complex) ^ (-z))).prod
    rw [<- (hA v).2 ((q v : Complex) ^ (-z))]
    unfold localFactor
    congr 1
    refine Finset.sum_congr rfl ?_
    intro k _
    have hq0 : Not ((q v : Complex) = 0) :=
      Nat.cast_ne_zero.mpr ((Ideal.absNorm_eq_zero_iff (I := v.val.asIdeal)).not.mpr v.val.ne_bot)
    unfold b
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hq0, <- mul_neg, Complex.cpow_nat_mul]
    ring
  have agree (z : Complex) (hz : 1 < z.re) : F z * den z = num z := by
    have dataB := sys.choose_spec.2
    have specB := dataB.choose_spec
    have atZ := specB.2.2.2 z hz
    have hpQ := hasProd_prod (s := Finset.univ) (f := fun i => l i z)
      (a := fun i => H i z / D i z) (fun i _ => (spec i).2.2 z hz)
    have e := block_product R dataB.choose specB.1 specB.2.1 specB.2.2.1
      (P z) _ _ atZ.1 atZ.2.1 atZ.2.2 hpQ
    have d0 : Not (Finset.univ.prod (fun i => D i z) = 0) :=
      Finset.prod_ne_zero_iff.mpr fun i _ => poles_nonzero (T i) z hz
    unfold den num
    rw [hp z hz, partial_eq, <- mul_assoc, e, Finset.prod_div_distrib]
    field_simp
  have hs0 : 0 < s.re := by linarith
  have eqn := continue_product E F num den dd hF hn agree s hs0 hsE
  rw [hzero, zero_mul] at eqn
  have nn : Not (num s = 0) := Finset.prod_ne_zero_iff.mpr fun i _ he =>
    (ne_of_gt hs) ((spec i).2.1 s hs0 he)
  exact nn eqn.symm

end OMA.R_wp_grand_riemann_hypothesis_R1_H2_R2
