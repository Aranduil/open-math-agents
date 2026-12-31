import OMAReductions.R_wp_grand_riemann_hypothesis_R1

-- Reduction of wp-grand-riemann-hypothesis.R1.H1
-- Credit: @kimihiro64
/-!
Rank one. Extract the unitary character, isolate every norm twist,
and restore the finite set of omitted local factors explicitly.
H1 gives the symmetric Dedekind completion and H2 treats the regular
characters. H3 supplies the arithmetic weights and H4 treats the rational
prime sum. The proof derives the full Euler product and nonvanishing on the one-line,
then compares analytic orders in the strip and uses reflection.
Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451,
ForMathlib/LFunction/{Hecke/Series,Hecke/GammaFactor,Dedekind/Completed,
Dedekind/Zeros,Artin/OneSidedBound}, ForMathlib/Analysis/Mellin/Laplace
and GeneralLinearForms.Link.Critical.
The punctured-domain argument adapts @kumagi's halfplane_punctured in
wp-grand-riemann-hypothesis.R1.H2.R1. The prime norm argument follows
wp-grand-riemann-hypothesis.R1.H1.R1.H1.R1 by Xavier Butler (Apache-2.0).
-/

namespace OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2
open OMA.S_wp_grand_riemann_hypothesis
open NumberField IsDedekindDomain
open Complex Filter MeasureTheory NumberField.InfinitePlace

def H1 : Prop :=
  forall (K : Type) [Field K] [NumberField K],
    let G (z : Complex) := exp (log (Real.pi : Complex) * (-z / 2)) * Gamma (z / 2)
    let D (z : Complex) :=
      exp (z * (Real.log (Real.sqrt (abs (discr K : Real))) : Complex)) *
        (G z ^ Fintype.card (InfinitePlace K) * G (z + 1) ^ nrComplexPlaces K)
    Exists fun xi : Complex -> Complex =>
      Differentiable Complex xi /\
      (forall s : Complex, 1 < s.re ->
        xi s = s * (s - 1) * (D s * dedekindZeta K s)) /\
      forall s : Complex, xi (1 - s) = xi s

def H2 : Prop :=
  forall (K : Type) [Field K] [NumberField K] (chi : GLA K 1 -> Complex),
    Continuous chi -> IsSmooth chi ->
    (forall x y, chi (x * y) = chi x * chi y) ->
    (forall x, Norm.norm (chi x) = 1) ->
    (forall g : Matrix.GeneralLinearGroup (Fin 1) K,
      chi (Matrix.GeneralLinearGroup.map (algebraMap K (Adeles K)) g) = 1) ->
    forall (S : Finset (HeightOneSpectrum (RingOfIntegers K)))
      (b : HeightOneSpectrum (RingOfIntegers K) -> Complex),
      (forall v, Not (Membership.mem S v) ->
        (forall u, IsInMaximalCompactAt v u -> chi u = 1) /\
        (forall R : Finset (GLA K 1), IsHeckeCosetReps v 1 R -> R.sum chi = b v)) ->
      (forall v, Not (Membership.mem S v) -> Norm.norm (b v) = 1) ->
      Not (Exists fun t : Real => forall v, Not (Membership.mem S v) ->
        b v = (Ideal.absNorm v.asIdeal : Complex) ^ ((t : Complex) * Complex.I)) ->
      Exists fun H : Complex -> Complex =>
        DifferentiableOn Complex H {z | 0 < z.re} /\
        (forall z : Complex, 0 < z.re -> H z = 0 -> z.re = 1 / 2) /\
        forall z : Complex, 1 < z.re ->
          HasProd (fun v : {v // Not (Membership.mem S v)} =>
            Inv.inv (1 - b v.val * (Ideal.absNorm v.val.asIdeal : Complex) ^ (-z))) (H z)

def H3 : Prop :=
  forall (K : Type) [Field K] [NumberField K],
    Exists fun q : Real => 1 < q /\ Exists fun Q : Nat => (2 * q) ^ 2 <= Q /\
    Exists fun m : Nat => 0 < m /\ Exists fun w : Fin m -> Complex =>
    Exists fun e : Fin m -> Real -> Real => Exists fun C : Real => 0 <= C /\
      (forall i u, 0 < u -> e i u <= C * u) /\
      let t (x : Real) := 8 * volume.real
        {l : Real | 1 < l /\ l <= 9 / 8 /\ l < x /\ x <= q * l}
      let W (y : Real) := integral (volume.restrict (Set.Ioi (0 : Real)))
        (fun x => t (y * x) * t x)
      let g (u : Real) := (tsum fun n : Nat =>
        (compl (Nat.smoothNumbers (Q + 1))).indicator ArithmeticFunction.vonMangoldt n *
        W (n / Real.exp u)) - 17 / 16 * (q - 1) * Real.log q * (Real.exp u + 1)
      let f (u : Real) := (Finset.univ.sum (fun i => w i * e i u)) /
        (m : Complex) * (Real.exp (u / 2) : Complex)
      (forall u, 0 < u -> Finset.univ.sum (fun i => e i u) / (m : Real) *
        Real.exp (u / 2) = g u) /\
      Measurable f /\ Exists fun J : Complex -> Complex =>
      AnalyticOnNhd Complex J {s : Complex | 0 < s.re} /\
      let T (s : Complex) :=
        8 * ((q : Complex) ^ s - 1) * (((9 / 8 : Real) : Complex) ^ (1 + s) - 1)
      let D (s : Complex) := s * (1 + s)
      forall s : Complex, 1 < s.re ->
        D s * D (1 - s) * (J s - integral (volume.restrict (Set.Ioi (0 : Real)))
          (fun u => f u * exp (-(s * u)))) =
        T s * T (1 - s) * logDeriv (fun z => (z - 1) * dedekindZeta K z) s

def H4 : Prop :=
  forall (q : Real), 1 < q -> forall Q : Nat, (2 * q) ^ 2 <= Q ->
    forall C : Real, 0 <= C ->
      let t (x : Real) := 8 * volume.real
        {l : Real | 1 < l /\ l <= 9 / 8 /\ l < x /\ x <= q * l}
      let W (y : Real) := integral (volume.restrict (Set.Ioi (0 : Real)))
        (fun x => t (y * x) * t x)
      let g (u : Real) := (tsum fun n : Nat =>
        (compl (Nat.smoothNumbers (Q + 1))).indicator ArithmeticFunction.vonMangoldt n *
        W (n / Real.exp u)) - 17 / 16 * (q - 1) * Real.log q * (Real.exp u + 1)
      let h (u : Real) := 2 * C * u * Real.exp (u / 2) - g u
      Exists fun M : Complex -> Complex =>
        DifferentiableOn Complex M (Metric.ball (3 / 2 : Complex) 1) /\
        forall s : Complex, 1 < s.re ->
          IntegrableOn (fun u : Real => (h u : Complex) * exp (-(s * u))) (Set.Ioi 0) /\
          integral (volume.restrict (Set.Ioi (0 : Real)))
            (fun u => (h u : Complex) * exp (-(s * u))) = M s / ((s - 1) * riemannZeta s)

theorem norm_gt_one {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (RingOfIntegers K)) : 1 < Ideal.absNorm v.asIdeal := by
  have hi := v.isMaximal
  have hf := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hn := Ideal.Quotient.nontrivial_iff.mpr v.isPrime.ne_top
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact Finite.one_lt_card

private theorem local_ne (q : Nat) (hq : 1 < q) (z : Complex) (hz : 0 < z.re) :
    Not (1 - (q : Complex) ^ (-z) = 0) := by
  have hqr : 1 < (q : Real) := by exact_mod_cast hq
  have hlt : Norm.norm ((q : Complex) ^ (-z)) < 1 := by
    rw [<- Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0 : Real) < q),
      Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hqr (neg_lt_zero.mpr hz)
  intro h
  rw [<- sub_eq_zero.mp h, norm_one] at hlt
  exact lt_irrefl _ hlt

private theorem omit_finite {V : Type} (q : V -> Nat) (hq : forall v, 1 < q v)
    (S : Finset V) (z L : Complex) (hz : 0 < z.re)
    (h : HasProd (fun v => Inv.inv (1 - (q v : Complex) ^ (-z))) L) :
    HasProd (fun v : {v // Not (Membership.mem S v)} =>
      Inv.inv (1 - (q v.val : Complex) ^ (-z)))
      (L * S.prod (fun v => 1 - (q v : Complex) ^ (-z))) := by
  classical
  let d (v : V) := 1 - (q v : Complex) ^ (-z)
  let g (v : V) := if Membership.mem S v then d v else 1
  have hg : HasProd g (S.prod d) := by
    have he : S.prod d = S.prod g := Finset.prod_congr rfl (fun v hv => (if_pos hv).symm)
    rw [he]
    exact hasProd_prod_of_ne_finset_one (fun v hv => if_neg hv)
  let f (v : V) := Inv.inv (d v)
  apply (hasProd_subtype_iff_mulIndicator (s := compl (S : Set V)) (f := f)).mpr
  have he : (compl (S : Set V)).mulIndicator f = fun v => f v * g v := by
    funext v
    by_cases hv : Membership.mem S v
    . have hne : Not (d v = 0) := local_ne _ (hq v) _ hz
      simp [Set.mulIndicator, hv, g, f, hne]
    . simp [Set.mulIndicator, hv, g]
  rw [he]
  exact h.mul hg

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
    (hd : Differentiable Complex D) (hn : forall z : Complex, 1 < z.re -> Not (D z = 0))
    (hF : DifferentiableOn Complex F (compl (E : Set Complex)))
    (hH : DifferentiableOn Complex H {z | 0 < z.re})
    (h : forall z : Complex, 1 < z.re -> F z = H z / D z)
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
      (fun z hz => (eq_div_iff (hn z hz)).mp (h z hz))
  exact ha.eqOn_of_preconnected_of_eventuallyEq hb (domain_connected E) huU hev
    (show Membership.mem U s from And.intro hs hsE)

private theorem scalar_law {K : Type} [Field K] [NumberField K]
    (f : GLA K 1 -> Complex) (w : Units (Adeles K) -> Complex)
    (h : IsUnitaryCuspForm f w) (x y : GLA K 1) :
    f (x * y) = w (Matrix.GeneralLinearGroup.det x) * f y := by
  have hx : Matrix.GeneralLinearGroup.scalar (Fin 1) (Matrix.GeneralLinearGroup.det x) = x := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i j
    change Matrix.scalar (Fin 1) x.val.det 0 0 = x.val 0 0
    rw [Matrix.det_fin_one]
    simp
  exact (congrArg (fun r => f (r * y)) hx.symm).trans (h.2.2.2.2.2.1 _ y)

open scoped Classical

private theorem ideal_sum (K : Type) [Field K] [NumberField K] (s : Complex) (hs : 1 < s.re) :
    HasSum (fun I : Ideal (RingOfIntegers K) =>
      (Ideal.absNorm I : Complex) ^ (-s)) (dedekindZeta K s) := by
  have hs0 : Not (s = 0) := by
    intro e
    rw [e, zero_re] at hs
    exact (not_lt_of_ge zero_le_one) hs
  let R := RingOfIntegers K
  let a (n : Nat) : Complex := Nat.card {I : Ideal R // I.absNorm = n}
  let u (I : Ideal R) := (Ideal.absNorm I : Complex) ^ (-s)
  have h := (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K))).and (Ioc_mem_nhdsGT hs)).exists
  let t := h.choose
  have ht := h.choose_spec
  have series : LSeriesSummable a s := by
    refine LSeriesSummable.of_re_le_re (s := (t : Complex)) ht.2.2 ?_
    by_contra hdiv
    exact right_ne_zero_of_mul ht.1 (tsum_eq_zero_of_not_summable hdiv)
  let F (n : Nat) : Set (Ideal R) := {I | I.absNorm = n}
  have hfin (n : Nat) : (F n).Finite := Ideal.finite_setOfPred_absNorm_eq n
  have term (n : Nat) :
      (tsum fun I : F n => u I.val) = LSeries.term a s n := by
    let := (hfin n).fintype
    have hval (I : F n) : u I.val = (n : Complex) ^ (-s) := by
      unfold u
      rw [show Ideal.absNorm I.val = n from I.property]
    change _ = LSeries.term (fun m => (Nat.card (F m) : Complex)) s n
    simp only [tsum_fintype, hval, Finset.sum_const, Finset.card_univ,
      LSeries.term_of_ne_zero' hs0, Nat.card_eq_fintype_card, nsmul_eq_mul, cpow_neg,
      div_eq_mul_inv]
  have mass (n : Nat) :
      (tsum fun I : F n => Norm.norm (u I.val)) = Norm.norm (LSeries.term a s n) := by
    let := (hfin n).fintype
    have hval (I : F n) : u I.val = (n : Complex) ^ (-s) := by
      unfold u
      rw [show Ideal.absNorm I.val = n from I.property]
    rw [<- term n]
    simp only [tsum_fintype, hval, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, norm_mul, Complex.norm_natCast]
  have hsum : Summable u := by
    apply Summable.of_norm
    refine (summable_partition (s := F) (fun _ => norm_nonneg _) ?_).2 ?_
    .
      intro I
      exact ExistsUnique.intro I.absNorm rfl (fun _ hmem => Eq.symm hmem)
    refine And.intro (fun n => ?_) ?_
    . let := (hfin n).fintype
      exact (hasSum_fintype _).summable
    . simpa only [mass] using (show Summable (LSeries.term a s) from series).norm
  rw [hsum.hasSum_iff, <- (hsum.hasSum.tsum_fiberwise Ideal.absNorm).tsum_eq]
  exact tsum_congr term

private theorem euler_of_sum (K : Type) [Field K] [NumberField K]
    (c : Ideal (RingOfIntegers K) -> Complex) (L : Complex)
    (hsum : HasSum c L) (h0 : c 0 = 0) (h1 : c 1 = 1)
    (hmul : forall I J, c (I * J) = c I * c J) :
    HasProd (fun v : HeightOneSpectrum (RingOfIntegers K) =>
      Inv.inv (1 - c v.asIdeal)) L := by
  let V := HeightOneSpectrum (RingOfIntegers K)
  let A := Ideal (RingOfIntegers K)
  let good (T : Finset V) (I : A) :=
    forall v : V, Membership.mem T v -> Not (Dvd.dvd v.asIdeal I)
  let g (T : Finset V) (I : A) := if good T I then c I else 0
  let f (v : V) := 1 - c v.asIdeal
  have sieve (T : Finset V) : HasSum (g T) (T.prod f * L) := by
    induction T using Finset.cons_induction with
    | empty => simpa [g, good] using hsum
    | cons w T hw ih =>
      let d (I : A) := if Dvd.dvd w.asIdeal I then g T I else 0
      have hinj : Function.Injective (fun I : A => w.asIdeal * I) :=
        IsLeftCancelMulZero.mul_left_cancel_of_ne_zero
          (show Not (w.asIdeal = 0) from w.ne_bot)
      have key (I : A) : good T (w.asIdeal * I) <-> good T I := by
        constructor
        . intro h v hv hd
          exact h v hv (dvd_mul_of_dvd_right hd _)
        . intro h v hv hd
          rcases v.prime.dvd_or_dvd hd with hdiv | hdiv
          . have e := w.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.dvd_iff_le.mp hdiv)
            have eq : w = v := HeightOneSpectrum.asIdeal_injective e
            exact hw (eq.symm.subst hv)
          . exact h v hv hdiv
      have removed : HasSum d (c w.asIdeal * (T.prod f * L)) := by
        refine (hinj.hasSum_iff (f := d) ?_).1 ?_
        . intro I h
          apply if_neg
          intro hd
          exact h (Exists.intro hd.choose hd.choose_spec.symm)
        . have eq : Function.comp d (fun I : A => w.asIdeal * I) =
              fun I => c w.asIdeal * g T I := by
            funext I
            simp [Function.comp, d, dvd_mul_right, g, key, hmul, mul_ite]
          rw [eq]
          exact ih.mul_left _
      have elim : g (T.cons w hw) = fun I => g T I - d I := by
        funext I
        by_cases h : Dvd.dvd w.asIdeal I <;> simp [d, g, good, h]
      rw [elim, Finset.prod_cons, mul_assoc, one_sub_mul]
      exact ih.sub removed
  let delta (I : A) : Complex := if I = 1 then 1 else 0
  have limit (I : A) : Filter.Eventually (fun T : Finset V => g T I = delta I) atTop := by
    by_cases hone : I = 1
    . have e (v : V) : Not (Dvd.dvd v.asIdeal 1) := v.prime.not_dvd_one
      exact Filter.Eventually.of_forall fun T => by simp [hone, g, good, e, delta, h1]
    by_cases hz : I = 0
    . exact Filter.Eventually.of_forall fun T => by simp [delta, hz, g, h0]
    have hmax := Ideal.exists_le_maximal I (by rwa [<- Ideal.one_eq_top])
    let M := hmax.choose
    have hM : M.IsMaximal := hmax.choose_spec.1
    have hIM : I <= M := hmax.choose_spec.2
    have hn : Not (M = 0) := by
      intro e
      rw [e] at hIM
      exact hz (le_bot_iff.mp hIM)
    let v : V := HeightOneSpectrum.mk M hM.isPrime hn
    filter_upwards [eventually_ge_atTop ({v} : Finset V)] with T hT
    have hv : Membership.mem T v := hT (Finset.mem_singleton_self v)
    have bad : Not (good T I) := fun h => h v hv (Ideal.dvd_iff_le.mpr hIM)
    simp [delta, hone, g, bad]
  have bound (T : Finset V) (I : A) : Norm.norm (g T I) <= Norm.norm (c I) := by
    unfold g
    split
    . exact le_rfl
    . rw [norm_zero]; exact norm_nonneg _
  have total : Tendsto (fun T : Finset V => T.prod f * L) atTop (nhds 1) := by
    have unit_sum : tsum delta = 1 := by
      have h : HasSum delta (delta 1) :=
        hasSum_single 1 (fun I hi => if_neg hi)
      rw [h.tsum_eq]
      simp [delta]
    simpa only [(sieve _).tsum_eq, unit_sum] using
      tendsto_tsum_of_dominated_convergence (f := g) (g := delta)
        hsum.summable.norm (fun I => tendsto_nhds_of_eventually_eq (limit I))
        (Filter.Eventually.of_forall bound)
  have hne : Not (L = 0) := by
    intro e
    have hlim : Tendsto (fun _ : Finset V => (0 : Complex)) atTop (nhds 1) := by
      rw [e] at total
      simp only [mul_zero] at total
      exact total
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)
  have hp : Tendsto (fun T : Finset V => T.prod f) atTop (nhds (Inv.inv L)) := by
    simpa [hne] using total.mul_const (Inv.inv L)
  have hcont : ContinuousAt (fun x : Complex => Inv.inv x) (Inv.inv L) := by
    fun_prop (disch := simp [hne])
  change Tendsto (fun T : Finset V => T.prod fun v => Inv.inv (f v)) atTop (nhds L)
  simp_rw [Finset.prod_inv_distrib]
  have h := hcont.tendsto.comp hp
  rw [inv_inv] at h
  exact h

theorem dedekind_product (K : Type) [Field K] [NumberField K] (s : Complex) (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (RingOfIntegers K) =>
      Inv.inv (1 - (Ideal.absNorm v.asIdeal : Complex) ^ (-s))) (dedekindZeta K s) := by
  refine euler_of_sum K (fun I => (Ideal.absNorm I : Complex) ^ (-s))
    (dedekindZeta K s) (ideal_sum K s hs) ?_ ?_ ?_
  . have hs0 : Not (s = 0) := by
      intro e
      rw [e, zero_re] at hs
      exact (not_lt_of_ge zero_le_one) hs
    simp [Complex.zero_cpow (neg_ne_zero.mpr hs0)]
  . simp
  . intro I J
    rw [map_mul, Nat.cast_mul]
    simpa only [Complex.ofReal_natCast] using
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg I.absNorm)
        (Nat.cast_nonneg J.absNorm) (-s)

private theorem six (D A B : Real) (hd : 0 <= D) (ha : 0 <= A) (hb : 0 <= B)
    (h : D * (1 + 4 * A + B) <= 6) : D ^ 6 * A ^ 4 * B <= 1 := by
  have e (x : Real) : x <= Real.exp (x - 1) := by
    linarith only [Real.add_one_le_exp (x - 1)]
  calc
    _ = D * (D * A) ^ 4 * (D * B) := by ring
    _ <= Real.exp (D - 1) * Real.exp (D * A - 1) ^ 4 * Real.exp (D * B - 1) :=
      mul_le_mul (mul_le_mul (e _) (show (D * A) ^ 4 <= Real.exp (D * A - 1) ^ 4 by gcongr; exact e _)
        (by positivity) (by positivity)) (e _) (mul_nonneg hd hb) (by positivity)
    _ <= 1 := by
      rw [<- Real.exp_nat_mul, <- Real.exp_add, <- Real.exp_add, Real.exp_le_one_iff]
      push_cast
      linarith

private theorem kernel (r : Real) (hr : 0 < r) (hr1 : r < 1)
    (z w : Complex) (hz : Norm.norm z = r) (hw : Norm.norm w = r)
    (eq : z * z = (r : Complex) * w) :
    Norm.norm ((1 - (r : Complex)) ^ 3 * (1 - z) ^ 4 * (1 - w)) <= 1 := by
  have relation := congrArg Complex.re eq
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at relation
  have ns (u : Complex) (he : Norm.norm u = r) :
      u.re * u.re + u.im * u.im = r ^ 2 := by
    rw [<- he, <- Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have sq (u : Complex) (he : Norm.norm u = r) :
      Norm.norm (1 - u) ^ 2 = 1 - 2 * u.re + r ^ 2 := by
    rw [<- Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, one_re, one_im]
    linarith only [ns u he]
  have identity : r * (6 - (1 - r) * (1 + 4 * Norm.norm (1 - z) ^ 2 +
      Norm.norm (1 - w) ^ 2)) =
      r ^ 3 + 5 * r ^ 4 + 4 * (1 - r) * (r + z.re) ^ 2 := by
    rw [sq z hz, sq w hw]
    linear_combination -2 * (1 - r) * (ns z hz) - 2 * (1 - r) * relation
  have h : (1 - r) * (1 + 4 * Norm.norm (1 - z) ^ 2 + Norm.norm (1 - w) ^ 2) <= 6 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hr
    rw [identity]
    have hd := sub_pos.mpr hr1
    positivity
  have d : Norm.norm (1 - (r : Complex)) = 1 - r := by
    simpa using Complex.norm_of_nonneg (sub_nonneg.mpr hr1.le)
  apply le_of_sq_le_sq _ zero_le_one
  rw [norm_mul, norm_mul, norm_pow, d, norm_pow, one_pow]
  calc
    _ = (1 - r) ^ 6 * (Norm.norm (1 - z) ^ 2) ^ 4 * Norm.norm (1 - w) ^ 2 := by ring
    _ <= 1 := six _ _ _ (sub_nonneg.mpr hr1.le) (sq_nonneg _) (sq_nonneg _) h

private theorem prime_inequality (q : Nat) (hq : 1 < q) (x : Real) (hx : 1 < x)
    (w : Complex) (hw : w.re = 0) :
    let f (z : Complex) := Inv.inv (1 - (q : Complex) ^ (-z))
    1 <= Norm.norm (f x ^ 3 * f (x + w) ^ 4 * f (x + 2 * w)) := by
  let r : Real := (q : Real) ^ (-x)
  let b (z : Complex) := (q : Complex) ^ (-z)
  have hqr : 1 < (q : Real) := by exact_mod_cast hq
  have hq0 := zero_lt_one.trans hqr
  have hr : 0 < r := Real.rpow_pos_of_pos hq0 _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hqr
    (neg_lt_zero.mpr (zero_lt_one.trans hx))
  have realval : b x = (r : Complex) := by
    simp [r, b, Complex.ofReal_cpow hq0.le]
  have val (z : Complex) (hz : z.re = x) : Norm.norm (b z) = r := by
    unfold b
    rw [<- Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq0, neg_re, hz]
  have h0 : Not ((q : Complex) = 0) := by exact_mod_cast (Nat.zero_lt_of_lt hq).ne'
  have v1 := val (x + w) (by simp [hw])
  have v2 := val (x + 2 * w) (by simp [hw])
  have identity : b (x + w) * b (x + w) = (r : Complex) * b (x + 2 * w) := by
    rw [<- realval]
    unfold b
    rw [<- Complex.cpow_add _ _ h0, <- Complex.cpow_add _ _ h0]
    congr 1
    ring
  have bound := kernel r hr hr1 _ _ v1 v2 identity
  rw [<- realval] at bound
  have ne (z : Complex) (hz : Norm.norm (b z) = r) : Not (1 - b z = 0) := by
    intro e
    rw [<- sub_eq_zero.mp e, norm_one] at hz
    exact hr1.ne hz.symm
  let P := (1 - b x) ^ 3 * (1 - b (x + w)) ^ 4 * (1 - b (x + 2 * w))
  have pne : Not (P = 0) := mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (ne x (val _ rfl))) (pow_ne_zero _ (ne _ v1))) (ne _ v2)
  have res : 1 <= Norm.norm (Inv.inv P) := by
    calc
      _ = Norm.norm (Inv.inv P * P) := by rw [show Inv.inv P * P = 1 by field_simp, norm_one]
      _ <= _ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) bound
  simpa only [P, b, mul_inv, inv_pow] using res

theorem three_four_one (K : Type) [Field K] [NumberField K]
    (x : Real) (hx : 1 < x) (w : Complex) (hw : w.re = 0) :
    1 <= Norm.norm (dedekindZeta K x ^ 3 * dedekindZeta K (x + w) ^ 4 *
      dedekindZeta K (x + 2 * w)) := by
  have a := dedekind_product K x hx
  have b := dedekind_product K (x + w) (by simpa [hw] using hx)
  have c := dedekind_product K (x + 2 * w) (by simpa [hw] using hx)
  have hp := (((a.pow 3).mul (b.pow 4)).mul c).norm
  apply ge_of_tendsto hp
  apply Filter.Eventually.of_forall
  intro T
  exact Finset.one_le_prod fun v _ => prime_inequality _
    (OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2.norm_gt_one v) x hx w hw

theorem nonzero_closed (K : Type) [Field K] [NumberField K]
    (H : Complex -> Complex) (hd : DifferentiableOn Complex H {z | 0 < z.re})
    (formula : forall z : Complex, 1 < z.re -> H z = (z - 1) * dedekindZeta K z)
    (s : Complex) (hs : 1 <= s.re) : Not (H s = 0) := by
  intro zero
  have hc (z : Complex) (hz : 0 < z.re) : ContinuousAt H z :=
    hd.continuousOn.continuousAt ((isOpen_lt continuous_const continuous_re).mem_nhds hz)
  have at_one : Not (H 1 = 0) := by
    have lim : Tendsto (fun x : Real => H x) (nhdsWithin 1 (Set.Ioi 1))
        (nhds (dedekindZeta_residue K : Complex)) :=
      (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr'
        (eventually_nhdsWithin_of_forall fun x hx => (formula x hx).symm)
    have h : ContinuousWithinAt (fun x : Real => H x) (Set.Ioi 1) 1 := by
      have h1 : ContinuousAt H (1 : Real) := by simpa using hc 1 one_pos
      exact (h1.comp continuous_ofReal.continuousAt).continuousWithinAt
    have he := tendsto_nhds_unique h lim
    simp only [Complex.ofReal_one] at he
    exact he.trans_ne (ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
  rcases hs.lt_or_eq with lt | eq
  . have hz : dedekindZeta K s = 0 := by
      rw [formula s lt] at zero
      exact (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr
        (fun e => by rw [e, one_re] at lt; exact lt_irrefl _ lt))
    have bound := three_four_one K s.re lt (s - s.re) (by simp)
    rw [show (s.re : Complex) + (s - s.re) = s by ring, hz] at bound
    norm_num at bound
  let w : Complex := s - 1
  have hs' : 1 + w = s := by unfold w; ring
  have hw : w.re = 0 := by simp [w, <- eq]
  have hw0 : Not (w = 0) := by
    intro e
    rw [e, add_zero] at hs'
    apply at_one
    rw [hs']
    exact zero
  let g := dslope H s
  have hg : ContinuousAt g s := by
    have nb : Membership.mem (nhds s) {z : Complex | 0 < z.re} :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (zero_lt_one.trans_le hs)
    exact ((continuousOn_dslope nb).2
      (And.intro hd.continuousOn (hd.differentiableAt nb))).continuousAt nb
  have factor (z : Complex) : (z - s) * g z = H z := by
    simpa [zero, g, smul_eq_mul] using sub_smul_dslope H s z
  let left (x : Real) := Norm.norm (((x : Complex) + w - 1) ^ 4 * (x + 2 * w - 1))
  let right (x : Real) := Norm.norm (((x : Complex) - 1) * H x ^ 3 *
    g (x + w) ^ 4 * H (x + 2 * w))
  have bound (x : Real) (hx : 1 < x) : left x <= right x := by
    have val1 := formula (x + w) (by simpa [hw] using hx)
    have val2 := formula (x + 2 * w) (by simpa [hw] using hx)
    have slope : ((x : Complex) - 1) * g (x + w) =
        (x + w - 1) * dedekindZeta K (x + w) := by
      rw [<- val1, <- factor]
      congr 1
      rw [<- hs']
      ring
    calc
      _ <= left x * Norm.norm (dedekindZeta K x ^ 3 * dedekindZeta K (x + w) ^ 4 *
          dedekindZeta K (x + 2 * w)) :=
        le_mul_of_one_le_right (norm_nonneg _) (three_four_one K x hx w hw)
      _ = right x := by
        unfold left right
        rw [<- norm_mul, formula x hx, val2]
        congr 1
        calc
          _ = dedekindZeta K x ^ 3 *
              ((x + w - 1) * dedekindZeta K (x + w)) ^ 4 *
              ((x + 2 * w - 1) * dedekindZeta K (x + 2 * w)) := by ring
          _ = _ := by rw [<- slope]; ring
  have hleft : ContinuousAt left 1 := by unfold left; fun_prop
  have hright : ContinuousAt right 1 := by
    have ha : ContinuousAt H ((1 : Real) : Complex) := by simpa using hc 1 one_pos
    have hb : ContinuousAt g (((1 : Real) : Complex) + w) := by simpa [hs'] using hg
    have hc' := hc (((1 : Real) : Complex) + 2 * w) (by simp [hw])
    unfold right
    fun_prop
  have lim := le_of_tendsto_of_tendsto
    (hleft.continuousWithinAt (s := Set.Ioi 1))
    (hright.continuousWithinAt (s := Set.Ioi 1))
    (eventually_nhdsWithin_of_forall bound)
  have hp := norm_pos_iff.mpr hw0
  have hlt : 0 < Norm.norm w ^ 4 * (2 * Norm.norm w) := by positivity
  apply (not_le.mpr hlt)
  simpa [left, right, norm_mul, norm_pow] using lim

theorem analytic_laplace (f : Real -> Complex)
    (conv : forall s : Complex, 1 / 2 < s.re ->
      IntegrableOn (fun u : Real => f u * exp (-(s * u))) (Set.Ioi 0)) :
    AnalyticOnNhd Complex (fun s : Complex =>
      integral (volume.restrict (Set.Ioi (0 : Real))) (fun u => f u * exp (-(s * u))))
      {s : Complex | 1 / 2 < s.re} := by
  let mu := volume.restrict (Set.Ioi (0 : Real))
  let F (z : Complex) (u : Real) := f u * exp (-(z * u))
  let G (z : Complex) (u : Real) := F z u * (-(u : Complex))
  let U := {s : Complex | 1 / 2 < s.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  apply DifferentiableOn.analyticOnNhd _ ho
  intro s hs
  change 1 / 2 < s.re at hs
  let a := (s.re + 1 / 2) / 2
  let d := (s.re - a) / 2
  have ha : 1 / 2 < a := by unfold a; linarith
  have hd : 0 < d := by unfold d a; linarith
  let S := {z : Complex | a + d < z.re}
  have hn : Membership.mem (nhds s) S :=
    (isOpen_lt continuous_const continuous_re).mem_nhds
      (show a + d < s.re by unfold d a; linarith)
  have fa : Integrable (F a) mu := conv a ha
  have fs : Integrable (F s) mu := conv s hs
  have hm : Filter.Eventually (fun z => AEStronglyMeasurable (F z) mu) (nhds s) :=
    eventually_of_mem (ho.mem_nhds hs) fun z hz => (conv z hz).1
  have gm : AEStronglyMeasurable (G s) mu := fs.1.mul (by fun_prop)
  have derivG (u : Real) (z : Complex) : HasDerivAt (fun w => F w u) (G z u) z := by
    simpa only [F, G, Pi.neg_apply, mul_neg, mul_assoc] using!
      ((hasDerivAt_mul_const (x := z) (u : Complex)).neg.cexp.const_mul (f u))
  have domination (u : Real) (hu : 0 < u) (z : Complex) (hz : Membership.mem S z) :
      Norm.norm (G z u) <= Norm.norm (F a u) / d := by
    change a + d < z.re at hz
    have e : u * d <= Real.exp ((z.re - a) * u) := by
      have l : d <= z.re - a := by linarith
      linarith only [mul_le_mul_of_nonneg_right l hu.le, Real.add_one_le_exp ((z.re - a) * u)]
    have main : Real.exp (-(z.re * u)) * (u * d) <= Real.exp (-(a * u)) := by
      apply (mul_le_mul_of_nonneg_left e (Real.exp_pos (-(z.re * u))).le).trans_eq
      rw [<- Real.exp_add]
      congr 1
      ring
    apply le_of_mul_le_mul_right _ hd
    rw [show Norm.norm (F a u) / d * d = Norm.norm (F a u) by field_simp]
    simp only [G, F, norm_mul, norm_neg, norm_exp, neg_re, mul_re, ofReal_re, ofReal_im,
      mul_zero, sub_zero, norm_real, Real.norm_eq_abs, abs_of_pos hu, mul_assoc]
    exact mul_le_mul_of_nonneg_left main (norm_nonneg _)
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) hn hm fs gm
    (h_bound := (ae_restrict_mem measurableSet_Ioi).mono (fun u hu => domination u hu))
    (fa.norm.div_const d) (Filter.Eventually.of_forall fun u z _ => derivG u z)
  exact hder.2.differentiableAt.differentiableWithinAt

private theorem order_contradiction (H A B : Complex -> Complex)
    (h : AnalyticOnNhd Complex H {z : Complex | 1 / 2 < z.re})
    (ha : AnalyticOnNhd Complex A {z : Complex | 1 / 2 < z.re})
    (hb : AnalyticOnNhd Complex B {z : Complex | 1 / 2 < z.re})
    (hid : forall z : Complex, 1 < z.re -> A z * deriv H z = B z * H z)
    (h1 : Not (H 1 = 0))
    (z : Complex) (hz : 1 / 2 < z.re) (hne : Not (A z = 0)) :
    Not (H z = 0) := by
  intro hzero
  let U := {w : Complex | 1 / 2 < w.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have hc : IsPreconnected U := (convex_halfSpace_gt reCLM.isLinear (1 / 2)).isPreconnected
  have hleft : AnalyticOnNhd Complex (A * deriv H) U :=
    fun w hw => (ha w hw).mul (h w hw).deriv
  have hright : AnalyticOnNhd Complex (B * H) U :=
    fun w hw => (hb w hw).mul (h w hw)
  have hlocal : Filter.EventuallyEq (nhds (2 : Complex)) (A * deriv H) (B * H) :=
    eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds
      (show 1 < (2 : Complex).re by norm_num)) fun w hw => hid w hw
  have heq := hleft.eqOn_of_preconnected_of_eventuallyEq hright hc
    (show Membership.mem U (2 : Complex) by norm_num [U]) hlocal
  have hnear : Filter.EventuallyEq (nhds z) (A * deriv H) (B * H) :=
    eventually_of_mem (ho.mem_nhds hz) fun _ hw => heq hw
  have ord := analyticOrderAt_congr hnear
  rw [analyticOrderAt_mul (ha z hz) (h z hz).deriv,
      analyticOrderAt_mul (hb z hz) (h z hz),
      (ha z hz).analyticOrderAt_eq_zero.mpr hne, zero_add] at ord
  have step : analyticOrderAt (deriv H) z + 1 = analyticOrderAt H z := by
    simpa only [hzero, sub_zero] using (h z hz).analyticOrderAt_deriv_add_one
  have h1u : Membership.mem U (1 : Complex) := by norm_num [U]
  have fin : Not (analyticOrderAt H z = Top.top) :=
    h.analyticOrderAt_ne_top_of_isPreconnected hc h1u hz
      (by rw [(h 1 h1u).analyticOrderAt_eq_zero.mpr h1]; exact ENat.zero_ne_top)
  have fd : Not (analyticOrderAt (deriv H) z = Top.top) := by
    intro e
    apply fin
    rw [<- step, e]
    exact top_unique le_self_add
  have lt : analyticOrderAt (deriv H) z < analyticOrderAt H z :=
    (ENat.add_one_le_iff fd).mp step.le
  rw [ord] at lt
  exact (not_lt_of_ge le_add_self) lt

theorem strip (K : Type) [Field K] [NumberField K]
    (H : Complex -> Complex) (hd : DifferentiableOn Complex H {z | 0 < z.re})
    (formula : forall z : Complex, 1 < z.re -> H z = (z - 1) * dedekindZeta K z)
    (q : Real) (hq : 1 < q) (f : Real -> Complex) (J : Complex -> Complex)
    (conv : forall s : Complex, 1 / 2 < s.re ->
      IntegrableOn (fun u : Real => f u * exp (-(s * u))) (Set.Ioi 0))
    (hj : AnalyticOnNhd Complex J {s : Complex | 0 < s.re})
    (hL : let T (s : Complex) :=
            8 * ((q : Complex) ^ s - 1) * (((9 / 8 : Real) : Complex) ^ (1 + s) - 1)
          let D (s : Complex) := s * (1 + s)
          forall s : Complex, 1 < s.re ->
            D s * D (1 - s) * (J s - integral (volume.restrict (Set.Ioi (0 : Real)))
              (fun u => f u * exp (-(s * u)))) =
            T s * T (1 - s) * logDeriv (fun z => (z - 1) * dedekindZeta K z) s)
    (z : Complex) (hz : 1 / 2 < z.re) : Not (H z = 0) := by
  have no := nonzero_closed K H hd formula
  by_cases hright : 1 <= z.re
  . exact no z hright
  let T (s : Complex) :=
    8 * ((q : Complex) ^ s - 1) * (((9 / 8 : Real) : Complex) ^ (1 + s) - 1)
  let D (s : Complex) := s * (1 + s)
  let L (s : Complex) := integral (volume.restrict (Set.Ioi (0 : Real)))
    (fun u => f u * exp (-(s * u)))
  let A (s : Complex) := T s * T (1 - s)
  let B (s : Complex) := D s * D (1 - s) * (J s - L s)
  have hp : 0 < q := one_pos.trans hq
  have all : Differentiable Complex A := by
    have hq0 : Not ((q : Complex) = 0) := ofReal_ne_zero.mpr hp.ne'
    have hc0 : Not (((9 / 8 : Real) : Complex) = 0) := by norm_num
    simp only [A, T, cpow_def_of_ne_zero hq0, cpow_def_of_ne_zero hc0]
    fun_prop
  have openU : IsOpen {s : Complex | 1 / 2 < s.re} := isOpen_lt continuous_const continuous_re
  have b : AnalyticOnNhd Complex B {s : Complex | 1 / 2 < s.re} := by
    have d : Differentiable Complex (fun s => D s * D (1 - s)) := by unfold D; fun_prop
    intro s hs
    exact (d.analyticAt s).mul ((hj s (lt_trans (by norm_num : (0 : Real) < 1 / 2) hs)).sub
      (analytic_laplace f conv s hs))
  have h : AnalyticOnNhd Complex H {s : Complex | 1 / 2 < s.re} :=
    (hd.mono (fun _ h => lt_trans (by norm_num : (0 : Real) < 1 / 2) h)).analyticOnNhd openU
  have eq (s : Complex) (hs : 1 < s.re) : A s * deriv H s = B s * H s := by
    have feq : Filter.EventuallyEq (nhds s) H (fun z => (z - 1) * dedekindZeta K z) :=
      eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds hs)
        fun w hw => formula w hw
    have ne := no s hs.le
    have eqB : B s = A s * (deriv H s / H s) := by
      rw [feq.deriv_eq, formula s hs]
      exact hL s hs
    rw [eqB]
    field_simp
  have factor (r : Real) (hr : 1 < r) (s : Complex) (hs : 0 < s.re) :
      Not ((r : Complex) ^ s - 1 = 0) := by
    intro e
    have v := Real.one_lt_rpow hr hs
    rw [<- norm_cpow_eq_rpow_re_of_pos (one_pos.trans hr), sub_eq_zero.mp e, norm_one] at v
    exact lt_irrefl _ v
  have nt (s : Complex) (hs : 0 < s.re) : Not (T s = 0) :=
    mul_ne_zero (mul_ne_zero (by norm_num) (factor q hq s hs))
      (factor _ (by norm_num) (1 + s) (add_pos one_pos hs))
  exact order_contradiction H A B h (fun s _ => all.analyticAt s) b eq (no 1 le_rfl)
    z hz (mul_ne_zero (nt _ (lt_trans (by norm_num : (0 : Real) < 1 / 2) hz))
      (nt _ (by rw [sub_re, one_re]; exact sub_pos.mpr (lt_of_not_ge hright))))

/-!
A zero-free disk for the pole-cleared Riemann zeta function. The
fractional-part integral has norm at most 1 / Re(s). The open disk
with center 3/2 and radius 1 is contained in |s - 1| < Re(s).
-/

namespace RationalDisk
open Complex Filter MeasureTheory

private theorem layer_sum (s : Complex) (hs : 1 < s.re) :
    integral (volume.restrict (Set.Ioi (0 : Real))) (fun u =>
      (Nat.floor (Real.exp u) : Complex) * exp (-(s * u))) = riemannZeta s / s := by
  let mu := volume.restrict (Set.Ici (0 : Real))
  let cut (n : Nat) := Real.log ((n + 1 : Nat) : Real)
  let E (z : Complex) (u : Real) := exp (-(z * u))
  let W (z : Complex) (n : Nat) :=
    (Set.Ici (cut n)).indicator (E z)
  have hi (z : Complex) (hz : 1 < z.re) (n : Nat) : Integrable (W z n) mu := by
    have neg : (-z).re < 0 := by rw [neg_re]; linarith
    have h : IntegrableOn (E z) (Set.Ici 0) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      simpa only [E, neg_mul] using integrableOn_exp_mul_complex_Ioi neg 0
    exact h.indicator measurableSet_Ici
  have term (z : Complex) (hz : 1 < z.re) (n : Nat) :
      integral mu (W z n) = 1 / (((n + 1 : Nat) : Complex) ^ z) / z := by
    have pos : 0 < ((n + 1 : Nat) : Real) := by positivity
    have nonneg : 0 <= cut n := Real.log_nonneg (by norm_cast; omega)
    have sub : Set.Ici (cut n) <= Set.Ici (0 : Real) := Set.Ici_subset_Ici.mpr nonneg
    have neg : (-z).re < 0 := by rw [neg_re]; linarith
    have h0 : Not (((n + 1 : Nat) : Complex) = 0) := by exact_mod_cast (Nat.succ_ne_zero n)
    unfold mu W
    rw [setIntegral_indicator measurableSet_Ici, Set.inter_eq_right.mpr sub,
      integral_Ici_eq_integral_Ioi]
    have h := integral_exp_mul_complex_Ioi neg (cut n)
    simp only [neg_mul] at h
    rw [show integral (volume.restrict (Set.Ioi (cut n))) (E z) =
        -exp (-(z * cut n)) / -z from h, neg_div_neg_eq]
    unfold cut
    rw [ofReal_log pos.le, ofReal_natCast, exp_neg, mul_comm z,
      cpow_def_of_ne_zero h0, one_div]
  have sum (z : Complex) (hz : 1 < z.re) :
      HasSum (fun n => integral mu (W z n)) (riemannZeta z / z) := by
    have hne : Not (z = 0) := fun e => by rw [e, zero_re] at hz; linarith
    have h : HasSum (fun n : Nat => 1 / (((n + 1 : Nat) : Complex) ^ z)) (riemannZeta z) := by
      apply (hasSum_nat_add_iff (f := fun n => 1 / ((n : Nat) : Complex) ^ z) 1).mpr
      simpa [zeta_eq_tsum_one_div_nat_cpow hz, Complex.zero_cpow hne] using
        (Complex.summable_one_div_nat_cpow.mpr hz).hasSum
    simp_rw [term z hz]
    exact h.div_const z
  have normW (n : Nat) (u : Real) : Norm.norm (W s n u) = (W s.re n u).re := by
    by_cases h : Membership.mem (Set.Ici (cut n)) u
    . rw [show W s n u = E s u from Set.indicator_of_mem h _,
          show W s.re n u = E s.re u from Set.indicator_of_mem h _]
      simp [E, norm_exp, exp_re]
    . simp [W, Set.indicator_of_notMem h]
  have hn : Summable (fun n => integral mu (fun u => Norm.norm (W s n u))) := by
    refine (hasSum_re (sum s.re hs)).summable.congr (fun n => ?_)
    simp_rw [normW]
    exact (integral_re (hi s.re hs n)).symm
  have count (u : Real) : tsum (fun n => W s n u) =
      (Nat.floor (Real.exp u) : Complex) * exp (-(s * u)) := by
    let J := Finset.range (Nat.floor (Real.exp u))
    have iff (n : Nat) : Membership.mem (Set.Ici (cut n)) u <-> Membership.mem J n := by
      unfold cut J
      rw [Set.mem_Ici, Finset.mem_range, Nat.lt_iff_add_one_le,
        Nat.le_floor_iff (Real.exp_pos u).le, Real.log_le_iff_le_exp (by positivity)]
    rw [tsum_eq_sum (s := J) (fun n h => Set.indicator_of_notMem (mt (iff n).mp h) _)]
    calc
      _ = J.sum (fun _ => E s u) :=
        Finset.sum_congr rfl (fun n h => Set.indicator_of_mem ((iff n).mpr h) _)
      _ = _ := by simp [J, E]
  have h := (hasSum_integral_of_summable_integral_norm (hi s hs) hn).unique (sum s hs)
  unfold mu at h
  simp_rw [count] at h
  rwa [integral_Ici_eq_integral_Ioi] at h

private theorem disk_geometry (s : Complex)
    (hs : Membership.mem (Metric.ball (3 / 2 : Complex) 1) s) :
    1 / 2 < s.re /\ Norm.norm (s - 1) < s.re := by
  rw [Metric.mem_ball, dist_eq_norm] at hs
  have hsq : Norm.norm (s - 3 / 2) ^ 2 < 1 := by
    nlinarith [norm_nonneg (s - 3 / 2)]
  have hp : 1 / 2 < s.re := by
    have l := (re_le_norm (3 / 2 - s)).trans_lt
      (show Norm.norm (3 / 2 - s) < 1 from (norm_sub_rev _ _).trans_lt hs)
    norm_num at l
    linarith
  have h : Norm.norm (s - 1) ^ 2 < s.re ^ 2 := by
    rw [<- Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
    rw [<- Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num at hsq
    norm_num
    nlinarith [sq_nonneg (s.re - 1 / 2)]
  exact And.intro hp (by nlinarith [norm_nonneg (s - 1)])

private theorem exp_integral (z : Complex) (hz : 0 < z.re) :
    IntegrableOn (fun u : Real => exp (-(z * u))) (Set.Ioi 0) /\
    integral (volume.restrict (Set.Ioi (0 : Real))) (fun u => exp (-(z * u))) = 1 / z := by
  have hneg : (-z).re < 0 := by rw [neg_re]; exact neg_lt_zero.mpr hz
  exact And.intro (by simpa only [neg_mul] using integrableOn_exp_mul_complex_Ioi hneg 0)
    (by simpa [neg_mul] using integral_exp_mul_complex_Ioi hneg 0)

end RationalDisk

open Complex Filter MeasureTheory RationalDisk

theorem rational_disk :
    Exists fun Z : Complex -> Complex =>
    DifferentiableOn Complex Z (Metric.ball (3 / 2 : Complex) 1) /\
    (forall z : Complex, Membership.mem (Metric.ball (3 / 2 : Complex) 1) z ->
      Not (Z z = 0)) /\
    forall s : Complex, 1 < s.re -> Z s = (s - 1) * riemannZeta s := by
  let mu := volume.restrict (Set.Ioi (0 : Real))
  let f (u : Real) : Complex := ((Real.exp u - Nat.floor (Real.exp u) : Real) : Complex)
  let L (s : Complex) := integral mu (fun u => f u * exp (-(s * u)))
  have bound (u : Real) : Norm.norm (f u) <= 1 := by
    have lo := Nat.floor_le (Real.exp_pos u).le
    unfold f
    rw [Complex.norm_of_nonneg (sub_nonneg.mpr lo)]
    linarith [Nat.lt_floor_add_one (Real.exp u)]
  have est (s : Complex) (hs : 1 / 2 < s.re) :
      IntegrableOn (fun u : Real => f u * exp (-(s * u))) (Set.Ioi 0) /\
      Norm.norm (L s) <= 1 / s.re := by
    have hpos : 0 < (s.re : Complex).re := by simpa using (by linarith : 0 < s.re)
    let w (u : Real) := exp (-((s.re : Complex) * u))
    have hw : Integrable w mu := (exp_integral _ hpos).1
    have hn (u : Real) : Norm.norm (f u * exp (-(s * u))) <= (w u).re := by
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (bound u)).trans_eq
      simp [w, norm_exp, exp_re]
    have he : integral mu (fun u => (w u).re) = 1 / s.re := by
      have value : integral mu w = 1 / (s.re : Complex) := (exp_integral _ hpos).2
      refine (integral_re hw).trans ?_
      rw [value]
      simp
    have meas : AEStronglyMeasurable (fun u : Real => f u * exp (-(s * u))) mu := by
      have mono : Monotone (fun u : Real => (Nat.floor (Real.exp u) : Real)) :=
        fun _ _ h => Nat.cast_le.mpr (Nat.floor_mono (Real.exp_le_exp.mpr h))
      have mf : Measurable f := Complex.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.sub mono.measurable)
      exact (mf.mul (show Continuous (fun u : Real => exp (-(s * u))) by
        fun_prop).measurable).aestronglyMeasurable
    exact And.intro (hw.re.mono' meas (Filter.Eventually.of_forall hn))
      ((norm_integral_le_of_norm_le hw.re (Filter.Eventually.of_forall hn)).trans_eq he)
  have analytic : AnalyticOnNhd Complex L {s : Complex | 1 / 2 < s.re} :=
    OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2.analytic_laplace f
      (fun s hs => (est s hs).1)
  refine Exists.intro (fun z => z * (1 - (z - 1) * L z)) (And.intro ?_ (And.intro ?_ ?_))
  . intro s hs
    have d := (analytic s (disk_geometry s hs).1).differentiableAt
    exact (show DifferentiableAt Complex (fun z => z * (1 - (z - 1) * L z)) s by
      fun_prop).differentiableWithinAt
  . intro s hs
    have geo := disk_geometry s hs
    have pos : 0 < s.re := (norm_nonneg _).trans_lt geo.2
    have ne : Not (s = 0) := fun e => by rw [e, zero_re] at pos; exact lt_irrefl _ pos
    have small : Norm.norm ((s - 1) * L s) < 1 := by
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_left (est s geo.1).2 (norm_nonneg _)).trans_lt
      rw [mul_one_div]
      exact (div_lt_one pos).mpr geo.2
    apply mul_ne_zero ne
    intro e
    rw [<- sub_eq_zero.mp e, norm_one] at small
    exact lt_irrefl _ small
  . intro s hs
    have hp : 1 / 2 < s.re := by linarith
    have hm : 0 < (s - 1).re := by simpa
    have split (u : Real) : (Nat.floor (Real.exp u) : Complex) * exp (-(s * u)) =
        exp (-((s - 1) * u)) - f u * exp (-(s * u)) := by
      have e : exp (-((s - 1) * u)) = (Real.exp u : Complex) * exp (-(s * u)) := by
        rw [ofReal_exp, <- exp_add]
        congr 1
        ring
      rw [e]
      unfold f
      push_cast
      ring
    have h := layer_sum s hs
    simp_rw [split] at h
    rw [integral_sub (exp_integral _ hm).1 (est s hp).1, (exp_integral _ hm).2] at h
    change 1 / (s - 1) - L s = riemannZeta s / s at h
    have sn : Not (s = 0) := by intro e; rw [e, zero_re] at hs; linarith
    have sm : Not (s - 1 = 0) := by intro e; rw [e, zero_re] at hm; linarith
    field_simp at h
    linear_combination h

/-! Landau's argument for the majorant of the prime-error transform.
Adapted from ForMathlib/Analysis/Mellin/{Basic,Laplace}.lean and the signed estimate
in ForMathlib/LFunction/{Artin/OneSidedBound,PrimeError}.lean in
constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451. -/

open Filter

private theorem integral_derivative (f : Real -> Complex)
    (conv : forall s : Complex, 1 < s.re ->
      IntegrableOn (fun u : Real => f u * exp (-(s * u))) (Set.Ioi 0))
    (s : Complex) (hs : 1 < s.re) :
    IntegrableOn (fun u : Real => -(u : Complex) * f u * exp (-(s * u))) (Set.Ioi 0) /\
    HasDerivAt (fun z : Complex => integral (volume.restrict (Set.Ioi (0 : Real)))
        (fun u => f u * exp (-(z * u))))
      (integral (volume.restrict (Set.Ioi (0 : Real)))
        (fun u => -(u : Complex) * f u * exp (-(s * u)))) s := by
  let mu := volume.restrict (Set.Ioi (0 : Real))
  let F (z : Complex) (u : Real) := f u * exp (-(z * u))
  let G (z : Complex) (u : Real) := F z u * (-(u : Complex))
  let U := {s : Complex | 1 < s.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  let a := (s.re + 1) / 2
  let d := (s.re - a) / 2
  have ha : 1 < a := by unfold a; linarith
  have hd : 0 < d := by unfold d a; linarith
  let S := {z : Complex | a + d < z.re}
  have hn : Membership.mem (nhds s) S :=
    (isOpen_lt continuous_const continuous_re).mem_nhds
      (show a + d < s.re by unfold d a; linarith)
  have fa : Integrable (F a) mu := conv a ha
  have fs : Integrable (F s) mu := conv s hs
  have hm : Filter.Eventually (fun z => AEStronglyMeasurable (F z) mu) (nhds s) :=
    eventually_of_mem (ho.mem_nhds hs) fun z hz => (conv z hz).1
  have gm : AEStronglyMeasurable (G s) mu := fs.1.mul (by fun_prop)
  have derivG (u : Real) (z : Complex) : HasDerivAt (fun w => F w u) (G z u) z := by
    simpa only [F, G, Pi.neg_apply, mul_neg, mul_assoc] using!
      ((hasDerivAt_mul_const (x := z) (u : Complex)).neg.cexp.const_mul (f u))
  have domination (u : Real) (hu : 0 < u) (z : Complex) (hz : Membership.mem S z) :
      Norm.norm (G z u) <= Norm.norm (F a u) / d := by
    change a + d < z.re at hz
    have e : u * d <= Real.exp ((z.re - a) * u) := by
      have l : d <= z.re - a := by linarith
      linarith only [mul_le_mul_of_nonneg_right l hu.le, Real.add_one_le_exp ((z.re - a) * u)]
    have main : Real.exp (-(z.re * u)) * (u * d) <= Real.exp (-(a * u)) := by
      apply (mul_le_mul_of_nonneg_left e (Real.exp_pos (-(z.re * u))).le).trans_eq
      rw [<- Real.exp_add]
      congr 1
      ring
    apply le_of_mul_le_mul_right _ hd
    rw [show Norm.norm (F a u) / d * d = Norm.norm (F a u) by field_simp]
    simp only [G, F, norm_mul, norm_neg, norm_exp, neg_re, mul_re, ofReal_re, ofReal_im,
      mul_zero, sub_zero, norm_real, Real.norm_eq_abs, abs_of_pos hu, mul_assoc]
    exact mul_le_mul_of_nonneg_left main (norm_nonneg _)
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) hn hm fs gm
    (h_bound := (ae_restrict_mem measurableSet_Ioi).mono (fun u hu => domination u hu))
    (fa.norm.div_const d) (Filter.Eventually.of_forall fun u z _ => derivG u z)
  have geq : G s = fun u : Real => -(u : Complex) * f u * exp (-(s * u)) := by
    funext u
    unfold G F
    ring
  rw [geq] at hder
  exact hder

private theorem moments (f : Real -> Complex) (F : Complex -> Complex)
    (eq : forall s : Complex, 1 < s.re ->
      IntegrableOn (fun u : Real => f u * exp (-(s * u))) (Set.Ioi 0) /\
      integral (volume.restrict (Set.Ioi (0 : Real)))
        (fun u => f u * exp (-(s * u))) = F s)
    (s : Complex) (hs : 1 < s.re) (n : Nat) :
    IntegrableOn (fun u : Real => (-(u : Complex)) ^ n * f u * exp (-(s * u)))
      (Set.Ioi 0) /\
    integral (volume.restrict (Set.Ioi (0 : Real))) (fun u =>
      (-(u : Complex)) ^ n * f u * exp (-(s * u))) = iteratedDeriv n F s := by
  induction n generalizing s with
  | zero => simpa using eq s hs
  | succ n ih =>
    let g (u : Real) := (-(u : Complex)) ^ n * f u
    have hd := integral_derivative g (fun z h => (ih z h).1) s hs
    have near : Filter.EventuallyEq (nhds s) (iteratedDeriv n F)
        (fun z => integral (volume.restrict (Set.Ioi (0 : Real)))
          (fun u => g u * exp (-(z * u)))) :=
      eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds hs)
        fun z h => (ih z h).2.symm
    rw [iteratedDeriv_succ, near.deriv_eq, hd.2.deriv]
    exact And.intro (by simpa only [g, pow_succ', mul_assoc] using hd.1)
      (by simp only [g, pow_succ', mul_assoc])

private theorem exp_series (x : Complex) :
    HasSum (fun n : Nat => x ^ n / (Nat.factorial n : Complex)) (exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp x
  have e : Complex.exp x = NormedSpace.exp x := by
    rw [Complex.exp]
    exact tendsto_nhds_unique x.exp'.tendsto_limit h.tendsto_sum_nat
  rw [e]
  exact h

private theorem integrable_sum (mu : Measure Real) (M : Nat -> Real -> Complex)
    (hi : forall i, Integrable (M i) mu)
    (hs : Summable fun i => integral mu (fun u => Norm.norm (M i u))) :
    Integrable (fun u => tsum (fun i => M i u)) mu := by
  refine And.intro (AEStronglyMeasurable.tsum fun i => (hi i).1) ?_
  apply lt_of_le_of_lt (lintegral_mono fun u => enorm_tsum_le_tsum_enorm)
  rw [lintegral_tsum fun i => (hi i).1.enorm]
  simp_rw [<- ofReal_integral_norm_eq_lintegral_enorm (hi _)]
  exact hs.tsum_ofReal_lt_top

theorem positive_laplace (b : Real -> Real) (F : Complex -> Complex)
    (nonneg : forall u : Real, 0 < u -> 0 <= b u)
    (eq : forall s : Complex, 1 < s.re ->
      IntegrableOn (fun u : Real => (b u : Complex) * exp (-(s * u))) (Set.Ioi 0) /\
      integral (volume.restrict (Set.Ioi (0 : Real)))
        (fun u => (b u : Complex) * exp (-(s * u))) = F s)
    (reg : DifferentiableOn Complex F (Metric.ball (3 / 2 : Complex) 1))
    (x : Real) (hx : 1 / 2 < x) :
    IntegrableOn (fun u : Real => (b u : Complex) * exp (-((x : Complex) * u)))
      (Set.Ioi 0) := by
  let a : Real := 3 / 2
  by_cases gt : 1 < x
  . exact (eq x gt).1
  have hxa : x <= a := by unfold a; linarith
  let mu := volume.restrict (Set.Ioi (0 : Real))
  let M (n : Nat) (u : Real) : Complex :=
    (b u : Complex) * exp (-((a : Complex) * u)) *
      ((((x : Complex) - a) * -(u : Complex)) ^ n / (Nat.factorial n : Complex))
  have expand (u : Real) : (b u : Complex) * exp (-((x : Complex) * u)) =
      tsum (fun n => M n u) := by
    unfold M
    rw [tsum_mul_left, (exp_series _).tsum_eq, mul_assoc, <- exp_add]
    congr 2
    ring
  have pos (n : Nat) : Set.EqOn (fun u => Norm.norm (M n u))
      (fun u => (M n u).re) (Set.Ioi 0) := by
    intro u hu
    have hn := nonneg u hu
    have hp : 0 <= (x - a) * -u :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxa)
        (neg_nonpos.mpr (le_of_lt hu))
    let y := b u * Real.exp (-(a * u)) *
      (((x - a) * -u) ^ n / (Nat.factorial n : Real))
    have hy : 0 <= y := by unfold y; positivity
    have he : M n u = (y : Complex) := by simp [M, y, ofReal_exp]
    change Norm.norm (M n u) = (M n u).re
    rw [he, Complex.norm_of_nonneg hy, ofReal_re]
  have scale (n : Nat) : M n = fun u : Real =>
      Inv.inv (Nat.factorial n : Complex) * (((x : Complex) - a) ^ n *
        ((-(u : Complex)) ^ n * (b u : Complex) * exp (-((a : Complex) * u)))) := by
    funext u
    unfold M
    rw [mul_pow, div_eq_mul_inv]
    ring
  have ha : 1 < (a : Complex).re := by norm_num [a]
  have hM := moments (fun u => (b u : Complex)) F eq a ha
  have hi (n) : Integrable (M n) mu := by
    rw [scale]
    exact ((hM n).1.const_mul _).const_mul _
  have inside : Membership.mem (Metric.ball (a : Complex) 1) (x : Complex) := by
    rw [Metric.mem_ball, isometry_ofReal.dist_eq, Real.dist_eq]
    unfold a
    exact abs_lt.mpr (And.intro (by linarith) (by linarith))
  have reg' : DifferentiableOn Complex F (Metric.ball (a : Complex) 1) := by
    simpa [a] using reg
  have taylor : HasSum (fun n => integral mu (M n)) (F x) := by
    simpa only [scale, integral_const_mul, (hM _).2, smul_eq_mul, mu] using!
      hasSum_taylorSeries_on_ball reg' inside
  have mass : Summable (fun n => integral mu (fun u => Norm.norm (M n u))) := by
    refine (hasSum_re taylor).summable.congr (fun n => ?_)
    exact ((setIntegral_congr_fun measurableSet_Ioi (pos n)).trans (integral_re (hi n))).symm
  have result := integrable_sum mu M hi mass
  simp_rw [expand]
  exact result

theorem dominated_laplace (f : Real -> Complex) (b : Real -> Real) (F : Complex -> Complex)
    (meas : Measurable f) (le : forall u : Real, 0 < u -> Norm.norm (f u) <= b u)
    (eq : forall s : Complex, 1 < s.re ->
      IntegrableOn (fun u : Real => (b u : Complex) * exp (-(s * u))) (Set.Ioi 0) /\
      integral (volume.restrict (Set.Ioi (0 : Real)))
        (fun u => (b u : Complex) * exp (-(s * u))) = F s)
    (reg : DifferentiableOn Complex F (Metric.ball (3 / 2 : Complex) 1))
    (s : Complex) (hs : 1 / 2 < s.re) :
    IntegrableOn (fun u : Real => f u * exp (-(s * u))) (Set.Ioi 0) := by
  have pos (u : Real) (hu : 0 < u) : 0 <= b u := (norm_nonneg _).trans (le u hu)
  have h := positive_laplace b F pos eq reg s.re hs
  apply h.norm.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  simp only [norm_mul, norm_exp, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero,
    sub_zero, Complex.norm_of_nonneg (pos u hu)]
  exact mul_le_mul_of_nonneg_right (le u hu) (Real.exp_pos _).le

theorem average_bound (m : Nat) (hm : 0 < m)
    (w : Fin m -> Complex) (e : Fin m -> Real)
    (B x : Real) (hb : 0 <= B) (hw : forall i, Norm.norm (w i) <= B)
    (hx : 0 <= x) (he : forall i, e i <= x) :
    Norm.norm (Finset.univ.sum (fun i => w i * (e i : Complex)) / (m : Complex)) <=
      B * (2 * x - Finset.univ.sum e / (m : Real)) := by
  have each (i) : Norm.norm (w i * (e i : Complex)) <= B * (2 * x - e i) := by
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hw i) (abs_le.mpr
      (And.intro (by linarith) (by linarith [he i]))) (abs_nonneg _) hb
  have mp : 0 < (m : Real) := by exact_mod_cast hm
  rw [norm_div, Complex.norm_natCast]
  calc
    _ <= Finset.univ.sum (fun i => B * (2 * x - e i)) / (m : Real) :=
      div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
        (Finset.sum_le_sum (fun i _ => each i))) mp.le
    _ = _ := by
      rw [<- Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

theorem make_majorant (dataQ : H3) (scalar : H4) :
    forall (K : Type) [Field K] [NumberField K],
    Exists fun q : Real => 1 < q /\
    Exists fun f : Real -> Complex => Exists fun J : Complex -> Complex =>
    Exists fun b : Real -> Real => Exists fun M : Complex -> Complex =>
      Measurable f /\
      (forall u : Real, 0 < u -> Norm.norm (f u) <= b u) /\
      DifferentiableOn Complex M (Metric.ball (3 / 2 : Complex) 1) /\
      (forall s : Complex, 1 < s.re ->
        IntegrableOn (fun u : Real => (b u : Complex) * exp (-(s * u))) (Set.Ioi 0) /\
        integral (volume.restrict (Set.Ioi (0 : Real)))
          (fun u => (b u : Complex) * exp (-(s * u))) = M s / ((s - 1) * riemannZeta s)) /\
      AnalyticOnNhd Complex J {s : Complex | 0 < s.re} /\
      let T (s : Complex) :=
        8 * ((q : Complex) ^ s - 1) * (((9 / 8 : Real) : Complex) ^ (1 + s) - 1)
      let D (s : Complex) := s * (1 + s)
      forall s : Complex, 1 < s.re ->
        D s * D (1 - s) * (J s - integral (volume.restrict (Set.Ioi (0 : Real)))
          (fun u => f u * exp (-(s * u)))) =
        T s * T (1 - s) * logDeriv (fun z => (z - 1) * dedekindZeta K z) s := by
  intro K _ _
  have hq := dataQ K
  let q := hq.choose
  have cut := hq.choose_spec.2
  let Q := cut.choose
  have size := cut.choose_spec.2
  let m := size.choose
  have weights := size.choose_spec.2
  let w : Fin m -> Complex := weights.choose
  have errors := weights.choose_spec
  let e : Fin m -> Real -> Real := errors.choose
  have upper := errors.choose_spec
  let C := upper.choose
  have specs := upper.choose_spec.2
  let t (x : Real) := 8 * volume.real
    {l : Real | 1 < l /\ l <= 9 / 8 /\ l < x /\ x <= q * l}
  let W (y : Real) := integral (volume.restrict (Set.Ioi (0 : Real)))
    (fun x => t (y * x) * t x)
  let g (u : Real) := (tsum fun n : Nat =>
    (compl (Nat.smoothNumbers (Q + 1))).indicator ArithmeticFunction.vonMangoldt n *
    W (n / Real.exp u)) - 17 / 16 * (q - 1) * Real.log q * (Real.exp u + 1)
  let f (u : Real) := (Finset.univ.sum (fun i => w i * (e i u : Complex))) /
    (m : Complex) * (Real.exp (u / 2) : Complex)
  let h (u : Real) := 2 * C * u * Real.exp (u / 2) - g u
  have coef := Finite.exists_le (fun i => Norm.norm (w i))
  let B := max 0 coef.choose
  have hb : 0 <= B := le_max_left _ _
  have hw (i) : Norm.norm (w i) <= B := (coef.choose_spec i).trans (le_max_right _ _)
  have dom (u : Real) (hu : 0 < u) : Norm.norm (f u) <= B * h u := by
    have cc : 0 <= C := upper.choose_spec.1
    have ep := Real.exp_pos (u / 2)
    have mean : Finset.univ.sum (fun i => e i u) / (m : Real) *
        Real.exp (u / 2) = g u := specs.2.1 u hu
    have le := average_bound m size.choose_spec.1 w (fun i => e i u) B (C * u) hb hw
      (mul_nonneg cc hu.le) (fun i => specs.1 i u hu)
    unfold f h
    rw [norm_mul, Complex.norm_of_nonneg ep.le, <- mean]
    apply (mul_le_mul_of_nonneg_right le ep.le).trans_eq
    ring
  have major := scalar q hq.choose_spec.1 Q cut.choose_spec.1 C upper.choose_spec.1
  let M := major.choose
  have der : DifferentiableOn Complex M (Metric.ball (3 / 2 : Complex) 1) := major.choose_spec.1
  have hj := specs.2.2.2
  refine Exists.intro q (And.intro hq.choose_spec.1 ?_)
  refine Exists.intro f (Exists.intro hj.choose ?_)
  refine Exists.intro (fun u => B * h u) (Exists.intro (fun s => (B : Complex) * M s) ?_)
  refine And.intro specs.2.2.1 (And.intro dom (And.intro (der.const_mul _) ?_))
  refine And.intro ?_ hj.choose_spec
  intro s hs
  have hM := major.choose_spec.2 s hs
  let ker (u : Real) := (h u : Complex) * exp (-(s * u))
  let mu := volume.restrict (Set.Ioi (0 : Real))
  have hi : Integrable ker mu := hM.1
  have he : integral mu ker = M s / ((s - 1) * riemannZeta s) := hM.2
  have scaled : (fun u : Real => ((B * h u : Real) : Complex) * exp (-(s * u))) =
      fun u => (B : Complex) * ker u := by
    funext u
    rw [ofReal_mul, mul_assoc]
  rw [scaled]
  exact And.intro (hi.const_mul _)
    ((integral_const_mul _ ker).trans (by rw [he, mul_div_assoc]))

theorem prime_transform (dataQ : H3) (scalar : H4) :
    forall (K : Type) [Field K] [NumberField K],
    Exists fun q : Real => 1 < q /\
    Exists fun f : Real -> Complex => Exists fun J : Complex -> Complex =>
      (forall s : Complex, 1 / 2 < s.re ->
        IntegrableOn (fun u : Real => f u * exp (-(s * u))) (Set.Ioi 0)) /\
      AnalyticOnNhd Complex J {s : Complex | 0 < s.re} /\
      let T (s : Complex) :=
        8 * ((q : Complex) ^ s - 1) * (((9 / 8 : Real) : Complex) ^ (1 + s) - 1)
      let D (s : Complex) := s * (1 + s)
      forall s : Complex, 1 < s.re ->
        D s * D (1 - s) * (J s - integral (volume.restrict (Set.Ioi (0 : Real)))
          (fun u => f u * exp (-(s * u)))) =
        T s * T (1 - s) * logDeriv (fun z => (z - 1) * dedekindZeta K z) s := by
  intro K _ _
  have anchor := rational_disk
  have prime := make_majorant dataQ scalar
  let Z := anchor.choose
  have specZ := anchor.choose_spec
  have q := prime K
  have f := q.choose_spec.2
  have J := f.choose_spec
  have b := J.choose_spec
  have M := b.choose_spec
  have spec := M.choose_spec
  let F := fun z => M.choose z / Z z
  have reg : DifferentiableOn Complex F (Metric.ball (3 / 2 : Complex) 1) :=
    spec.2.2.1.div specZ.1 specZ.2.1
  have eq (s : Complex) (hs : 1 < s.re) :
      IntegrableOn (fun u : Real => (b.choose u : Complex) * exp (-(s * u))) (Set.Ioi 0) /\
      integral (volume.restrict (Set.Ioi (0 : Real)))
        (fun u => (b.choose u : Complex) * exp (-(s * u))) = F s := by
    unfold F Z
    rw [specZ.2.2 s hs]
    exact spec.2.2.2.1 s hs
  exact Exists.intro q.choose (And.intro q.choose_spec.1
    (Exists.intro f.choose (Exists.intro J.choose
      (And.intro (dominated_laplace f.choose b.choose F spec.1 spec.2.1 eq reg)
        spec.2.2.2.2))))

theorem dedekind_case (completed : H1) (laplace :
    forall (K : Type) [Field K] [NumberField K],
    Exists fun q : Real => 1 < q /\
    Exists fun f : Real -> Complex => Exists fun J : Complex -> Complex =>
      (forall s : Complex, 1 / 2 < s.re ->
        IntegrableOn (fun u : Real => f u * exp (-(s * u))) (Set.Ioi 0)) /\
      AnalyticOnNhd Complex J {s : Complex | 0 < s.re} /\
      let T (s : Complex) :=
        8 * ((q : Complex) ^ s - 1) * (((9 / 8 : Real) : Complex) ^ (1 + s) - 1)
      let D (s : Complex) := s * (1 + s)
      forall s : Complex, 1 < s.re ->
        D s * D (1 - s) * (J s - integral (volume.restrict (Set.Ioi (0 : Real)))
          (fun u => f u * exp (-(s * u)))) =
        T s * T (1 - s) * logDeriv (fun z => (z - 1) * dedekindZeta K z) s) :
    forall (K : Type) [Field K] [NumberField K],
    Exists fun H : Complex -> Complex =>
      DifferentiableOn Complex H {z | 0 < z.re} /\
      (forall z : Complex, 0 < z.re -> H z = 0 -> z.re = 1 / 2) /\
      forall z : Complex, 1 < z.re ->
        HasProd (fun v : HeightOneSpectrum (RingOfIntegers K) =>
          Inv.inv (1 - (Ideal.absNorm v.asIdeal : Complex) ^ (-z))) (H z / (z - 1)) := by
  intro K _ _
  let G (z : Complex) := exp (log (Real.pi : Complex) * (-z / 2)) * Gamma (z / 2)
  let D (z : Complex) :=
    exp (z * (Real.log (Real.sqrt (abs (discr K : Real))) : Complex)) *
      (G z ^ Fintype.card (InfinitePlace K) * G (z + 1) ^ nrComplexPlaces K)
  have hxi := completed K
  let xi := hxi.choose
  have analytic : Differentiable Complex xi := hxi.choose_spec.1
  have formula : forall z : Complex, 1 < z.re ->
      xi z = z * (z - 1) * (D z * dedekindZeta K z) := hxi.choose_spec.2.1
  have symmetric : forall z : Complex, xi (1 - z) = xi z := hxi.choose_spec.2.2
  have half (z : Complex) (hz : 0 < z.re) : 0 < (z / 2).re := by
    simpa [div_eq_mul_inv, mul_re] using (half_pos hz)
  have shift (z : Complex) (hz : 0 < z.re) : 0 < (z + 1).re :=
    add_pos hz one_pos
  have nzG (z : Complex) (hz : 0 < z.re) : Not (G z = 0) :=
    mul_ne_zero (exp_ne_zero _) (Gamma_ne_zero_of_re_pos (half z hz))
  have diffG (z : Complex) (hz : 0 < z.re) : DifferentiableAt Complex G z := by
    have dg : DifferentiableAt Complex Gamma (z / 2) := by
      apply differentiableAt_Gamma
      intro m em
      have ht := half z hz
      rw [em, neg_re, natCast_re] at ht
      exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg _))) ht
    unfold G
    exact DifferentiableAt.mul (by fun_prop)
      (dg.comp z (differentiableAt_id.div_const _))
  have nz (z : Complex) (hz : 0 < z.re) : Not (z * D z = 0) := by
    have hzn : Not (z = 0) := fun e => by rw [e, zero_re] at hz; exact lt_irrefl _ hz
    exact mul_ne_zero hzn (mul_ne_zero (exp_ne_zero _)
      (mul_ne_zero (pow_ne_zero _ (nzG z hz)) (pow_ne_zero _ (nzG _ (shift z hz)))))
  have dm (z : Complex) (hz : 0 < z.re) :
      DifferentiableAt Complex (fun w => w * D w) z := by
    have shifted : DifferentiableAt Complex (fun w => G (w + 1)) z :=
      (diffG _ (shift z hz)).comp z (differentiableAt_id.add_const 1)
    unfold D
    exact differentiableAt_id.mul (DifferentiableAt.mul (by fun_prop)
      (((diffG z hz).pow _).mul (shifted.pow _)))
  let H (z : Complex) := xi z / (z * D z)
  have hd : DifferentiableOn Complex H {z : Complex | 0 < z.re} :=
    fun z hz => ((analytic z).div (dm z hz) (nz z hz)).differentiableWithinAt
  have hf (z : Complex) (hz : 1 < z.re) : H z = (z - 1) * dedekindZeta K z := by
    apply (div_eq_iff (nz z (zero_lt_one.trans hz))).mpr
    rw [formula z hz]
    ring
  have dataL := laplace K
  let q := dataL.choose
  have hq : 1 < q := dataL.choose_spec.1
  have fdata := dataL.choose_spec.2
  let f := fdata.choose
  have jdata := fdata.choose_spec
  let J := jdata.choose
  have no := strip K H hd hf q hq f J jdata.choose_spec.1
    jdata.choose_spec.2.1 jdata.choose_spec.2.2
  have le (z : Complex) (h : xi z = 0) : z.re <= 1 / 2 :=
    le_of_not_gt fun gt => no z gt (by simp [H, h])
  have zeros (z : Complex) (h : xi z = 0) : z.re = 1 / 2 := by
    have left := le (1 - z) ((symmetric z).trans h)
    rw [sub_re, one_re] at left
    linarith [le z h]
  refine Exists.intro H (And.intro hd (And.intro ?_ ?_))
  . intro z hz he
    exact zeros z ((div_eq_iff (nz z hz)).mp he |>.trans (zero_mul _))
  . intro z hz
    have h1 : Not (z - 1 = 0) := by
      intro e
      rw [sub_eq_zero.mp e, one_re] at hz
      exact lt_irrefl _ hz
    have h : H z / (z - 1) = dedekindZeta K z := by
      apply (div_eq_iff h1).mpr
      rw [hf z hz, mul_comm]
    rw [h]
    exact dedekind_product K z hz

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_grand_riemann_hypothesis_R1.H1 := by
  classical
  intro completion reg weights scalar K _ _ f w hf S c hc norms F E hF hp s hsE hs hz _
  have ded := dedekind_case completion (prime_transform weights scalar)
  let V := HeightOneSpectrum (RingOfIntegers K)
  let q (v : V) := Ideal.absNorm v.asIdeal
  let b (v : V) := c v 1
  have hs0 : 0 < s.re := by linarith
  by_cases twist : Exists fun t : Real => forall v, Not (Membership.mem S v) ->
      b v = (q v : Complex) ^ ((t : Complex) * Complex.I)
  . let t := twist.choose
    let u (z : Complex) := z - (t : Complex) * Complex.I
    have ur (z : Complex) : (u z).re = z.re := by simp [u]
    have du : Differentiable Complex u := differentiable_id.sub_const _
    have uq (v : V) : Not ((q v : Complex) = 0) :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt (norm_gt_one v)))
    let A (z : Complex) := S.prod (fun v => 1 - (q v : Complex) ^ (-u z))
    have da : Differentiable Complex A := by
      refine Differentiable.fun_finsetProd (f := fun v z => 1 - (q v : Complex) ^ (-u z)) ?_
      intro v _
      exact (differentiable_const _).sub (du.neg.const_cpow (Or.inl (uq v)))
    have an : Not (A s = 0) := by
      exact Finset.prod_ne_zero_iff.mpr (fun v _ => local_ne _ (norm_gt_one v) _ (by rw [ur]; exact hs0))
    have data := ded K
    let H := data.choose
    have h := data.choose_spec
    have dh : DifferentiableOn Complex (fun z => H (u z)) {z | 0 < z.re} := by
      exact h.1.comp du.differentiableOn (fun z hz' => show 0 < (u z).re by rw [ur]; exact hz')
    have dn (z : Complex) (h1 : 1 < z.re) : Not (u z - 1 = 0) := by
      intro he
      have er := congrArg Complex.re (sub_eq_zero.mp he)
      rw [ur, Complex.one_re] at er
      exact (ne_of_gt h1) er
    have agree (z : Complex) (h1 : 1 < z.re) : F z = H (u z) * A z / (u z - 1) := by
      have h1' : 1 < (u z).re := by rw [ur]; exact h1
      have hh := omit_finite q (fun v => norm_gt_one v) S (u z) _ (by linarith) (h.2.2 _ h1')
      rw [hp z h1, mul_div_right_comm]
      refine Eq.trans ?_ hh.tprod_eq
      apply tprod_congr
      intro v
      have hw : b v.val = (q v.val : Complex) ^ ((t : Complex) * Complex.I) :=
        twist.choose_spec v.val v.property
      change Inv.inv (1 - b v.val * (q v.val : Complex) ^ (-z)) =
        Inv.inv (1 - (q v.val : Complex) ^ (-u z))
      rw [hw, <- Complex.cpow_add _ _ (uq v.val)]
      have eq : (t : Complex) * Complex.I + -z = -u z := by unfold u; ring
      rw [eq]
    have hcont := continue_product E F (fun z => H (u z) * A z) (fun z => u z - 1)
      (du.sub_const 1) dn hF (dh.mul da.differentiableOn) agree s hs0 hsE
    rw [hz, zero_mul] at hcont
    have hroot := (mul_eq_zero.mp hcont.symm).resolve_right an
    have line := h.2.1 (u s) (by rw [ur]; exact hs0) hroot
    rw [ur] at line
    exact (ne_of_gt hs) line
  . have h1 : Not (f 1 = 0) := by
      intro zero
      have ne := hf.1
      have e := scalar_law f w hf ne.choose 1
      rw [mul_one, zero, mul_zero] at e
      exact ne.choose_spec e
    let chi (g : GLA K 1) := f g / f 1
    have cv (x : GLA K 1) : chi x = w (Matrix.GeneralLinearGroup.det x) := by
      apply (div_eq_iff h1).mpr
      simpa only [mul_one] using scalar_law f w hf x 1
    have cm (x y : GLA K 1) : chi (x * y) = chi x * chi y := by
      rw [cv x]
      unfold chi
      rw [scalar_law f w hf, mul_div_assoc]
    have cu (x : GLA K 1) : Norm.norm (chi x) = 1 := by
      rw [cv]; exact hf.2.2.2.2.1 _
    have cr (g : Matrix.GeneralLinearGroup (Fin 1) K) :
        chi (Matrix.GeneralLinearGroup.map (algebraMap K (Adeles K)) g) = 1 := by
      apply (div_eq_iff h1).mpr
      simpa only [mul_one, one_mul] using hf.2.2.2.1 g 1
    have cs : IsSmooth chi := by
      have hj := hf.2.2.2.2.2.2.1
      refine Exists.intro hj.choose (And.intro hj.choose_spec.1 ?_)
      intro a ha harch g
      unfold chi
      rw [hj.choose_spec.2 a ha harch g]
    have hchar := reg K chi (hf.2.1.div_const _) cs cm cu cr S b
    have hsystem : forall v, Not (Membership.mem S v) ->
        (forall u, IsInMaximalCompactAt v u -> chi u = 1) /\
        (forall R : Finset (GLA K 1), IsHeckeCosetReps v 1 R -> R.sum chi = b v) := by
      intro v hv
      constructor
      . intro u hu
        apply (div_eq_iff h1).mpr
        simpa only [one_mul] using (hc v hv).1 1 u hu
      . intro R hR
        unfold chi
        rw [<- Finset.sum_div]
        apply (div_eq_iff h1).mpr
        simpa only [one_mul] using (hc v hv).2 1 le_rfl R hR 1
    have data := hchar hsystem (fun v hv => (norms v hv).2) twist
    let H := data.choose
    have h := data.choose_spec
    have eqn (z : Complex) (h1' : 1 < z.re) : F z = H z / 1 := by
      rw [div_one, hp z h1']
      exact (h.2.2 z h1').tprod_eq
    have cont := continue_product E F H (fun _ => 1) (differentiable_const _)
      (fun _ _ => one_ne_zero) hF h.1 eqn s hs0 hsE
    rw [hz, zero_mul] at cont
    exact (ne_of_gt hs) (h.2.1 s hs0 cont.symm)

end OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2
