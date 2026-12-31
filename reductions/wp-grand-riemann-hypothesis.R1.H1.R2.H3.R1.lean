import OMAReductions.R_wp_grand_riemann_hypothesis_R1_H1_R2

-- Reduction of wp-grand-riemann-hypothesis.R1.H1.R2.H3
-- Credit: @kimihiro64
/-!
H1 is the two-sheet estimate with forward, inverse and diagonal terms.
H2 counts the Frobenius lifts including ramification, H3 evaluates the
Dedekind logarithmic derivative, and H4 takes the Laplace transform.
The normalized indicator of the subgroup fixing K gives the required
weight. The full group average is checked on the rational prime ideals.

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451,
ForMathlib/NumberField/Place/ValuationRing.lean,
ForMathlib/LFunction/Artin/Frobenius.lean,
GaussianModel/AbcAndZeta/Zeta/CastelnuovoSeveri.lean and
GaussianModel/AbcAndZeta/Zeta/RiemannHypothesis/ErrorTerms.lean.
-/

namespace OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1
open NumberField IsDedekindDomain ArithmeticFunction MeasureTheory
open scoped Classical

def H1 : Prop :=
  forall (L : Type) [Field L] [NumberField L] [IsGalois Rat L],
    IsSquare (-1 : L) ->
    let F (g : AlgEquiv Rat L L) (n : Nat) :=
      tsum fun v : HeightOneSpectrum (RingOfIntegers L) =>
        if (Exists fun j : Nat => 0 < j /\
          ringChar (HasQuotient.Quotient (RingOfIntegers L) v.asIdeal) ^ j = n) /\
          (forall x : RingOfIntegers L, Membership.mem v.asIdeal (SMul.smul g x - x ^ n))
        then Real.log (Ideal.absNorm v.asIdeal) else 0
    Exists fun q : Real => 1 < q /\ Exists fun Q : Nat => (2 * q) ^ 2 <= Q /\
      let t (x : Real) := 8 * volume.real
        {l : Real | 1 < l /\ l <= 9 / 8 /\ l < x /\ x <= q * l}
      let W (y : Real) := integral (volume.restrict (Set.Ioi (0 : Real)))
        (fun x => t (y * x) * t x)
      let S (b : Nat -> Real) (u : Real) := tsum fun n : Nat =>
        (compl (Nat.smoothNumbers (Q + 1))).indicator b n * W (n / Real.exp u)
      let c := 17 / 16 * (q - 1) * Real.log q
      Exists fun C : Real => 0 <= C /\
      forall (g : AlgEquiv Rat L L) (u : Real), Real.log (2 * q) <= u ->
        let r := Real.exp (u / 2)
        S (F g) u / r + 2 * S (F 1) 0 + r * S (F (Inv.inv g)) (-u) <=
          c * (1 + r) * (1 + 1 / r) + C * (3 * u + 2 * Real.log 2)

def H2 : Prop :=
  forall (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
      [Algebra K L] [IsGalois K L],
    let F (g : AlgEquiv Rat L L) (n : Nat) :=
      tsum fun v : HeightOneSpectrum (RingOfIntegers L) =>
        if (Exists fun j : Nat => 0 < j /\
          ringChar (HasQuotient.Quotient (RingOfIntegers L) v.asIdeal) ^ j = n) /\
          (forall x : RingOfIntegers L, Membership.mem v.asIdeal (SMul.smul g x - x ^ n))
        then Real.log (Ideal.absNorm v.asIdeal) else 0
    let b (n : Nat) := tsum fun v : HeightOneSpectrum (RingOfIntegers K) =>
      if Exists fun j : Nat => 0 < j /\ Ideal.absNorm v.asIdeal ^ j = n
      then Real.log (Ideal.absNorm v.asIdeal) else 0
    forall n : Nat, Finset.univ.sum (fun g : AlgEquiv K L L =>
      F (g.restrictScalars Rat) n) = (Fintype.card (AlgEquiv K L L) : Real) * b n

def H3 : Prop :=
  forall (K : Type) [Field K] [NumberField K],
    let b (n : Nat) := tsum fun v : HeightOneSpectrum (RingOfIntegers K) =>
      if Exists fun j : Nat => 0 < j /\ Ideal.absNorm v.asIdeal ^ j = n
      then Real.log (Ideal.absNorm v.asIdeal) else 0
    forall s : Complex, 1 < s.re ->
      LSeries (fun n => (b n : Complex)) s = -logDeriv (dedekindZeta K) s

open Complex

def H4 : Prop :=
  forall (K : Type) [Field K] [NumberField K] (a : Nat -> Real),
    (Exists fun d : Real => 0 <= d /\ forall n, 0 <= a n /\ a n <= d * vonMangoldt n) ->
    (forall s : Complex, 1 < s.re ->
        LSeries (fun n => (a n : Complex)) s = -logDeriv (dedekindZeta K) s) ->
    forall q : Real, 1 < q -> forall Q : Nat, (2 * q) ^ 2 <= Q ->
      let t (x : Real) := 8 * volume.real
        {l : Real | 1 < l /\ l <= 9 / 8 /\ l < x /\ x <= q * l}
      let W (y : Real) := integral (volume.restrict (Set.Ioi (0 : Real)))
        (fun x => t (y * x) * t x)
      let S (b : Nat -> Real) (u : Real) := tsum fun n : Nat =>
        (compl (Nat.smoothNumbers (Q + 1))).indicator b n * W (n / Real.exp u)
      let c := 17 / 16 * (q - 1) * Real.log q
      let f (u : Real) : Complex := ((S a u - c * (Real.exp u + 1) : Real) : Complex)
      Measurable f /\ Exists fun J : Complex -> Complex =>
      AnalyticOnNhd Complex J {s : Complex | 0 < s.re} /\
      let T (s : Complex) :=
        8 * ((q : Complex) ^ s - 1) * (((9 / 8 : Real) : Complex) ^ (1 + s) - 1)
      let D (s : Complex) := s * (1 + s)
      forall s : Complex, 1 < s.re ->
        D s * D (1 - s) * (J s - integral (volume.restrict (Set.Ioi (0 : Real)))
          (fun u => f u * exp (-(s * u)))) =
        T s * T (1 - s) * logDeriv (fun z => (z - 1) * dedekindZeta K z) s

open IntermediateField

theorem normal_field (K : Type) [Field K] [NumberField K] :
    Exists fun N : IntermediateField K (AlgebraicClosure K) =>
    Exists fun _ : NumberField N => IsGalois Rat N /\ IsSquare (-1 : N) := by
  let U := AlgebraicClosure K
  have root := IsAlgClosed.exists_pow_nat_eq (-1 : U) (by decide : 0 < 2)
  let i := root.choose
  let E := IntermediateField.adjoin K ({i} : Set U)
  let _ : FiniteDimensional K E := adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := K) i)
  let _ : Module.Finite Rat E := Module.Finite.trans K E
  let _ : IsAlgClosure Rat U := IsAlgClosure.ofAlgebraic Rat K U
  let _ : IsGalois Rat U := IsAlgClosure.isGalois Rat U
  let N := IntermediateField.normalClosure Rat E U
  have sub : E.restrictScalars Rat <= N := (E.restrictScalars Rat).le_normalClosure
  let M := N.toSubfield.toIntermediateField (K := K) fun x => sub (E.algebraMap_mem x)
  have mem : Membership.mem M i := sub (mem_adjoin_simple_self K i)
  have gal : IsGalois Rat N := IsGalois.normalClosure Rat E U
  refine Exists.intro M (Exists.intro (NumberField.of_module_finite Rat N) (And.intro gal ?_))
  refine Exists.intro (Subtype.mk i mem) (Subtype.ext ?_)
  change (-1 : U) = i * i
  exact (show i * i = -1 by rw [<- sq]; exact root.choose_spec).symm

private theorem rat_norm (p : Nat) :
    Ideal.absNorm (Ideal.span {(p : RingOfIntegers Rat)}) = p := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

theorem rat_norm_prime (v : HeightOneSpectrum (RingOfIntegers Rat)) :
    Nat.Prime (Ideal.absNorm v.asIdeal) := by
  let n := Ideal.absNorm v.asIdeal
  have hn : 1 < n := OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2.norm_gt_one v
  have dv (m : Nat) (pos : 0 < m)
      (hm : Membership.mem v.asIdeal (m : RingOfIntegers Rat)) : n <= m := by
    have h := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hm)
    rw [rat_norm] at h
    exact Nat.le_of_dvd pos h
  apply Nat.prime_def_lt.mpr
  refine And.intro hn ?_
  intro k hk hkn
  let j := hkn.choose
  have eq : n = k * j := hkn.choose_spec
  have kp : 0 < k := Nat.pos_of_ne_zero fun he => by rw [he, zero_mul] at eq; omega
  have jp : 0 < j := Nat.pos_of_ne_zero fun he => by rw [he, mul_zero] at eq; omega
  have mem : Membership.mem v.asIdeal
      ((k : RingOfIntegers Rat) * (j : RingOfIntegers Rat)) := by
    rw [<- Nat.cast_mul, <- eq]
    exact Ideal.absNorm_mem _
  rcases v.isPrime.mem_or_mem mem with left | right
  . exact False.elim (hk.not_ge (dv k kp left))
  . have le := dv j jp right
    by_contra ne
    have low : 2 <= k := by omega
    nlinarith

theorem rat_prime (p : Nat) (hp : p.Prime) :
    Exists fun v : HeightOneSpectrum (RingOfIntegers Rat) =>
      Ideal.absNorm v.asIdeal = p /\
        forall w : HeightOneSpectrum (RingOfIntegers Rat),
          Ideal.absNorm w.asIdeal = p -> w = v := by
  have nz : Not ((p : RingOfIntegers Rat) = 0) := Nat.cast_ne_zero.mpr hp.ne_zero
  have pp : Prime (p : RingOfIntegers Rat) :=
    Ideal.prime_of_irreducible_absNorm_span nz (by rw [rat_norm]; exact (Nat.prime_iff.mp hp).irreducible)
  let v := HeightOneSpectrum.mk (Ideal.span {(p : RingOfIntegers Rat)})
    ((Ideal.span_singleton_prime nz).mpr pp) (fun h => nz (Ideal.span_singleton_eq_bot.mp h))
  refine Exists.intro v (And.intro (rat_norm p) ?_)
  intro w hw
  have incl : v.asIdeal <= w.asIdeal := (Ideal.span_singleton_le_iff_mem w.asIdeal).mpr
    (show Membership.mem w.asIdeal (p : RingOfIntegers Rat) by rw [<- hw]; exact Ideal.absNorm_mem _)
  exact HeightOneSpectrum.asIdeal_injective (v.isMaximal.eq_of_le w.isPrime.ne_top incl).symm

theorem rat_coeff (n : Nat) :
    let b (n : Nat) := tsum fun v : HeightOneSpectrum (RingOfIntegers Rat) =>
      if Exists fun j : Nat => 0 < j /\ Ideal.absNorm v.asIdeal ^ j = n
      then Real.log (Ideal.absNorm v.asIdeal) else 0
    b n = vonMangoldt n := by
  intro b
  have valid (v : HeightOneSpectrum (RingOfIntegers Rat))
      (h : Exists fun j : Nat => 0 < j /\ Ideal.absNorm v.asIdeal ^ j = n) :
      IsPrimePow n := (isPrimePow_nat_iff n).mpr
    (Exists.intro _ (Exists.intro h.choose (And.intro (rat_norm_prime v) h.choose_spec)))
  by_cases hn : IsPrimePow n
  . have fac := (isPrimePow_nat_iff n).mp hn
    let p := fac.choose
    have hj := fac.choose_spec
    let j := hj.choose
    have hp : p.Prime := hj.choose_spec.1
    have jp : 0 < j := hj.choose_spec.2.1
    have eq : p ^ j = n := hj.choose_spec.2.2
    have hv := rat_prime p hp
    let v := hv.choose
    have nv : Ideal.absNorm v.asIdeal = p := hv.choose_spec.1
    have key : Exists fun k : Nat => 0 < k /\ Ideal.absNorm v.asIdeal ^ k = n :=
      Exists.intro j (And.intro jp (by rw [nv, eq]))
    unfold b
    rw [tsum_eq_single v, if_pos key, nv, <- eq, vonMangoldt_apply_pow jp.ne', vonMangoldt_apply_prime hp]
    intro w ne
    apply if_neg
    intro kw
    have dw : Nat.Prime (Ideal.absNorm w.asIdeal) := rat_norm_prime w
    have dvd : Dvd.dvd (Ideal.absNorm w.asIdeal) (p ^ j) := by
      rw [eq, <- kw.choose_spec.2]
      exact dvd_pow_self _ kw.choose_spec.1.ne'
    have d := dw.dvd_of_dvd_pow dvd
    have same := (Nat.dvd_prime hp).mp d
    exact ne (hv.choose_spec.2 w (same.resolve_left dw.ne_one))
  . have hzero : (fun v : HeightOneSpectrum (RingOfIntegers Rat) =>
        if Exists fun j : Nat => 0 < j /\ Ideal.absNorm v.asIdeal ^ j = n
        then Real.log (Ideal.absNorm v.asIdeal) else 0) = fun _ => (0 : Real) := by
      funext v
      exact if_neg (fun h => hn (valid v h))
    unfold b
    rw [hzero, tsum_zero, vonMangoldt_apply, if_neg hn]

theorem subgroup_weights {G H : Type} [Fintype G] [Fintype H] [Nonempty G] [Nonempty H]
    (i : H -> G) : Exists fun w : G -> Real =>
    (forall g, 0 <= w g) /\ Finset.univ.sum w = (Fintype.card G : Real) /\
    forall (v : G -> Real) (a : Real), Finset.univ.sum (fun h => v (i h)) =
      (Fintype.card H : Real) * a ->
      Finset.univ.sum (fun g => w g * v g) / (Fintype.card G : Real) = a := by
  let m : Real := Fintype.card G
  let d : Real := Fintype.card H
  have hm : 0 < m := by unfold m; exact_mod_cast (show 0 < Fintype.card G from Fintype.card_pos)
  have hd : 0 < d := by unfold d; exact_mod_cast (show 0 < Fintype.card H from Fintype.card_pos)
  let w (g : G) := Finset.univ.sum (fun h => if i h = g then m / d else 0)
  have change_sum (v : G -> Real) : Finset.univ.sum (fun g => w g * v g) =
      m / d * Finset.univ.sum (fun h => v (i h)) := by
    simp only [w, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [ite_mul, zero_mul]
    exact Fintype.sum_ite_eq (i h) (fun g => m / d * v g)
  refine Exists.intro w (And.intro ?_ (And.intro ?_ ?_))
  . intro g
    exact Finset.sum_nonneg fun h _ => by split <;> positivity
  . have units : Finset.univ.sum w = m / d * d := by
      simpa [d] using change_sum (fun _ => 1)
    change Finset.univ.sum w = m
    rw [units]
    field_simp
  . intro v a avg
    rw [change_sum v, avg]
    change m / d * (d * a) / m = a
    field_simp

set_option maxHeartbeats 800000 in
theorem assemble (cs : H1) (trace_avg : H2) (euler : H3)
    (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois Rat L] (sq : IsSquare (-1 : L)) :
    Exists fun q : Real => 1 < q /\ Exists fun Q : Nat => (2 * q) ^ 2 <= Q /\
    Exists fun m : Nat => 0 < m /\ Exists fun w : Fin m -> Real =>
    Exists fun L : Fin m -> Nat -> Real =>
      (forall i n, 0 <= L i n) /\
      (forall n, Finset.univ.sum (fun i => L i n) = (m : Real) * vonMangoldt n) /\
      (forall i, 0 <= w i) /\ Finset.univ.sum w = (m : Real) /\
      let a (n : Nat) := Finset.univ.sum (fun i => w i * L i n) / (m : Real)
      (forall s : Complex, 1 < s.re ->
        LSeries (fun n => (a n : Complex)) s = -logDeriv (dedekindZeta K) s) /\
      let t (x : Real) := 8 * volume.real
        {l : Real | 1 < l /\ l <= 9 / 8 /\ l < x /\ x <= q * l}
      let W (y : Real) := integral (volume.restrict (Set.Ioi (0 : Real)))
        (fun x => t (y * x) * t x)
      let S (b : Nat -> Real) (u : Real) := tsum fun n : Nat =>
        (compl (Nat.smoothNumbers (Q + 1))).indicator b n * W (n / Real.exp u)
      let c := 17 / 16 * (q - 1) * Real.log q
      Exists fun C : Real => 0 <= C /\ Exists fun j : Fin m =>
      forall i : Fin m, Exists fun k : Fin m =>
      forall u : Real, Real.log (2 * q) <= u ->
        let r := Real.exp (u / 2)
        S (L i) u / r + 2 * S (L j) 0 + r * S (L k) (-u) <=
          c * (1 + r) * (1 + 1 / r) + C * (3 * u + 2 * Real.log 2) := by
  let G := AlgEquiv Rat L L
  let H := AlgEquiv K L L
  let m := Fintype.card G
  let e := (Fintype.equivFin G).symm
  let i : H -> G := AlgEquiv.restrictScalars Rat
  let F (g : AlgEquiv Rat L L) (n : Nat) :=
      tsum fun v : HeightOneSpectrum (RingOfIntegers L) =>
        if (Exists fun j : Nat => 0 < j /\
          ringChar (HasQuotient.Quotient (RingOfIntegers L) v.asIdeal) ^ j = n) /\
          (forall x : RingOfIntegers L, Membership.mem v.asIdeal (SMul.smul g x - x ^ n))
        then Real.log (Ideal.absNorm v.asIdeal) else 0
  let b (n : Nat) := tsum fun v : HeightOneSpectrum (RingOfIntegers K) =>
      if Exists fun j : Nat => 0 < j /\ Ideal.absNorm v.asIdeal ^ j = n
      then Real.log (Ideal.absNorm v.asIdeal) else 0
  let _ : IsGalois K L := IsGalois.tower_top_of_isGalois Rat K L
  have rational (n : Nat) : Finset.univ.sum (fun g : G => F g n) =
      (m : Real) * vonMangoldt n := by
    calc
      _ = (m : Real) * (tsum fun v : HeightOneSpectrum (RingOfIntegers Rat) =>
          if Exists fun j : Nat => 0 < j /\ Ideal.absNorm v.asIdeal ^ j = n
          then Real.log (Ideal.absNorm v.asIdeal) else 0) := trace_avg Rat L n
      _ = _ := congrArg (fun z : Real => (m : Real) * z) (rat_coeff n)
  have weights := subgroup_weights i
  let w := weights.choose
  have pw : forall g, 0 <= w g := weights.choose_spec.1
  have mass : Finset.univ.sum w = (m : Real) := weights.choose_spec.2.1
  have avg (n : Nat) : Finset.univ.sum (fun k => w (e k) * F (e k) n) / (m : Real) = b n := by
    have eq := weights.choose_spec.2.2 (fun g => F g n) (b n) (trace_avg K L n)
    rw [e.sum_comp (fun g => w g * F g n)]
    exact eq
  have positive (g : G) (n : Nat) : 0 <= F g n := by
    apply tsum_nonneg
    intro v
    split
    . exact Real.log_nonneg (by exact_mod_cast
        (OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2.norm_gt_one v).le)
    . exact le_rfl
  have data := cs L sq
  let q := data.choose
  have cutoff := data.choose_spec.2
  let Q := cutoff.choose
  have paired := cutoff.choose_spec.2
  refine Exists.intro q (And.intro data.choose_spec.1
    (Exists.intro Q (And.intro cutoff.choose_spec.1
      (Exists.intro m (And.intro Fintype.card_pos
        (Exists.intro (fun k => w (e k)) (Exists.intro (fun k => F (e k)) ?_)))))))
  refine And.intro (fun k => positive (e k)) (And.intro ?_
    (And.intro (fun k => pw (e k)) (And.intro ?_ (And.intro ?_ ?_))))
  . intro n
    exact (e.sum_comp (fun g => F g n)).trans (rational n)
  . exact (e.sum_comp w).trans mass
  . intro s hs
    have fn : (fun n => ((Finset.univ.sum (fun k => w (e k) * F (e k) n) /
        (m : Real) : Real) : Complex)) = fun n => (b n : Complex) :=
      funext fun n => congrArg Complex.ofReal (avg n)
    rw [fn]
    exact euler K s hs
  . refine Exists.intro paired.choose (And.intro paired.choose_spec.1
      (Exists.intro (e.symm 1) ?_))
    intro k
    refine Exists.intro (e.symm (Inv.inv (e k))) ?_
    simp only [Equiv.apply_symm_apply]
    exact paired.choose_spec.2 (e k)

theorem arithmetic (cs : H1) (trace_avg : H2) (euler : H3) :
    forall (K : Type) [Field K] [NumberField K],
    Exists fun q : Real => 1 < q /\ Exists fun Q : Nat => (2 * q) ^ 2 <= Q /\
    Exists fun m : Nat => 0 < m /\ Exists fun w : Fin m -> Real =>
    Exists fun L : Fin m -> Nat -> Real =>
      (forall i n, 0 <= L i n) /\
      (forall n, Finset.univ.sum (fun i => L i n) = (m : Real) * vonMangoldt n) /\
      (forall i, 0 <= w i) /\ Finset.univ.sum w = (m : Real) /\
      let a (n : Nat) := Finset.univ.sum (fun i => w i * L i n) / (m : Real)
      (forall s : Complex, 1 < s.re ->
        LSeries (fun n => (a n : Complex)) s = -logDeriv (dedekindZeta K) s) /\
      let t (x : Real) := 8 * volume.real
        {l : Real | 1 < l /\ l <= 9 / 8 /\ l < x /\ x <= q * l}
      let W (y : Real) := integral (volume.restrict (Set.Ioi (0 : Real)))
        (fun x => t (y * x) * t x)
      let S (b : Nat -> Real) (u : Real) := tsum fun n : Nat =>
        (compl (Nat.smoothNumbers (Q + 1))).indicator b n * W (n / Real.exp u)
      let c := 17 / 16 * (q - 1) * Real.log q
      Exists fun C : Real => 0 <= C /\ Exists fun j : Fin m =>
      forall i : Fin m, Exists fun k : Fin m =>
      forall u : Real, Real.log (2 * q) <= u ->
        let r := Real.exp (u / 2)
        S (L i) u / r + 2 * S (L j) 0 + r * S (L k) (-u) <=
          c * (1 + r) * (1 + 1 / r) + C * (3 * u + 2 * Real.log 2) := by
  intro K _ _
  have cover := normal_field K
  let L := cover.choose
  let _ : NumberField L := cover.choose_spec.choose
  let _ : IsGalois Rat L := cover.choose_spec.choose_spec.1
  exact assemble cs trace_avg euler K L cover.choose_spec.choose_spec.2

open Filter

theorem two_sheets (u c C v d z : Real)
    (hu : Real.log 2 <= u) (hc : 0 <= c) (hC : 0 <= C)
    (hd : 0 <= d) (hz : 0 <= z)
    (h : let r := Real.exp (u / 2)
         v / r + 2 * d + r * z <=
           c * (1 + r) * (1 + 1 / r) + C * (3 * u + 2 * Real.log 2)) :
    (v - c * (Real.exp u + 1)) / Real.exp (u / 2) <= (5 * C + 4 * c) * u := by
  let r := Real.exp (u / 2)
  have hr : 0 < r := Real.exp_pos _
  have h2 : (1 : Real) <= 2 * u := by linarith [Real.log_two_gt_d9]
  have hs : Real.exp u = r ^ 2 := by
    unfold r
    rw [sq, <- Real.exp_add]
    congr 1
    ring
  have exact_main :
      c * (1 + r) * (1 + 1 / r) - c * (Real.exp u + 1) / r = 2 * c := by
    rw [hs]
    field_simp
    ring
  rw [sub_div]
  change v / r - c * (Real.exp u + 1) / r <= _
  change v / r + 2 * d + r * z <=
    c * (1 + r) * (1 + 1 / r) + C * (3 * u + 2 * Real.log 2) at h
  linarith [mul_nonneg hr.le hz, mul_le_mul_of_nonneg_left hu hC,
    mul_le_mul_of_nonneg_left h2 hc]

theorem mass_bound {m : Nat} (L : Fin m -> Nat -> Real)
    (pos : forall i n, 0 <= L i n)
    (total : forall n, Finset.univ.sum (fun i => L i n) = (m : Real) * vonMangoldt n)
    (i : Fin m) (n : Nat) : L i n <= (m : Real) * vonMangoldt n := by
  rw [<- total]
  exact Finset.single_le_sum (fun j _ => pos j n) (Finset.mem_univ i)

private theorem clear_means (b t m r : Real) (hm : 0 < m) (hr : 0 < r) :
    (m * b - m * t) / r / m * r = b - t := by
  field_simp

private theorem scale_mean (b m : Real) (hm : 0 < m) : b = m * (b / m) := by
  field_simp

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2.H3 := by
  intro sheets trace_avg euler transform K _ _
  have hq0 := arithmetic sheets trace_avg euler K
  let q := hq0.choose
  have hq : 1 < q := hq0.choose_spec.1
  have hQ0 := hq0.choose_spec.2
  let Q := hQ0.choose
  have hQ : (2 * q) ^ 2 <= Q := hQ0.choose_spec.1
  have hm0 := hQ0.choose_spec.2
  let m := hm0.choose
  have hm : 0 < m := hm0.choose_spec.1
  have hm' : 0 < (m : Real) := by exact_mod_cast hm
  let w := hm0.choose_spec.2.choose
  have mat := hm0.choose_spec.2.choose_spec
  let L : Fin m -> Nat -> Real := mat.choose
  have data := mat.choose_spec
  have pos : forall i n, 0 <= L i n := data.1
  have total : forall n, Finset.univ.sum (fun i => L i n) =
      (m : Real) * vonMangoldt n := data.2.1
  have pw : forall i, 0 <= w i := data.2.2.1
  have mw : Finset.univ.sum w = (m : Real) := data.2.2.2.1
  let a (n : Nat) := Finset.univ.sum (fun i => w i * L i n) / (m : Real)
  have bound (n : Nat) : 0 <= a n /\ a n <= (m : Real) * vonMangoldt n := by
    refine And.intro (div_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (pw i) (pos i n))) hm'.le)
      ?_
    have b : Finset.univ.sum (fun i => w i * L i n) <=
        Finset.univ.sum (fun i => w i * ((m : Real) * vonMangoldt n)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mass_bound L pos total i n) (pw i)
    rw [<- Finset.sum_mul, mw] at b
    calc
      _ <= (m : Real) * (m * vonMangoldt n) / m := div_le_div_of_nonneg_right b hm'.le
      _ = _ := by field_simp
  have result := transform K a (Exists.intro (m : Real) (And.intro hm'.le bound))
    data.2.2.2.2.1 q hq Q hQ
  let t (x : Real) := 8 * volume.real
    {l : Real | 1 < l /\ l <= 9 / 8 /\ l < x /\ x <= q * l}
  let W (y : Real) := integral (volume.restrict (Set.Ioi (0 : Real)))
    (fun x => t (y * x) * t x)
  let S (b : Nat -> Real) (u : Real) := tsum fun n : Nat =>
    (compl (Nat.smoothNumbers (Q + 1))).indicator b n * W (n / Real.exp u)
  let c := 17 / 16 * (q - 1) * Real.log q
  have t_nonneg (x : Real) : 0 <= t x := by unfold t; positivity
  have t_support {y : Real} (hne : Not (t y = 0)) : 1 < y /\ y <= 2 * q := by
    have hex := nonempty_of_measureReal_ne_zero (right_ne_zero_of_mul hne)
    have ht := hex.choose_spec
    exact And.intro (lt_trans ht.1 ht.2.2.1)
      (ht.2.2.2.trans (by nlinarith [ht.2.1]))
  have cap (u : Real) (n : Nat) (hne : Not (W (n / Real.exp u) = 0)) :
      (n : Real) <= 2 * q * Real.exp u := by
    have h := exists_ne_zero_of_integral_ne_zero hne
    have h1 := (t_support (right_ne_zero_of_mul h.choose_spec)).1
    have hm' := (t_support (left_ne_zero_of_mul h.choose_spec)).2
    have lim : (n : Real) / Real.exp u <= 2 * q :=
      (le_mul_of_one_le_right (by positivity) h1.le).trans hm'
    have pe := Real.exp_pos u
    field_simp at lim
    linarith only [lim]
  have nonneg (i : Fin m) (u : Real) : 0 <= S (L i) u := by
    have nw (y : Real) : 0 <= W y :=
      integral_nonneg fun x => mul_nonneg (t_nonneg _) (t_nonneg _)
    exact tsum_nonneg fun n => mul_nonneg (Set.indicator_nonneg (fun n _ => pos i n) n) (nw _)
  have early (i : Fin m) (u : Real) (hu : u <= Real.log (2 * q)) : S (L i) u = 0 := by
    have zero_sum (f : Nat -> Real) (zero : forall n, f n = 0) : tsum f = 0 := by
      simp [funext zero]
    apply zero_sum
    intro n
    by_cases hn : n = 0
    . have low := mass_bound L pos total i 0
      simp at low
      have zero := le_antisymm low (pos i 0)
      simp [hn, Set.indicator_apply, zero]
    by_cases hw : W (n / Real.exp u) = 0
    . rw [hw, mul_zero]
    have lim := Real.exp_le_exp.mpr hu
    rw [Real.exp_log (by linarith : 0 < 2 * q)] at lim
    have nq : (n : Real) <= Q := (cap u n hw).trans
      ((mul_le_mul_of_nonneg_left lim (by linarith : 0 <= 2 * q)).trans (by rwa [<- sq]))
    have sm := Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hn)
      (Nat.lt_succ_of_le (show n <= Q by exact_mod_cast nq))
    simp [sm]
  have cc : 0 <= c := by
    unfold c
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.log_pos hq).le
  have cs := data.2.2.2.2.2
  let C := cs.choose
  have hC : 0 <= C := cs.choose_spec.1
  let j : Fin m := cs.choose_spec.2.choose
  let e (i : Fin m) (u : Real) := (S (L i) u - c * (Real.exp u + 1)) / Real.exp (u / 2)
  have upper (i : Fin m) (u : Real) (hu : 0 < u) : e i u <= (5 * C + 4 * c) * u := by
    rcases le_total u (Real.log (2 * q)) with near | far
    . have np : e i u <= 0 := by
        unfold e
        rw [early i u near]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by positivity)) (Real.exp_pos _).le
      exact np.trans (by positivity)
    . have k := cs.choose_spec.2.choose_spec i
      exact two_sheets u c C (S (L i) u) (S (L j) 0) (S (L k.choose) (-u))
        ((Real.log_le_log two_pos (by linarith : (2 : Real) <= 2 * q)).trans far) cc hC
        (nonneg j 0) (nonneg k.choose (-u)) (k.choose_spec u far)
  have weighted (b : Nat -> Real) (v : Fin m -> Real) (mass : Finset.univ.sum v = (m : Real))
      (coeff : forall n, Finset.univ.sum (fun i => v i * L i n) = (m : Real) * b n)
      (u : Real) : Finset.univ.sum (fun i => v i * e i u) / (m : Real) *
        Real.exp (u / 2) = S b u - c * (Real.exp u + 1) := by
    have cut := exists_nat_gt (2 * q * Real.exp u)
    let N := cut.choose
    have small (n : Nat) (hn : Not (Membership.mem (Finset.range N) n)) :
        W (n / Real.exp u) = 0 := by
      by_contra hw
      have lt : (n : Real) < N := (cap u n hw).trans_lt cut.choose_spec
      exact hn (Finset.mem_range.mpr (by exact_mod_cast lt))
    let I := compl (Nat.smoothNumbers (Q + 1))
    have truncate (b' : Nat -> Real) : S b' u = (Finset.range N).sum
        (fun n => I.indicator b' n * W (n / Real.exp u)) :=
      tsum_eq_sum (fun n hn => by rw [small n hn, mul_zero])
    have wsum : Finset.univ.sum (fun i => v i * S (L i) u) = (m : Real) * S b u := by
      simp only [truncate, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases mem : Membership.mem I n
      . simp only [Set.indicator_of_mem mem, <- mul_assoc, <- Finset.sum_mul, coeff]
      . simp [Set.indicator_of_notMem mem]
    simp only [e, <- mul_div_assoc, <- Finset.sum_div, mul_sub, Finset.sum_sub_distrib]
    rw [wsum, <- Finset.sum_mul, mass]
    exact clear_means _ _ _ _ hm' (Real.exp_pos _)
  let wc (i : Fin m) : Complex := w i
  refine Exists.intro q (And.intro hq (Exists.intro Q (And.intro hQ (Exists.intro m
    (And.intro hm (Exists.intro wc (Exists.intro e (Exists.intro (5 * C + 4 * c)
      (And.intro (by positivity) (And.intro upper ?_))))))))))
  refine And.intro ?_ ?_
  . intro u _
    simpa only [one_mul] using weighted vonMangoldt (fun _ => 1)
      (by simp) (by simpa only [one_mul] using total) u
  . have eq : (fun u : Real => Finset.univ.sum (fun i => wc i * (e i u : Complex)) /
        (m : Complex) * (Real.exp (u / 2) : Complex)) =
        fun u : Real => ((S a u - c * (Real.exp u + 1) : Real) : Complex) := by
      funext u
      have ev := weighted a w mw (fun n => scale_mean _ _ hm') u
      simpa only [wc, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_natCast] using congrArg Complex.ofReal ev
    rw [eq]
    exact result

end OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1
