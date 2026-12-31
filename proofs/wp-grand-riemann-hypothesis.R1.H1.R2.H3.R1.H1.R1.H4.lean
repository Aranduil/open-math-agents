import OMAReductions.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1_H1_R1

-- Step wp-grand-riemann-hypothesis.R1.H1.R2.H3.R1.H1.R1.H4
-- Credit: @kimihiro64
/-!
Compare the smooth weight with the integer counts before summing at
each prime ideal. The two endpoint losses remain explicit. Adapted
from mul_trapezoid_le_windowCount and sum_primesAbove_Icc_ite in
constantterm/gln,
9924a353b78b2920c20fdf585ae0e302d6206451.
-/

namespace WindowBound
open IsDedekindDomain NumberField MeasureTheory Set
open scoped Classical

noncomputable def grid (m i : Nat) : Real := 1 + (i:Real)/((m-1:Nat):Real)/8

noncomputable def idx (q : Real) (m : Nat) (y : Real) :=
  (Finset.range m).filter fun (i : Nat) => grid m i < y /\ y <= q * grid m i

noncomputable def cnt (q : Real) (m : Nat) (y : Real) : Real := (idx q m y).card

noncomputable def trap (q y : Real) : Real :=
  8 * volume.real {l : Real | 1 < l /\ l <= 9 / 8 /\ l < y /\ y <= q * l}

theorem edge (q y : Real) (m : Nat) (hm : 1 < m) (hq : 2 <= q) :
    let z := cnt q m y / (m-1:Nat)
    1 <= z \/ y <= 1 + z/8 \/ q * (9/8 - z/8) < y := by
  let d := m-1
  let j := (idx q m y).card
  have pos : (0 : Real) < d := by exact_mod_cast (show 0 < d by omega)
  have qp : 0 <= q := by linarith
  have mono : Monotone (grid m) := by
    intro i k h
    unfold grid
    gcongr
  have base (i : Nat) : 1 <= grid m i := le_add_of_nonneg_right (by positivity)
  intro z
  by_cases large : d <= j
  . apply Or.inl
    exact (one_le_div pos).mpr (Nat.cast_le.mpr large)
  have few : j < d := Nat.lt_of_not_ge large
  have rev : grid m (d-j) = 9/8 - z/8 := by
    change 1 + ((d-j : Nat) : Real)/d/8 = 9/8 - (j:Real)/d/8
    rw [Nat.cast_sub few.le, sub_div, div_self pos.ne']
    ring
  apply Or.inr
  by_cases small : y <= q
  . apply Or.inl
    by_contra! ey
    have low : grid m j < y := ey
    have cover : Finset.range (j+1) <= idx q m y := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact Finset.mem_filter.mpr (And.intro (Finset.mem_range.mpr (by omega))
        (And.intro ((mono (show i <= j by omega)).trans_lt low)
          (small.trans (le_mul_of_one_le_right qp (base i)))))
    have impossible : j+1 <= j := (Finset.card_range _).symm.le.trans
      (Finset.card_le_card cover)
    omega
  . apply Or.inr
    by_contra! ey
    have top : grid m d = 9/8 := by
      change 1 + (d:Real)/d/8 = 9/8
      rw [div_self pos.ne']
      norm_num
    have hi : y <= q * grid m (d-j) := by rw [rev]; exact ey
    have cover : Finset.Icc (d-j) d <= idx q m y := by
      intro i h
      have range := Finset.mem_Icc.mp h
      have lo := (mono range.2).trans_eq top
      exact Finset.mem_filter.mpr (And.intro (Finset.mem_range.mpr (by omega))
        (And.intro (by linarith) (hi.trans (mul_le_mul_of_nonneg_left (mono range.1) qp))))
    have impossible : (Finset.Icc (d-j) d).card <= j := Finset.card_le_card cover
    rw [Nat.card_Icc] at impossible
    omega

theorem point (q y : Real) (m : Nat) (hm : 1 < m) (hq : 2 <= q) :
    ((m:Real)-1) * trap q y <= cnt q m y := by
  let z := cnt q m y / (m-1:Nat)
  have pos : (0:Real) < (m-1:Nat) := by exact_mod_cast (show 0 < m-1 by omega)
  have zp : 0 <= z/8 := by unfold z cnt; positivity
  have bound : Exists fun c : Real =>
      {l : Real | 1 < l /\ l <= 9/8 /\ l < y /\ y <= q*l} <= Ioc c (c+z/8) := by
    rcases edge q y m hm hq with big | left | right
    . refine Exists.intro 1 ?_
      intro l hl
      exact mem_Ioc.mpr (And.intro hl.1 (by change 1 <= z at big; linarith [hl.2.1]))
    . exact Exists.intro 1 (fun _ hl => And.intro hl.1 (hl.2.2.1.le.trans left))
    . refine Exists.intro (9/8 - z/8) ?_
      intro l hl
      exact mem_Ioc.mpr (And.intro
        (lt_of_mul_lt_mul_left (right.trans_le hl.2.2.2) (by linarith))
        (by rw [sub_add_cancel]; exact hl.2.1))
  have le : trap q y <= z := by
    have size : volume.real {l : Real | 1 < l /\ l <= 9/8 /\ l < y /\ y <= q*l}
        <= volume.real (Ioc bound.choose (bound.choose + z/8)) :=
      measureReal_mono bound.choose_spec measure_Ioc_lt_top.ne
    rw [Real.volume_real_Ioc, add_sub_cancel_left, max_eq_left zp] at size
    unfold trap
    linarith only [size]
  rw [<- Nat.cast_pred (by omega : 0 < m)]
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right le pos.le).trans_eq (by
    unfold z
    field_simp)

noncomputable def cell (q : Real) (m i : Nat) :=
  (Ioc (grid m i) (q * grid m i)).indicator (1 : Real -> Real)

theorem count_eq (q : Real) (m : Nat) :
    cnt q m = (Finset.range m).sum (cell q m) := by
  funext y
  simp only [cnt, idx, Finset.sum_apply, cell, indicator_apply, mem_Ioc, Pi.one_apply,
    Finset.sum_boole]

theorem measurable_cnt (q : Real) (m : Nat) : Measurable (cnt q m) := by
  rw [count_eq]
  exact Finset.sum_induction _ _ (fun _ _ => .add) measurable_zero fun _ _ =>
    measurable_one.indicator measurableSet_Ioc

theorem integrable_cnt (q : Real) (m : Nat) : Integrable (cnt q m) := by
  rw [count_eq]
  exact integrable_finsetSum' _ fun i _ =>
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

theorem trap_pos (q x : Real) : 0 <= trap q x :=
  mul_nonneg (by norm_num) measureReal_nonneg

theorem compare (q y : Real) (a b : Nat) (hq : 2 <= q) (ha : 1 < a) (hb : 1 < b) :
    ((a:Real)-1)*((b:Real)-1)*integral (volume.restrict (Ioi (0 : Real)))
      (fun x => trap q (y*x)*trap q x) <=
    integral (volume.restrict (Ioi (0 : Real))) (fun x => cnt q b (y*x)*cnt q a x) := by
  have pa : 0 <= (a:Real)-1 := sub_nonneg.mpr (by exact_mod_cast ha.le)
  have pb : 0 <= (b:Real)-1 := sub_nonneg.mpr (by exact_mod_cast hb.le)
  have prod : Integrable (fun x => cnt q b (y*x)*cnt q a x) := by
    refine (integrable_cnt q a).bdd_mul (c := (b:Real))
      ((measurable_cnt q b).comp (measurable_const.mul measurable_id)).aestronglyMeasurable ?_
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold cnt; positivity)]
    unfold cnt idx
    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range b).le
  rw [<- integral_const_mul]
  refine integral_mono_of_nonneg ?_ prod.integrableOn ?_
  . exact Filter.Eventually.of_forall (fun x => mul_nonneg (mul_nonneg pa pb)
      (mul_nonneg (trap_pos _ _) (trap_pos _ _)))
  . apply Filter.Eventually.of_forall
    intro x
    dsimp only
    calc
      _ = (((b:Real)-1)*trap q (y*x)) * (((a:Real)-1)*trap q x) := by ring
      _ <= _ := mul_le_mul (point q (y*x) b hb hq) (point q x a ha hq)
        (mul_nonneg pa (trap_pos _ _)) (by unfold cnt; positivity)

end WindowBound

namespace Boundary
open NumberField IsDedekindDomain
open scoped Classical

abbrev Spec (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (RingOfIntegers K)
abbrev Aut (K L : Type) [Field K] [Field L] [Algebra K L] := AlgEquiv K L L

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]

abbrev Residue (w : Spec L) := HasQuotient.Quotient (RingOfIntegers L) w.asIdeal
noncomputable def rc (w : Spec L) := ringChar (Residue w)
noncomputable def N (w : Spec L) := Ideal.absNorm w.asIdeal

theorem norm_card (v : Spec K) : N v = Nat.card (Residue v) := by
  rw [N, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem rc_prime (w : Spec L) : (rc w).Prime :=
  CharP.char_is_prime (Residue w) (ringChar (Residue w))

theorem card_power (K : Type) [Field K] [NumberField K] [Algebra K L] (w : Spec L) :
    Exists fun f : Nat => 0 < f /\ rc w ^ f = N (w.under (RingOfIntegers K)) := by
  let v := w.under (RingOfIntegers K)
  let B := Residue v
  let _ : Field B := Ideal.Quotient.field v.asIdeal
  let _ : Fintype B := Fintype.ofFinite B
  have natmem : Membership.mem w.asIdeal ((rc w) : RingOfIntegers L) := by
    rw [<- Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero (Residue w) (ringChar (Residue w))
  have nmem : Membership.mem v.asIdeal ((rc w) : RingOfIntegers K) := by
    change Membership.mem (Ideal.under (RingOfIntegers K) w.asIdeal) _
    rw [Ideal.mem_under, map_natCast]
    exact natmem
  let _ : CharP B (rc w) := (CharP.charP_iff_prime_eq_zero (rc_prime w)).mpr (by
    change ((rc w : Nat) : Residue v) = 0
    rw [<- map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
    exact nmem)
  have h := FiniteField.card B (rc w)
  refine Exists.intro _ (And.intro h.choose.pos ?_)
  rw [norm_card, Nat.card_eq_fintype_card]
  exact h.choose_spec.2.symm

variable [Algebra K L] [IsGalois K L]

def above (L : Type) [Field L] [NumberField L] [Algebra K L] (v : Spec K) : Set (Spec L) :=
  Set.preimage (HeightOneSpectrum.under (RingOfIntegers K)) {v}

omit [IsGalois K L] in
theorem above_iff (v : Spec K) (w : Spec L) :
    Membership.mem (above L v) w <-> w.asIdeal.LiesOver v.asIdeal := by
  rw [Ideal.liesOver_iff]
  change w.under (RingOfIntegers K) = v <-> v.asIdeal =
    (w.under (RingOfIntegers K)).asIdeal
  exact Iff.intro (fun h => congrArg HeightOneSpectrum.asIdeal h.symm)
    (fun h => HeightOneSpectrum.asIdeal_injective h.symm)

theorem finite_above (L : Type) [Field L] [NumberField L] [Algebra K L] (v : Spec K) :
    (above L v).Finite := by
  let S := IsDedekindDomain.primesOverFinset v.asIdeal (RingOfIntegers L)
  have le : above L v <= Set.preimage HeightOneSpectrum.asIdeal (S : Set (Ideal (RingOfIntegers L))) := by
    intro w hw
    exact (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot _).mpr
      (And.intro w.isPrime ((above_iff v w).mp hw))
  exact (S.finite_toSet.preimage HeightOneSpectrum.asIdeal_injective.injOn).subset le

theorem above_mass (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (v : Spec K) :
    Nat.card (above L v) *
      (v.asIdeal.ramificationIdxIn (RingOfIntegers L) * v.asIdeal.inertiaDegIn (RingOfIntegers L)) =
        Nat.card (Aut K L) := by
  have eq : (above L v).ncard = (v.asIdeal.primesOver (RingOfIntegers L)).ncard := by
    refine Set.ncard_congr (fun w _ => w.asIdeal)
      (fun w hw => And.intro w.isPrime ((above_iff v w).mp hw))
      (fun a b _ _ h => HeightOneSpectrum.asIdeal_injective h) ?_
    intro P hP
    have hp : P.IsPrime := hP.1
    let _ : P.LiesOver v.asIdeal := hP.2
    let w : Spec L := HeightOneSpectrum.mk P hp
      (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P)
    exact Exists.intro w (Exists.intro ((above_iff v w).mpr hP.2) rfl)
  rw [Nat.card_coe_set_eq, eq]
  exact Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    v.asIdeal (RingOfIntegers L) (Aut K L)

theorem below (v : Spec L) : rc v = N (v.under (RingOfIntegers Rat)) := by
  have h := card_power Rat v
  have dv : Dvd.dvd (rc v) (N (v.under (RingOfIntegers Rat))) := by
    rw [<- h.choose_spec.2]
    exact dvd_pow_self _ h.choose_spec.1.ne'
  exact (Nat.prime_dvd_prime_iff_eq (rc_prime v) (OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1.rat_norm_prime _)).mp dv

noncomputable def cost (Q : Nat) (v : Spec L) : Real :=
  if Q = rc v then Real.log (N v) *
    (v.under (RingOfIntegers Rat)).asIdeal.ramificationIdxIn (RingOfIntegers L)
  else 0

theorem mass (L : Type) [Field L] [NumberField L] [IsGalois Rat L] (Q : Nat)
    (hQ : Q.Prime) :
    Summable (cost (L := L) Q) /\
      tsum (cost (L := L) Q) = (Fintype.card (Aut Rat L):Real)*Real.log Q := by
  have base := OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1.rat_prime Q hQ
  let v := base.choose
  have nv : N v = Q := base.choose_spec.1
  let S := (finite_above L v).toFinset
  have mem (w : Spec L) : Membership.mem S w <-> w.under (RingOfIntegers Rat) = v :=
    (finite_above L v).mem_toFinset
  have outside (w : Spec L) (hw : Not (Membership.mem S w)) : cost Q w = 0 := by
    refine if_neg ?_
    intro h
    exact hw ((mem w).mpr (base.choose_spec.2 _ ((below w).symm.trans h.symm)))
  have few : Summable (cost (L := L) Q) := by
    refine summable_of_hasFiniteSupport (S.finite_toSet.subset ?_)
    intro w hw
    by_contra bad
    exact hw (outside w bad)
  refine And.intro few ?_
  let e := v.asIdeal.ramificationIdxIn (RingOfIntegers L)
  let f := v.asIdeal.inertiaDegIn (RingOfIntegers L)
  have each (w : Spec L) (hw : Membership.mem S w) : cost Q w =
      ((e*f:Nat):Real) * Real.log Q := by
    have eq := (mem w).mp hw
    let _ : w.asIdeal.LiesOver v.asIdeal := (above_iff v w).mp eq
    have deg := Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal (Aut Rat L)
    have logN : Real.log (N w) = (f:Real) * Real.log Q := by
      rw [<- nv]
      unfold N f
      rw [deg, <- Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal, Nat.cast_pow, Real.log_pow]
    have hit : Q = rc w := by rw [below, eq, nv]
    rw [cost, if_pos hit, logN, eq, Nat.cast_mul]
    unfold e
    ring
  have card : S.card = Nat.card (above L v) := by
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_eq_toFinset_card _ (finite_above L v)).symm
  rw [tsum_eq_sum outside, Finset.sum_congr rfl each, Finset.sum_const, nsmul_eq_mul,
    card, <- mul_assoc, <- Nat.cast_mul, show Nat.card (above L v) * (e*f) =
      Nat.card (Aut Rat L) from above_mass L v, Nat.card_eq_fintype_card]

end Boundary

open IsDedekindDomain NumberField
open scoped Classical
theorem OMA.solution : OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1_H1_R1.H4 := by
  intro L _ _ _ g q R Q w a b B pq hq ha hb t W count U A E d
  let fac := ((a:Real)-1)*((b:Real)-1)
  have summ (f : Real -> Real) : Summable (A f) := by
    let d := Module.finrank Int (RingOfIntegers L)
    apply summable_of_hasFiniteSupport
    refine ((Ideal.finite_setOfPred_absNorm_le (S := RingOfIntegers L) ((2^w)^d)).preimage
      HeightOneSpectrum.asIdeal_injective.injOn).subset ?_
    intro v hv
    let B := HasQuotient.Quotient (RingOfIntegers L) v.asIdeal
    let p := ringChar B
    have hp : p.Prime := CharP.char_is_prime B p
    have lt : p <= 2^w := by
      by_contra bad
      apply hv
      unfold A
      dsimp only
      exact if_neg fun h => bad h.2
    have mem : Membership.mem v.asIdeal (p : RingOfIntegers L) := by
      rw [<- Ideal.Quotient.eq_zero_iff_mem, map_natCast]
      exact CharP.cast_eq_zero B p
    have dv := Ideal.absNorm_dvd_absNorm_of_le
      ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr mem)
    rw [Ideal.absNorm_span_natCast] at dv
    exact (Nat.le_of_dvd (Nat.pow_pos hp.pos) dv).trans (Nat.pow_le_pow_left lt d)
  have agree (m : Nat) (y : Real) : (count m y : Real) = WindowBound.cnt q m y := by
    unfold count WindowBound.cnt WindowBound.idx
    apply congrArg (fun s : Finset Nat => (s.card:Real))
    ext i
    constructor
    . intro h
      apply Finset.mem_filter.mpr
      exact Finset.mem_filter.mp h
    . intro h
      apply Finset.mem_filter.mpr
      exact Finset.mem_filter.mp h
  have each (y : Real) : fac * W y <= U y := by
    unfold U
    simp only [agree]
    exact WindowBound.compare q y a b hq ha hb
  have ce : Summable E /\ tsum E = d * Real.log Q := Boundary.mass L Q pq
  rw [(summ U).tsum_add (ce.1.mul_right B), tsum_mul_right, ce.2]
  refine add_le_add ?_ le_rfl
  change fac * tsum (A W) <= tsum (A U)
  rw [<- tsum_mul_left]
  refine Summable.tsum_le_tsum ?_ ((summ W).mul_left fac) (summ U)
  intro v
  dsimp only
  split
  . rw [mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (Real.log_natCast_nonneg _)
    intro j _
    split
    . exact each _
    . rw [mul_zero]
  . rw [mul_zero]
