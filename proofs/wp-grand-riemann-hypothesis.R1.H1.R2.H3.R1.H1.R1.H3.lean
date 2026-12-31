import OMAReductions.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1_H1_R1

-- Step wp-grand-riemann-hypothesis.R1.H1.R2.H3.R1.H1.R1.H3
-- Credit: @kimihiro64
/-!
Reindex the rough Frobenius sum by prime ideals and strictly positive
powers of their residue characteristics. We keep the action condition,
including at ramified primes, and never choose a Frobenius representative.
Compare ForMathlib/LFunction/Artin/PrimeSums.lean at constantterm/gln
9924a353b78b2920c20fdf585ae0e302d6206451.
-/

namespace PrimeCut
open IsDedekindDomain NumberField MeasureTheory Set
open scoped Classical

noncomputable def trap (q x : Real) : Real :=
  8 * volume.real {l : Real | 1 < l /\ l <= 9 / 8 /\ l < x /\ x <= q * l}

noncomputable def corr (q y : Real) : Real :=
  integral (volume.restrict (Ioi (0 : Real))) (fun x => trap q (y * x) * trap q x)

private theorem trap_support {q y : Real} (hq : 1 < q) (hne : Not (trap q y = 0)) :
    1 < y /\ y <= 2 * q := by
  have hex := nonempty_of_measureReal_ne_zero (right_ne_zero_of_mul hne)
  have ht := hex.choose_spec
  exact And.intro (lt_trans ht.1 ht.2.2.1)
    (ht.2.2.2.trans (by nlinarith [ht.2.1]))

private theorem corr_support {q y : Real} (hq : 1 < q) (hne : Not (corr q y = 0)) :
    y <= 2 * q := by
  have h := exists_ne_zero_of_integral_ne_zero hne
  have hm := trap_support hq (left_ne_zero_of_mul h.choose_spec)
  have h1 := (trap_support hq (right_ne_zero_of_mul h.choose_spec)).1
  have hy := pos_of_mul_pos_left (one_pos.trans hm.1) (one_pos.trans h1).le
  exact (le_mul_of_one_le_right hy.le h1.le).trans hm.2


abbrev Spec (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (RingOfIntegers L)

variable {L : Type} [Field L] [NumberField L]

abbrev Residue (w : Spec L) := HasQuotient.Quotient (RingOfIntegers L) w.asIdeal
noncomputable def rc (w : Spec L) := ringChar (Residue w)
noncomputable def N (w : Spec L) := Ideal.absNorm w.asIdeal

def Hit (p n : Nat) : Prop := Exists fun i : Nat => 0 < i /\ p ^ i = n

theorem rc_prime (w : Spec L) : (rc w).Prime :=
  CharP.char_is_prime (Residue w) (ringChar (Residue w))

def Acts (g : AlgEquiv Rat L L) (v : Spec L) (n : Nat) : Prop :=
  forall x : RingOfIntegers L, Membership.mem v.asIdeal (SMul.smul g x - x ^ n)

noncomputable def term (g : AlgEquiv Rat L L) (n : Nat) (v : Spec L) : Real :=
  if Hit (rc v) n /\ Acts g v n then Real.log (N v) else 0

noncomputable def frob (g : AlgEquiv Rat L L) (n : Nat) := tsum (term g n)

noncomputable def S (q : Real) (Q : Nat) (g : AlgEquiv Rat L L) (u : Real) :=
  tsum fun n : Nat => (compl (Nat.smoothNumbers (Q+1))).indicator (frob g) n *
    corr q (n / Real.exp u)

noncomputable def piece (q : Real) (Q : Nat) (g : AlgEquiv Rat L L)
    (u : Real) (n : Nat) (v : Spec L) :=
  if Membership.mem (Nat.smoothNumbers (Q+1)) n then (0 : Real)
  else term g n v * corr q (n / Real.exp u)

theorem summable_term (g : AlgEquiv Rat L L) (n : Nat) : Summable (term g n) := by
  let d := Module.finrank Int (RingOfIntegers L)
  apply summable_of_hasFiniteSupport
  refine ((Ideal.finite_setOfPred_absNorm_le (S := RingOfIntegers L) (n ^ d)).preimage
    HeightOneSpectrum.asIdeal_injective.injOn).subset ?_
  intro v hv
  change Not (term g n v = 0) at hv
  have hit : Hit (rc v) n := by
    by_contra bad
    exact hv (if_neg fun h => bad h.1)
  have lt := (Nat.le_self_pow hit.choose_spec.1.ne' (rc v)).trans_eq hit.choose_spec.2
  have mem : Membership.mem v.asIdeal ((rc v) : RingOfIntegers L) := by
    rw [<- Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero (Residue v) (ringChar (Residue v))
  have dv := Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr mem)
  rw [Ideal.absNorm_span_natCast] at dv
  exact (Nat.le_of_dvd (Nat.pow_pos (rc_prime v).pos) dv).trans (Nat.pow_le_pow_left lt d)

theorem rows (q : Real) (Q : Nat) (g : AlgEquiv Rat L L) (u : Real) :
    S q Q g u = tsum fun n : Nat => tsum (piece q Q g u n) := by
  refine tsum_congr fun n => ?_
  by_cases hn : Membership.mem (Nat.smoothNumbers (Q+1)) n
  . unfold piece
    simp [hn]
  . unfold piece
    simp [hn, frob, tsum_mul_right]

theorem cap (q u : Real) (hq : 2 <= q) (n : Nat)
    (hne : Not (corr q (n / Real.exp u) = 0)) :
    (n : Real) <= 2*q*Real.exp u := by
  have h := corr_support (by linarith : 1 < q) hne
  have hp := Real.exp_pos u
  field_simp at h
  linarith only [h]

theorem early (q : Real) (Q : Nat) (hq : 2 <= q) (hQ : (2*q)^2 <= Q)
    (g : AlgEquiv Rat L L) (u : Real) (hu : u <= 0) : S q Q g u = 0 := by
  have zero (n : Nat) (v : Spec L) : piece q Q g u n v = 0 := by
    by_cases he : Hit (rc v) n
    . have pos : 0 < n := by rw [<- he.choose_spec.2]; exact Nat.pow_pos (rc_prime v).pos
      by_cases hw : corr q (n / Real.exp u) = 0
      . simp [piece, hw]
      have lim : (n : Real) <= Q := by
        nlinarith [cap q u hq n hw, Real.exp_le_one_iff.mpr hu]
      have sm := Nat.mem_smoothNumbers_of_lt pos
        (Nat.lt_succ_of_le (show n <= Q by exact_mod_cast lim))
      exact if_pos sm
    . simp [piece, term, he]
  rw [rows]
  simp only [funext (zero _), tsum_zero]

theorem smooth_power (p Q j : Nat) (hp : p.Prime) (hj : 0 < j) :
    Membership.mem (Nat.smoothNumbers (Q+1)) (p ^ j) <-> p <= Q := by
  rw [Nat.mem_smoothNumbers']
  constructor
  . intro h
    exact Nat.le_of_lt_succ (h p hp (dvd_pow_self _ hj.ne'))
  . intro le b hb div
    have eq := (Nat.prime_dvd_prime_iff_eq hb hp).mp (hb.dvd_of_dvd_pow div)
    rw [eq]
    exact Nat.lt_succ_of_le le

noncomputable def column (q : Real) (Q : Nat) (g : AlgEquiv Rat L L)
    (u : Real) (w : Nat) (v : Spec L) : Real :=
  if Q < rc v /\ rc v <= 2^w then Real.log (N v) *
    (Finset.range w).sum (fun j =>
      let n := rc v ^ (j+1)
      if Acts g v n then corr q (n / Real.exp u) else 0)
  else 0

theorem by_place (q : Real) (Q : Nat) (g : AlgEquiv Rat L L) (u : Real) (w : Nat)
    (hq : 2 <= q) (wide : 2*q*Real.exp u <= 2^w) (v : Spec L) :
    (tsum fun n : Nat => piece q Q g u n v) = column q Q g u w v := by
  let p := rc v
  have hp : p.Prime := rc_prime v
  let f (j : Nat) := p ^ (j+1)
  have support (n : Nat) (hn : Not (piece q Q g u n v = 0)) :
      (Q < p /\ p <= 2^w) /\ Membership.mem ((Finset.range w).image f) n := by
    have hm : Not (Membership.mem (Nat.smoothNumbers (Q+1)) n) := fun h => hn (if_pos h)
    have ok : Hit p n := by
      by_contra bad
      exact hn (by rw [piece, if_neg hm, term, if_neg (fun t => bad t.1), zero_mul])
    have good : Not (corr q (n / Real.exp u) = 0) := by
      intro zero
      exact hn (by simp [piece, zero])
    have le : n <= 2^w := by exact_mod_cast (cap q u hq n good).trans wide
    let i := ok.choose
    have hi : 0 < i := ok.choose_spec.1
    have eq : p ^ i = n := ok.choose_spec.2
    have gt : Q < p := lt_of_not_ge (fun h => hm (by
      rw [<- eq]; exact (smooth_power p Q i hp hi).mpr h))
    have low : p <= 2^w := (Nat.le_self_pow hi.ne' p).trans (eq.le.trans le)
    have ix : i <= w := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left hp.two_le i).trans (eq.le.trans le))
    exact And.intro (And.intro gt low) (Finset.mem_image.mpr
      (Exists.intro (i-1) (And.intro (Finset.mem_range.mpr (by omega))
        (by unfold f; rw [Nat.sub_add_cancel hi, eq]))))
  by_cases cond : Q < p /\ p <= 2^w
  . have inj : Function.Injective f := fun _ _ h =>
      Nat.succ.inj (Nat.pow_right_injective hp.two_le h)
    have cut : (tsum fun n => piece q Q g u n v) =
        ((Finset.range w).image f).sum (fun n => piece q Q g u n v) :=
      tsum_eq_sum fun n hn => by
        by_contra h
        exact hn (support n h).2
    rw [cut, Finset.sum_image inj.injOn, column, if_pos cond, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hit : Hit p (f j) := Exists.intro (j+1) (And.intro (Nat.succ_pos _) rfl)
    have rough : Not (Membership.mem (Nat.smoothNumbers (Q+1)) (f j)) := fun h =>
      cond.1.not_ge ((smooth_power p Q (j+1) hp (Nat.succ_pos _)).mp h)
    rw [piece, if_neg rough, term]
    dsimp only
    by_cases act : Acts g v (f j)
    . rw [if_pos (And.intro hit act), if_pos act]
    . rw [if_neg (fun e => act e.2), if_neg act, zero_mul, mul_zero]
  . have zero (n : Nat) : piece q Q g u n v = 0 := by
      by_contra h
      exact cond (support n h).1
    rw [column, if_neg cond]
    simp only [zero, tsum_zero]

theorem regroup (q : Real) (Q : Nat) (g : AlgEquiv Rat L L) (u : Real) (w : Nat)
    (hq : 2 <= q) (wide : 2*q*Real.exp u <= 2^w) :
    S q Q g u = tsum (column q Q g u w) := by
  let T := Finset.Iic (2^w : Nat)
  have outside (n : Nat) (hn : Not (Membership.mem T n)) (v : Spec L) :
      piece q Q g u n v = 0 := by
    have zero : corr q (n / Real.exp u) = 0 := by
      by_contra h
      exact hn (Finset.mem_Iic.mpr (by exact_mod_cast (cap q u hq n h).trans wide))
    simp [piece, zero]
  have summ (n : Nat) (_ : Membership.mem T n) : Summable (piece q Q g u n) := by
    by_cases sm : Membership.mem (Nat.smoothNumbers (Q+1)) n
    . unfold piece
      simp [sm]
    . unfold piece
      simpa only [if_neg sm] using
        (summable_term g n).mul_right (corr q (n / Real.exp u))
  rw [rows]
  calc
    _ = T.sum (fun n => tsum (piece q Q g u n)) :=
      tsum_eq_sum fun n hn => by rw [funext (outside n hn), tsum_zero]
    _ = tsum (fun v => T.sum (fun n => piece q Q g u n v)) :=
      (Summable.tsum_finsetSum summ).symm
    _ = _ := tsum_congr fun v =>
      (tsum_eq_sum (s := T) (f := fun n => piece q Q g u n v)
        (fun n hn => outside n hn v)).symm.trans (by_place q Q g u w hq wide v)

end PrimeCut

theorem OMA.solution : OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1_H1_R1.H3 := by
  intro L _ _ F q Q hq hQ t W S g
  exact And.intro (PrimeCut.early q Q hq hQ g)
    (fun u w hw => PrimeCut.regroup q Q g u w hq hw)
