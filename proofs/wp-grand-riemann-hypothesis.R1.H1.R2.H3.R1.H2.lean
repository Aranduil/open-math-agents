import OMAReductions.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1

-- Step wp-grand-riemann-hypothesis.R1.H1.R2.H3.R1.H2
-- Credit: @kimihiro64
/-!
Frobenius trace with ramification. Adapted from
ForMathlib/LFunction/Artin/Frobenius.lean and
ForMathlib/NumberField/Order.lean in constantterm/gln at
9924a353b78b2920c20fdf585ae0e302d6206451.
-/

namespace FieldTrace
open NumberField IsDedekindDomain
open scoped Classical

abbrev Spec (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (RingOfIntegers K)
abbrev Aut (K L : Type) [Field K] [Field L] [Algebra K L] := AlgEquiv K L L

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]

abbrev Residue (w : Spec L) := HasQuotient.Quotient (RingOfIntegers L) w.asIdeal
noncomputable def rc (w : Spec L) := ringChar (Residue w)
noncomputable def N (w : Spec L) := Ideal.absNorm w.asIdeal

def Hit (p n : Nat) : Prop := Exists fun i : Nat => 0 < i /\ p ^ i = n

theorem norm_pos (v : Spec K) : 1 < N v :=
  OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2.norm_gt_one v

theorem norm_card (v : Spec K) : N v = Nat.card (Residue v) := by
  rw [N, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem rc_prime (w : Spec L) : (rc w).Prime :=
  CharP.char_is_prime (Residue w) (ringChar (Residue w))

variable [Algebra K L] [IsGalois K L]

def Acts (g : Aut K L) (n : Nat) (w : Spec L) : Prop :=
  forall x : RingOfIntegers L, Membership.mem w.asIdeal (HSMul.hSMul g x - x ^ n)

omit [NumberField K] [IsGalois K L] in
theorem acts_pow {w : Spec L} {g : Aut K L} {n : Nat} (h : Acts g n w)
    (j : Nat) : Acts (g ^ j) (n ^ j) w := by
  intro x
  unfold Acts at h
  simp only [<- Ideal.Quotient.eq] at h
  simp only [<- Ideal.Quotient.eq]
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_smul, h, map_pow, ih, <- map_pow, <- pow_mul, pow_succ]

theorem power_divides {q f j : Nat} (hq : 1 < q)
    (h : Dvd.dvd (q ^ f - 1) (q ^ j - 1)) : Dvd.dvd f j := by
  have e := Nat.mod_eq_zero_of_dvd h
  rw [Nat.pow_sub_one_mod_pow_sub_one] at e
  apply Nat.dvd_of_mod_eq_zero
  by_contra nz
  have := Nat.one_lt_pow nz hq
  omega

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

theorem hit_iff {g : Aut K L} {w : Spec L} {n : Nat} (act : Acts g n w) :
    Hit (rc w) n <-> Hit (N (w.under (RingOfIntegers K))) n := by
  let v := w.under (RingOfIntegers K)
  have h := card_power K w
  let f := h.choose
  have hf : 0 < f := h.choose_spec.1
  have key : rc w ^ f = N v := h.choose_spec.2
  constructor
  . intro hn
    let j := hn.choose
    have hj : 0 < j := hn.choose_spec.1
    have nj : rc w ^ j = n := hn.choose_spec.2
    let B := Residue v
    let _ : Field B := Ideal.Quotient.field v.asIdeal
    let _ : Fintype B := Fintype.ofFinite B
    have pow_eq (x : B) : x ^ n = x := by
      have z := Ideal.Quotient.mk_surjective (I := v.asIdeal) x
      rw [<- z.choose_spec, <- map_pow, eq_comm, Ideal.Quotient.eq]
      change Membership.mem (Ideal.under (RingOfIntegers K) w.asIdeal) _
      rw [Ideal.mem_under, map_sub, map_pow]
      simpa only [smul_algebraMap] using act
        (algebraMap (RingOfIntegers K) (RingOfIntegers L) z.choose)
    have dvd := (FiniteField.forall_pow_eq_one_iff B (n - 1)).mp (fun x => by
      have pos : 1 <= n := by rw [<- nj]; exact Nat.one_le_pow j _ (rc_prime w).pos
      rw [pow_sub x pos, pow_one, mul_inv_eq_one]
      exact Units.ext (pow_eq x.val))
    have norm_eq : Fintype.card B = rc w ^ f := by
      rw [Fintype.card_eq_nat_card, key, norm_card]
    rw [norm_eq, <- nj] at dvd
    have div := power_divides (rc_prime w).one_lt dvd
    have dj : j = f * div.choose := div.choose_spec
    refine Exists.intro div.choose (And.intro ?_ ?_)
    . by_contra! bad
      have z : div.choose = 0 := by omega
      rw [z, mul_zero] at dj
      omega
    . change N v ^ div.choose = n
      rw [<- key, <- pow_mul, <- dj, nj]
  . intro hn
    refine Exists.intro (f * hn.choose) (And.intro (Nat.mul_pos hf hn.choose_spec.1) ?_)
    rw [pow_mul, key]
    exact hn.choose_spec.2

theorem count_at (K : Type) [Field K] [NumberField K] [Algebra K L] [IsGalois K L]
    (w : Spec L) (n : Nat) (hn : Hit (N (w.under (RingOfIntegers K))) n) :
    (Finset.univ.filter (fun g : Aut K L => Acts g n w)).card =
      (w.under (RingOfIntegers K)).asIdeal.ramificationIdxIn (RingOfIntegers L) := by
  let v := w.under (RingOfIntegers K)
  let G := Aut K L
  let I := w.asIdeal.inertia G
  let _ : w.asIdeal.LiesOver v.asIdeal := (Ideal.liesOver_iff _ _).mpr rfl
  have root := IsArithFrobAt.exists_of_isInvariant (RingOfIntegers K) G w.asIdeal
  have first : Acts root.choose (N v) w := by
    rw [norm_card]
    exact root.choose_spec
  let phi := root.choose ^ hn.choose
  have hg : Acts phi n w := by
    rw [<- hn.choose_spec.2]
    exact acts_pow first _
  have same (g : G) : Acts (g * phi) n w <-> Membership.mem I g := by
    change Acts (g * phi) n w <-> forall x : RingOfIntegers L,
      Membership.mem w.asIdeal (HSMul.hSMul g x - x)
    rw [(MulAction.surjective phi).forall]
    unfold Acts at hg
    unfold Acts
    simp only [<- Ideal.Quotient.eq] at hg
    simp only [<- Ideal.Quotient.eq]
    simp only [mul_smul, hg]
  let U := Finset.univ.filter (fun g : G => Membership.mem I g)
  have card : U.card = Nat.card I := by
    rw [Nat.card_eq_fintype_card]
    have hsum : U.sum (fun _ => (1 : Nat)) = Finset.univ.sum (fun _ : I => (1 : Nat)) :=
      Finset.sum_subtype U (p := fun g => Membership.mem I g) (by simp [U]) (fun _ => 1)
    simpa using hsum
  have hcard := Ideal.card_inertia_eq_ramificationIdxIn (G := G) v.asIdeal w.asIdeal
  refine Eq.trans ?_ (card.trans hcard)
  symm
  exact Finset.card_equiv (Equiv.mulRight phi) (by simp [U, same])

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

noncomputable def term (g : Aut K L) (n : Nat) (w : Spec L) : Real :=
  if Hit (rc w) n /\ Acts g n w then Real.log (N w) else 0

theorem finite_term (g : Aut K L) (n : Nat) : Summable (term g n) := by
  let S := {v : Spec K | Hit (N v) n}
  have small : S.Finite := by
    refine ((Ideal.finite_setOfPred_absNorm_le (S := RingOfIntegers K) n).preimage
      HeightOneSpectrum.asIdeal_injective.injOn).subset ?_
    intro v hv
    change N v <= n
    change Hit (N v) n at hv
    have le := Nat.le_self_pow hv.choose_spec.1.ne' (N v)
    exact le.trans_eq hv.choose_spec.2
  have support := small.biUnion (fun v _ => finite_above L v)
  apply summable_of_hasFiniteSupport
  refine support.subset ?_
  intro w hw
  change Not (term g n w = 0) at hw
  have ok : Hit (rc w) n /\ Acts g n w := by
    by_contra bad
    exact hw (if_neg bad)
  exact Set.mem_biUnion ((hit_iff ok.2).mp ok.1) (show Membership.mem
    (above L (w.under (RingOfIntegers K))) w from rfl)

theorem one_above (K : Type) [Field K] [NumberField K] [Algebra K L] [IsGalois K L]
    (w : Spec L) (n : Nat) :
    let v := w.under (RingOfIntegers K)
    Finset.univ.sum (fun g : Aut K L => term g n w) =
      ((v.asIdeal.ramificationIdxIn (RingOfIntegers L) *
        v.asIdeal.inertiaDegIn (RingOfIntegers L) : Nat) : Real) *
      (if Hit (N v) n then Real.log (N v) else 0) := by
  intro v
  let _ : w.asIdeal.LiesOver v.asIdeal := (Ideal.liesOver_iff _ _).mpr rfl
  have deg := Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal (Aut K L)
  have ul : Real.log (N w) =
      (v.asIdeal.inertiaDegIn (RingOfIntegers L) : Real) * Real.log (N v) := by
    unfold N
    rw [deg, <- Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal, Nat.cast_pow, Real.log_pow]
  by_cases hn : Hit (N v) n
  . have eq (g : Aut K L) : term g n w = if Acts g n w then Real.log (N w) else 0 := by
      by_cases act : Acts g n w
      . have hr := (hit_iff act).mpr hn
        simp [term, hr, act]
      . simp [term, act]
    simp only [eq, if_pos hn, <- Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, count_at K w n hn, ul, Nat.cast_mul, mul_assoc]
    rfl
  . have zero (g : Aut K L) : term g n w = 0 :=
      if_neg (fun h => hn ((hit_iff h.2).mp h.1))
    simp [zero, hn]

theorem count_over (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (v : Spec K) (n : Nat) :
    (tsum fun w : above L v => Finset.univ.sum (fun g : Aut K L => term g n w.val)) =
      (Fintype.card (Aut K L) : Real) * (if Hit (N v) n then Real.log (N v) else 0) := by
  let _ : Fintype (above L v) := (finite_above L v).fintype
  have packet (w : above L v) : Finset.univ.sum (fun g : Aut K L => term g n w.val) =
      ((v.asIdeal.ramificationIdxIn (RingOfIntegers L) *
        v.asIdeal.inertiaDegIn (RingOfIntegers L) : Nat) : Real) *
      (if Hit (N v) n then Real.log (N v) else 0) := by
    have ht := one_above K w.val n
    dsimp only at ht
    rw [show w.val.under (RingOfIntegers K) = v from w.property] at ht
    exact ht
  rw [tsum_congr packet, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    <- mul_assoc, Fintype.card_eq_nat_card, <- Nat.cast_mul, above_mass, Fintype.card_eq_nat_card]

theorem full_trace : OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1.H2 := by
  intro K L _ _ _ _ _ _ F b n
  change Finset.univ.sum (fun g : Aut K L => tsum (term g n)) =
    (Fintype.card (Aut K L) : Real) * tsum (fun v : Spec K =>
      if Hit (N v) n then Real.log (N v) else 0)
  have h (g : Aut K L) (_ : Membership.mem Finset.univ g) := finite_term g n
  let psi (w : Spec L) := Finset.univ.sum (fun g : Aut K L => term g n w)
  have conv : Summable psi := summable_sum h
  rw [<- Summable.tsum_finsetSum h, <- tsum_mul_left]
  have t := conv.hasSum.tsum_fiberwise (HeightOneSpectrum.under (RingOfIntegers K))
  exact t.tsum_eq.symm.trans (tsum_congr (fun v => count_over L v n))

end FieldTrace

theorem OMA.solution : OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1.H2 := by
  exact FieldTrace.full_trace
