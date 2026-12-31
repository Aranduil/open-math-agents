import OMAReductions.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1

-- Step wp-grand-riemann-hypothesis.R1.H1.R2.H3.R1.H3
-- Credit: @kimihiro64
/-!
Euler logarithm from the prime ideal powers. We use the Euler product
in the rank-one reduction and differentiate the resulting L-series.
Compare ForMathlib/LFunction/LogSeries.lean and
ForMathlib/LFunction/Dedekind/VonMangoldtFunction.lean in
constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451.
-/

namespace IdealLog
open IsDedekindDomain NumberField Complex LSeries Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

abbrev Place (K : Type) [Field K] [NumberField K] :=
  HeightOneSpectrum (RingOfIntegers K)

noncomputable def pn (v : Place K) : Nat := Ideal.absNorm v.asIdeal

theorem gt (v : Place K) : 1 < pn v :=
  OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2.norm_gt_one v

noncomputable def index (x : Prod (Place K) Nat) : Nat := pn x.1 ^ (x.2 + 1)

noncomputable def base (K : Type) [Field K] [NumberField K] (n : Nat) : Real :=
  tsum fun v : Place K =>
    if Exists fun j : Nat => 0 < j /\ pn v ^ j = n then Real.log (pn v) else 0

noncomputable def coeff (K : Type) [Field K] [NumberField K] (n : Nat) : Complex :=
  (base K n : Complex) / log n

noncomputable def packet (s : Complex) (x : Prod (Place K) Nat) : Complex :=
  (index x : Complex) ^ (-s) / ((x.2 + 1 : Nat) : Complex)

theorem inj : Function.Injective (fun x : Prod (Place K) Nat => x.1.asIdeal ^ (x.2 + 1)) := by
  intro x y e
  have eq : x.1 = y.1 := by
    apply HeightOneSpectrum.asIdeal_injective
    have r := congrArg Ideal.radical e
    simpa only [Ideal.radical_pow _ (Nat.succ_ne_zero _), x.1.isPrime.radical,
      y.1.isPrime.radical] using r
  have nv := congrArg Ideal.absNorm e
  simp only [map_pow] at nv
  rw [eq] at nv
  exact Prod.ext eq (Nat.succ.inj (Nat.pow_right_injective (gt y.1) nv))

-- The ideal-sum argument in the parent reduction is private.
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

theorem packet_summable (K : Type) [Field K] [NumberField K]
    (s : Complex) (hs : 1 < s.re) : Summable (packet (K := K) s) := by
  have hi := ideal_sum K s hs
  refine (hi.summable.norm.comp_injective (inj (K := K))).of_norm_bounded fun x => ?_
  simp only [Function.comp_apply, packet, norm_div, norm_natCast, map_pow, index, pn]
  exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_pos x.2)

private theorem coeff_div (v : Place K) (k : Nat) (s : Complex) :
    packet s (v, k) =
      (Real.log (pn v) : Complex) / log (index (v,k) : Complex) /
        ((index (v,k) : Complex) ^ s) := by
  have hl : 0 < Real.log (pn v) := Real.log_pos (by exact_mod_cast gt v)
  have hn : Not ((Real.log (pn v) : Complex) = 0) := ofReal_ne_zero.mpr hl.ne'
  have hp : log (index (v,k) : Complex) =
      ((k + 1 : Nat) : Complex) * (Real.log (pn v) : Complex) := by
    rw [<- natCast_log]
    simp only [index, Nat.cast_pow, Real.log_pow, ofReal_mul, ofReal_natCast]
  have hj : Not (((k + 1 : Nat) : Complex) = 0) :=
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [hp]
  unfold packet
  rw [cpow_neg]
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

theorem fiber (s : Complex) (v : Place K) (n : Nat) :
    (tsum fun k : Nat => if index (v,k) = n then packet s (v,k) else 0) =
      ((if Exists fun j : Nat => 0 < j /\ pn v ^ j = n then
        Real.log (pn v) else 0 : Real) : Complex) / log n / ((n : Complex) ^ s) := by
  by_cases ex : Exists fun j : Nat => 0 < j /\ pn v ^ j = n
  . let k := ex.choose - 1
    have hk : index (v,k) = n := by
      change pn v ^ (ex.choose - 1 + 1) = n
      rw [Nat.sub_add_cancel ex.choose_spec.1, ex.choose_spec.2]
    rw [if_pos ex, tsum_eq_single k, if_pos hk, coeff_div, hk]
    intro i hi
    exact if_neg (fun he => hi (Nat.succ.inj (Nat.pow_right_injective
      (gt v) (he.trans hk.symm))))
  . have each (i : Nat) : Not (index (v,i) = n) :=
      fun h => ex (Exists.intro (i + 1) (And.intro (Nat.succ_pos _) h))
    simp [each, ex]

theorem grouped (K : Type) [Field K] [NumberField K] (s : Complex) (hs : 1 < s.re) :
    HasSum (term (coeff K) s) (tsum (packet (K := K) s)) := by
  have h := packet_summable K s hs
  have nz := ne_zero_of_re_pos (one_pos.trans hs)
  have hsum := h.hasSum.tsum_fiberwise index
  refine hsum.congr_fun fun n => ?_
  let A : Set (Prod (Place K) Nat) := Set.preimage index {n}
  rw [tsum_subtype, (h.indicator A).tsum_prod, term_of_ne_zero' nz]
  unfold coeff base
  rw [ofReal_tsum, <- tsum_div_const, <- tsum_div_const]
  refine tsum_congr fun v => ?_
  symm
  simpa only [A, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff] using fiber s v n

private theorem lt_one (s : Complex) (hs : 1 < s.re) (v : Place K) :
    Norm.norm ((pn v : Complex) ^ (-s)) < 1 := by
  rw [norm_natCast_cpow_of_pos (one_pos.trans (gt v)), neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast gt v) (by linarith)

theorem by_place (s : Complex) (hs : 1 < s.re) (v : Place K) :
    HasSum (fun k : Nat => packet s (v,k)) (-log (1 - (pn v : Complex) ^ (-s))) := by
  refine (hasSum_taylorSeries_neg_log' (lt_one s hs v)).congr_fun ?_
  intro k
  unfold packet index
  simp only [Nat.cast_pow]
  rw [<- natCast_cpow_natCast_mul, cpow_nat_mul, Nat.cast_add, Nat.cast_one]

theorem euler_log (K : Type) [Field K] [NumberField K] (s : Complex) (hs : 1 < s.re) :
    dedekindZeta K s = exp (LSeries (coeff K) s) := by
  have h := (packet_summable K s hs).hasSum.prod_fiberwise (by_place s hs)
  have e := OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2.dedekind_product K s hs
  rw [show LSeries (coeff K) s = tsum (packet (K := K) s) from (grouped K s hs).tsum_eq]
  refine e.unique (h.cexp.congr_fun ?_)
  intro v
  have nz : Not (1 - (pn v : Complex) ^ (-s) = 0) := by
    intro eq
    have le := lt_one s hs v
    rw [<- sub_eq_zero.mp eq, norm_one] at le
    exact (lt_irrefl _ le)
  simp only [Function.comp_apply, exp_neg, exp_log nz]
  rfl

theorem coeff_one (K : Type) [Field K] [NumberField K] : base K 1 = 0 := by
  have no (v : Place K) : Not (Exists fun j : Nat => 0 < j /\ pn v ^ j = 1) := by
    intro ex
    exact (Nat.one_lt_pow ex.choose_spec.1.ne' (gt v)).ne' ex.choose_spec.2
  simp only [base, if_neg (no _), tsum_zero]

theorem derivative (K : Type) [Field K] [NumberField K] (s : Complex) (hs : 1 < s.re) :
    LSeries (fun n => (base K n : Complex)) s = -logDeriv (dedekindZeta K) s := by
  have bound := abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (f := coeff K)
    (x := 1) (fun y hy => (grouped K y hy).summable)
  have agree {n : Nat} (hn : Not (n = 0)) :
      logMul (coeff K) n = (base K n : Complex) := by
    by_cases hn1 : n = 1
    . simp [hn1, logMul, coeff, coeff_one]
    have pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have nz : Not (log (n : Complex) = 0) := by
      rw [<- natCast_log]
      exact ofReal_ne_zero.mpr pos.ne'
    unfold logMul coeff
    field_simp
  have near : Filter.EventuallyEq (nhds s) (dedekindZeta K)
      (fun z => exp (LSeries (coeff K) z)) := by
    have reg : IsOpen {z : Complex | 1 < z.re} := isOpen_lt continuous_const continuous_re
    exact Filter.Eventually.mono (reg.mem_nhds hs) (fun z hz => euler_log K z hz)
  have hd := (LSeries_hasDerivAt (s := s) (bound.trans_lt (by exact_mod_cast hs))).cexp
  have hn := exp_ne_zero (LSeries (coeff K) s)
  rw [logDeriv_apply, (hd.congr_of_eventuallyEq near).deriv, euler_log K s hs,
    LSeries_congr agree]
  field_simp

end IdealLog

theorem OMA.solution : OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1.H3 := by
  intro K _ _ b s hs
  exact IdealLog.derivative K s hs
