import OMAReductions.R_oeis_a234615_R1_H3_R1_H2_R1

/-!
# Strict partition counts via a weighted carry bound

For a subset with sum at most 4096 the weight exp(-sum/64) is at
least exp(-64). The total weight is at most exp(64), independently
of the size of the ambient set. Thus 192 bits per coefficient
suffice, even for the two large arguments 2819 and 4079.

The subset bijection, digit extraction, primality and rank checks
adapt the preceding interval proof, with new data and a smaller
radix justified by the weight estimate.
-- Credit: @Genbox, @Bondyboy2001 and @Jwolf52
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/850fa185fce3cf1701e8082355e1313e8d7600fd/proofs/oeis-a234615.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a000009.R3.lean
-/

namespace StrictSplits
open OMA.S_oeis_a234615 Finset

private def radix : ℕ := 2^192

private def packed : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let s := packed k
    (s + (s <<< (192*(k+1)))) &&& (2^(192*4080)-1)

private def digit (i : ℕ) := (packed 4079 >>> (192*i)) % radix

private noncomputable def weight : ℝ := Real.exp (-(1/64))

private lemma geoBound (k : ℕ) :
    (∑ i ∈ Icc 1 k, weight^i) + 64*weight^k ≤ 64 := by
  have w : 65*weight ≤ 64 := by
    rw [weight,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (1/64)]
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_left w (pow_nonneg (show 0 ≤ weight from (Real.exp_pos _).le) k)
    change weight^k * (65*weight) ≤ weight^k * 64 at h
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ]
    linarith

private lemma expBound : Real.exp 128 < (2:ℝ)^192 := by
  have h : Real.exp 2 < (2:ℝ)^3 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  calc
    _ = Real.exp 2 ^ 64 := by rw [← Real.exp_nat_mul]; norm_num
    _ < ((2:ℝ)^3)^64 := pow_lt_pow_left₀ h (Real.exp_pos _).le (by decide)
    _ = _ := by rw [← pow_mul]

-- This is a bound on all relevant subsets together.
theorem smallSubsets (k : ℕ) :
    ((Icc 1 k).powerset.filter (fun s : Finset ℕ => (∑ i ∈ s, i) ≤ 4096)).card < 2^192 := by
  let S := (Icc 1 k).powerset.filter (fun s : Finset ℕ => (∑ i ∈ s, i) ≤ 4096)
  have pos : 0 < weight := Real.exp_pos _
  have h : (S.card : ℝ)*Real.exp (-64) ≤ Real.exp 64 := by
    calc
      _ = ∑ _s ∈ S, Real.exp (-64) := by simp
      _ ≤ ∑ s ∈ S, ∏ i ∈ s, weight^i := by
        refine Finset.sum_le_sum fun s hs => ?_
        have lim : (∑ i ∈ s, i) ≤ 4096 := (mem_filter.mp hs).2
        have l : (((∑ i ∈ s, i) : ℕ) : ℝ) ≤ 4096 := by exact_mod_cast lim
        rw [Finset.prod_pow_eq_pow_sum, weight, ← Real.exp_nat_mul,Real.exp_le_exp]
        linarith
      _ ≤ ∑ s ∈ (Icc 1 k).powerset, ∏ i ∈ s, weight^i := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun s _ _ => Finset.prod_nonneg (fun _ _ => pow_nonneg pos.le _))
      _ = ∏ i ∈ Icc 1 k, (1+weight^i) := (Finset.prod_one_add _).symm
      _ ≤ ∏ i ∈ Icc 1 k, Real.exp (weight^i) := by
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
        rw [add_comm]
        exact Real.add_one_le_exp _
      _ ≤ Real.exp 64 := by
        rw [← Real.exp_sum, Real.exp_le_exp]
        linarith [geoBound k, pow_nonneg pos.le k]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add,
    show (64:ℝ) + 64 = 128 by norm_num] at h
  have h' := h.trans_lt expBound
  change S.card < 2^192
  exact_mod_cast h'
private theorem readCoeff {α : Type} (s : Finset α) (w : α → ℕ)
    {b n : ℕ} (hb : 1 < b) (hs : (s.filter (fun x => w x ≤ 4096)).card < b)
    (hn : 0 < n) (hu : n ≤ 4096) :
    (∑ x ∈ s, b ^ w x) / b ^ n % b = (s.filter (fun x => w x = n)).card := by
  let lo := fun x => if w x < n then b ^ w x else 0
  let hi := fun x => if w x < n then 0 else b ^ (w x - n)
  have bp : 0 < b := by omega
  have splitSum : (∑ x ∈ s, b ^ w x) =
      (∑ x ∈ s, lo x) + b ^ n * (∑ x ∈ s, hi x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : w x < n
    · simp [lo, hi, h]
    · simp only [lo, hi, if_neg h, zero_add, ← Nat.pow_add, Nat.add_sub_of_le (not_lt.mp h)]
  have small : (∑ x ∈ s, lo x) < b ^ n := by
    calc
      _ ≤ ∑ x ∈ s, if w x ≤ 4096 then b ^ (n-1) else 0 := by
        refine Finset.sum_le_sum fun x _ => ?_
        unfold lo
        by_cases hx : w x < n
        · rw [if_pos hx,if_pos (by omega : w x ≤ 4096)]
          exact Nat.pow_le_pow_right bp (by omega)
        · rw [if_neg hx]; exact Nat.zero_le _
      _ = (s.filter (fun x => w x ≤ 4096)).card * b^(n-1) := by
        rw [← Finset.sum_filter]
        simp
      _ < b * b^(n-1) := Nat.mul_lt_mul_of_pos_right hs (Nat.pow_pos bp)
      _ = b^n := by rw [Nat.mul_comm, ← Nat.pow_succ, show (n - 1).succ = n by omega]
  have high : ∀ x, hi x % b = if w x = n then 1 else 0 := by
    intro x
    rcases lt_trichotomy (w x) n with h | h | h
    · simp [hi, h, ne_of_lt h]
    · simp [hi, h, Nat.mod_eq_of_lt hb]
    · simp only [hi, if_neg (not_lt.mpr h.le), if_neg (ne_of_gt h)]
      exact Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
  rw [splitSum, Nat.add_mul_div_left _ _ (Nat.pow_pos bp), Nat.div_eq_of_lt small,
    Nat.zero_add, Finset.sum_nat_mod]
  simp_rw [high]
  rw [Finset.sum_boole, Nat.cast_id, Nat.mod_eq_of_lt]
  apply lt_of_le_of_lt _ hs
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨mem, eq.le.trans hu⟩

private theorem subsetQ (n : ℕ) (hn : n ≤ 4079) :
    q n = ((Icc 1 4079).powerset.filter (fun t : Finset ℕ => ∑ x ∈ t, x = n)).card := by
  unfold q
  refine card_bij' (fun p _ => p.parts.toFinset)
    (fun s hs => ⟨s.val, fun {i} hi => (mem_Icc.mp ((mem_powerset.mp (mem_filter.mp hs).1) hi)).1,
      by simpa [sum_val] using (mem_filter.mp hs).2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    have hd : p.parts.Nodup := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨mem_powerset.mpr (fun i hi => ?_), ?_⟩
    · have h := Multiset.mem_toFinset.mp hi
      have le := Multiset.le_sum_of_mem h
      rw [p.parts_sum] at le
      exact mem_Icc.mpr ⟨p.parts_pos h, le.trans hn⟩
    · rw [sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hd]
      simpa using p.parts_sum
  · intro s _
    exact mem_filter.mpr ⟨mem_univ _, s.nodup⟩
  · intro p hp
    have hd : p.parts.Nodup := (mem_filter.mp hp).2
    ext1
    simp [Multiset.dedup_eq_self.mpr hd]
  · intro s _
    ext1
    simp


private theorem packedForm (k : ℕ) :
    packed k = (∏ i ∈ Icc 1 k, (1 + radix^i)) % radix^4080 := by
  induction k with
  | zero =>
    rw [packed, Finset.Icc_eq_empty_of_lt (by decide), Finset.prod_empty]
    decide +kernel
  | succ k ih =>
    have shift (i : ℕ) : (2:ℕ)^(192*i) = radix^i := pow_mul _ _ _
    have mask (i m : ℕ) : (m &&& (2^(192*i)-1)) = m % radix^i := by
      rw [Nat.and_two_pow_sub_one_eq_mod, shift]
    rw [packed, mask, Nat.shiftLeft_eq, ih, shift (k+1), Finset.prod_Icc_succ_top (by omega)]
    rw [show ∀ x y : ℕ, x + x*y = x*(1+y) from fun x y => by ring]
    exact Nat.mod_mul_mod _ _ _

private theorem digitMod (v b m n : ℕ) (hl : n < m) :
    (v % b^m) / b^n % b = v / b^n % b := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  rw [← Nat.pow_succ]
  exact Nat.pow_dvd_pow _ hl

private theorem q_digit (n : ℕ) (hn : 0 < n) (hl : n ≤ 4079) :
    q n = digit n := by
  rw [subsetQ n hl, digit, Nat.shiftRight_eq_div_pow,
    show (2:ℕ)^(192*n) = radix^n from pow_mul _ _ _, packedForm,
    digitMod _ radix _ _ (show n < 4080 by omega), Finset.prod_one_add]
  have e (t : Finset ℕ) : (∏ i ∈ t, radix^i) = radix^(∑ i ∈ t, i) :=
    Finset.prod_pow_eq_pow_sum t (fun i => i) radix
  simp_rw [e]
  exact (readCoeff _ (fun s => ∑ i ∈ s, i) (show 1 < radix by decide)
    (smallSubsets 4079) hn (by omega)).symm

private def smallPrime (m : ℕ) : Bool :=
  Nat.ble 2 m && Nat.beq (Nat.gcd m (Nat.factorial m.sqrt)) 1

private theorem smallPrime_ok {m : ℕ} (h : smallPrime m = true) : m.Prime := by
  rw [smallPrime, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro k hk hs hd
  have div := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) hs)
  rw [h.2, Nat.dvd_one] at div
  omega

-- Binary powering for the fixed 160-bit certificates.
private def residue (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    let r := residue p a k (n/2)
    (r*r*(if n%2 = 0 then 1 else a)) % p

private theorem residue_cast (p a k n : ℕ) (h : n < 2^k) :
    (residue p a k n : ZMod p) = (a : ZMod p)^n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [this, residue]
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have h₁ := ih (n/2) ((Nat.div_lt_iff_lt_mul (by decide)).2 h)
    rw [residue, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, h₁, ← pow_add]
    by_cases b : n%2 = 0
    · rw [if_pos b, Nat.cast_one, mul_one, show n/2+n/2=n by omega]
    · rw [if_neg b, ← pow_succ, show n/2+n/2+1=n by omega]

private abbrev Row := ℕ × ℕ × List ℕ

private def listed (t : List Row) (p : ℕ) : Bool :=
  decide (p ∈ t.map Prod.fst) || (Nat.ble p 17000 && smallPrime p)

private def inspectRow (t : List Row) (e : Row) : Bool :=
  let (p,a,l) := e
  decide (1 < p ∧ p < 2^160 ∧ l.prod = p-1 ∧ residue p a 160 (p-1) = 1) &&
    l.all fun r => listed t r && decide (residue p a 160 ((p-1)/r) ≠ 1)

private def checks : List Row → Bool
  | [] => true
  | e :: t => inspectRow t e && checks t

private theorem certifiedRow {t : List Row} (ih : ∀ p, listed t p = true → p.Prime)
    {p a : ℕ} {l : List ℕ} (h : inspectRow t (p,a,l) = true) : p.Prime := by
  simp only [inspectRow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hp, hb, hl, he⟩, hw⟩ := h
  let _ : Fact (1 < p) := ⟨hp⟩
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [← residue_cast _ _ 160 _ (by omega), he, Nat.cast_one]
  intro q hq hdiv
  rw [← hl] at hdiv
  obtain ⟨r, hr, hd⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp hdiv
  have eq := (Nat.prime_dvd_prime_iff_eq hq (ih r (hw r hr).1)).mp hd
  subst q
  have hr' : (p-1)/r < 2^160 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  rw [← residue_cast _ _ 160 _ hr']
  intro hbad
  have v := congrArg ZMod.val hbad
  rw [ZMod.val_natCast, ZMod.val_one, residue, Nat.mod_mod] at v
  exact (hw r hr).2 v

private theorem certified {t : List Row} (h : checks t = true) (p : ℕ)
    (hp : listed t p = true) : p.Prime := by
  induction t generalizing p with
  | nil =>
    simp only [listed, List.map_nil, List.not_mem_nil, decide_false, Bool.false_or,
      Bool.and_eq_true] at hp
    exact smallPrime_ok hp.2
  | cons e t ih =>
    obtain ⟨n,a,l⟩ := e
    rw [checks, Bool.and_eq_true] at h
    by_cases e : p = n
    · subst p
      exact certifiedRow (ih h.2) h.1
    · apply ih h.2 p
      simpa [listed, e] using hp

private def lucasData : List Row :=
  [(75706528924369201228554872987427005367921213703,3,[2,3,29,435094993818213800164108465444982789470811573]),
   (435094993818213800164108465444982789470811573,2,[2,2,23,29,37536286597,3239393604467,1341168159360334121]),
   (326033386646595458662191828888146112979,2,[2,3,743,139501,207073,29003927,87289983501733871]),
   (20557774525717988142856527912112710143,5,[2,7,7,19,79,2316703052749,60325226276907424871]),
   (145464242180631569963,2,[2,13,19,41,199,449,34061,2359873]),
   (60325226276907424871,11,[2,5,43,17509,88003,91048267]),
   (1341168159360334121,3,[2,2,2,5,307,109215648156379]),
   (87289983501733871,11,[2,5,11,13,31,797,2470633687]),
   (39413984631175423,3,[2,3,3,37,97,113,131,41214937]),
   (13378670620050079,3,[2,3,3,3,3,7,11797769506217]),
   (10743948315198451,2,[2,3,3,5,5,11,37,43,233,251,23327]),
   (109215648156379,2,[2,3,18202608026063]),
   (27077619952639,3,[2,3,3,139,10822390069]),
   (18202608026063,5,[2,53,97,239,7407269]),
   (11797769506217,3,[2,2,2,223,619,10683521]),
   (3626048321047,5,[2,3,3,201447128947]),
   (3239393604467,2,[2,31,311,4649,36137]),
   (2316703052749,2,[2,2,3,7,27579798247]),
   (201447128947,2,[2,3,7,149,907,35491]),
   (48626519093,2,[2,2,17,715095869]),
   (37536286597,2,[2,2,3,157,19923719]),
   (35692320959,7,[2,7,25309,100733]),
   (27579798247,6,[2,3,7,11,13,41,47,2383]),
   (23515017983,5,[2,73,163,988109]),
   (10822390069,6,[2,2,3,7,347,371291]),
   (2470633687,5,[2,3,3,137257427]),
   (715095869,2,[2,2,178773967]),
   (281138047,3,[2,3,7,199,33637]),
   (178773967,10,[2,3,3,3,3,7,157649]),
   (137257427,2,[2,739,92867]),
   (91048267,3,[2,3,3,3,19,88741]),
   (41214937,5,[2,2,2,3,7,17,14431]),
   (29003927,5,[2,7,71,29179]),
   (20792119,6,[2,3,19,182387]),
   (19923719,7,[2,89,173,647]),
   (10683521,3,[2,2,2,2,2,2,2,5,16693]),
   (7407269,2,[2,2,11,168347]),
   (2359873,7,[2,2,2,2,2,2,3,3,17,241]),
   (988109,3,[2,2,11,17,1321]),
   (371291,6,[2,5,107,347]),
   (207073,5,[2,2,2,2,2,3,3,719]),
   (182387,2,[2,91193]),
   (168347,2,[2,41,2053]),
   (157649,3,[2,2,2,2,59,167]),
   (139501,6,[2,2,3,3,5,5,5,31]),
   (100733,2,[2,2,25183]),
   (92867,2,[2,59,787]),
   (91193,3,[2,2,2,11399]),
   (88741,2,[2,2,3,3,5,17,29]),
   (88003,2,[2,3,3,4889]),
   (36137,3,[2,2,2,4517]),
   (35491,7,[2,3,5,7,13,13]),
   (34061,2,[2,2,5,13,131]),
   (33637,2,[2,2,3,2803]),
   (29179,13,[2,3,3,1621]),
   (25309,13,[2,2,3,3,19,37]),
   (25183,5,[2,3,3,1399]),
   (23327,5,[2,107,109]),
   (17509,2,[2,2,3,1459])]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
private theorem lucasData_ok : checks lucasData = true := by
  decide +kernel

private theorem smallPrime_iff (m : ℕ) : smallPrime m = true ↔ m.Prime := by
  refine ⟨smallPrime_ok, fun p => ?_⟩
  rw [smallPrime, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
  refine ⟨p.two_le, (p.coprime_iff_not_dvd.mpr ?_).gcd_eq_one⟩
  rw [p.dvd_factorial]
  exact Nat.not_le_of_lt (Nat.sqrt_lt_self p.one_lt)

private def countBits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => countBits f n + (bif f n then 1 else 0)

private theorem countBits_eq {P : ℕ → Prop} [DecidablePred P] (f : ℕ → Bool)
    (hf : ∀ i, f i = true ↔ P i) (n : ℕ) : countBits f n = Nat.count P n := by
  induction n with
  | zero => simp [countBits]
  | succ n ih =>
    rw [countBits, Nat.count_succ, ih]
    by_cases h : P n
    · rw [if_pos h, (hf n).2 h]
      rfl
    · rw [if_neg h, Bool.eq_false_iff.mpr (mt (hf n).1 h)]
      rfl

private def rank (p : ℕ) := countBits smallPrime p + 1
private def tot (m : ℕ) := countBits (fun i => Nat.beq (Nat.gcd m i) 1) m

private theorem rank_eq {p : ℕ} (hp : p.Prime) : prime (rank p) = p := by
  rw [prime, rank, Nat.add_sub_cancel, countBits_eq _ smallPrime_iff, Nat.nth_count hp]

private theorem tot_eq (m : ℕ) : tot m = Nat.totient m := by
  rw [tot, countBits_eq (P := fun i => m.Coprime i) _ (fun i => ?_),
    Nat.count_eq_card_filter_range, Nat.totient_eq_card_coprime]
  rw [Nat.beq_eq, Nat.coprime_iff_gcd_eq_one]

private def args : List ℕ := [11,13,19,23,43,53,59,151,191,269,277,283,373,419,571,577,607,859,2657,2819,4079]

-- Twelve bits for each selected prime, beginning with n = 8.
private def choices : ℕ := 0x8b01f03509703b0430b51df0350b510f06706b92b2ab0b306b24b06b11b01306d0d315bfa70050ef04703b0df0fb0a708314b11b02b1cf17b02b1f70530e301706d11b0df01d0e308314b0e306701d01305907f0830b30650b30172830ef0e304308301700708b04f08b00501f08916f03b08b17b1cf15b14b0fb0d3a3113708302b06701d00b0a32e306708b0430950fb0970970531df0030fb0e30e31c103b03d00309d14b0c703b1cf00706d15114b2cf0a30a30470a314b0350a713308b0fb1af06510117f00508b0b30b306b03509714b2b30c70b306d1cfa7b0e32930b30d306d00b01f00d17b06501106b01311510f0130970071190b306b0712e302b0bf16706b0c10e314b2931bb09703b08308b01f06b0830ef0950fb26b09703b0a70fb0171b71df01d0d31f31750d30b306d02b08b08b0e304317b15b02f0fb0130590970650430d31510351af0d311501108901706703b02b0df2e318d01d0970e314b0e304f0470e50950ad06d1af0070a70c703b06b01303503b0c70472e300b03500b00d1df0f104301315b0950171cf04f06d11509501f06b0fb08306b0251071670292ab11508b02f1e70590950f103516f1011b101d16f03d0ad1cf1df06b0430611070470490350b31f31df1cf13306705310d1bb06d10f05906b08b0ad1e71af0ef0a31f30b309506714b1bb06b06d15b1190712d711b1330071c90ef1371f30b309d0530bf07f1992ef15b0ad02b0b51f308908b1eb1f30d31f308320b01102509509709715b00508909d0c710114b08b0a31eb1071b715b2d71331b70651b715b1f303d0b30b51df1390ad1f31e70352e30c50bf0c10e30ef0c50070951e70ad00d1250ef09515b1670fb04f20b0f11370a314b01f3130ad1f31b70df0671990e30e508920b02f0970671371510ef0f10bf1f306503b0c516710733b1b11e715b0b504710115b06d15b20910715d20b09501310d10f1f316115b20b17f0bf0e511911b1371670d31670ad09d06b17f1250c707115b17b17f00514b0a315b16f0950e913317b0fb1371391670df13d17521d01f16715b17b0c50ad15b0ad0d317b14b03535522317f15117b16715d0e32230a30ef00515b15d0c517f1610ad0c50e30fb1670e50b517b2572590e916f0e518d2330bf1750d32330c519117b0050e917f0030f12390df1852391910e516100b19918d1071011911010f10df10f0830e31990031070e916f10f00b10f0ef0f10fb01d10f0071151010171070fb02510f10700b10100711510711910701d00d02501702501f00b01d00b01302500700301d00b00d02501d01100301702901702900700d02b00301f02f01f00b02502500d00302902b02f00502f02501302500b02902900d01101300500701100b00b

private def available (n : ℕ) : Bool :=
  let p := Nat.land 4095 (Nat.shiftRight choices (12*(n-8)))
  smallPrime p && Nat.blt (rank p) n && decide (p + tot (n - rank p) ∈ args)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
private theorem checked :
    (List.range' 8 665).all available = true := by
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
private theorem args_ok :
    ∀ p ∈ args, 0 < p ∧ p ≤ 4079 ∧ smallPrime p = true ∧
      listed lucasData (digit p - 1) = true := by
  decide +kernel

private theorem selected {n p : ℕ} (h : smallPrime p = true)
    (hk : rank p < n) (hm : p + tot (n - rank p) ∈ args) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Good n k := by
  refine ⟨rank p, Nat.succ_pos _, hk, ?_⟩
  rw [Good, rank_eq (smallPrime_ok h), ← tot_eq]
  obtain ⟨hl, hu, hprime, hcert⟩ := args_ok _ hm
  rw [q_digit _ hl hu]
  exact ⟨smallPrime_ok hprime, certified lucasData_ok _ hcert⟩

theorem through {n : ℕ} (lo : 8 ≤ n) (hi : n ≤ 672) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Good n k := by
  have h := List.all_eq_true.mp checked n (by rw [List.mem_range'_1]; omega)
  simp only [available, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at h
  exact selected h.1.1 h.1.2 h.2

end StrictSplits

theorem OMA.solution : OMA.R_oeis_a234615_R1_H3_R1_H2_R1.H1 := by
  intro n lo hi
  exact StrictSplits.through (by omega) hi
