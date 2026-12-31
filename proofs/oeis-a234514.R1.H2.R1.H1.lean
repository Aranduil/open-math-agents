import OMAReductions.R_oeis_a234514_R1_H2_R1

/-!
# Fifty-six prime partition values suffice

The witness for each n is a small prime p. Compute φ(n-p) by
successively removing a certified prime factor. This leaves just
56 distinct arguments for the second primality test. The weight
parameter 73 handles the largest argument, 5329 = 73².

The imported reduction by @Gonhog-Creator reports a numerical
check up to 10000. We certify witnesses through 10091.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a234514.R1.H2.R1.lean

The weighted coefficient bound, packed Euler product and Lucas
certificates adapt my A234615 proof and its cited predecessors.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/407869
-- Credit: @Genbox, @Bondyboy2001 and @Jwolf52
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/850fa185fce3cf1701e8082355e1313e8d7600fd/proofs/oeis-a234615.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a000009.R3.lean
-/

namespace PartitionPlusOne
open OMA.S_oeis_a234514 Finset

private def radix : ℕ := 2^219

private def packed : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let s := packed k
    (s + (s <<< (219*(k+1)))) &&& (2^(219*5330)-1)

private def digit (i : ℕ) := (packed 5329 >>> (219*i)) % radix

private noncomputable def weight : ℝ := Real.exp (-(1/73))

private lemma geoBound (k : ℕ) :
    (∑ i ∈ Icc 1 k, weight^i) + 73*weight^k ≤ 73 := by
  have w : 74*weight ≤ 73 := by
    rw [weight,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (1/73)]
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_left w (pow_nonneg (show 0 ≤ weight from (Real.exp_pos _).le) k)
    change weight^k * (74*weight) ≤ weight^k * 73 at h
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ]
    linarith

private lemma expBound : Real.exp 146 < (2:ℝ)^219 := by
  have h : Real.exp 2 < (2:ℝ)^3 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  calc
    _ = Real.exp 2 ^ 73 := by rw [← Real.exp_nat_mul]; norm_num
    _ < ((2:ℝ)^3)^73 := pow_lt_pow_left₀ h (Real.exp_pos _).le (by decide)
    _ = _ := by rw [← pow_mul]

-- This is a bound on all relevant subsets together.
theorem smallSubsets (k : ℕ) :
    ((Icc 1 k).powerset.filter (fun s : Finset ℕ => (∑ i ∈ s, i) ≤ 5329)).card < 2^219 := by
  let S := (Icc 1 k).powerset.filter (fun s : Finset ℕ => (∑ i ∈ s, i) ≤ 5329)
  have pos : 0 < weight := Real.exp_pos _
  have h : (S.card : ℝ)*Real.exp (-73) ≤ Real.exp 73 := by
    calc
      _ = ∑ _s ∈ S, Real.exp (-73) := by simp
      _ ≤ ∑ s ∈ S, ∏ i ∈ s, weight^i := by
        refine Finset.sum_le_sum fun s hs => ?_
        have lim : (∑ i ∈ s, i) ≤ 5329 := (mem_filter.mp hs).2
        have l : (((∑ i ∈ s, i) : ℕ) : ℝ) ≤ 5329 := by exact_mod_cast lim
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
      _ ≤ Real.exp 73 := by
        rw [← Real.exp_sum, Real.exp_le_exp]
        linarith [geoBound k, pow_nonneg pos.le k]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add,
    show (73:ℝ) + 73 = 146 by norm_num] at h
  have h' := h.trans_lt expBound
  change S.card < 2^219
  exact_mod_cast h'

private theorem readCoeff {α : Type} (s : Finset α) (w : α → ℕ)
    {b n : ℕ} (hb : 1 < b) (hs : (s.filter (fun x => w x ≤ 5329)).card < b)
    (hn : 0 < n) (hu : n ≤ 5329) :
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
      _ ≤ ∑ x ∈ s, if w x ≤ 5329 then b ^ (n-1) else 0 := by
        refine Finset.sum_le_sum fun x _ => ?_
        unfold lo
        by_cases hx : w x < n
        · rw [if_pos hx,if_pos (by omega : w x ≤ 5329)]
          exact Nat.pow_le_pow_right bp (by omega)
        · rw [if_neg hx]; exact Nat.zero_le _
      _ = (s.filter (fun x => w x ≤ 5329)).card * b^(n-1) := by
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

private theorem subsetQ (n : ℕ) (hn : n ≤ 5329) :
    q n = ((Icc 1 5329).powerset.filter (fun t : Finset ℕ => ∑ x ∈ t, x = n)).card := by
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
    packed k = (∏ i ∈ Icc 1 k, (1 + radix^i)) % radix^5330 := by
  induction k with
  | zero =>
    rw [packed, Finset.Icc_eq_empty_of_lt (by decide), Finset.prod_empty]
    decide +kernel
  | succ k ih =>
    have shift (i : ℕ) : (2:ℕ)^(219*i) = radix^i := pow_mul _ _ _
    have mask (i m : ℕ) : (m &&& (2^(219*i)-1)) = m % radix^i := by
      rw [Nat.and_two_pow_sub_one_eq_mod, shift]
    rw [packed, mask, Nat.shiftLeft_eq, ih, shift (k+1), Finset.prod_Icc_succ_top (by omega)]
    rw [show ∀ x y : ℕ, x + x*y = x*(1+y) from fun x y => by ring]
    exact Nat.mod_mul_mod _ _ _

private theorem digitMod (v b m n : ℕ) (hl : n < m) :
    (v % b^m) / b^n % b = v / b^n % b := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  rw [← Nat.pow_succ]
  exact Nat.pow_dvd_pow _ hl

private theorem q_digit (n : ℕ) (hn : 0 < n) (hl : n ≤ 5329) :
    q n = digit n := by
  rw [subsetQ n hl, digit, Nat.shiftRight_eq_div_pow,
    show (2:ℕ)^(219*n) = radix^n from pow_mul _ _ _, packedForm,
    digitMod _ radix _ _ (show n < 5330 by omega), Finset.prod_one_add]
  have e (t : Finset ℕ) : (∏ i ∈ t, radix^i) = radix^(∑ i ∈ t, i) :=
    Finset.prod_pow_eq_pow_sum t (fun i => i) radix
  simp_rw [e]
  exact (readCoeff _ (fun s => ∑ i ∈ s, i) (show 1 < radix by decide)
    (smallSubsets 5329) hn (by omega)).symm

private def smallPrime (m : ℕ) : Bool :=
  Nat.ble 2 m && Nat.beq (Nat.gcd m (Nat.factorial m.sqrt)) 1

private theorem smallPrime_ok {m : ℕ} (h : smallPrime m = true) : m.Prime := by
  rw [smallPrime, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro k hk hs hd
  have div := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) hs)
  rw [h.2, Nat.dvd_one] at div
  omega

-- Binary powering for the fixed 180-bit certificates.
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
  (Nat.ble p 17000 && smallPrime p) || decide (p ∈ t.map Prod.fst)

private def inspectRow (t : List Row) (e : Row) : Bool :=
  let (p,a,l) := e
  decide (1 < p ∧ p < 2^180 ∧ l.prod = p-1 ∧ residue p a 180 (p-1) = 1) &&
    l.all fun r => listed t r && decide (residue p a 180 ((p-1)/r) ≠ 1)

private def checks : List Row → Bool
  | [] => true
  | e :: t => inspectRow t e && checks t

private theorem certifiedRow {t : List Row} (ih : ∀ p, listed t p = true → p.Prime)
    {p a : ℕ} {l : List ℕ} (h : inspectRow t (p,a,l) = true) : p.Prime := by
  simp only [inspectRow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hp, hb, hl, he⟩, hw⟩ := h
  let _ : Fact (1 < p) := ⟨hp⟩
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [← residue_cast _ _ 180 _ (by omega), he, Nat.cast_one]
  intro q hq hdiv
  rw [← hl] at hdiv
  obtain ⟨r, hr, hd⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp hdiv
  have eq := (Nat.prime_dvd_prime_iff_eq hq (ih r (hw r hr).1)).mp hd
  subst q
  have hr' : (p-1)/r < 2^180 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  rw [← residue_cast _ _ 180 _ hr']
  intro hbad
  have v := congrArg ZMod.val hbad
  rw [ZMod.val_natCast, ZMod.val_one, residue, Nat.mod_mod] at v
  exact (hw r hr).2 v

private theorem certified {t : List Row} (h : checks t = true) (p : ℕ)
    (hp : listed t p = true) : p.Prime := by
  induction t generalizing p with
  | nil =>
    simp only [listed, List.map_nil, List.not_mem_nil, decide_false, Bool.or_false,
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
  [
    (969272799364685290921888721561837740346703198695445833, 3, [2,2,2,97,307,1399,5189,820213,683310186477911792636562031493793757]),
    (379837024935326960781699425246243690457425733531452417, 3, [2,2,2,2,2,2,2,2,2,2,7531456369603921091,49251376687310301272240689251899]),
    (69859071623159284378516377127850078399482585894353161, 3, [2,2,2,5,41,48619,87556049163041,10006605612488698600669133596111]),
    (65615134576121877833980658031445153542091294779095041, 26, [2,2,2,2,2,2,2,2,2,2,2,3,5,9311,1272421,1569131,2494433,2761449045869,16679674756981]),
    (10516127401164538885503589163831768009016942477230081, 6, [2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,13,19,6947,19609,3815190223916048926064320985750585779]),
    (177109569198432991111522731986951123679879369216001, 22, [2,2,2,2,2,2,2,2,2,2,2,2,3,5,5,5,337,1871,1987,4621,366315511,18168687569,2992501809421]),
    (74192733953044932978985337832206846833727988772609, 7, [2,2,2,2,2,2,2,2,3,157,997,17029829157282961351,36240572769574547119139]),
    (1545575634025133931373343960213534703029378031809, 3, [2,2,2,2,2,2,6229,15704198795707,246874465881082031474709298549]),
    (1208342260074790216228947938864875356798255691777, 7, [2,2,2,2,2,2,2,2,2,2,2,3,11,17879117247792232129334575326480755160959039]),
    (474599555196315031864625577953070418054709806081, 11, [2,2,2,2,2,2,2,2,2,2,3,3,5,13,37,71,8658289,36439961,41458075801,23056443044819]),
    (413399150370694423269477769252460461097183580481, 7, [2,2,2,2,2,2,3,5,9109,12309545671,1275644547062027,3010620008963771]),
    (17879117247792232129334575326480755160959039, 13, [2,23,157,134171,328007,39259151788457,1432867087964201]),
    (7014323904823470875505719664746643337310059, 7, [2,3,3,3,7,89,4139,6791,7417795451891218525626713208101]),
    (5013732765638094093517024272388893762875117, 2, [2,2,11,1583,30763603099,2339862790719829101864403117]),
    (478357371299151106022845124182991245971457, 5, [2,2,2,2,2,2,2,2,2,2,2,2,3,3,33767,2308799868833,166445188883195275639]),
    (59770519670802988078793856413222478647, 5, [2,343891,650500097568767,133594586499910759]),
    (3815190223916048926064320985750585779, 2, [2,3,23,27646305970406151638147253519931781]),
    (1070440234697693836559213223494453249, 3, [2,2,2,2,2,2,2,2,2,2,2,41,10091,15332401049333,82395641402287]),
    (683310186477911792636562031493793757, 2, [2,2,3,2524567,1469873877713,15345098347567003]),
    (485787611714890405905163615493080801, 11, [2,2,2,2,2,3,3,5,5,7,67,251499119,3363101221,170084481169]),
    (27646305970406151638147253519931781, 2, [2,2,5,31,34216307,1303203647351546283988417]),
    (13680502151820939798489567018878099, 2, [2,41,1433,1725707,67464442399095877185019]),
    (858985253189181400700062495844641, 13, [2,2,2,2,2,3,3,5,19,31395659838785869908628015199]),
    (49251376687310301272240689251899, 2, [2,191531,960016175543,133927805309153]),
    (10006605612488698600669133596111, 11, [2,3,3,5,111184506805429984451879262179]),
    (7417795451891218525626713208101, 2, [2,2,5,5,11,83,7331,2560770379,4327830255713]),
    (246874465881082031474709298549, 2, [2,2,3,3,83,4562321,15961873,1134555879287]),
    (111184506805429984451879262179, 2, [2,101,2927,4933,38120541980816297879]),
    (54632099269455641608961645677, 2, [2,2,3,3,163,21790186937,427264517121961]),
    (31395659838785869908628015199, 11, [2,67,71,18121,21703573,8390601031279]),
    (9654641045122279111406411777, 3, [2,2,2,2,2,2,2,2,2,2,2,2,2,541,1013,2150500151365708291]),
    (5129223004398843565197542093, 3, [2,2,13,101,24319403569,40158172811459]),
    (2339862790719829101864403117, 2, [2,2,3,344353,6721009,84250172212009]),
    (1182549051421214773727067137, 3, [2,2,2,2,2,2,2,2,2,2,13567,2573413,33076983139309]),
    (676645243377017243764925953, 5, [2,2,2,2,2,2,2,2,2,3,3,7,11,197,233,759329,54714911843]),
    (487546407521584245178924091, 6, [2,5,7,106279,120077,545771222392589]),
    (1303203647351546283988417, 5, [2,2,2,2,2,2,3,103,1422221,46334741707271]),
    (243326531331488287685911, 6, [2,3,5,709,11439893339515199233]),
    (67464442399095877185019, 2, [2,3,3,17,17609,12520417626439517]),
    (36240572769574547119139, 2, [2,3023,4159,1539793,935999569]),
    (14645830893921972478273, 5, [2,2,2,2,2,2,3,7,7,11,1777,7583,24229,433471]),
    (4041914787171704356883, 2, [2,43,984670487,47730697501]),
    (335433994275434973761, 3, [2,2,2,2,2,2,5,11923,16141,23029,236519]),
    (166445188883195275639, 3, [2,3,3,13,12144247,58571291081]),
    (38120541980816297879, 7, [2,23,41,4231,4777210221683]),
    (17029829157282961351, 6, [2,3,5,5,113532194381886409]),
    (11439893339515199233, 10, [2,2,2,2,2,2,2,2,3,3,311,827,1223,15785093]),
    (7531456369603921091, 2, [2,5,7,1427,13121,5746322761]),
    (2150500151365708291, 2, [2,3,5,1163,61636576422061]),
    (666708477940781057, 3, [2,2,2,2,2,2,2,2,2,2,2,2,11,151,271,361607231]),
    (476517655182415361, 6, [2,2,2,2,2,2,2,2,2,5,41389,4497323179]),
    (445433800804233383, 5, [2,174703,1274831573597]),
    (133594586499910759, 3, [2,3,67,83,109,36733153757]),
    (113532194381886409, 11, [2,2,2,3,19,73,359,1759,5400961]),
    (15345098347567003, 12, [2,3,7,283,16651,77534257]),
    (12520417626439517, 2, [2,2,281,11139161589359]),
    (3010620008963771, 2, [2,5,7,7,7,877731781039]),
    (2608327191289921, 11, [2,2,2,2,2,2,3,5,113,809,29721031]),
    (1432867087964201, 6, [2,2,2,5,5,7,29,1607,21961601]),
    (1275644547062027, 2, [2,149,1213,21433,164653]),
    (650500097568767, 5, [2,113,457,11959,526657]),
    (545771222392589, 2, [2,2,131,100279,10386503]),
    (427264517121961, 33, [2,2,2,3,5,7,137,3712760837]),
    (133927805309153, 3, [2,2,2,2,2,17,881,279444743]),
    (87556049163041, 3, [2,2,2,2,2,5,17,32189723957]),
    (84250172212009, 7, [2,2,2,3,11,10099,31600103]),
    (82395641402287, 5, [2,3,59,1123,207262733]),
    (61636576422061, 6, [2,2,3,3,3,5,8147,14010287]),
    (50968570620481, 7, [2,2,2,2,2,2,3,5,8353,6356071]),
    (46334741707271, 17, [2,5,4633474170727]),
    (40158172811459, 2, [2,13,1544545108133]),
    (39259151788457, 3, [2,2,2,4907393973557]),
    (33076983139309, 6, [2,2,3,3,3,133831,2288471]),
    (23056443044819, 2, [2,11528221522409]),
    (16679674756981, 6, [2,2,3,3,3,3,3,5,283,12127321]),
    (15704198795707, 3, [2,3,31,74383,1135087]),
    (15332401049333, 2, [2,2,3833100262333]),
    (11528221522409, 3, [2,2,2,281,643,7975447]),
    (11139161589359, 11, [2,11,17,37,804969041]),
    (8390601031279, 11, [2,3,1398433505213]),
    (4907393973557, 2, [2,2,23,122839,434237]),
    (4777210221683, 2, [2,449,5319833209]),
    (4743946406977, 5, [2,2,2,2,2,2,3,7,2221,1589249]),
    (4633474170727, 3, [2,3,3,4421,58225567]),
    (4338469000207, 6, [2,3,3,11,71,2711,113837]),
    (4327830255713, 3, [2,2,2,2,2,17,101,78768023]),
    (3833100262333, 2, [2,2,3,3,11,15493,624769]),
    (2992501809421, 2, [2,2,3,5,49875030157]),
    (2761449045869, 2, [2,2,29,23805595223]),
    (2308799868833, 3, [2,2,2,2,2,853,84583817]),
    (1544545108133, 2, [2,2,13,17,379,4610087]),
    (1469873877713, 3, [2,2,2,2,29,617,5134249]),
    (1398433505213, 2, [2,2,349608376303]),
    (1274831573597, 2, [2,2,7,71,1213,528659]),
    (1134555879287, 5, [2,447677,1267159]),
    (960016175543, 5, [2,39343,12200597]),
    (877731781039, 6, [2,3,7,8297,2518787]),
    (519999315041, 3, [2,2,2,2,2,5,3249995719]),
    (349608376303, 3, [2,3,17,19,1907,94597]),
    (170084481169, 29, [2,2,2,2,3,7,229,2210497]),
    (58571291081, 6, [2,2,2,5,1997,733241]),
    (54714911843, 2, [2,17,29,7043,7879]),
    (49875030157, 2, [2,2,3,7,23,37,37,109,173]),
    (47730697501, 2, [2,2,3,5,5,5,5,1823,3491]),
    (41458075801, 11, [2,2,2,3,5,5,69096793]),
    (36733153757, 2, [2,2,13,239,1289,2293]),
    (32189723957, 2, [2,2,13,619033153]),
    (30763603099, 2, [2,3,3,181,9442481]),
    (26114971541, 2, [2,2,5,7,29,79,81421]),
    (24319403569, 11, [2,2,2,2,3,3,1291,130817]),
    (23805595223, 5, [2,47,53,53,89,1013]),
    (21790186937, 3, [2,2,2,7,19,23,31,28723]),
    (18168687569, 3, [2,2,2,2,71,15993563]),
    (12309545671, 3, [2,3,5,151,2717339]),
    (5746322761, 29, [2,2,2,3,5,19,23,109579]),
    (5319833209, 7, [2,2,2,3,23,83,116113]),
    (4497323179, 3, [2,3,749553863]),
    (3712760837, 2, [2,2,2729,340121]),
    (3363101221, 2, [2,2,3,5,53,1057579]),
    (3249995719, 3, [2,3,541665953]),
    (2560770379, 2, [2,3,3,142265021]),
    (984670487, 5, [2,492335243]),
    (935999569, 22, [2,2,2,2,3,3,7,7,109,1217]),
    (804969041, 3, [2,2,2,2,5,17,17,37,941]),
    (749553863, 5, [2,241,1555091]),
    (619033153, 5, [2,2,2,2,2,2,3,3224131]),
    (541665953, 3, [2,2,2,2,2,113,163,919]),
    (492335243, 2, [2,7,7,31,162059]),
    (406072423, 3, [2,3,3,7,3222797]),
    (366315511, 6, [2,3,5,11,601,1847]),
    (361607231, 13, [2,5,181,199783]),
    (279444743, 5, [2,17,19,432577]),
    (251499119, 7, [2,13,9673043]),
    (207262733, 2, [2,2,51815683]),
    (150473569, 17, [2,2,2,2,2,3,7,223919]),
    (142265021, 2, [2,2,5,443,16057]),
    (132535703, 5, [2,13,37,137771]),
    (84583817, 3, [2,2,2,59,179203]),
    (78768023, 5, [2,73,539507]),
    (77534257, 5, [2,2,2,2,3,1259,1283]),
    (69096793, 5, [2,2,2,3,29,99277]),
    (58225567, 5, [2,3,7,59,23497]),
    (51815683, 3, [2,3,3,431,6679]),
    (36439961, 3, [2,2,2,5,67,13597]),
    (34216307, 2, [2,17108153]),
    (31600103, 5, [2,239,66109]),
    (29721031, 6, [2,3,5,61,109,149]),
    (21961601, 3, [2,2,2,2,2,2,2,5,5,6863]),
    (21703573, 2, [2,2,3,3,3,11,18269]),
    (17108153, 3, [2,2,2,41,43,1213]),
    (15993563, 2, [2,13,615137]),
    (15961873, 17, [2,2,2,2,3,193,1723]),
    (15785093, 2, [2,2,61,64693]),
    (14010287, 5, [2,1427,4909]),
    (12200597, 2, [2,2,389,7841]),
    (12144247, 5, [2,3,61,33181]),
    (12127321, 7, [2,2,2,3,3,3,3,5,19,197]),
    (10386503, 5, [2,7,19,39047]),
    (9673043, 2, [2,4836521]),
    (9442481, 6, [2,2,2,2,5,17,53,131]),
    (8658289, 7, [2,2,2,2,3,3,60127]),
    (7975447, 3, [2,3,1329241]),
    (6721009, 31, [2,2,2,2,3,7,83,241]),
    (6356071, 3, [2,3,3,3,3,5,7,19,59]),
    (5400961, 7, [2,2,2,2,2,2,2,3,5,29,97]),
    (5134249, 19, [2,2,2,3,3,7,61,167]),
    (4836521, 6, [2,2,2,5,13,71,131]),
    (4610087, 5, [2,13,281,631]),
    (4562321, 3, [2,2,2,2,5,7,8147]),
    (3725411, 2, [2,5,13,28657]),
    (3224131, 2, [2,3,5,7,13,1181]),
    (3222797, 2, [2,2,223,3613]),
    (2717339, 2, [2,13,104513]),
    (2573413, 11, [2,2,3,214451]),
    (2524567, 3, [2,3,11,29,1319]),
    (2518787, 2, [2,1259393]),
    (2494433, 3, [2,2,2,2,2,77951]),
    (2368801, 26, [2,2,2,2,2,3,3,5,5,7,47]),
    (2288471, 11, [2,5,228847]),
    (2210497, 10, [2,2,2,2,2,2,3,29,397]),
    (1725707, 2, [2,709,1217]),
    (1589249, 3, [2,2,2,2,2,2,2,2,2,2,2,2,2,2,97]),
    (1569131, 2, [2,5,156913]),
    (1555091, 2, [2,5,155509]),
    (1539793, 19, [2,2,2,2,3,3,17,17,37]),
    (1422221, 3, [2,2,5,17,47,89]),
    (1329241, 17, [2,2,2,3,5,11,19,53]),
    (1272421, 2, [2,2,3,3,5,7069]),
    (1267159, 3, [2,3,211193]),
    (1259393, 3, [2,2,2,2,2,2,2,9839]),
    (1135087, 5, [2,3,37,5113]),
    (1057579, 14, [2,3,19,9277]),
    (820213, 2, [2,2,3,68351]),
    (759329, 3, [2,2,2,2,2,61,389]),
    (733241, 3, [2,2,2,5,23,797]),
    (624769, 7, [2,2,2,2,2,2,2,3,1627]),
    (615137, 3, [2,2,2,2,2,47,409]),
    (570079, 3, [2,3,3,3,3,3,3,17,23]),
    (539507, 5, [2,11,137,179]),
    (528659, 2, [2,13,20333]),
    (526657, 5, [2,2,2,2,2,2,3,13,211]),
    (447677, 2, [2,2,111919]),
    (434237, 2, [2,2,11,71,139]),
    (433471, 3, [2,3,5,14449]),
    (432577, 5, [2,2,2,2,2,2,3,3,751]),
    (344353, 10, [2,2,2,2,2,3,17,211]),
    (343891, 3, [2,3,3,5,3821]),
    (340121, 3, [2,2,2,5,11,773]),
    (328007, 5, [2,7,7,3347]),
    (236519, 19, [2,118259]),
    (228847, 3, [2,3,43,887]),
    (223919, 11, [2,111959]),
    (214451, 2, [2,5,5,4289]),
    (211193, 3, [2,2,2,26399]),
    (199783, 3, [2,3,3,11,1009]),
    (191531, 2, [2,5,107,179]),
    (179203, 2, [2,3,29867]),
    (174703, 3, [2,3,11,2647]),
    (173683, 2, [2,3,3,9649]),
    (164653, 2, [2,2,3,13721]),
    (162059, 2, [2,13,23,271]),
    (156913, 5, [2,2,2,2,3,7,467]),
    (155509, 2, [2,2,3,12959]),
    (137771, 10, [2,5,23,599]),
    (134171, 6, [2,5,13417]),
    (133831, 3, [2,3,3,5,1487]),
    (130817, 3, [2,2,2,2,2,2,2,2,7,73]),
    (122839, 3, [2,3,59,347]),
    (120077, 2, [2,2,11,2729]),
    (118259, 2, [2,7,8447]),
    (116113, 11, [2,2,2,2,3,41,59]),
    (113837, 2, [2,2,149,191]),
    (111959, 7, [2,7,11,727]),
    (111919, 3, [2,3,23,811]),
    (109579, 2, [2,3,7,2609]),
    (106279, 3, [2,3,17713]),
    (104513, 3, [2,2,2,2,2,2,23,71]),
    (100279, 3, [2,3,3,3,3,619]),
    (99277, 2, [2,2,3,8273]),
    (94597, 5, [2,2,3,7883]),
    (81421, 11, [2,2,3,5,23,59]),
    (77951, 11, [2,5,5,1559]),
    (74383, 5, [2,3,7,7,11,23]),
    (70489, 17, [2,2,2,3,3,11,89]),
    (68351, 17, [2,5,5,1367]),
    (66109, 2, [2,2,3,7,787]),
    (64693, 2, [2,2,3,3,3,599]),
    (60127, 3, [2,3,11,911]),
    (48619, 2, [2,3,3,37,73]),
    (41389, 6, [2,2,3,3449]),
    (39343, 3, [2,3,79,83]),
    (39047, 5, [2,7,2789]),
    (33767, 5, [2,16883]),
    (33181, 6, [2,2,3,5,7,79]),
    (29867, 2, [2,109,137]),
    (28723, 2, [2,3,4787]),
    (28657, 5, [2,2,2,2,3,3,199]),
    (26399, 7, [2,67,197]),
    (24229, 2, [2,2,3,3,673]),
    (23497, 5, [2,2,2,3,11,89]),
    (23029, 2, [2,2,3,19,101]),
    (21433, 5, [2,2,2,3,19,47]),
    (20333, 3, [2,2,13,17,23]),
    (19609, 13, [2,2,2,3,19,43]),
    (18269, 2, [2,2,4567]),
    (18121, 23, [2,2,2,3,5,151]),
    (17713, 7, [2,2,2,2,3,3,3,41]),
    (17609, 3, [2,2,2,31,71])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem lucasData_ok : checks lucasData = true := by
  decide +kernel

private def args : List ℕ := [3,4,8,11,14,27,28,29,47,50,79,89,103,121,127,179,181,197,271,331,377,379,434,533,677,679,689,887,973,1019,1123,1429,1443,1467,1531,1559,1637,2106,2251,2445,2489,2719,3269,3421,3443,4201,4211,4279,4297,4585,4651,4967,5112,5117,5253,5329]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem args_ok :
    ∀ p ∈ args, 0 < p ∧ p ≤ 5329 ∧ listed lucasData (digit p + 1) = true := by
  decide +kernel

-- The trial division hint need not be trusted, since a nonzero answer
-- requires every chosen divisor to be verified prime.
private def trial (m : ℕ) : ℕ :=
  if m%2 = 0 then 2 else
  if m%3 = 0 then 3 else
  if m%5 = 0 then 5 else
  if m%7 = 0 then 7 else
  if m%11 = 0 then 11 else
  if m%13 = 0 then 13 else
  if m%17 = 0 then 17 else
  if m%19 = 0 then 19 else
  if m%23 = 0 then 23 else
  if m%29 = 0 then 29 else
  if m%31 = 0 then 31 else
  if m%37 = 0 then 37 else
  if m%41 = 0 then 41 else
  if m%43 = 0 then 43 else
  if m%47 = 0 then 47 else
  if m%53 = 0 then 53 else
  if m%59 = 0 then 59 else
  if m%61 = 0 then 61 else
  if m%67 = 0 then 67 else
  if m%71 = 0 then 71 else
  if m%73 = 0 then 73 else
  if m%79 = 0 then 79 else
  if m%83 = 0 then 83 else
  if m%89 = 0 then 89 else
  if m%97 = 0 then 97 else
  m

private def phi : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, m =>
    let p := trial m
    if m = 1 then 1
    else if smallPrime p = true ∧ p ∣ m then
      (if p ∣ m/p then p else p-1) * phi k (m/p)
    else 0

private theorem phi_ok (k m : ℕ) (h : 0 < phi k m) : phi k m = Nat.totient m := by
  induction k generalizing m with
  | zero => simp [phi] at h
  | succ k ih =>
    by_cases one : m = 1
    · simp [phi, one]
    let p := trial m
    rw [phi, if_neg one] at h ⊢
    by_cases good : smallPrime p = true ∧ p ∣ m
    · rw [if_pos good] at h ⊢
      have hφ : 0 < phi k (m/p) := Nat.pos_of_mul_pos_left h
      rw [ih (m/p) hφ]
      have prime := smallPrime_ok good.1
      have mul : p * (m/p) = m := Nat.mul_div_cancel' good.2
      by_cases divides : p ∣ m/p
      · rw [if_pos divides]
        exact (Nat.totient_mul_of_prime_of_dvd prime divides).symm.trans
          (congrArg Nat.totient mul)
      · rw [if_neg divides]
        exact (Nat.totient_mul_of_prime_of_not_dvd prime divides).symm.trans
          (congrArg Nat.totient mul)
    · rw [if_neg good] at h
      exact (Nat.lt_irrefl _ h).elim

private def choices : ℕ := 0x407dad2ed56e6c41480f01f5c4a4adcbaeb719ab01d526b8958dbbb4ccb01f5cdbca52e31c52c0c275736eb1617b7f4e6f0fd3c6b31d00ade737eb1b5736b11545c714ea2fd93cebf654c30c92c9bcc5526f25596ba1c66eceb5dcbc35882fd1323c455b0292550fc0f53b309d555b794e9709114aab3dcb30515e7b9ac1a703d591bae531e833452b44d5568e953fbb4530b12d6c6ba1db9adff173bc35e62ffd285bdfceaac833f6901d4fed69105b2cceaadbd12fc9e420312d591bae550af174c7b3acfb6ed1620badc98ee7d45faca5b8edc91e8be9d8c2fa75abb9c47e2aed5e5b89d912edb2e8c4b5cfaed5491c094d07139630b6dd5171d13ababcde630256e3b875292a5772cbd34aaf10546eb2450b2dbd1719305712db75eea78caa2e751cbbe9d922e5d177be54eaa9d9810c0e5552dcd12fb6f57d303d63bb89c9fb00f6e4bd1d79f1c5249c4b56cadcd69ebbb4cb69850c6b88592b2313edbcc57ead4f55ac21cc3f09d5fabaddbfb1d1482be9dce306947ab8745dec0b603b74c602e4b44fc49cf92eef5c6b8746eee95456b5e53c6ceb315c3c5c3b0394b5b8ed462bfb738b974a06de748ec515646b6f4f7c14517ae95567a4acfd723126aba5520b0256e6b484676be9474baddddb159323c07d3eeb2956cb79411312d510b79d8bf15949abeb59e2dfd65cc1e438302173ec095cbb105234bc1d5ceeb71b9c324aaed13612b4ad882e1d407c695ce2f0d389c71466f09d315c0855e303d2c0b2559e309d509bd6416ab89579c2c571b15f4aac085652d3f5e1b8ec602df3567af0d7d2eb1342c515082f675c6be9d0a70fd341b5a5cbb091402a0857babb96c2c68463aeb951cbc35462e3b22ebae556af67620bf44766d3f549aad51eae3b351afd5d72f257a6b9746daf254d4b6ad62a883366b0bd652fd1608c9e4952c2f630bca4b92fbb4c2c1e573708532ab0c496301f75cbac547aeef1bbc455b02ddb72bc8c4a4f241630b85d6aef95410c305646be9630b9ad26b039639ae651b6c77362b85ce4f0b16e3cb046db073560b1056aefd11b9b40d7f6fd920db885353181639b244a16c314d6bf44eab051281c39c9c312d32ab1b54cefef1c5bd0d106e7d59fb9acb9f08541182754c30c137eb2cd4c7021689a84cee70af71ac4e51071f53e6bf45cfb09d6e3b3c53b312773e9a84766eed5aec6955b2e355a8aedcc0ee2f648a9d58831d12bbc3c467a8dd588b9aca2312d369ac8dd6f1a7320c5a593af5973ab31ceaaffd828c2458bf231366bd6cc0efa3641bf6562b18d6489ed4be701f429c2453eedd3545bd6cd07145456b0c5516eb7630c245b92f5969ec30520b02b5cdb92d246e4b53ac275cb2eed6e6c564fb709d39baf85bcaf5b4feb44d976a995bdbd6cb3ef433a2b89c15ae5d207c695292f4f5c6b3acc82f0d366b95ca071d145fbc35976a636f286942bb09d492b79d5531a12edbfbd556b995c6b394ca709d4fbafed7271155c6c49d29eb9b62fc39d1970b1798bc5da271a12cab74db92cc746ea6b546312d366b9ad786ed5306bf6568ee7d560c8c4ba2f2973eb9acca71a73ceb4859cb03d182b68c9468bd672b31d2d71a747abd9d59f02163bc9e52ef145549b01cea2f4d6c0ad959e3087620b9d4bcf0c1798c274a37231315bfed35303d69eb88593affb73ebb0d79f0851bbbcc5d73051630b8d53470fd6c0b95ce9efa751eb4ad3eea3d6a7bd6d35abe968198455cad212caba1d8db1d1492b725712cbb5e5be85516e8753ac694cfebe9644b6349d6cf1687c275a9efd33f6b4fe072fd1306ba555030c15c6bb55502dc9542c415b92ffd743ba3d26b12d5eebeb5c4efad555c30524b0a51f2bd1c80edf354ca78d3d71c54a7c635652fb3659c9e49c321d5f4bed5eb309d40ab095a5aedb65cc39cb930fd810be9ddab1c5125c5a557b0255e7ba6d55318d4f5bd0d62b27927fc4153b2be96c2c324c8f0514ecbff4e9f1d1419c4b5a7f11572eb4b43a70515a3be9dddad6955ec635b92cb353dbcc5582d03603c145aab1d14c7c07dda25112dfc74535301f5e5c2c5823231428c0f5e1afd16bcc744836b9b72cb24567f1d136fc695352fd3630c4555b2d134c2afd44aefb345ec4b5796f5372eb3ac4ef12d4feb1b567effb4d4c0ad4730c96e6bd6d0a703f6edbaddbcafa35c6c08568ed211fec39c8ab07b608b3c585ed0f441c60571303d67dc09475b073618b17ddab139428b76d56b025704bd65256c61555b31c2cf01f308af2dcb2ed56c5ba1ce12c0773ec325ddb03d23fbd9de1aed54ecbd6d62318d6c0a87d07f1ef36fc4b44b2eb7689c4b4c82c6d70ec275b8efd1119c634fb70b162fbd6cee70f16c6bd35a7ae71530c6953eeffd4cdc8c56531d1738bff5a2703d474c0f5822b657a6b43c3331a5560c07d6f71ef2e5c5160a2f5962fc4e4ba31a575cb89dbcb03f477c5a5cfaeed776c0f504f0fd810b725b8f1f5393aaad73710538fc7d4dbec916d5c1e5a26fad036bdfd77300f6a7b9f56a31d1639b4fdbfb03d3abc605bb711576ac9e494710b6c0c1e57331fb630c3f59d70256c2bfa56af0fd5dcac0db930c16c0c49de62a497d6cad50a318d393bd655db2c11f2bb6de630f372bbe9cf9b0216e4bff4b4ed2d51ec8750b302562fc4152931056edc09604afa3378c295533051648a6157130736eaa9254f6dc9630b6ad6531593f5c2451d32d16edbd1de62fa35c6b9adcb30fd710bf64d729ef680a98dd6ee8f537c5a5d73105429c83573316f7ecbb0d00afa7533a1a579709153dbe8cabb12d56cb95dcaf01f540c1cdbe703d659badccf31156f9c4153c6f6b303c0fd19703f65ccad556b21d54cb2e4edb23142cc49d7bb0fd6c5be9d1d312d6ffc455dab2c1189bc1e0a26cd776c39db93169663b76c5f2f5365a93355e6f316f29a0ceaf21d477c0e5e2efe9429c32472f0517a6be8d8c312d6ffbd65787231470c1cd7eb0255faacb50b215b70bc2757d29fd4aac49d7f70fd4c7beecdbefd9413b0c5dab181369c696162a7b690c9e5b931275c6bc5c74303d4afab9d80ee7d7cac30534712d768beb5cbb22b3c5c5a54c703d11db6f5443069717ba1dddb2312f3c1e51d31d16d1b8d42cf23171aba1d9f6eb9263c49dc76b93713b79cca6b29810bf4596723137dbc2dd7309d6e6cad4c92c07681b634f6b08550fb3ede63073612c635cbadc94fbbd6df5b2374fbc49e043079617b7cc8871456dec4b5caf2c147ac9f586315f438bbe50e32d170eba6da9ebb7495b9adcfacf76f2b9c514ad3f72cabb5d6e665591c8754c6d8768fc30593b1a1798c24588302554cc63586309146db7558c2f6755eb9ac506ed1428c515cd7159695b7f4aa31a5786c2c5b9af5b64ec68580ed69710be9cd5b21d73ec4151b701f6c0c24d0b2f176e3ab054c2d79786c275a7b1f5294c9e5cfb231848badcfeef2973ebdfdb9aed14a6c9050b30916a79dcd62b0b1747c685ba6fe94f7c275c6ae6b495cad4ccb18d50fab05a9f1393cec6960a30a3491cb05cb321d54cc295aab1476e3b6ac60adbd758c7d4eaad2174aaf75906e2f492cc65ffaf9576ab6059130a3608b9accf30fd5c6b68da0701f64ec5656ba509792c7150e2d0f4c7a4759770f37a6bcc4fc2d854aac455bca9fd64ec145bb70c15cdbeed246db7687ae4dcbb0915a8b8754aefa14ecc4b4f771630c2b6ae07afad630c715d730c16bcb635a02be962fc305b1702565ac3260d31833abcb34def1d1798c07d5e64e153ab76d04ed3f6c2a8859e316953dc8c50e320d429c5a55db1d1776b8bd516eed81caf2dd0ee59549bdfd71afb576abd4d8ef10b5f4c0f57eb12d22aabcd3fb09d7a3bd6d76ea13747c2c51bb2c1572afa5976c5b545bd0d526c734f5af0e13b15f5f4c3055cf03d6d1bbe4e971d1576c6951eb27953fbdad9d6f0b73abd6d9e321d6d5acfdd732b5581bfedddf1a184ec07c382b896d5c245d6f09d1d4cc6584b01f6a7c9e505321d6dbb4853b32b54fec875b0b0856e3cad529a8ad6debd34aeef4f540c56538f1a77d3bc5c83318d554b5a59c703d44dc9f59cb10b648bdfd3b321d783bd9d93b0913c6b396073115689c3c4f9b18d39bb9ad43f01f6c0bf661631a57acbe9db1b16f5e5be9dcaf09d45fc7d5862d21860cb34cf318d6eda415636fe9555a385647105680bfbcb2b1ab73eb3ddbcb11569eb965a7ef25758b7550d321d792bfbdf2b0af540c9f60a327975bb9c5b92d2d51cbe9db46fa345ec0ad24b1c5689be8cfb6c07578b62daf30fd5bdb7cd71311559fc634f930b14cdc454f93297221afa580effb6deb8d55e2ffd810b605a3f297306bdada430c1545cbf5c3b1057a1c00dc130e7311c3c5502d6988ac30520f12758abb45a5700f495c745c770fd76dbe9db931e765dbd0deb29c745298452931d153dccb5bcb1ab70bc9e613b2b564ec49deb712d713bc943a70c97adbd3dd8703d4c2c695b6ef4d776cda550316f5dcbd3dd732c1620bd6decf1c57acc87525f1ab5fdc45529f09d554c455bcf2316a7c7d50bb27d7bfc07cdeef7f2d9b31d2aaf59842cad55532d171ac715b8efd95f4c685ad2db7776b2cd04f253810c39d9e32af617c49de0f03d725b8d5772be953ac3c5b92ddb6dec51da0709d465cad5736d6953fbe85c972b5672c49d772bcf725cad4edaa3d76ac745c4e9fd608c8c5be71c5678b79c5f32c1852bcc613b2c15eec685b9303d72b8f2d0b31595c4b735dab2c14e3c87620b073794c69d5169ef735c565d73241710c5bdf472316c2b79cf3b1c37d1bdfe07b0fd2e5c9e54eace57a6be9d6231c3735ae4d502d1f5cdc8a5b1adf32d5c715b92f5b828c27613ae8f509c71580efef776c0f5cb3105882c3f553315f696c79e0430512c0cda51f2e6b7ddc1ce273381630b79e19316f555cb35b0b319663b605d0efd969fc1456531f57a3be8c892fe9594c5147731a770eb9ad773231798cbf5c432d1828b7cd6cb115524cae60730bb50fccb54732d17e9b01d787279419c6057d31a5389b38d6cb27d8e8c60529b18d5e5b3adb7b183812c75d8231277a7c56625b0c164ec9f5b9af6b7a6bed5e6327d4ecbc2dd732cd636c49dbe718d75bc49db17073612c1cd3c72df53fc875eb2c897d3cd15863279608b485d6f2df4b5c4b5dab2314f1cda5cb316f58dbae579714572eb9f5b0f1a17e8c5a592321d7fe9b7e03ef673a5c875ecf0852f9bf65533319858cb05fd2eb971396662b3237798c215bcb1c3882c9e4b26dff630a84d5daed181ec4b4e8b28f704c69531f00373ec69dcd71a776acda5e1ad816f9b8861fb0916a7a8f55332797accd1543f1ef858c3c4fc3369680b89e042fbb6e4b8bd6a2a85810c1e5e9b07b639c39d7971454a7cbf5822e575e5b755ddb2cd3a2cad59d71a5776c51d07ec315eeb8edd6f2fd810c79e462fd9812bac528721f81fc28dd72e5972ec8a61630a542ccbf53d71fb6c3c515c6af7f6f9b8edaab1c53abc03dc2f23181fb6dc8d336969eb85d3531d187ec8a5907073510c3257730af648a92580f18d896bfa565339169fc3f54df16956cc9f5cba7b57a9c1edda31d1828b0c5e2f18d6c0bd6d8b6df3549bdad516cc767bc905f4f2b5798c9c5cd71a57f4bb4588327d30bb20d7d319b64ec39e1e70c1429ce0565330d636c275d87357680c8c58dad6983cc57d6cb2b3834b3de13b2b571db74da7f2317fdbff5e62f7f798c71610b381828b9c62b31e772bc75da0721d5c6b79dcd724764ece45c7727972ecd15eb321f6d5bf4dcbb18d786c7bd966ed1644cda5b8ed3f681c1e613b2d16d5c9c62bf1f5896cda4c5721d6b4c39de9b2c154bbc35cd6da37a6b9c5492fa1882b2cce3f21f792c8a58631fb21fc87553ecc7849c07deb300370ecad593b21d73ec9059e32297adb44d0831456e9987dcfb1fb848cd15dab2c1777c1cde1b369591c8a58db16f675c095a27391852c30613b32d465c79d50318d7b5c1ed7d32798e8c0adce322b7a6b9d6162dc981ebb455cad0353db485e6332d620c79de8721d7f4ccb5eb32976f9c4b5e8f38169ec21dd370fd7f7c8c5b8f27d7bfcc64b7f34575cc605e0f2796c3cda571b39172ebeed96b2536a7c87da27237896c0f584b1c5864c0fe03f345710bac6343223858cda551727d639c9f5e8e5fb456c415a9f2d17cac3c58bf1c5710c8a604b00f4d1c715cba8a52e7c03ddab10b65cccb631b1157dac9e64f327d80fc49d2d72416bcbd6ded7381777cb35d6e3df7fdc2bdffb1d1776b31ddab3456a7bae5a032417a3c1edb02e4b70bcad625b345639c39e1e69ef77ccd1567f247879c49e22b3197d6b825cd721d798c69dd6f3498e2c49d4df1276edb485a072c180fc3c5922ed1695b3de0f307b591c07db57247848cad5c4efd96debd6dcb33577a6c9e5a7b24181ec145b92e71885c605df3069594b79dc3a85f7e8ce0610b3915dcb9c618318d65dc7d5ceb25387ec1edb1725f7ecc21cf6b35737ecb35be72cd73ec69dcbb27d65ccbf5ecf35770ecae620b1c3857c0e5b171f5960bb55fd31a775cc0adaf2de7860b87573327193cb40e22b3697adc91dbe718d85dcd759e32c18d3b68d0833197fecc35eb70857b3cda53ef27d69fc63607338770bbb45d36f7f896c2ed38f3076f9beecc5f369743c51d772c9d84ec455a0320d918c9c558337b6bcc9cde4b2b573ecc358232b58a3cae634b36934ecda5ad2eef560b9f6043279873c9e55db21f812ba1db9ae9b8a2bc1dd6f3916e9cad5f4f21d713cb063432cd896c275d63271747cad603f21d842cdb5dab21d84ec5a562b21f8afc28d97712781eba1de871e7878bc1ddaaf435eecad56233816e3cb059232738a2bdade9b2fd5facb05e9b1ab7d6cb45eb732d7a9c9e60a32b9690cda605738174dbe8e4f2f0b7ecba55b0327d77cc875eb33456c3ca5dce2f4f8d2c0e604b27d864c3c51d30037a7c79e4628ad8c6ce05e8f2376f3ce05e6318d7acccb5922e8f88ace0592aa856f9c5be162f2975cc8c55e718d839cfe60f3183828987e2d31c364ebeee4f32d18d2c75d52eeb97acb8d5cb338777cb92df4e8bd896bcc5b933918cdc49d4df27d65acda5c2f2af896b4ade632b38acc79d9d70396edc91e34f2b56d1c1ed8db3818d3c39d786e4b7cab9c5b932c1878c9f502a9f5743b85d65b393810ac6deb721d839bfed4731f56dea4d615f21d786cd15e9b2bf839c695e2ee576e6cbf634b3197d9c88da42e875c4cd257c2dab6eac905f5b345509cae5da332d80f99261831a7843c39dd73069689cdb6122f4368fcf55e62cf1710ce4631b39f7e8cbf63a32d184ec5bda2736995ab3c596739f7b3cb45f6b2b9483c0adeb330d7adbdfd04f069776bed64f28e98c6cc65a7b2b96e4bf6634b3d57f7cd25f472cd851c1ed5cf2798f7cbf607b27d71dcc35ce331980fcfe620b2476c6cda615f27d617c87656b3577e8c1edcbb34f8f7906e25a65b87ecd15cd732d8c098adcfaeb18facad507f1e7882ce75fb31d1461c21dc2ef0d8fdbeee43b2fd810cda613afa38c6cc65d2b2b375bcb357f739188ac75dc4ef6b7d1cdb5b0ed69864c9059d70e7725ccb5cbb1ab5dccfe553f2cd906b9c5b4735d858c0e656b07355ebf45d7330d70ecbf62d33f9896c905eb33578c0c49da2730d7a6c5a628b1e741fbed5ad2e7142cc24e27338190fc9c57273f97acccb5eb736998ccb05caef0b690cb364fb1c3810c91e457387864c295e8707b7f4bed624f3c3777b8be01f3455e5abb5bcb36d918cd1542727d896bb6e582abd8b7cfe62172af6edc9f61faf6b6e3ce0613b1c387ecace4f32b570bcc653b339181fcad604300f6e4cf55f4f369882ccb643b2b975bcd151bb345815c87e0432d1966a53e0573f9812c875b0321d920c295ff738165ac51e632aed80fbe8dc3b39181fc5150b322383cbf6620b3d57a1cc3622b3698b4cfe5c5f32d83c942607b21d8c6c88e07f3576e9c42e07b369636a7d5ad30c9725ce05d6f345893bbbe122dd57fdcb4625b3817b3c2be3eb3818c6c2c6342fd395acda62bf22b842c91d9e2fd9807c42e192fb59b4c57e4625094c2c2ee59ae098d0c70dceb42193cc57e34b0a5879cda665b3458e2c8c5ed734597ec8ae4fb3f987ec91e13b3497fec1cd1073937f7bc1d5db3918e2c91dddf38181fccb598f25f74ac5bdb472fd80fc69dd2b34f90ec79e28aae57a6c0fe4fb3f94c2c8c652edf3882cfb5d6338794ba88610b2716c5cd5dc5f39f8c1c9c618330d7d3a27e2c73d5761ce066d2fd367dbeb5fb335d839cd7610b3f980fcfe634b0698b4c70df4f39d95ac91e4f32478facdee22b345893cfe603f387957cdb61233f96f9ce7656b3918d3c415ddaf0b95ac1a56533f98e2c91e13b36d84ece45ddee8f996c1ee2df3ff7b5bb0e6d336d6f99f3d7d328f743c21e3573ff885c94e68b087929c42e2b30857e9c79e2dee4b90eca3e59b3818f3cb45ea730d9b4bfed96725f8e8c97deb2e1d735ce764f330d581cf5500b2978c6cf563eb1c395ccd164633819a2ce05a7f3af89cbf665bf0398d5c8760a2b93996cd15cd70e76e9ce1dce339190ecae5e870918d3c69e38b2718d3c97deb738b914cc35eb33277d0ce0577342f8c0c87e7032bf960bd9e34332d97ece462df0e783dcd2622b27d9c8c39decf3d581ec03e24f35d8e2c03e6af22311dc9f58bf2bf893a71e386f438d0cc657c32b3947d165d874219b4ce764f338b95ace7e6d339f483c79ddf33459a2c745b0efef915cd2622b3c390ec70d92b36d8e8cb461e30a38d2bc2df471c591bc3ce34b421605ca3e43b28f5fdcd1634f2b35eebbb63a2f4d9a2aa1641b34980fcfe524b39d64ad165fa33ff8b7cf563cf42f8e2cd266d2fd3959cd75fa2f59801c75e3033d583ccf566d33f995ca17d7972b3996c75e4e322390fbd1e28b3bb8e1d135fd33378face0577335d914ca3e632e178d0c2c59ef3f9920c8a597342f95acf0e34b3c38d3d1665732b38d5cfe665b4598b4c1a5f4f039938c79e4633499c0c21e24f1e7923cf65e9f30d8c1c42e01f3ff9abcace25b45983ccda613b069636b92e5a33f97adba554c736d94bc2966af3d54a1c42db0b3df9c3b9d5bcf43b920cdb63af28f914cd7659b0c19b4cfe5b4747190ebd4e6f72c1695d16607f3ff878c8764533458afca3e7f339f95abd6e6d336d915c2c5c2f223929ca3df5b24197ed0864f344591899366db24755ece0656b307986ca5e2d30f3860bc960e744d966cd25f433eb983cb460f33ed911cfb66d3471986cb3670320d9c0ce2e24f34f9c0abcdc7745996fcfce34f3d5923bed63430699c3c97e572e5795abc960d33f9996bc95d6f36d9ead166192fa395fcafe72707392fc91e6d332d9fccf563873f9996cffdce33ff97ec8765832df6c6a9fe56b47185dc58e7872fd95ad1c643b39f9cfcc365a3459960bd4e4e3247960d085f42e719fccc366daf259a2ad964faa396f9c276692f4f8ebc8ada3efd98d5c21e25b253938cabdbff45981cc2c673b4718fdd08615f231939d1161cf0399e1c91e6d2bdd578cdb67f34219a4cd2617736d90fcdb66af0bb69ec24e182e879a7bdfe6d33679e1c0f5b4730d9b6d13634f4218d5cda622b43b9ead166447471878cae67f330d986bdfe46336d843c91e70f47191bcafe43b44d9abc9f64fb3c394bc28dc6b24799bcafe34b45996fd1167034597bfcfe5b02f258b1d1660730c99b6d1c61e33d5747bb46387471996ce4638b4339a2cc660e7475801c94e5fb1478d5d13557b471986cd25c7741b9f6ca3db7af319c0d166123459959cafe7f335d9f9c97e65b3d99b4bc1e7f334f9abc66e22b39175cae4e6d2bf59c9d0867ff4459c5cf7de9f4719ffd11648e2b39b4bd4dbb70699cfcd2631b39d99bca3e61b2b39c3ce768b344d7d1c415e0f1059a1bbb65a2bdd9c0cb4610f10b9cec56656b0f39a7ccde7ab36d9eace45ce34719abd1d6723459a2cd0866bb4a1620d1166db459947be8e59b3f3968d165d2afb59d7c24e1e3345993c57e337471a269b164a734392fd1c68b2abd76ad2861e34456c6c296702fa38e8ce4641b35d9c3cafe7ff3ffa17cacdd874218f3cd167234719e1c66e22b39d411aa5e4474a1639d1ae8b2f0d9eabd6e56739da1dc39e692b5d9eabd65cbb46f9fccace3f7499768d1c660f4a19ff9e35b6f4759a4cafdda2f679ddca5e51ef5b993ce764572b39ecc66e84344592fc3ce8b34a19ffcc1e8e30c99efd2864533076dbcafd35b39d603cd768b2f299c0d06e68b4459aecd9e51f4a1918bd9e35736d9a4d265ddf4a19f5bc5e7db42195cc32652f2bf923c58e6bafb395fc42e7f344da22cc1e1cf4a19ff8a966d34b1a35d2368b3159a26c42e07349fa10ce462730b1a38bc2e7ab159a1dd2866bb10b99bc66e8b342f783cdeda43445a22bc968434a192fd0ce4fb4b1959d265f6b39da2ccc1e10eaab947cae57c34b1a19d1366934599cfcc1de0f49f9a4bc2e2d343ba50d28669f2bfa3ace0688b39da0dd2c601f3bb735ce765674457b5d2f64474b1a10c5168e33bb9abc58e8b31599e1cc1e4f3445a22c66e55f4bd852d16656739d95acc369434b19fccc1e7ab44da37ae4e8e34b1815d135cfb2d1a19d2f693319b9b4c4b67233c39a4bed661b4bd9c8cf56446f67a4fbd4e3a3147a50bd6e91b4bd7a1c66e7f3459864d2f5f46f7f9ffd166932b1ba5ed1c696339fa4fcb7e9433d56febe8e43b3bb747c66df7746f864bd3db1b4cba5ecc65d36f679c8d32e48f475a5bcebdf6b3af8f3d32e97b4cb76dcc1e632fb3a65d1c689b3d5a17d1d66db147a65b095ff74759c9bd66567159a1dbe5656af47a2cd1be64f47183dceedcaf47599bd1c614b3079cecc9e89b3d9a38bca610f4759a1cf66583475a37c4e68b33d99b6cf0dcaf15f9a7c6adf5b2fda3acc9e4fb3df4e3c56586315fa35ccde1e73d59d7bed68e33df67dcf665a2ae59c8c66e19315f75ccf66566713852cc1e7773079c8ccddda33d59ddc516042f0d7b3c66de17039851cc9e7ab3df801cc366f719b9e1c66da433d99c5ccdda033d9983cf6670f3eb7b5cc9dd873ed6decf56306f179ecc00e73b3eb9ddcf7dffb3df9d7cfae573319858cfb673f3439eaccde7b33ed9d79e76566fa19ecc4e65671a74f5be867bf003947cd0e5fb3ed9efccde14afb39eccfae61b3f39ecc6861933ed83dc7167873ed9efc6ae7d70397f7cd0e64f3f39f5c75e7b334f9f6cfce07303f9efcfb5e0f32d7ddcfe6572ffb9f9becde173f99f5cd25caf3f99f9b1b614b3f99fcccde632b659f6cd3de6334396fc7467e71a7798c66e66f343747cd3e28f02175bc14612315f6d1be9e0731836fecd3dd731696d5ae4e61afe9983cd261cf1d784ecd3e65b1452bbcd3e176ffb8accd0dd87343852c51e2b334f99bcd5dcd71a1798c6ae687039983c0e6337349785cd266331d77bfcd3c04b35776abd3e13b1599a7cd5e632fef882beee6871ef71aa57e66f1ab9a4c6ae183159885cd5e693039879bf46687159852cd76686ffb768cd5dea71a199bcd5e692f5b81fc605ce303d9a7cd7619303f9a1c57e6af35d776ad766931d78acc745ea71fb885c0ae6bb16370bc7bd29ab8d777b02e6bb1a18acc745eb6fe9864c7d624f1d77ecc70e0d31a1786c00e336fd3852c7ee3371c57bfc75decf1ef8b1b1ddecf00383dc68514affb497c145e9b1a175b9fb5b0b1ef885c7ee2b27d38d0c00de8f1a7792bf4e34303f717c0e6192c8353dc745cb31f5879bfa5fb2ffd74ac7ee2b30398a3c75de2f1fb88abfbe25b1817f7c0fe2c71ef8acc7bdd3703f8acc60dceb1a17a9c7edd86fe97adbfbdd36ab50f9c7ee28b0398a3a3bcedb1ef792bed61930698cdbf4e2bf18d182c0f5da300f8afc7ee2b300f8c1c0fe3a31e78afae2634efbb8b1bf4de9f02b798aee62d319b7b5be863431fb8e8c7bc6aabc38a2c7bdf46abd74abe9e336ffb8ebc7edf430697a7c66e3df19b8c1c83634f1a18f7c7d620b0698ebc7ee31b1a17a7c8362b31a1555c085da31c589cc0e63f71fb7acc1451bb0518c1c696342c9d73ec69e3eb00f7d9c7163aecb38d5c0fe3a31c58afc8363df02b7ecc7463af03f8faa27e3df1c58aca1a627306974ac085e62c778fdc0e5ddefe97bfc1460070517b5bff63df20d8cdc8363a31d1758c7160730397a7b1863df03f8d0c7163eb21f8c6a17e34f03d8afc87e3f7069906c0f5d7321f7dac0fe41b03f7a7c87deb321f81cc0ae3eb1d17bfc88e0a31d18fdc08641b1c5801c87d24b1d77d3c88dddac252bb8ca5e8f02b90fc88e41b1d78d3c0ae43f2238cdc88e43f1d1828b0c5d2b07b410b20e43b1d18cdbfedf77229911c8a5f2b2297d3c0fe452bc37b3c21ddf3069801c0fd7870878e2c75e0a31d78e28d1dfd28515faa085f5b0877e9b2263aefe97bfc1e63a2ffd8eba09e38b093786afd5e8f0797fdc1edf66c5b81cc03df5ac7381cc0ae0a23718ebb20df668157d18a4df67021171c79e0731e75bdc79dfb30918f3c1a5ff70937f7c0ae07ec6d792bfedf7702b81fbfee007039530c0adf6b07b801c24dfd26cd7dac00e0a30217a3b38e0d307b7fdb27529b0877a9c00d6aeb1b812b1ce0a307981fc21de52be981cc1a5fa3087801c1ee07307b5abc295fdf09d81fc1ee006c2f7cab01dfd2b5d7fdc21e0730697ecc1a579f0a581ec21dfa30937e9c0e604307b7e9c2160a2be97a9c21dffab2d801c296057021834c21dfd30a581fb0960a307381fc2c60a303d7f7c2158170a581eb2cdf430917d1c24e04308758dc246043093828c1ed3df0937fdc24e05683383dc21e0730b17d0c2960f7025807c09607e6fd83dc29579f0b17ddc21e10f09d81fc0ad57b093849c27550b0b17da97ee10f093815c0f60f3021815b2760a30b17fdb2ce1270b18158b3df5b0a5807c29565ab9383cc2c60f6c6d81fb2d572683f852c24e0f6cbb843c28e01f09383dc2961230b1843ae64496c9d7ecb38e1630b1849c2960f6cfb852c0fe0d30a584ea57e10ac41605b1060f7039849c28e0d3051852c0fe12635f852b39610f0c1839c28e07b0517fdb04613b0bb7feb0961630c1636c29614b0517fdc2be10b0c1843993514ac6d857c3055e30c1807c2be14b051849c2c6146cfb85dc2bd7870b1542c1461830af605c2be04b0b1851c2c614acb54619b4e162c77807b39607b051857b186162cbb51895960a305158ab2254fec1180fb1ccf9e9a381eb18604ac9d573c1a607a8cb5dcadec1e2b7b555afa56aec83323a27d622cfb5b2c1a60729235e7b3ee07b0693ab9e760a2869542a294962cbb55ab38e0d2cb5578b39550a90762d8cee0d2ce5572b3ed84acb354fa14557ace332db1cd62ab8d5a8b38d7eace33bcb1dd23ac11579b2ccb66d03491b2ec1e23e55aeb20d6ba3f5554ae4d816b93591b44cf86c6136fa1a5462cfb50fb20d906cc7266b38cf92c6d617ae656ae095605b20d4eac25540b38d80e78d083b395552c6d636a30d8be871171882cfc28c3285b2cd7eac6d6189a8d7ba9c75a3a0a56de2bd5c4b2cd58244358aa1456baceb605b44cb02c9d573b3c571abf562da4959068414bbb3ed76ecb5555b3c40ce8295919d2d7ea4275ccb1056ae425617b3c579e7ed63699958eed0f062a63d6ca829596b2e4b9e5a7605b2ccd8abb75888cf579ebb95dc9ae557a47f630b39571acf1596b44d5b2cb56418f957ead13441b38d8829c75dcb3ec4d62c55c48ddd6ae94f6128e2d92ace558da2f58dac91579b39547acb55a3b244f9ece5155a66d862ce35cdb40c8fec2f524b3ec63a9f7249b44c296cb5659b3c4f9e26b5bdb2ed6ded03605b2d58b6c9d5abb2e57bad2b5c9a57d8becf16189bdd93a38f5cca68d6cac2565a9c9d7ea9c7578a385052bdd5c4b3c56ba8f95b2a4958eecfb266b44d8dabdd119b3c57eac4165db31cb3ecf15e1b44d8e6c115a3af8584acc7630b394ef2d0f5bdb47d79ece3195b3ecca6d2b2fdb3ec7becf708a910d85ecfb5bd9025462d13554b2d5906d03608b44d7bace5644b185906d2b2f9a055966977099b4ad6bac252fdb44ccb6943636b044f3a1af5dc9e2d96acfb636b3ed84ad0f64eb38d92ad0362d8a55816ceb671b38d85ed1f55aa4757ba3b3618b4ad0bece5104b1b4d0a8e1311b44cda68515faa55596a923315b485882c255fab3ad9c67cd26693f43ced1f67d9eed966cf15ccb43c84e9f75fab4ad17ecf15dba71d6ba9c75e1b3c5966c0b63bb4ad9ca37764eb48585e9495e7b3ed9f6d0f2edb4ad6bac255dbb48487ed2b64eb3c58c2cfb630b4ad7c2c2f452b4b584ace5672b44cc1ad2d6188a0d98ed1f67db4056f6c5f351b40d822c4128a9b4d8be8695fdb184f1a4c165d9d2d79e9f7393b4f5a06d1f608b4b59128bd605a53d9c6d210e4a3859c681567db4ad8eed0365db43cd3a96b64493058eed2b6398fed5e29a3659b4ac7bed2d648b4f59ca94f630b48592a8f9663b0bd8628dd630b185a1ecfb608b1b593ad3d678b4844aed3f67d8e5d9e2d01689b47d6ba8592fda56466a71358da414cb6d2167da7f50be40f5aea145a56d2d5c99335196d0f19bb4b4e8ad4f62fb4ad2bec4165cb485a06d2118eb4acc92c77678b4ac3fad2d293b53cda6d2d695b4f57d2d2d63b9d44ef28dd67db485a1ed136959f0d106d4f6788ddda269eb5abb53c58ad2d6089e2d972d4f681a0fd9ca9eb5f4b53d9c6d2b68f9175a1ec833b6a5dd0a28ad663b555a42d21414b4f59cad2168fb4fc00e50b5bdb5551d2d4f675a7dcec2d3d690b16da56d4f672a385a5a9a33aaa7f51ded3d687b17da7ad3f5c9b225a3ed2b6789e2d7329a3696b5550527cf680a415a3e85969eb53da02c95695b53d0a2d4f429a87da7ed3d6819f3cfeed3f690a63da9e407689a71d20ed55690b55584ac95351a7dcf6ac9d3bcb255a5ad3d6a7a09da7a8f967db225a9ed3d690b4fd29ed3f6aaa2f50a6c950e0b1ddaaac776909275a9ec95687b5a5a9e905695b2250bec9d696a71daaa9eb40aa3e505251b69fb5a4cb6c956a7a3752aad6962fb275aaad55695b20da5a1a369f9275ad2d4f3e9a7bc5ded55617b255ad2c89605a3e467ad5569f8cec0c2c9d636b555106d5563095750528bd6449f8518667f6a7a2959129ef2d9a84daaac9d63b9e2cc22905369a20d05256530ba3752868f964ab2551365093f6a7dd9064ff038a87d0e2c9d641924d1b63374a79d3d29e851008a76593ac9d644942d15a7513509d448ba9076449fad2aa8ad42e92c5106cb3648a7ad92acb530fa1653469c71faa884c9acb3644a7dcb1e10f63bb2cd38e3c72fdb2d412a9eb64ea2b5196cb563bb2e4eda9eb3e6945c54acb964aa2f51068f91b6b2e52becb540a9454b7ecb941fb2e51bacbb362a4d538ecb51558f5d92acb5251a765966cb9315a3850b2cbb6598acd17e9f765ab2ed9728230efa1c43e68bd65ca38524679f65d9dcc45aa13659a4753ee44565d90b4b9691d4e3a7bd196a5745fa47445a7cf492a87d20e7cf044a3e49aa4493bca7ac7168e11bba41519650336ca7bd07e8bd3699f6d3469ef41fa52421a9234e3a2fc75a50b0fba7dc1068dd4aaa8e44ae9594f5a87d24a3710e0928d14a9f7044a0a520a4554d48f2d1c2a574a793353d678b40791fcaca9fd429a32cf164c13f6a474ec245d452918cb7e92f4fba884004a5738fa5353d68dd465a95c05e93542f9f0ca528f9009a534dfa90522491a529e9591b9906d0d24c74e395753d6469434a414b1e9354fba37524a8a50fb9f6cfd679f1b8a95d25e8ad3cea84d1ea90540a8d6d3b2a1345ea55528694d140a87c71e3f54c7a41520a8f9470a08d2aa8ad4fea474acaa63222a2b53b27cf1e8a95d336959441a3a4766a633cea56523aa1f4d1a95d346a2149191fd24a52f4af9bc4e4ea31470a9bcec213d4f59ed4656a57351a5353d68f5428a95d2d67db474a4742ba9490a8946d3fa8f9194a0a4ef29590e9a08d1f2a6f3939f0d29a4254a7a98d3525512d5a3752aa4cf4e3a5c53fa1a345293fd3365574af924d00a4eb128a53544290545ea9bc63aa394b5a95d346a6312b9544f8692345e9655346a574bba8f53d67eb258a99cea2a631a3a9bcf6a9592079f6d20a93541f8e2d31243f11da55430a95f45fa0153b28534f7a5c50d24fd4e3a9bc5ea923510a9248aaa6f04aa565442427518a9d4cb6a63465a98d3d691d143a5c54ae91d482a9bd3b297117ca4d4caaa7b37da9bc67a4fd420a1053d6a63434a95d3d685f059a95d1c29254e3a9ed4261df52ba9bd1c235b4fba9fd4727eb44fa14d0a297152b90b53b2a7b40794246e6959452a9eccfea6f452a98ce4ea7b135a98cf9e853203a9ed4265574f7a9bd44293547ca9fd4c6a674fbaa04e4e9715319454dee4c73fba9fc6b64cd47caa051baa7b45ea4947ae95941fa1754dea7b45fa14d462989509949d20aa7f0d1a5c46e64d548292f4272a8b50fa9fcf7685f46eaa054c695949a945cdbe977207a9ed4c695f52baa2c5baa7b1d0a17d0d297753aa9fc83283f369928d4f695f221a9fd4c6a814a4aa0523aa8b5339d454ea4e148e93fd4c698953daa2c84aa9345e955d4f6955491aa4d4de94d540aa2d29aa934829605502a8b4a6aa4d4f6a9353393ad5164eb53faa5c24a4eb537a48d50294d4aaaa4cea295f2d6aa5c7be82353daa65516989549aa5d502a991e8a625526a9747caa5d526a99545aa6463a955482902553251b4b8931d0e298954ba5ad53296b19d930484e989482a20c45a4454a493fd29a971482a5646da9714a68cad1c298f4a7a14d2e2989159946cfda49d4af92f46e25934aaa5dd2e232b12891747ca5094aca20cf1a95f497a6252be551212a17d00a83f48e942d15a943231a1047f69894aa97547ca85f49192a4f3e99b49a93347ea94d1e8a52500a9894b5a20d23a99b216a63c7f63374a691a47be94d4c4a624f9e5d53a7946d2ee5774a6a14d0a685d4bba26d1ba9551efa63c8fe8834afa5552b299b245a20cf864d54af928d24a9a347797552e24eb0e795dd20a2874c2a1c531e9a93f5a5c4ef25290bfa57d2b25d54bba66c9d699b4b5a1c505251b4c7a6a4fee79f3c594bcfc29a94b5a6b492646327ea26c30a9ad4c4a68d3365571dca6b485a9a94cd949cf9e9ad42fa6b4946557495a20d0be9a94afa26d3129a94d18a352aa9ad1e5955d0829ad28492f480e5574d4a1c535a5774cd955c5ce4634d6a5dd2925034d6946c76689b0e694bcf9a5934b893852aa5d542981249fa98506997251064e14bba26d00a59f167955c9fa985141a27c8121eb2608d546e698542fa20ca4e5bf1c5a6250be98522a949d07e989441a26c99a98941185850e29894c495dd30a313441955d00a5571d09f24a1655d18092a508289b438942c4d689f42997244464cf28a822507e5d521fa26c88651b18097248d2593411a2b50a619127093fc0b228d212a26c88a5652aea2b480e5d51d997550be4d51aa94a513689b28d942d0ba7db41fa27d0be52711d93ac8ba89f27e974478e5d524988ed0e259f1e5a2b483659342994250e25d522e942d0b2577441967c9fa18d20d942c6b25d544d95dc98e2f53a2918d0d25112a89384e968ad27fa2b50e21a53a8967c92655728494547ae5db285945c7528bf1d9945c93a58124ea2fd13e515456955ca2a8bf28a966515a59f28aa2fc52a8bf2548aac9460c51fda30c8ba4cf44d954515a59f44fa2fca4e51b260a30c9621a51b9959480e5e745fa30d15a0653c695dd17e8c3189a30d17e5e72949724aba593171a01517a481221955cf3e5ab46194bcaae599249964c99e5d525196647ca5ab22a92f484e58f2518bbc506295263983498e38b27f967ca4e5d51f2967c8ba4cd24595dcf863472ca975499a5d53e495dc81e517249965484a527297969ca365b31c796aca165ad2ab95dcfb64bd0d895dc6265ab3f096649622332a8931c9d64d5266946c8aa517221967c9fe50b2ab963caba82325e96ccaba5fb249967c87e5cf2758a948aa52921394a484e5bf4029354b5a5db1c59544a365ab2b294bc88628d27595dc39252f251969c80e611267975489250b1eb96aca2a5172ab94a504651b0c6946ca125a71358dcc9fe4d524595748865cf2bb92c4a065e724e96ac8fe5c9222972499e5ab22295dca1260d19e96aca165932c096b478e34728a973ca365b320d933ca225d524098348c61cd27e92f4baa5d52759844a2e50b267964c9fa6112938cacb265b31f8964c9fe2cf2cf967c8c65cf2a8976c9d65db26396ac8c659f2ea965423652728d9844b3e4fd1d08db4a5252f2cf969ca4e61728a955caae5b3221973ca5e59310496fc2fe0b52d3979c84e33b2758eccaee59f0c6967c8ba60d2889574a165bf27f967c9aa58f21396cc93a5772d9849490261f281973ca2e2092e494a499e6232409844aa25f31fe96aca063471b994a4a2a6232df963c9825ab28d945cb2652f2cf96ccaae62f2bb9844b925932ab973ca525952f3892c9265db2ea8cecaae61128d973ca365992e7940c99e5a72e8967cb3e62b224979c9d638b14698f495262f2c984f4bb65bf1e3973caca60d2ed97449fe2e7251969cb2659f2cf98bc77260d2cf972c99e5e72c9969cbce63d263976cc1a6232f396cc99a52f25896ac49651b2349444b4e5ad1498f94a125a72e4985cb3261728d990497a5032cf973cb025db1ad96ccb0263d294963cbaa5cf2d5946ca4e6412fd987cb5662f2c9979ca4e51528198f4b32595263988c9fe5bf2cf9904b6651126a8be4aa26412ed96fca125ab2d59934b2a5bf2cc972ca5264130698acc225152f3945c8325db2cf976c8d264718996acb9e62f28d979cc2263d30b972cb9264d27099042025cb14a8b74b4e5db2d59924aae64d30f973cc4638b2ed97ccb6663d317979c8ba64d30896b4a4e33d2cf973cc7a6472e78f94aa264d31596ccc5e64d2f997ccb1e6410f99904aba6532d99934aae65508d97ccb7e397320979cb66653311991cbb664730b994cb3e64d2ed9954aca5cb31e979cc9a65531796fca165f33208d54b563c72d3972cc8e5fb171976cba2655323963cb562dd324994cbaa65b320976cb5a65508c95942ea6553239724ca641b2cf8d6cc9a65b32997ccc8259332a996cb1e5f33238e3c6aa5cf2f3981cb4e5e732d976cbe655d3298fecbb658f32d8ca4b9218529497ecb7e6072d9979cbb65652f9981cb921c92e8976cbe62e32888b9cbce577267976cb7e1fd1b6981cb5a5e72859594bf63351199834be659f17a981cb5a17f2f3981cb9256528b964cb9e58f14a98346e65a72f99844c0e60d2c9964ca226111498c04bce5772ed97ccc1a6112e5984466e5772e79594c2258f29397cca1233d294828cc2238f1c597cc50e40f2979604a2a5f308097ccaca5ab2f38f5cb263fb15096ac5ea3d71198bd43a65812f98dc4b1e3132bb969caca58f1a396ac66e5a71678f7cb3e427017964cb4e57718296ccaba3b315596acaee4272c796b458a58117196cc52a58f1738d54b564072b296ccb1e581125964c66e5b32bb96cc68e41b2d39654aba3772c09664b5a22d0e98accb265992d98cf47be35512b8b9c03a59f0fb9024b3258f2c7967c5263732bb967cb3222d16e967cb3e36d1c5963cb0258f19490b471e40f2c78fec6aa3730fe964c7ca5932c7964c72e3fd2c9906c4d24271508d5459e3551ac8ddc67641b1ad8e5c7161df1b9906c67a4270c290b46e60ad1a3901c67638f1168ecc67a1c9111846450236d0a890246aa42d1d98f2c59e2e71c5887457a3b31f2903c68e23b1508ecc7ca3471fa888c1464270a5909c6ee35f0b08ee48361eb1678e8478e3cb1258e2c30a43f155906c6aa36d0b38dc452a4271aa906c6b21fd150906c7163551c590fc7ae31320d90b46be337162910c8123591cb8ecc7be36d20d8e5c2ce43f1678db47423b31c790fc68e251204909c75243f16b909c6522091b890fc7ae3732078bbc7ca39717c910c84e36d17191147be33b21390b41ca3c7207910c6aa2f51e3911460a43f19b8ee45422410fb8f4483643f17a825c80e36d1eb8db47664431738f2c85a3ad1048eb481e44f0f3910c8121f7041911484e3731c78ecc81e0e921690fc84e25f20d913c6da43f1d98f2c65238b167910c74223b1948cec87e3b91d9910c84e445152911481244f0b78f5c6e23cb1d08ea484e3d721f913c85a22d09b8f5c87e2090ae8f2c72e33b222913c5ea3a918e89a488a44f0fe8cf487e3ad1b98f2c89e33b2218e2c60a3d71b98ea488a2511b691547963df19b8cdc6e60a721f917489e2690e488b488a45d1ac8d1c8923d117c8ca474245d22791745f22391aa810c8ba3970fe8f943323ad1d98f5c8ba3d70e78ea478e3291e88ca431a26919d8ea47ae1a51b889447723a10f58eb475a2511cb8f7c7a225f0bf8ee409e3ad1eb8d1c75a21d1678cdc7ae2651b9895c7963e51ad88e42f63b90b08ea445a26b0c88cdc7be3ad18e8fc47ae35f1d48cec6da3ad1e589a47ca33d1b98ee46262811bb8fc467624b1eb8fd47523f11cb89dc2f63f51d48d1c65226b1d08d7c7e23f51778fd430a1c10f98ee47ea35b1d48d7c4462411dc89947ea10d105894466a2770b38d7c74225709289ac63a2691208d647523c71dc8d7c67a24b1198f1c6762811d9895c4722690dd8f1c7723c71a389dc30a2691e389a445a2770fe8f2c6763cb1e38f2c6522811e58d7c47226b0f3897c67626b1af8d7c6521cd10e892c0b22570f580ec68e2591ac846c472281120895c6b224b0fb8a046b618d1198db445a287111897c4722771a389946b226513484343be2811af8db445a2830098dc44be36d11c89dc6b237112089640e23730fe8a046da37108d8dcc3e628d11d8dcc6e22810ef8dcc6e60ef12b8a0c6e228112f89dc4d21cf0f58a34482265128845445a28d12f8a044ae2830fb8a344721a50628a0c43a28d13289dc4962831198a3445a2690448a0c46629312f89dc4a21331208a1c4d628113484cc4462931358a344d21cd08c8a1c4b21b11408a5441228d1358a0c47610111c84544ee2830628a0449628d1328a1c47628712b84944ca29300984cc47229313b8a1c14e28d12b877c4d628d1348a3445a28d1358a0c50e2a11348a4c0ce2831468a544ae2931418a4c20229512b84f45062951438a844d629313b8a1c51a2a112b8a944a228d1468a544d62a51418a4c52629512b8a945062a1149852c4ee2a514a8a9450e1df14683ec18e2a114384cc5062a11498a545262a5143846c1be2a513b84e451a2ab150849454a14b1498aac52a0df1528a8452613d1528aac3822ab143843c51a10d1558a8414e2a11498a8452a2a1155828c5422a107d852c0862a51508a945422a505984f454a1150e6858417e1fd0e7879c3a611b06284cc21e11b0ef854412a1fd0e087ac1de1670dd83c41e21f7077845408e1fd0e083ec3be1fd0d1825c39a035051852c2020e508d87f43d615104184e416a13908685441660710f387dc2021f70dd805c2661fd0f5852c1f600706083bc3fa1fd0ef882418203d04b834c18e20908784f43ee151086882421e0610fb85441de209099882404a20b0ef856c22a13901d85442021390fb84dc16a20909281ac3fa20b08c846c1e214b09c882c41213d0fb858420213d104837c20e151105852c24a07f08a856c1be065105857417e15b080846c27a06d051856c24a15106f864418e161041846421e0df08681c429614b01d857421a16109c852c26e15b0b0843c27215109b837c2ce167092856c13a07f08d85742a215b0bd814c20216109284540b216109e859c15a06d02c84cc2fe1670a885841be1a303383bc23611b08d856c2721670a585741be1670c8859c2a216101484cc04a1370a8859c2c216f07d834c21e08306985bc3461af0ae859c2b61af01d84dc2ba1670d786c435e1b10d8859c2ce16f0ad83bc1d20950a584e42ba0e50ad85bc2ce13900885bc2c216f0b385d42ce0890b785bc2ba1750ad800c2de0e303585d42de1750b785d416a1750b383c42ea1750b7820c16a1750ba84e42ea08b06383ec23208908d812417e09d09c84f40e209509980f427208304483bc26e0f101d83c41820fb014822c1ca09d003820c1a60ad09b83ec27209702c825427a07f04a82541c60ad07883ec10609d02c82541e20fb041809408e0ad03880d41f609d077841c13a0a706f82541e20ad07184040e20ad044841c06a09500101841f60b3045841c1e20b5030801c0fe107021841c0da0b307d829c0220a703582cc2020ad04482d404a10d083843415a10d029825c21a097033828c0ca09d04a825c14e0a300e811c13a0b5053828c0ca0a704182cc04a0b3044829c12e0b504a819c12a0b5053828c166061012829c15a0a705981b412a0bf05a828c02e06705382fc1460a700f830413a0ad05182fc0560c105982b41460c105f819c12a0c106082b414e0ad05f805c14e0ad05182b40a604905381ac15a06d02482cc15a0b301a82cc15a06d05981b40d606d00581b408606703281240c207103681c4092049033805c0da06d01a805c0d6071033810c0c204303280740da07101d810c09200503681c40da07103680740e204903381840a604903580f4092061017811c0e204f023807c06a061029818401600201d814c0c2007015812407606502781940c206502380440ca047029811c08604901d812407a00502980a409200d00e802c016011023809409201300880a403e02500100a403a029003803401602b00e803404a02901480ac03a02f00680ac05202f01480ac056013017800805e017009805c022017005805c02601700b805c022005008805c02e00700b800c02e005002801c00400b001001c00a00b002801c00e002005803401600d006800800a007002801c00e003001000c006002

private def available (n : ℕ) : Bool :=
  let p := (choices >>> (13*(n-5))) % 8192
  let t := phi 14 (n-p)
  smallPrime p && Nat.blt p (n-2) && Nat.blt 0 t && decide (p+t/2 ∈ args)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
private theorem split_ok (n : ℕ) (lo : 4 < n) (hi : n ≤ 10091) : available n = true := by
  have part : ∀ b : ℕ, b < 7 → ∀ j : Fin 1441,
      available (5 + 1441*b + j.val) = true := by
    intro b hb
    interval_cases b <;> decide +kernel
  have h := part ((n-5)/1441) (by omega) ⟨(n-5)%1441, by omega⟩
  change available (5 + 1441*((n-5)/1441) + (n-5)%1441) = true at h
  rwa [show 5 + 1441*((n-5)/1441) + (n-5)%1441 = n by omega] at h

private theorem witness {n p : ℕ} (hp : smallPrime p = true) (lt : p < n-2)
    (hφ : 0 < phi 14 (n-p)) (harg : p + phi 14 (n-p) / 2 ∈ args) :
    ∃ p : ℕ, p.Prime ∧ p < n - 2 ∧ p + Nat.totient (n-p) / 2 ≤ 5329 ∧
      (q (p + Nat.totient (n-p) / 2) + 1).Prime := by
  rw [phi_ok _ _ hφ] at harg
  obtain ⟨lo, hi, mem⟩ := args_ok _ harg
  refine ⟨p, smallPrime_ok hp, lt, hi, ?_⟩
  rw [q_digit _ lo hi]
  exact certified lucasData_ok _ mem

theorem through (n : ℕ) (lo : 4 < n) (hi : n ≤ 10091) :
    ∃ p : ℕ, p.Prime ∧ p < n - 2 ∧ p + Nat.totient (n-p) / 2 ≤ 5329 ∧
      (q (p + Nat.totient (n-p) / 2) + 1).Prime := by
  have h := split_ok n lo hi
  simp only [available, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at h
  exact witness h.1.1.1 h.1.1.2 h.1.2 h.2

end PartitionPlusOne

theorem OMA.solution : OMA.R_oeis_a234514_R1_H2_R1.H1 := by
  intro n lo hi
  obtain ⟨p,hp,lt,_,hq⟩ := PartitionPlusOne.through n lo (by omega)
  exact ⟨p,hp,lt,hq⟩
