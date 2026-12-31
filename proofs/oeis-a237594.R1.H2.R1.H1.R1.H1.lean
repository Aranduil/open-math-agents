import OMAReductions.R_oeis_a237594_R1_H2_R1_H1_R1

namespace OMA.P_oeis_a237594_R1_H2_R1_H1_R1_H1

private def hasNoDiv (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
      if n < d * d then true
      else if n % d == 0 then false
      else hasNoDiv n (d + 1) fuel

private def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 || 2700 ≤ n then false else hasNoDiv n 2 50

private lemma hasNoDiv_sound {n d fuel : ℕ} (h : hasNoDiv n d fuel = true)
    (hf : n < (d + fuel) * (d + fuel)) {k : ℕ} (hk1 : d ≤ k) (hk2 : k * k ≤ n) : ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    have h1 : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
    simp only [Nat.add_zero] at hf
    omega
  | succ fuel ih =>
    simp only [hasNoDiv] at h
    by_cases h1 : n < d * d
    · have h3 : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · rw [if_neg h1] at h
      by_cases h2 : (n % d == 0) = true
      · rw [if_pos h2] at h
        exact Bool.noConfusion h
      · rw [if_neg h2] at h
        have hmod : n % d ≠ 0 := by simpa using h2
        by_cases hkd : k = d
        · subst hkd
          intro hdvd
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · have hf' : n < (d + 1 + fuel) * (d + 1 + fuel) := by
            have heq : d + 1 + fuel = d + (fuel + 1) := by omega
            rw [heq]; exact hf
          exact ih h hf' (by omega)

private lemma isPrimeBool_sound {n : ℕ} (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  by_cases hbad : n < 2 || 2700 ≤ n
  · rw [if_pos hbad] at h
    exact Bool.noConfusion h
  · rw [if_neg hbad] at h
    have hbounds : 2 ≤ n ∧ n < 2700 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
      exact hbad
    refine Nat.prime_def.mpr ⟨hbounds.1, fun m hm => ?_⟩
    obtain ⟨k, hk⟩ := hm
    by_cases hm0 : m = 0
    · subst hm0; omega
    by_cases hm1 : m = 1
    · exact Or.inl hm1
    by_cases hk0 : k = 0
    · subst hk0; simp at hk; omega
    by_cases hk1 : k = 1
    · subst hk1; simp at hk; exact Or.inr hk.symm
    exfalso
    have hm2 : 2 ≤ m := by omega
    have hk2 : 2 ≤ k := by omega
    have hf : n < (2 + 50) * (2 + 50) := by omega
    by_cases hmk : m ≤ k
    · exact hasNoDiv_sound h hf hm2 (by nlinarith) ⟨k, hk⟩
    · exact hasNoDiv_sound h hf hk2 (by nlinarith) ⟨m, by linarith⟩

private lemma hasNoDiv_complete {n : ℕ} (hp : n.Prime) :
    ∀ fuel d : ℕ, 2 ≤ d → hasNoDiv n d fuel = true
  | 0, _, _ => rfl
  | fuel + 1, d, hd => by
    simp only [hasNoDiv]
    by_cases h1 : n < d * d
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : (n % d == 0) = true
      · exfalso
        have hmod : n % d = 0 := by simpa using h2
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
        · omega
        · have : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd
          omega
      · rw [if_neg h2]
        exact hasNoDiv_complete hp fuel (d + 1) (by omega)

private lemma isPrimeBool_complete {n : ℕ} (hp : n.Prime) (hlt : n < 2700) :
    isPrimeBool n = true := by
  unfold isPrimeBool
  have hbad : ¬ (n < 2 || 2700 ≤ n) = true := by
    have := hp.two_le
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  rw [if_neg hbad]
  exact hasNoDiv_complete hp 50 2 (le_refl 2)

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, k, m =>
      if k == 0 then 1 % m
      else
        let h := powModFuel fuel a (k / 2) m
        let s := (h * h) % m
        if k % 2 == 0 then s else (s * a) % m

private lemma powModFuel_spec :
    ∀ fuel a k m : ℕ, k < 2 ^ fuel →
      ((powModFuel fuel a k m : ℕ) : ZMod m) = (a : ZMod m) ^ k
  | 0, a, k, m, hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp [powModFuel]
  | fuel + 1, a, k, m, hk => by
    simp only [powModFuel]
    by_cases h0 : k = 0
    · subst h0; simp
    · have h0b : (k == 0) = false := beq_false_of_ne h0
      rw [h0b]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hhalf : k / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have ih := powModFuel_spec fuel a (k / 2) m hhalf
      by_cases h2 : k % 2 = 0
      · have h2b : (k % 2 == 0) = true := beq_iff_eq.mpr h2
        rw [h2b]; simp only [↓reduceIte]
        have hk' : k / 2 + k / 2 = k := by omega
        simp only [ZMod.natCast_mod, Nat.cast_mul, ih, ← pow_add, hk']
      · have h2b : (k % 2 == 0) = false := beq_false_of_ne h2
        rw [h2b]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hk' : k / 2 + k / 2 + 1 = k := by omega
        simp only [ZMod.natCast_mod, Nat.cast_mul, ih, ← pow_add, ← pow_succ, hk']

private lemma orderOf_eq_of_pow_eq_one_and_prime_dvd {G : Type*} [Monoid G] (a : G) (N : ℕ)
    (hpow : a ^ N = 1)
    (hmin : ∀ r : ℕ, r.Prime → r ∣ N → a ^ (N / r) ≠ 1) :
    orderOf a = N := by
  have hdvd : orderOf a ∣ N := orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨k, hk⟩ := hdvd
  by_contra hne
  have hk1 : k ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hk
    exact hne hk.symm
  obtain ⟨r, hrp, hrk⟩ := Nat.exists_prime_and_dvd hk1
  have hrN : r ∣ N := by rw [hk]; exact dvd_mul_of_dvd_right hrk _
  obtain ⟨c, rfl⟩ := hrk
  have hdiv : orderOf a ∣ N / r := by
    have hEq : N / r = orderOf a * c := by
      rw [hk, ← mul_assoc, mul_comm (orderOf a) r, mul_assoc, Nat.mul_div_cancel_left _ hrp.pos]
    rw [hEq]
    exact dvd_mul_right _ _
  have h1 : a ^ (N / r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdiv
  exact hmin r hrp hrN h1

private lemma mem_of_prime_dvd_prod {r : ℕ} (hr : r.Prime) :
    ∀ {fs : List ℕ}, (∀ x ∈ fs, x.Prime) → r ∣ fs.prod → r ∈ fs
  | [], _, hd => by
      simp at hd
      exact absurd hd hr.ne_one
  | x :: xs, hxs, hd => by
      rw [List.prod_cons] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have hx : x.Prime := hxs x List.mem_cons_self
        have heq : r = x := (Nat.prime_dvd_prime_iff_eq hr hx).mp h1
        exact heq ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _
          (mem_of_prime_dvd_prod hr (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) h2)

private def checkPrimRoot (a N m : ℕ) (fs : List ℕ) : Bool :=
  decide (1 < m) && decide (N < 1048576) &&
  fs.all isPrimeBool && (fs.prod == N) &&
  (powModFuel 20 a N m % m == 1) &&
  fs.all fun r => powModFuel 20 a (N / r) m % m != 1

private lemma checkPrimRoot_sound {a N m : ℕ} {fs : List ℕ}
    (h : checkPrimRoot a N m fs = true) : orderOf (a : ZMod m) = N := by
  simp only [checkPrimRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne] at h
  rcases h with ⟨⟨⟨⟨⟨hm, hNlt⟩, hfs_p⟩, hprod⟩, hpow⟩, hmin⟩
  have h1mod : 1 % m = 1 := Nat.mod_eq_of_lt hm
  have hN20 : N < 2 ^ 20 := hNlt
  apply orderOf_eq_of_pow_eq_one_and_prime_dvd _ N
  · rw [← powModFuel_spec 20 a N m hN20, ← Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff' (powModFuel 20 a N m) 1 m).mpr (by rw [h1mod]; exact hpow)
  · intro r hr hrN hbad
    have hrmem : r ∈ fs := mem_of_prime_dvd_prod hr
      (fun x hx => isPrimeBool_sound (hfs_p x hx)) (hprod.symm ▸ hrN)
    have hdivlt : N / r < 2 ^ 20 := lt_of_le_of_lt (Nat.div_le_self N r) hN20
    rw [← powModFuel_spec 20 a (N / r) m hdivlt, ← Nat.cast_one] at hbad
    have hmod := (ZMod.natCast_eq_natCast_iff' (powModFuel 20 a (N / r) m) 1 m).mp hbad
    rw [h1mod] at hmod
    exact hmin r hrmem hmod

private def bellVals : List ℕ :=
  [1,
   1,
   2,
   5,
   15,
   52,
   203,
   877,
   4140,
   21147,
   115975,
   678570,
   4213597,
   27644437,
   190899322,
   1382958545,
   10480142147,
   82864869804,
   682076806159,
   5832742205057,
   51724158235372,
   474869816156751,
   4506715738447323,
   44152005855084346,
   445958869294805289,
   4638590332229999353,
   49631246523618756274,
   545717047936059989389,
   6160539404599934652455,
   71339801938860275191172,
   846749014511809332450147,
   10293358946226376485095653,
   128064670049908713818925644,
   1629595892846007606764728147,
   21195039388640360462388656799,
   281600203019560266563340426570,
   3819714729894818339975525681317,
   52868366208550447901945575624941,
   746289892095625330523099540639146,
   10738823330774692832768857986425209,
   157450588391204931289324344702531067,
   2351152507740617628200694077243788988,
   35742549198872617291353508656626642567,
   552950118797165484321714693280737767385,
   8701963427387055089023600531855797148876,
   139258505266263669602347053993654079693415,
   2265418219334494002928484444705392276158355,
   37450059502461511196505342096431510120174682]

private def dotChoose (n : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ
  | _, _, acc, [] => acc
  | j, c, acc, b :: bs =>
      if n < j then acc
      else dotChoose n (j + 1) (c * (n - j) / (j + 1)) (acc + c * b) bs

private lemma dotChoose_spec (n : ℕ) :
    ∀ (bs : List ℕ) (j acc : ℕ),
      n + 1 ≤ j + bs.length →
      (∀ t, j + t ≤ n → bs.getD t 0 = (j + t).bell) →
      dotChoose n j (n.choose j) acc bs =
        acc + ∑ t ∈ Finset.range (n + 1 - j), n.choose (j + t) * (j + t).bell
  | [], j, acc, hlen, _ => by
    simp only [List.length_nil, add_zero] at hlen
    have hsub : n + 1 - j = 0 := by omega
    simp [dotChoose, hsub]
  | b :: bs, j, acc, hlen, hbs => by
    simp only [dotChoose]
    by_cases hgt : n < j
    · rw [if_pos hgt]
      have hsub : n + 1 - j = 0 := by omega
      simp [hsub]
    · rw [if_neg hgt]
      have hstep : n.choose j * (n - j) / (j + 1) = n.choose (j + 1) := by
        rw [← Nat.choose_succ_right_eq n j, Nat.mul_div_cancel _ (Nat.succ_pos j)]
      have hb : b = j.bell := by
        have h0 := hbs 0 (by omega)
        simpa using h0
      rw [hstep, hb]
      have hlen' : n + 1 ≤ (j + 1) + bs.length := by simp at hlen; omega
      have hbs' : ∀ t, (j + 1) + t ≤ n → bs.getD t 0 = ((j + 1) + t).bell := by
        intro t ht
        have h1 := hbs (t + 1) (by omega)
        have hidx : j + (t + 1) = j + 1 + t := by omega
        rw [hidx] at h1
        simpa using h1
      rw [dotChoose_spec n bs (j + 1) (acc + n.choose j * j.bell) hlen' hbs']
      have hrange : n + 1 - j = (n + 1 - (j + 1)) + 1 := by omega
      rw [hrange, Finset.sum_range_succ']
      have hsum :
          (∑ t ∈ Finset.range (n + 1 - (j + 1)), n.choose (j + 1 + t) * (j + 1 + t).bell) =
          (∑ t ∈ Finset.range (n + 1 - (j + 1)), n.choose (j + (t + 1)) * (j + (t + 1)).bell) :=
        Finset.sum_congr rfl fun t _ => by
          have ht : j + 1 + t = j + (t + 1) := by omega
          rw [ht]
      rw [hsum, add_zero]
      omega

private lemma bell_succ_sum (n : ℕ) :
    (n + 1).bell = ∑ j ∈ Finset.range (n + 1), n.choose j * j.bell := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
  have h := Finset.sum_range_reflect (fun j => n.choose j * j.bell) (n + 1)
  rw [← h]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : n + 1 - 1 - i = n - i := by omega
  rw [hsub, Nat.choose_symm hi']

private def checkBellStep (n : ℕ) : Bool :=
  dotChoose n 0 1 0 bellVals == bellVals.getD (n + 1) 0

private def checkAllBells : ℕ → Bool
  | 0 => bellVals.getD 0 0 == 1
  | n + 1 => checkBellStep n && checkAllBells n

private lemma checkAllBells_ok : checkAllBells 47 = true := by decide

private lemma bellVals_len : bellVals.length = 48 := by decide

private lemma bellVals_spec : ∀ k ≤ 47, checkAllBells k = true →
    ∀ j ≤ k, bellVals.getD j 0 = j.bell
  | 0, _, hchk, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [checkAllBells, beq_iff_eq] at hchk
    simpa using hchk
  | k + 1, hk, hchk, j, hj => by
    simp only [checkAllBells, Bool.and_eq_true] at hchk
    have ih := bellVals_spec k (by omega) hchk.2
    by_cases hjk : j ≤ k
    · exact ih j hjk
    · have hjeq : j = k + 1 := by omega
      subst hjeq
      have hstep : dotChoose k 0 1 0 bellVals = bellVals.getD (k + 1) 0 := by
        simpa [checkBellStep] using hchk.1
      rw [← hstep]
      have hspec := dotChoose_spec k bellVals 0 0 (by rw [bellVals_len]; omega)
        (fun t ht => by simpa using ih t (by omega))
      simp only [Nat.choose_zero_right, zero_add, Nat.sub_zero] at hspec
      rw [hspec, bell_succ_sum k]

private lemma bellVals_eq {q : ℕ} (hq : q ≤ 47) : bellVals.getD q 0 = q.bell :=
  bellVals_spec 47 (le_refl 47) checkAllBells_ok q hq

private def allInRangeFuel : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, hi, f => if lo ≤ hi then f lo else true
  | fuel + 1, lo, hi, f =>
      if hi < lo then true
      else if lo == hi then f lo
      else
        let mid := (lo + hi) / 2
        allInRangeFuel fuel lo mid f && allInRangeFuel fuel (mid + 1) hi f

private lemma allInRangeFuel_spec :
    ∀ fuel lo hi (f : ℕ → Bool), hi - lo < 2 ^ fuel →
      allInRangeFuel fuel lo hi f = true →
      ∀ p, lo ≤ p → p ≤ hi → f p = true
  | 0, lo, hi, f, hspan, h, p, hlo, hhi => by
    have heq : p = lo := by simp at hspan; omega
    subst heq
    have hle : p ≤ hi := hhi
    simpa [allInRangeFuel, hle] using h
  | fuel + 1, lo, hi, f, hspan, h, p, hlo, hhi => by
    simp only [allInRangeFuel] at h
    have hnotlt : ¬ hi < lo := by omega
    rw [if_neg hnotlt] at h
    by_cases heq : lo = hi
    · have hbeq : (lo == hi) = true := beq_iff_eq.mpr heq
      rw [if_pos hbeq] at h
      have hp : p = lo := by omega
      rwa [hp]
    · have hbeq : (lo == hi) = false := beq_false_of_ne heq
      rw [if_neg (by simp [hbeq])] at h
      simp only [Bool.and_eq_true] at h
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      by_cases hmid : p ≤ (lo + hi) / 2
      · exact allInRangeFuel_spec fuel lo ((lo + hi) / 2) f (by omega) h.1 p hlo hmid
      · exact allInRangeFuel_spec fuel ((lo + hi) / 2 + 1) hi f (by omega) h.2 p (by omega) hhi

private def table : List (ℕ × ℕ × ℕ × List ℕ) :=
  [(1009, 0, 52, [2, 2, 2, 2, 3, 3, 7]), (1013, 0, 5, [2, 2, 11, 23]),
   (1019, 0, 2, [2, 509]), (1021, 1, 13, [2, 2, 3, 5, 17]),
   (1031, 1, 17, [2, 5, 103]), (1033, 0, 5, [2, 2, 2, 3, 43]),
   (1039, 0, 877, [2, 3, 173]), (1049, 1, 11, [2, 2, 2, 131]),
   (1051, 0, 52, [2, 3, 5, 5, 7]), (1061, 0, 2, [2, 2, 5, 53]),
   (1063, 1, 23, [2, 3, 3, 59]), (1069, 1, 19, [2, 2, 3, 89]),
   (1087, 0, 52, [2, 3, 181]), (1091, 0, 2, [2, 5, 109]),
   (1093, 0, 5, [2, 2, 3, 7, 13]), (1097, 0, 5, [2, 2, 2, 137]),
   (1103, 0, 5, [2, 19, 29]), (1109, 0, 2, [2, 2, 277]),
   (1117, 0, 2, [2, 2, 3, 3, 31]), (1123, 0, 2, [2, 3, 11, 17]),
   (1129, 1, 11, [2, 2, 2, 3, 47]), (1151, 0, 52, [2, 5, 5, 23]),
   (1153, 0, 5, [2, 2, 2, 2, 2, 2, 2, 3, 3]), (1163, 0, 5, [2, 7, 83]),
   (1171, 0, 2, [2, 3, 3, 5, 13]), (1181, 0, 52, [2, 2, 5, 59]),
   (1187, 0, 2, [2, 593]), (1193, 0, 5, [2, 2, 2, 149]),
   (1201, 0, 52, [2, 2, 2, 2, 3, 5, 5]), (1213, 0, 2, [2, 2, 3, 101]),
   (1217, 0, 5, [2, 2, 2, 2, 2, 2, 19]), (1223, 0, 5, [2, 13, 47]),
   (1229, 0, 2, [2, 2, 307]), (1231, 0, 877, [2, 3, 5, 41]),
   (1237, 0, 2, [2, 2, 3, 103]), (1249, 1, 23, [2, 2, 2, 2, 2, 3, 13]),
   (1259, 0, 2, [2, 17, 37]), (1277, 0, 2, [2, 2, 11, 29]),
   (1279, 0, 877, [2, 3, 3, 71]), (1283, 0, 2, [2, 641]),
   (1289, 0, 52, [2, 2, 2, 7, 23]), (1291, 0, 2, [2, 3, 5, 43]),
   (1297, 1, 47, [2, 2, 2, 2, 3, 3, 3, 3]), (1301, 0, 2, [2, 2, 5, 5, 13]),
   (1303, 1, 19, [2, 3, 7, 31]), (1307, 0, 2, [2, 653]),
   (1319, 0, 52, [2, 659]), (1321, 1, 17, [2, 2, 2, 3, 5, 11]),
   (1327, 0, 5, [2, 3, 13, 17]), (1361, 1, 11, [2, 2, 2, 2, 5, 17]),
   (1367, 0, 5, [2, 683]), (1373, 0, 2, [2, 2, 7, 7, 7]),
   (1381, 0, 2, [2, 2, 3, 5, 23]), (1399, 0, 52, [2, 3, 233]),
   (1409, 0, 52, [2, 2, 2, 2, 2, 2, 2, 11]), (1423, 0, 52, [2, 3, 3, 79]),
   (1427, 0, 2, [2, 23, 31]), (1429, 1, 11, [2, 2, 3, 7, 17]),
   (1433, 0, 5, [2, 2, 2, 179]), (1439, 0, 877, [2, 719]),
   (1447, 1, 13, [2, 3, 241]), (1451, 0, 2, [2, 5, 5, 29]),
   (1453, 0, 2, [2, 2, 3, 11, 11]), (1459, 1, 41, [2, 3, 3, 3, 3, 3, 3]),
   (1471, 1, 37, [2, 3, 5, 7, 7]), (1481, 0, 877, [2, 2, 2, 5, 37]),
   (1483, 0, 2, [2, 3, 13, 19]), (1487, 0, 5, [2, 743]),
   (1489, 0, 52, [2, 2, 2, 2, 3, 31]), (1493, 0, 2, [2, 2, 373]),
   (1499, 0, 2, [2, 7, 107])]

private def findRow (p : ℕ) : List (ℕ × ℕ × ℕ × List ℕ) → Option (ℕ × ℕ × ℕ × List ℕ)
  | [] => none
  | e :: es => if e.1 == p then some e else findRow p es

private def checkRow (p : ℕ) (e : ℕ × ℕ × ℕ × List ℕ) : Bool :=
  let (p', mode, val, fs) := e
  p' == p &&
  if mode == 0 then
    (val == 2 || val == 5 || val == 52 || val == 877) &&
    checkPrimRoot val (p - 1) p fs
  else
    isPrimeBool val && decide (val ≤ 47) && decide (2 * val < p) &&
    checkPrimRoot (bellVals.getD val 0 % p) (p - 1) p fs

private def checkAll : Bool :=
  allInRangeFuel 9 1001 1500 fun p =>
    if isPrimeBool p then
      match findRow p table with
      | none => false
      | some e => checkRow p e
    else true

private lemma checkAll_ok : checkAll = true := by decide

end OMA.P_oeis_a237594_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a237594_R1_H2_R1_H1_R1.H1 := by
  intro p hlo hhi hp h2 h5 h52 h877
  have hrow := OMA.P_oeis_a237594_R1_H2_R1_H1_R1_H1.allInRangeFuel_spec 9 1001 1500 _
    (by decide) OMA.P_oeis_a237594_R1_H2_R1_H1_R1_H1.checkAll_ok p (by omega) hhi
  have hpb := OMA.P_oeis_a237594_R1_H2_R1_H1_R1_H1.isPrimeBool_complete hp (by omega)
  simp only [hpb, ↓reduceIte] at hrow
  cases hfind : OMA.P_oeis_a237594_R1_H2_R1_H1_R1_H1.findRow p OMA.P_oeis_a237594_R1_H2_R1_H1_R1_H1.table with
  | none => rw [hfind] at hrow; exact Bool.noConfusion hrow
  | some e =>
    rw [hfind] at hrow
    rcases e with ⟨p', mode, val, fs⟩
    have hchk := hrow
    simp only [OMA.P_oeis_a237594_R1_H2_R1_H1_R1_H1.checkRow, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨_, hbody⟩
    split_ifs at hbody with hmode
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbody
      rcases hbody with ⟨hval, hpr⟩
      have hord : OMA.S_oeis_a237594.IsPrimitiveRootMod val p :=
        OMA.P_oeis_a237594_R1_H2_R1_H1_R1_H1.checkPrimRoot_sound hpr
      rcases hval with ((rfl | rfl) | rfl) | rfl
      · exact absurd hord h2
      · exact absurd hord h5
      · exact absurd hord h52
      · exact absurd hord h877
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
      rcases hbody with ⟨⟨⟨hvp, hvle⟩, hvlt⟩, hpr⟩
      have hord := OMA.P_oeis_a237594_R1_H2_R1_H1_R1_H1.checkPrimRoot_sound hpr
      rw [ZMod.natCast_mod, OMA.P_oeis_a237594_R1_H2_R1_H1_R1_H1.bellVals_eq hvle] at hord
      exact ⟨val, OMA.P_oeis_a237594_R1_H2_R1_H1_R1_H1.isPrimeBool_sound hvp, hvlt, hord⟩
