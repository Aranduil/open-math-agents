import OMAReductions.R_oeis_a380414_R2

namespace OMA.P_oeis_a380414_H2

open OMA.S_oeis_a380414

private theorem beq_true {a b : ℕ} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b :=
  Nat.ne_of_beq_eq_false h

private theorem ble_true {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a :=
  Nat.lt_of_not_le (Nat.not_le_of_not_ble_eq_true (by rw [h]; decide))

private def noDivFrom (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    match Nat.ble (Nat.mul d d) p with
    | false => true
    | true =>
      match Nat.beq (Nat.mod p d) 0 with
      | true => false
      | false => noDivFrom p fuel (Nat.add d 1)

private theorem noDivFrom_spec (p fuel d : ℕ) (h : noDivFrom p fuel d = true) :
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ p → ¬ (k ∣ p) := by
  induction fuel generalizing d with
  | zero => intro k hk1 hk2; omega
  | succ fuel ih =>
    simp only [noDivFrom] at h
    cases hle : Nat.ble (Nat.mul d d) p with
    | false =>
      have hgt : p < d * d := ble_false hle
      intro k hk1 _ hsq
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    | true =>
      rw [hle] at h
      cases hmod : Nat.beq (Nat.mod p d) 0 with
      | true => rw [hmod] at h; cases h
      | false =>
        rw [hmod] at h
        have hne : p % d ≠ 0 := beq_false hmod
        intro k hk1 hk2 hsq hdvd
        by_cases hkd : k = d
        · subst hkd
          exact hne (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h k (by omega) (by omega) hsq hdvd

private theorem noDivFrom_of_prime (p fuel d : ℕ) (hp : p.Prime) (hd : 2 ≤ d) :
    noDivFrom p fuel d = true := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    simp only [noDivFrom]
    cases hle : Nat.ble (Nat.mul d d) p with
    | false => rfl
    | true =>
      have hsq : d * d ≤ p := ble_true hle
      have hne : p % d ≠ 0 := by
        intro h0
        have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h0
        have hlt : d < p := by nlinarith
        rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega
      have hbf : Nat.beq (Nat.mod p d) 0 = false := by
        cases hm : Nat.beq (Nat.mod p d) 0 with
        | false => rfl
        | true => exact absurd (beq_true hm) hne
      rw [hbf]
      exact ih (d + 1) (by omega)

private theorem small_prime_500 (p : ℕ) (h2 : 2 ≤ p) (hlt : p < 500)
    (hnd : noDivFrom p 23 2 = true) : p.Prime := by
  by_contra hnp
  have hne1 : p ≠ 1 := by omega
  have hmp : p.minFac.Prime := Nat.minFac_prime hne1
  have hmdvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hmsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have hm2 : 2 ≤ p.minFac := hmp.two_le
  have hmlt : p.minFac < 2 + 23 := by nlinarith
  exact noDivFrom_spec p 23 2 hnd p.minFac hm2 hmlt hmsq hmdvd

private def allBin (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => if len = 0 then true else f lo
  | d + 1, lo, len =>
    let half := 2 ^ d
    if len ≤ half then allBin f d lo len
    else allBin f d lo half && allBin f d (lo + half) (len - half)

private theorem allBin_true (f : ℕ → Bool) (d lo len : ℕ) (hlen : len ≤ 2 ^ d)
    (h : allBin f d lo len = true) :
    ∀ x, lo ≤ x → x < lo + len → f x = true := by
  induction d generalizing lo len with
  | zero =>
    intro x hx1 hx2
    have hlen1 : len = 1 := by omega
    subst hlen1
    have hx : x = lo := by omega
    subst hx
    simpa [allBin] using h
  | succ d ih =>
    simp only [allBin] at h
    split_ifs at h with hle
    · exact ih lo len hle h
    · simp only [Bool.and_eq_true] at h
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      intro x hx1 hx2
      by_cases hx : x < lo + 2 ^ d
      · exact ih lo (2 ^ d) le_rfl h.1 x hx1 hx
      · exact ih (lo + 2 ^ d) (len - 2 ^ d) (by omega) h.2 x (by omega) (by omega)

private def primes110 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

private theorem primes110_check :
    primes110.all (fun p => 2 ≤ p && p < 500 && noDivFrom p 23 2) = true := by decide +kernel

private theorem primes110_prime : ∀ p ∈ primes110, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp primes110_check p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact small_prime_500 p h.1.1 h.1.2 h.2

private theorem primes110_complete_check :
    allBin (fun p => !(2 ≤ p && noDivFrom p 23 2) || primes110.contains p) 7 0 113 = true := by
  decide +kernel

private theorem prime_lt_113_mem (p : ℕ) (hp : p.Prime) (hlt : p < 113) : p ∈ primes110 := by
  have h := allBin_true _ 7 0 113 (by omega) primes110_complete_check p (by omega) (by omega)
  have h2 : 2 ≤ p := hp.two_le
  have hnd : noDivFrom p 23 2 = true := noDivFrom_of_prime p 23 2 hp (by omega)
  simp only [h2, decide_true, hnd, Bool.and_self, Bool.not_true, Bool.false_or,
    List.contains_eq_mem, decide_eq_true_eq] at h
  exact h

private def firstDiv (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: tl =>
    match Nat.beq (Nat.mod n p) 0 with
    | true => p
    | false => firstDiv n tl

private theorem firstDiv_zero (n : ℕ) (l : List ℕ) (hpos : ∀ p ∈ l, 0 < p)
    (h : firstDiv n l = 0) :
    ∀ p ∈ l, ¬ (p ∣ n) := by
  induction l with
  | nil => intro p hp; simp at hp
  | cons p tl ih =>
    simp only [firstDiv] at h
    cases hmod : Nat.beq (Nat.mod n p) 0 with
    | true =>
      rw [hmod] at h
      have hp0 : 0 < p := hpos p (List.mem_cons_self ..)
      have hpz : p = 0 := h
      omega
    | false =>
      rw [hmod] at h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | htl
      · intro hdvd; exact beq_false hmod (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (fun r hr => hpos r (List.mem_cons_of_mem _ hr)) h q htl

private theorem firstDiv_ne_zero (n : ℕ) (l : List ℕ) (hpos : ∀ p ∈ l, 0 < p)
    (hne : firstDiv n l ≠ 0) : firstDiv n l ∈ l ∧ firstDiv n l ∣ n := by
  induction l with
  | nil => simp [firstDiv] at hne
  | cons p tl ih =>
    simp only [firstDiv] at hne ⊢
    cases hmod : Nat.beq (Nat.mod n p) 0 with
    | true =>
      exact ⟨List.mem_cons_self .., Nat.dvd_of_mod_eq_zero (beq_true hmod)⟩
    | false =>
      rw [hmod] at hne
      have hrec := ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq)) hne
      exact ⟨List.mem_cons_of_mem _ hrec.1, hrec.2⟩

private def divOut (p : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n =>
    match Nat.beq (Nat.mod n p) 0 with
    | true => divOut p fuel (Nat.div n p)
    | false => n

private theorem divOut_eq_one (p fuel n : ℕ) (h : divOut p fuel n = 1) :
    ∃ k, n = p ^ k := by
  induction fuel generalizing n with
  | zero => exact ⟨0, by simpa [divOut] using h⟩
  | succ fuel ih =>
    simp only [divOut] at h
    cases hmod : Nat.beq (Nat.mod n p) 0 with
    | true =>
      rw [hmod] at h
      rcases ih (n / p) h with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero (beq_true hmod)
      rw [pow_succ', ← hk, Nat.mul_div_cancel' hdvd]
    | false =>
      rw [hmod] at h
      exact ⟨0, by simpa using h⟩

private theorem divOut_pow (p fuel k : ℕ) (hp : 2 ≤ p) (hk : k ≤ fuel) :
    divOut p fuel (p ^ k) = 1 := by
  induction fuel generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ fuel ih =>
    cases k with
    | zero =>
      simp only [pow_zero, divOut]
      have hmod : 1 % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      cases hm : Nat.beq (Nat.mod 1 p) 0 with
      | false => rfl
      | true => exact absurd (beq_true hm) hmod
    | succ k =>
      simp only [divOut]
      have hmod : Nat.mod (p ^ (k + 1)) p = 0 := by
        change p ^ (k + 1) % p = 0
        rw [pow_succ', Nat.mul_mod_right]
      rw [hmod]
      have hdiv : Nat.div (p ^ (k + 1)) p = p ^ k := by
        change p ^ (k + 1) / p = p ^ k
        rw [pow_succ', Nat.mul_div_right _ (by omega)]
      rw [hdiv]
      exact ih k (by omega)

private theorem divOut_dvd_and_not_dvd (p fuel n : ℕ) (hp : 2 ≤ p) (hn : n < 2 ^ fuel) :
    divOut p fuel n ∣ n ∧ (n ≠ 0 → ¬ (p ∣ divOut p fuel n)) ∧
    ∃ k, n = p ^ k * divOut p fuel n := by
  induction fuel generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨dvd_refl 0, fun h => absurd rfl h, 0, by simp [divOut]⟩
  | succ fuel ih =>
    simp only [divOut]
    cases hmod : Nat.beq (Nat.mod n p) 0 with
    | true =>
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero (beq_true hmod)
      have hlt : n / p < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        have hle : n / p ≤ n / 2 := Nat.div_le_div_left hp (by omega)
        omega
      rcases ih (n / p) hlt with ⟨h1, h2, k, hk⟩
      refine ⟨dvd_trans h1 (Nat.div_dvd_of_dvd hdvd), fun hn0 => ?_, k + 1, ?_⟩
      · apply h2
        intro hq0
        have := Nat.mul_div_cancel' hdvd
        rw [hq0, mul_zero] at this
        exact hn0 this.symm
      · calc n = p * (n / p) := (Nat.mul_div_cancel' hdvd).symm
          _ = p * (p ^ k * divOut p fuel (n / p)) := congrArg (p * ·) hk
          _ = p ^ (k + 1) * divOut p fuel (n / p) := by rw [pow_succ', mul_assoc]
    | false =>
      refine ⟨dvd_refl n, fun _ hdvd => beq_false hmod (Nat.mod_eq_zero_of_dvd hdvd), 0, by simp⟩

private def isPrimePow110 (n : ℕ) : Bool :=
  match Nat.ble 2 n with
  | false => false
  | true =>
    let p := firstDiv n primes110
    match Nat.beq p 0 with
    | true => true
    | false => Nat.beq (divOut p 14 n) 1

private theorem isPrimePow110_iff (n : ℕ) (hlt : n < 12769) :
    isPrimePow110 n = true ↔ IsPrimePow n := by
  constructor
  · intro h
    simp only [isPrimePow110] at h
    cases h2 : Nat.ble 2 n with
    | false => rw [h2] at h; cases h
    | true =>
      rw [h2] at h
      have h2le : 2 ≤ n := ble_true h2
      dsimp only at h
      cases h0 : Nat.beq (firstDiv n primes110) 0 with
      | true =>
        have hf0 : firstDiv n primes110 = 0 := beq_true h0
        have hpos : ∀ q ∈ primes110, 0 < q := fun q hq => (primes110_prime q hq).pos
        have hno : ∀ p ∈ primes110, ¬ (p ∣ n) := firstDiv_zero n primes110 hpos hf0
        have hprime : n.Prime := by
          by_contra hnp
          have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
          have hmsq : n.minFac * n.minFac ≤ n := by
            have := Nat.minFac_sq_le_self (by omega) hnp
            nlinarith
          have hmlt : n.minFac < 113 := by nlinarith
          exact hno n.minFac (prime_lt_113_mem _ hmp hmlt) (Nat.minFac_dvd n)
        exact hprime.isPrimePow
      | false =>
        rw [h0] at h
        have hfne : firstDiv n primes110 ≠ 0 := beq_false h0
        have hdiv1 : divOut (firstDiv n primes110) 14 n = 1 := beq_true h
        have hpos : ∀ q ∈ primes110, 0 < q := fun q hq => (primes110_prime q hq).pos
        have hfd := firstDiv_ne_zero n primes110 hpos hfne
        have hp : (firstDiv n primes110).Prime := primes110_prime _ hfd.1
        rcases divOut_eq_one _ 14 n hdiv1 with ⟨k, hk⟩
        have hkpos : 0 < k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; simp at hk; omega
        rw [isPrimePow_nat_iff]
        exact ⟨firstDiv n primes110, k, hp, hkpos, hk.symm⟩
  · intro hpp
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨r, k, hr, hkpos, rfl⟩
    have h2le : 2 ≤ r ^ k := by
      calc 2 ≤ r := hr.two_le
        _ = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ k := Nat.pow_le_pow_right hr.pos hkpos
    simp only [isPrimePow110]
    have hb2 : Nat.ble 2 (r ^ k) = true := Nat.ble_eq.mpr h2le
    rw [hb2]
    dsimp only
    cases h0 : Nat.beq (firstDiv (r ^ k) primes110) 0 with
    | true => rfl
    | false =>
      have hfne : firstDiv (r ^ k) primes110 ≠ 0 := beq_false h0
      have hpos : ∀ q ∈ primes110, 0 < q := fun q hq => (primes110_prime q hq).pos
      have hfd := firstDiv_ne_zero (r ^ k) primes110 hpos hfne
      have hp : (firstDiv (r ^ k) primes110).Prime := primes110_prime _ hfd.1
      have hdvd_r : firstDiv (r ^ k) primes110 ∣ r := hp.dvd_of_dvd_pow hfd.2
      have heq_r : firstDiv (r ^ k) primes110 = r := by
        rcases hr.eq_one_or_self_of_dvd _ hdvd_r with h1 | h2
        · exact absurd h1 hp.ne_one
        · exact h2
      rw [heq_r]
      have hk14 : k ≤ 14 := by
        by_contra hgt
        have h15 : 15 ≤ k := by omega
        have hpow : 2 ^ 15 ≤ r ^ k :=
          le_trans (Nat.pow_le_pow_right (by omega) h15) (Nat.pow_le_pow_left hr.two_le k)
        omega
      rw [divOut_pow r 14 k hr.two_le hk14]
      rfl

private def noPPBetween (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
    match isPrimePow110 lo with
    | true => false
    | false => noPPBetween (Nat.add lo 1) len

private theorem noPPBetween_spec (lo len : ℕ) (hhi : lo + len ≤ 12769)
    (h : noPPBetween lo len = true) :
    ∀ m, lo ≤ m → m < lo + len → ¬ IsPrimePow m := by
  induction len generalizing lo with
  | zero => intro m h1 h2; omega
  | succ len ih =>
    simp only [noPPBetween] at h
    cases hpp_b : isPrimePow110 lo with
    | true => rw [hpp_b] at h; cases h
    | false =>
      rw [hpp_b] at h
      intro m h1 h2
      by_cases hm : m = lo
      · subst hm
        intro hpp
        have := (isPrimePow110_iff m (by omega)).mpr hpp
        rw [hpp_b] at this; cases this
      · exact ih (lo + 1) (by omega) h m (by omega) (by omega)

private theorem count_eq_of_no_pp (a b : ℕ) (hab : a ≤ b)
    (hno : ∀ m, a ≤ m → m < b → ¬ IsPrimePow m) :
    Nat.count IsPrimePow b = Nat.count IsPrimePow a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; rfl
    · have hab' : a ≤ b := by omega
      rw [Nat.count_succ, if_neg (hno b hab' (by omega)), add_zero]
      exact ih hab' (fun m hm1 hm2 => hno m hm1 (by omega))

private def checkQList : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, q :: tl =>
    match Nat.ble (Nat.add prev 1) q with
    | false => false
    | true =>
      match Nat.ble q 12768 with
      | false => false
      | true =>
        match isPrimePow110 q with
        | false => false
        | true =>
          match noPPBetween (Nat.add prev 1) (Nat.sub (Nat.sub q prev) 1) with
          | false => false
          | true => checkQList q tl

private theorem checkQList_map_aux (prev idx : ℕ) (qs : List ℕ)
    (hcnt : Nat.count IsPrimePow (prev + 1) = idx)
    (h : checkQList prev qs = true) :
    (List.range' idx qs.length).map OMA.S_oeis_a380414.q = qs ∧
    Nat.count IsPrimePow (qs.getLastD prev + 1) = idx + qs.length := by
  induction qs generalizing prev idx with
  | nil => simp [List.getLastD, hcnt]
  | cons qk tl ih =>
    simp only [checkQList] at h
    cases h1 : Nat.ble (Nat.add prev 1) qk with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      cases h2 : Nat.ble qk 12768 with
      | false => rw [h2] at h; cases h
      | true =>
        rw [h2] at h
        cases h3 : isPrimePow110 qk with
        | false => rw [h3] at h; cases h
        | true =>
          rw [h3] at h
          cases h4 : noPPBetween (Nat.add prev 1) (Nat.sub (Nat.sub qk prev) 1) with
          | false => rw [h4] at h; cases h
          | true =>
            rw [h4] at h
            have hlt : prev + 1 ≤ qk := ble_true h1
            have hlt12 : qk ≤ 12768 := ble_true h2
            have hpp : IsPrimePow qk := (isPrimePow110_iff qk (by omega)).mp h3
            have hno : ∀ m, prev + 1 ≤ m → m < qk → ¬ IsPrimePow m := by
              have := noPPBetween_spec (prev + 1) (qk - prev - 1) (by omega) h4
              intro m hm1 hm2; exact this m hm1 (by omega)
            have hcnt_q : Nat.count IsPrimePow qk = idx := by
              rw [count_eq_of_no_pp (prev + 1) qk (by omega) hno, hcnt]
            have hq_eq : OMA.S_oeis_a380414.q idx = qk := by
              rw [OMA.S_oeis_a380414.q, ← hcnt_q]
              exact Nat.nth_count hpp
            have hcnt_q1 : Nat.count IsPrimePow (qk + 1) = idx + 1 := by
              rw [Nat.count_succ, if_pos hpp, hcnt_q]
            rcases ih qk (idx + 1) hcnt_q1 h with ⟨hmap, hlast⟩
            constructor
            · simp only [List.length_cons, List.range'_succ, List.map_cons, hq_eq, hmap]
            · cases tl with
              | nil => simpa [List.getLastD] using hcnt_q1
              | cons t2 tl2 =>
                have hgl : (qk :: t2 :: tl2).getLastD prev = (t2 :: tl2).getLastD qk := rfl
                rw [hgl, hlast]
                simp only [List.length_cons]
                omega

private theorem checkQList_map (prev idx len last : ℕ) (qs : List ℕ)
    (hlen : qs.length = len) (hlast : qs.getLastD prev = last)
    (hcnt : Nat.count IsPrimePow (prev + 1) = idx)
    (h : checkQList prev qs = true) :
    (List.range' idx len).map OMA.S_oeis_a380414.q = qs ∧
    Nat.count IsPrimePow (last + 1) = idx + len := by
  have hs := checkQList_map_aux prev idx qs hcnt h
  rw [hlen, hlast] at hs
  exact hs

-- Fast totient: zero-pair common path + direct Nat primitives + match Bool

private def medPrimes : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439]

private def P_med : ℕ := 1148009779463724869752641044503439352914643609433120834202050599793852897965173413063138929705065910036206798477654985486094399976266134780423038459031248913692142143770333531223

private theorem P_med_eq : P_med = medPrimes.prod := by decide +kernel

private theorem medPrimes_check :
    medPrimes.all (fun p => 11 ≤ p && p < 500 && noDivFrom p 23 2) = true := by decide +kernel

private theorem medPrimes_prime : ∀ p ∈ medPrimes, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp medPrimes_check p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact small_prime_500 p (by omega) h.1.2 h.2

private theorem medPrimes_complete_check :
    allBin (fun p => !(11 ≤ p && noDivFrom p 23 2) || medPrimes.contains p) 9 0 443 = true := by
  decide +kernel

private theorem prime_11_443_mem (p : ℕ) (hp : p.Prime) (hlo : 11 ≤ p) (hhi : p < 443) :
    p ∈ medPrimes := by
  have h := allBin_true _ 9 0 443 (by omega) medPrimes_complete_check p (by omega) (by omega)
  have hnd : noDivFrom p 23 2 = true := noDivFrom_of_prime p 23 2 hp (by omega)
  simp only [hlo, decide_true, hnd, Bool.and_self, Bool.not_true, Bool.false_or,
    List.contains_eq_mem, decide_eq_true_eq] at h
  exact h

private def isSortedList : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: tl => a < b && isSortedList (b :: tl)

private theorem isSortedList_pairwise (l : List ℕ) (h : isSortedList l = true) :
    l.Pairwise (· < ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b tl2 =>
      simp only [isSortedList, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      rw [List.pairwise_cons] at hpw ⊢
      refine ⟨fun x hx => ?_, List.pairwise_cons.mpr hpw⟩
      rcases List.mem_cons.mp hx with rfl | hx2
      · exact h.1
      · exact lt_trans h.1 (hpw.1 x hx2)

private theorem medPrimes_sorted : medPrimes.Pairwise (· < ·) :=
  isSortedList_pairwise medPrimes (by decide +kernel)

private def gcdFuel : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | fuel + 1, a, b =>
    match Nat.beq b 0 with
    | true => a
    | false => gcdFuel fuel b (Nat.mod a b)

private theorem two_step_mod_lt (a b : ℕ) (hb : 0 < b) (hr : 0 < a % b) :
    2 * (b % (a % b)) < b := by
  have hrb : a % b < b := Nat.mod_lt a hb
  by_cases hhalf : 2 * (a % b) ≤ b
  · have := Nat.mod_lt b hr
    omega
  · have hsub : b % (a % b) = b - a % b := by
      rw [Nat.mod_eq_sub_mod (le_of_lt hrb), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem gcdFuel_eq (k a b : ℕ) (hb : b < 2 ^ k) :
    gcdFuel (2 * k) a b = Nat.gcd a b := by
  induction k generalizing a b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0
    simp [gcdFuel]
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [h2]
    simp only [gcdFuel]
    cases hb0 : Nat.beq b 0 with
    | true =>
      have := beq_true hb0
      subst this
      simp
    | false =>
      have hbne : b ≠ 0 := beq_false hb0
      cases hr0 : Nat.beq (Nat.mod a b) 0 with
      | true =>
        have hr : a % b = 0 := beq_true hr0
        rw [Nat.gcd_comm, Nat.gcd_rec, hr, Nat.gcd_zero_left]
      | false =>
        have hrne : a % b ≠ 0 := beq_false hr0
        dsimp only
        have hlt : b % (a % b) < 2 ^ k := by
          have hts := two_step_mod_lt a b (by omega) (by omega)
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
        change gcdFuel (2 * k) (a % b) (b % (a % b)) = Nat.gcd a b
        rw [ih (a % b) (b % (a % b)) hlt]
        have h1 : Nat.gcd (a % b) (b % (a % b)) = Nat.gcd b (a % b) := by
          rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        have h2' : Nat.gcd b (a % b) = Nat.gcd a b := by
          rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        rw [h1, h2']

private def stripDiv (p : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, tmp, res => (tmp, res)
  | fuel + 1, tmp, res =>
    let q := Nat.div tmp p
    match Nat.beq (Nat.mod q p) 0 with
    | true => stripDiv p fuel q (Nat.mul res p)
    | false => (q, Nat.mul res (Nat.sub p 1))

private theorem stripDiv_spec (p fuel tmp res : ℕ) (hp : p.Prime) (hdvd : p ∣ tmp)
    (htmp : tmp < 2 ^ fuel) :
    let r := stripDiv p fuel tmp res
    r.2 * r.1.totient = res * tmp.totient ∧ r.1 ∣ tmp ∧ (tmp ≠ 0 → ¬ (p ∣ r.1)) := by
  induction fuel generalizing tmp res with
  | zero =>
    have h0 : tmp = 0 := by omega
    subst h0
    simp [stripDiv]
  | succ fuel ih =>
    simp only [stripDiv]
    cases hmod2 : Nat.beq (Nat.mod (Nat.div tmp p) p) 0 with
    | true =>
      have hdvd2 : p ∣ tmp / p := Nat.dvd_of_mod_eq_zero (beq_true hmod2)
      have hlt : tmp / p < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        have hle : tmp / p ≤ tmp / 2 := Nat.div_le_div_left hp.two_le (by omega)
        omega
      rcases ih (tmp / p) (res * p) hdvd2 hlt with ⟨htot, hdv, hnd⟩
      dsimp only
      change (stripDiv p fuel (tmp / p) (res * p)).2 * (stripDiv p fuel (tmp / p) (res * p)).1.totient = res * tmp.totient ∧
        (stripDiv p fuel (tmp / p) (res * p)).1 ∣ tmp ∧ (tmp ≠ 0 → ¬ (p ∣ (stripDiv p fuel (tmp / p) (res * p)).1))
      refine ⟨?_, dvd_trans hdv (Nat.div_dvd_of_dvd hdvd), fun hne0 => ?_⟩
      · rw [htot, mul_assoc, ← Nat.totient_mul_of_prime_of_dvd hp hdvd2, Nat.mul_div_cancel' hdvd]
      · apply hnd
        intro hq0
        have := Nat.mul_div_cancel' hdvd
        rw [hq0, mul_zero] at this
        exact hne0 this.symm
    | false =>
      have hndvd2 : ¬ (p ∣ tmp / p) := fun h => beq_false hmod2 (Nat.mod_eq_zero_of_dvd h)
      refine ⟨?_, Nat.div_dvd_of_dvd hdvd, fun _ => hndvd2⟩
      change res * (p - 1) * (tmp / p).totient = res * tmp.totient
      rw [mul_assoc, ← Nat.totient_mul_of_prime_of_not_dvd hp hndvd2, Nat.mul_div_cancel' hdvd]

private theorem stripDiv_eq_pow_mul (p fuel tmp res : ℕ) (hp : p.Prime) (hdvd : p ∣ tmp)
    (htmp : tmp < 2 ^ fuel) :
    ∃ m, tmp = p ^ m * (stripDiv p fuel tmp res).1 := by
  induction fuel generalizing tmp res with
  | zero => exact ⟨0, by simp [stripDiv]⟩
  | succ fl ihf =>
    simp only [stripDiv]
    cases hm : Nat.beq (Nat.mod (Nat.div tmp p) p) 0 with
    | false => exact ⟨1, by rw [pow_one]; exact (Nat.mul_div_cancel' hdvd).symm⟩
    | true =>
      have hd2 : p ∣ tmp / p := Nat.dvd_of_mod_eq_zero (beq_true hm)
      have hlt2 : tmp / p < 2 ^ fl := by
        have hpow : 2 ^ (fl + 1) = 2 * 2 ^ fl := by ring
        have hle2 : tmp / p ≤ tmp / 2 := Nat.div_le_div_left hp.two_le (by omega)
        omega
      rcases ihf (tmp / p) (res * p) hd2 hlt2 with ⟨m, hm_eq⟩
      refine ⟨m + 1, ?_⟩
      calc tmp = p * (tmp / p) := (Nat.mul_div_cancel' hdvd).symm
        _ = p * (p ^ m * (stripDiv p fl (tmp / p) (res * p)).1) := congrArg (p * ·) hm_eq
        _ = p ^ (m + 1) * (stripDiv p fl (tmp / p) (res * p)).1 := by rw [pow_succ', mul_assoc]

private def stripMedFuel (fuel : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], tmp, res, _ => (tmp, res)
  | p :: tl, tmp, res, g =>
    match Nat.beq g 1 with
    | true => (tmp, res)
    | false =>
      match Nat.ble (Nat.mul p p) g with
      | false => stripDiv g fuel tmp res
      | true =>
        match Nat.beq (Nat.mod g p) 0 with
        | true =>
          let r := stripDiv p fuel tmp res
          stripMedFuel fuel tl r.1 r.2 (divOut p fuel (Nat.div g p))
        | false => stripMedFuel fuel tl tmp res g

private theorem stripMedFuel_spec (fuel : ℕ) (l : List ℕ) (tmp res g : ℕ)
    (htmp : tmp < 2 ^ fuel) (htmp0 : tmp ≠ 0) (hg : g < 2 ^ fuel) (hg0 : g ≠ 0)
    (hg_dvd_tmp : g ∣ tmp)
    (hpr : ∀ q ∈ l, q.Prime) (hsorted : l.Pairwise (· < ·))
    (hsub : ∀ q, q.Prime → q ∣ g → q ∈ l) :
    let r := stripMedFuel fuel l tmp res g
    r.2 * r.1.totient = res * tmp.totient ∧ r.1 ∣ tmp ∧
    (∀ q, q.Prime → q ∣ g → ¬ (q ∣ r.1)) := by
  induction l generalizing tmp res g with
  | nil =>
    refine ⟨rfl, dvd_refl tmp, fun q hq hdvd => ?_⟩
    exact absurd (hsub q hq hdvd) (by simp)
  | cons p tl ih =>
    simp only [stripMedFuel]
    have hp : p.Prime := hpr p (List.mem_cons_self ..)
    have htl_pr : ∀ q ∈ tl, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    rw [List.pairwise_cons] at hsorted
    cases hg1 : Nat.beq g 1 with
    | true =>
      have := beq_true hg1
      subst this
      exact ⟨rfl, dvd_refl tmp, fun q hq hdvd => absurd hdvd hq.not_dvd_one⟩
    | false =>
      have hgne1 : g ≠ 1 := beq_false hg1
      cases hle : Nat.ble (Nat.mul p p) g with
      | false =>
        have hgt : g < p * p := ble_false hle
        have hg_prime : g.Prime := by
          by_contra hnp
          have hmp : g.minFac.Prime := Nat.minFac_prime hgne1
          have hmdvd : g.minFac ∣ g := Nat.minFac_dvd g
          have hmem : g.minFac ∈ p :: tl := hsub g.minFac hmp hmdvd
          have hp_le : p ≤ g.minFac := by
            rcases List.mem_cons.mp hmem with rfl | htl
            · exact le_rfl
            · exact le_of_lt (hsorted.1 _ htl)
          have hmsq : g.minFac * g.minFac ≤ g := by
            have := Nat.minFac_sq_le_self (by omega) hnp
            nlinarith
          have : p * p ≤ g.minFac * g.minFac := Nat.mul_le_mul hp_le hp_le
          omega
        rcases stripDiv_spec g fuel tmp res hg_prime hg_dvd_tmp htmp with ⟨htot, hdv, hnd⟩
        refine ⟨htot, hdv, fun q hq hqg => ?_⟩
        rcases hg_prime.eq_one_or_self_of_dvd q hqg with hq1 | rfl
        · exact absurd hq1 hq.ne_one
        · exact hnd htmp0
      | true =>
        cases hmod : Nat.beq (Nat.mod g p) 0 with
        | true =>
          have hpg : p ∣ g := Nat.dvd_of_mod_eq_zero (beq_true hmod)
          have hptmp : p ∣ tmp := dvd_trans hpg hg_dvd_tmp
          rcases stripDiv_spec p fuel tmp res hp hptmp htmp with ⟨htot1, hdv1, hnd1⟩
          have hgdiv_lt : g / p < 2 ^ fuel :=
            lt_of_le_of_lt (Nat.div_le_self g p) hg
          have hgdiv_ne0 : g / p ≠ 0 := by
            intro h0; have := Nat.mul_div_cancel' hpg; rw [h0, mul_zero] at this; exact hg0 this.symm
          rcases divOut_dvd_and_not_dvd p fuel (g / p) hp.two_le hgdiv_lt with ⟨hg'dvd0, hg'nd, k, hgk0⟩
          have hg'dvd : divOut p fuel (g / p) ∣ g := dvd_trans hg'dvd0 (Nat.div_dvd_of_dvd hpg)
          have hgk : g = p ^ (k + 1) * divOut p fuel (g / p) := by
            calc g = p * (g / p) := (Nat.mul_div_cancel' hpg).symm
              _ = p * (p ^ k * divOut p fuel (g / p)) := congrArg (p * ·) hgk0
              _ = p ^ (k + 1) * divOut p fuel (g / p) := by rw [pow_succ', mul_assoc]
          have htmp1_lt : (stripDiv p fuel tmp res).1 < 2 ^ fuel :=
            lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdv1) htmp
          have htmp1_ne0 : (stripDiv p fuel tmp res).1 ≠ 0 := by
            intro h0; rw [h0] at hdv1; exact htmp0 (Nat.eq_zero_of_zero_dvd hdv1)
          have hg'_lt : divOut p fuel (g / p) < 2 ^ fuel :=
            lt_of_le_of_lt (Nat.le_of_dvd (by omega) hg'dvd) hg
          have hg'_ne0 : divOut p fuel (g / p) ≠ 0 := by
            intro h0; rw [h0] at hg'dvd; exact hg0 (Nat.eq_zero_of_zero_dvd hg'dvd)
          have hg'_dvd_tmp1 : divOut p fuel (g / p) ∣ (stripDiv p fuel tmp res).1 := by
            have hcop : Nat.Coprime (divOut p fuel (g / p)) p :=
              (hp.coprime_iff_not_dvd.mpr (hg'nd hgdiv_ne0)).symm
            have htmp_eq : ∃ m, tmp = p ^ m * (stripDiv p fuel tmp res).1 :=
              stripDiv_eq_pow_mul p fuel tmp res hp hptmp htmp
            rcases htmp_eq with ⟨m, hm_eq⟩
            have hd_tmp : divOut p fuel (g / p) ∣ p ^ m * (stripDiv p fuel tmp res).1 := by
              rw [← hm_eq]; exact dvd_trans hg'dvd hg_dvd_tmp
            exact (hcop.pow_right m).dvd_of_dvd_mul_left hd_tmp
          have hsub' : ∀ q, q.Prime → q ∣ divOut p fuel (g / p) → q ∈ tl := by
            intro q hq hqg'
            have hmem := hsub q hq (dvd_trans hqg' hg'dvd)
            rcases List.mem_cons.mp hmem with rfl | htl
            · exact absurd hqg' (hg'nd hgdiv_ne0)
            · exact htl
          rcases ih _ _ _ htmp1_lt htmp1_ne0 hg'_lt hg'_ne0 hg'_dvd_tmp1 htl_pr hsorted.2 hsub' with ⟨htot2, hdv2, hnd2⟩
          refine ⟨htot2.trans htot1, dvd_trans hdv2 hdv1, fun q hq hqg => ?_⟩
          by_cases hqp : q = p
          · subst hqp
            intro hq2
            exact hnd1 htmp0 (dvd_trans hq2 hdv2)
          · rw [hgk] at hqg
            rcases hq.dvd_mul.mp hqg with hqp_pow | hqg'
            · have hd1 : q ∣ p := hq.dvd_of_dvd_pow hqp_pow
              rcases hp.eq_one_or_self_of_dvd q hd1 with h1 | h2
              · exact absurd h1 hq.ne_one
              · exact absurd h2 hqp
            · exact hnd2 q hq hqg'
        | false =>
          have hsub' : ∀ q, q.Prime → q ∣ g → q ∈ tl := by
            intro q hq hqg
            have hmem := hsub q hq hqg
            rcases List.mem_cons.mp hmem with rfl | htl
            · exact absurd (Nat.mod_eq_zero_of_dvd hqg) (beq_false hmod)
            · exact htl
          exact ih tmp res g htmp htmp0 hg hg0 hg_dvd_tmp htl_pr hsorted.2 hsub'

private def fastAfter7Aux (fuel gfuel P : ℕ) (l : List ℕ) (tmp res : ℕ) : ℕ :=
  match Nat.beq tmp 1 with
  | true => res
  | false =>
    match Nat.ble 121 tmp with
    | false => Nat.mul res (Nat.sub tmp 1)
    | true =>
      let g := gcdFuel gfuel tmp (Nat.mod P tmp)
      match Nat.beq g 1 with
      | true => Nat.mul res (Nat.sub tmp 1)
      | false =>
        match Nat.ble 121 g with
        | false =>
          let r5 := stripDiv g fuel tmp res
          match Nat.beq r5.1 1 with
          | true => r5.2
          | false => Nat.mul r5.2 (Nat.sub r5.1 1)
        | true =>
          let r5 := stripMedFuel fuel l tmp res g
          match Nat.beq r5.1 1 with
          | true => r5.2
          | false => Nat.mul r5.2 (Nat.sub r5.1 1)

private def fastTotientAux (fuel gfuel P : ℕ) (l : List ℕ) (n : ℕ) : ℕ :=
  let (t1, r1) :=
    match Nat.beq (Nat.mod n 2) 0 with
    | true => stripDiv 2 fuel n 1
    | false => (n, 1)
  let (t2, r2) :=
    match Nat.beq (Nat.mod t1 3) 0 with
    | true => stripDiv 3 fuel t1 r1
    | false => (t1, r1)
  let (t3, r3) :=
    match Nat.beq (Nat.mod t2 5) 0 with
    | true => stripDiv 5 fuel t2 r2
    | false => (t2, r2)
  match Nat.beq (Nat.mod t3 7) 0 with
  | true =>
    let r4 := stripDiv 7 fuel t3 r3
    fastAfter7Aux fuel gfuel P l r4.1 r4.2
  | false =>
    fastAfter7Aux fuel gfuel P l t3 r3

-- Fast specialized version with ZERO pair allocation on common path
private def fastAfter7 (tmp res : ℕ) : ℕ := fastAfter7Aux 18 36 P_med medPrimes tmp res

private def fast7 (tmp res : ℕ) : ℕ :=
  match Nat.beq (Nat.mod tmp 7) 0 with
  | true => let r := stripDiv 7 18 tmp res; fastAfter7 r.1 r.2
  | false => fastAfter7 tmp res

private def fast5 (tmp res : ℕ) : ℕ :=
  match Nat.beq (Nat.mod tmp 5) 0 with
  | true => let r := stripDiv 5 18 tmp res; fast7 r.1 r.2
  | false => fast7 tmp res

private def fast3 (tmp res : ℕ) : ℕ :=
  match Nat.beq (Nat.mod tmp 3) 0 with
  | true => let r := stripDiv 3 18 tmp res; fast5 r.1 r.2
  | false => fast5 tmp res

private def fastTotient (n : ℕ) : ℕ :=
  match Nat.beq (Nat.mod n 2) 0 with
  | true => let r := stripDiv 2 18 n 1; fast3 r.1 r.2
  | false => fast3 n 1

private theorem prime_of_no_small_7 (x : ℕ) (h2 : 2 ≤ x) (hlt : x < 121)
    (h2d : ¬ 2 ∣ x) (h3d : ¬ 3 ∣ x) (h5d : ¬ 5 ∣ x) (h7d : ¬ 7 ∣ x) : x.Prime := by
  by_contra hnp
  have hmp : x.minFac.Prime := Nat.minFac_prime (by omega)
  have hmdvd : x.minFac ∣ x := Nat.minFac_dvd x
  have hmsq : x.minFac * x.minFac ≤ x := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have hm11 : x.minFac < 11 := by nlinarith
  have h2l := hmp.two_le
  interval_cases h : x.minFac
  · exact h2d hmdvd
  · exact h3d hmdvd
  · exact absurd hmp (by decide)
  · exact h5d hmdvd
  · exact absurd hmp (by decide)
  · exact h7d hmdvd
  · exact absurd hmp (by decide)
  · exact absurd hmp (by decide)
  · exact absurd hmp (by decide)

private theorem prime_of_no_small_439 (l : List ℕ)
    (hl_compl : ∀ q, q.Prime → 11 ≤ q → q < 443 → q ∈ l)
    (x : ℕ) (h2 : 2 ≤ x) (hlt : x < 196249)
    (h2d : ¬ 2 ∣ x) (h3d : ¬ 3 ∣ x) (h5d : ¬ 5 ∣ x) (h7d : ¬ 7 ∣ x)
    (hmed : ∀ q ∈ l, ¬ (q ∣ x)) : x.Prime := by
  by_contra hnp
  have hmp : x.minFac.Prime := Nat.minFac_prime (by omega)
  have hmdvd : x.minFac ∣ x := Nat.minFac_dvd x
  have hmsq : x.minFac * x.minFac ≤ x := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have hm443 : x.minFac < 443 := by nlinarith
  by_cases h11 : 11 ≤ x.minFac
  · exact hmed x.minFac (hl_compl _ hmp h11 hm443) hmdvd
  · have h2l := hmp.two_le
    interval_cases h : x.minFac
    · exact h2d hmdvd
    · exact h3d hmdvd
    · exact absurd hmp (by decide)
    · exact h5d hmdvd
    · exact absurd hmp (by decide)
    · exact h7d hmdvd
    · exact absurd hmp (by decide)
    · exact absurd hmp (by decide)
    · exact absurd hmp (by decide)

private theorem dvd_P_med_of_mem (q : ℕ) (hq : q ∈ medPrimes) : q ∣ P_med := by
  rw [P_med_eq]
  exact List.dvd_prod hq

private theorem prime_dvd_P_med_mem (q : ℕ) (hq : q.Prime) (hdvd : q ∣ P_med) : q ∈ medPrimes := by
  rw [P_med_eq] at hdvd
  have hgo : ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → q ∣ l.prod → q ∈ l := by
    intro l hpr hdl
    induction l with
    | nil => simp at hdl; exact absurd hdl hq.ne_one
    | cons p tl ih =>
      simp only [List.prod_cons] at hdl
      rcases hq.dvd_mul.mp hdl with h1 | h2
      · have hp := hpr p (List.mem_cons_self ..)
        rcases hp.eq_one_or_self_of_dvd q h1 with hq1 | rfl
        · exact absurd hq1 hq.ne_one
        · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) h2)
  exact hgo medPrimes medPrimes_prime hdvd

private theorem fastAfter7Aux_eq (fuel gfuel P : ℕ) (l : List ℕ)
    (hgf : gfuel = 2 * fuel)
    (hl_pr : ∀ q ∈ l, q.Prime) (hl_sorted : l.Pairwise (· < ·))
    (hl_compl : ∀ q, q.Prime → 11 ≤ q → q < 443 → q ∈ l)
    (hP1 : ∀ q ∈ l, q ∣ P) (hP2 : ∀ q, q.Prime → q ∣ P → q ∈ l)
    (t4 r4 : ℕ) (ht4_ne0 : t4 ≠ 0) (ht4_lt : t4 < 2 ^ fuel) (ht4_hi : t4 < 196000)
    (hno2 : ¬ 2 ∣ t4) (hno3 : ¬ 3 ∣ t4) (hno5 : ¬ 5 ∣ t4) (hno7 : ¬ 7 ∣ t4) :
    fastAfter7Aux fuel gfuel P l t4 r4 = r4 * t4.totient := by
  simp only [fastAfter7Aux]
  cases h41 : Nat.beq t4 1 with
  | true =>
    have ht4_1 : t4 = 1 := beq_true h41
    rw [ht4_1, Nat.totient_one, mul_one]
  | false =>
    have ht4_ne1 : t4 ≠ 1 := beq_false h41
    cases h4121 : Nat.ble 121 t4 with
    | false =>
      have ht4_lt121 : t4 < 121 := ble_false h4121
      have hp4' : t4.Prime := prime_of_no_small_7 t4 (by omega) ht4_lt121 hno2 hno3 hno5 hno7
      change r4 * (t4 - 1) = r4 * t4.totient
      rw [Nat.totient_prime hp4']
    | true =>
      have hrem_lt : P % t4 < 2 ^ fuel :=
        lt_trans (Nat.mod_lt P (by omega)) ht4_lt
      have hgcd_eq0 : gcdFuel gfuel t4 (Nat.mod P t4) = Nat.gcd t4 P := by
        rw [hgf]
        have h1 := gcdFuel_eq fuel t4 (P % t4) hrem_lt
        have h2 : Nat.gcd t4 (P % t4) = Nat.gcd t4 P := by
          rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        exact h1.trans h2
      generalize gcdFuel gfuel t4 (Nat.mod P t4) = g at hgcd_eq0 ⊢
      have hg_dvd_t4 : g ∣ t4 := hgcd_eq0 ▸ Nat.gcd_dvd_left t4 P
      have hg_dvd_P : g ∣ P := hgcd_eq0 ▸ Nat.gcd_dvd_right t4 P
      have hg_ne0 : g ≠ 0 := fun h => ht4_ne0 (Nat.eq_zero_of_zero_dvd (h ▸ hg_dvd_t4))
      have hg_lt : g < 2 ^ fuel := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hg_dvd_t4) ht4_lt
      dsimp only
      cases hg1 : Nat.beq g 1 with
      | true =>
        have hg_1 : g = 1 := beq_true hg1
        have hno_med : ∀ q ∈ l, ¬ (q ∣ t4) := by
          intro q hq hqt4
          have hqg : q ∣ g := hgcd_eq0.symm ▸ Nat.dvd_gcd hqt4 (hP1 q hq)
          rw [hg_1] at hqg
          exact (hl_pr q hq).not_dvd_one hqg
        have hp4' : t4.Prime := prime_of_no_small_439 l hl_compl t4 (by omega) (by omega) hno2 hno3 hno5 hno7 hno_med
        change r4 * (t4 - 1) = r4 * t4.totient
        rw [Nat.totient_prime hp4']
      | false =>
        have hg_ne1 : g ≠ 1 := beq_false hg1
        cases hg121 : Nat.ble 121 g with
        | false =>
          have hg_lt121 : g < 121 := ble_false hg121
          have hg_prime : g.Prime := prime_of_no_small_7 g (by omega) hg_lt121
            (fun h => hno2 (dvd_trans h hg_dvd_t4))
            (fun h => hno3 (dvd_trans h hg_dvd_t4))
            (fun h => hno5 (dvd_trans h hg_dvd_t4))
            (fun h => hno7 (dvd_trans h hg_dvd_t4))
          have hsp5 := stripDiv_spec g fuel t4 r4 hg_prime hg_dvd_t4 ht4_lt
          generalize stripDiv g fuel t4 r4 = p5 at hsp5 ⊢
          rcases p5 with ⟨t5, r5⟩
          rcases hsp5 with ⟨ht5, hd5, hnd5⟩
          have ht5_ne0 : t5 ≠ 0 := fun h => ht4_ne0 (Nat.eq_zero_of_zero_dvd (h ▸ hd5))
          have ht5_le : t5 ≤ t4 := Nat.le_of_dvd (by omega) hd5
          dsimp only
          cases h51 : Nat.beq t5 1 with
          | true =>
            have ht5_1 : t5 = 1 := beq_true h51
            rw [← ht5, ht5_1, Nat.totient_one, mul_one]
          | false =>
            have ht5_ne1 : t5 ≠ 1 := beq_false h51
            have hno_med : ∀ q ∈ l, ¬ (q ∣ t5) := by
              intro q hq hqt5
              have hqg : q ∣ g := hgcd_eq0.symm ▸ Nat.dvd_gcd (dvd_trans hqt5 hd5) (hP1 q hq)
              rcases hg_prime.eq_one_or_self_of_dvd q hqg with h1 | rfl
              · exact absurd h1 (hl_pr q hq).ne_one
              · exact hnd5 ht4_ne0 hqt5
            have hp5' : t5.Prime := prime_of_no_small_439 l hl_compl t5 (by omega) (by omega)
              (fun h => hno2 (dvd_trans h hd5))
              (fun h => hno3 (dvd_trans h hd5))
              (fun h => hno5 (dvd_trans h hd5))
              (fun h => hno7 (dvd_trans h hd5)) hno_med
            change r5 * (t5 - 1) = r4 * t4.totient
            rw [← ht5, Nat.totient_prime hp5']
        | true =>
          have hsub : ∀ q, q.Prime → q ∣ g → q ∈ l := fun q hq hqg =>
            hP2 q hq (dvd_trans hqg hg_dvd_P)
          have hsp5 := stripMedFuel_spec fuel l t4 r4 g ht4_lt ht4_ne0 hg_lt hg_ne0 hg_dvd_t4 hl_pr hl_sorted hsub
          generalize stripMedFuel fuel l t4 r4 g = p5 at hsp5 ⊢
          rcases p5 with ⟨t5, r5⟩
          rcases hsp5 with ⟨ht5, hd5, hnd5⟩
          have ht5_ne0 : t5 ≠ 0 := fun h => ht4_ne0 (Nat.eq_zero_of_zero_dvd (h ▸ hd5))
          have ht5_le : t5 ≤ t4 := Nat.le_of_dvd (by omega) hd5
          dsimp only
          cases h51 : Nat.beq t5 1 with
          | true =>
            have ht5_1 : t5 = 1 := beq_true h51
            rw [← ht5, ht5_1, Nat.totient_one, mul_one]
          | false =>
            have ht5_ne1 : t5 ≠ 1 := beq_false h51
            have hno_med : ∀ q ∈ l, ¬ (q ∣ t5) := by
              intro q hq hqt5
              have hqg : q ∣ g := hgcd_eq0.symm ▸ Nat.dvd_gcd (dvd_trans hqt5 hd5) (hP1 q hq)
              exact hnd5 q (hl_pr q hq) hqg hqt5
            have hp5' : t5.Prime := prime_of_no_small_439 l hl_compl t5 (by omega) (by omega)
              (fun h => hno2 (dvd_trans h hd5))
              (fun h => hno3 (dvd_trans h hd5))
              (fun h => hno5 (dvd_trans h hd5))
              (fun h => hno7 (dvd_trans h hd5)) hno_med
            change r5 * (t5 - 1) = r4 * t4.totient
            rw [← ht5, Nat.totient_prime hp5']

private theorem fastAfter7_eq (t4 r4 : ℕ) (ht4_ne0 : t4 ≠ 0) (ht4_hi : t4 < 196000)
    (hno2 : ¬ 2 ∣ t4) (hno3 : ¬ 3 ∣ t4) (hno5 : ¬ 5 ∣ t4) (hno7 : ¬ 7 ∣ t4) :
    fastAfter7 t4 r4 = r4 * t4.totient :=
  fastAfter7Aux_eq 18 36 P_med medPrimes rfl medPrimes_prime medPrimes_sorted prime_11_443_mem
    dvd_P_med_of_mem prime_dvd_P_med_mem t4 r4 ht4_ne0 (by omega) ht4_hi hno2 hno3 hno5 hno7

private theorem fast7_eq (t3 r3 : ℕ) (ht3_ne0 : t3 ≠ 0) (ht3_hi : t3 < 196000)
    (hno2 : ¬ 2 ∣ t3) (hno3 : ¬ 3 ∣ t3) (hno5 : ¬ 5 ∣ t3) :
    fast7 t3 r3 = r3 * t3.totient := by
  simp only [fast7]
  cases hm : Nat.beq (Nat.mod t3 7) 0 with
  | false =>
    exact fastAfter7_eq t3 r3 ht3_ne0 ht3_hi hno2 hno3 hno5 (fun h => beq_false hm (Nat.mod_eq_zero_of_dvd h))
  | true =>
    have hd : 7 ∣ t3 := Nat.dvd_of_mod_eq_zero (beq_true hm)
    have hsp := stripDiv_spec 7 18 t3 r3 (by decide) hd (by omega)
    rcases hsp with ⟨htot, hdv, hnd⟩
    have hle : (stripDiv 7 18 t3 r3).1 ≤ t3 := Nat.le_of_dvd (by omega) hdv
    have hne0 : (stripDiv 7 18 t3 r3).1 ≠ 0 := fun h => ht3_ne0 (Nat.eq_zero_of_zero_dvd (h ▸ hdv))
    dsimp only
    rw [fastAfter7_eq _ _ hne0 (by omega)
      (fun h => hno2 (dvd_trans h hdv)) (fun h => hno3 (dvd_trans h hdv))
      (fun h => hno5 (dvd_trans h hdv)) (hnd ht3_ne0), htot]

private theorem fast5_eq (t2 r2 : ℕ) (ht2_ne0 : t2 ≠ 0) (ht2_hi : t2 < 196000)
    (hno2 : ¬ 2 ∣ t2) (hno3 : ¬ 3 ∣ t2) :
    fast5 t2 r2 = r2 * t2.totient := by
  simp only [fast5]
  cases hm : Nat.beq (Nat.mod t2 5) 0 with
  | false =>
    exact fast7_eq t2 r2 ht2_ne0 ht2_hi hno2 hno3 (fun h => beq_false hm (Nat.mod_eq_zero_of_dvd h))
  | true =>
    have hd : 5 ∣ t2 := Nat.dvd_of_mod_eq_zero (beq_true hm)
    have hsp := stripDiv_spec 5 18 t2 r2 Nat.prime_five hd (by omega)
    rcases hsp with ⟨htot, hdv, hnd⟩
    have hle : (stripDiv 5 18 t2 r2).1 ≤ t2 := Nat.le_of_dvd (by omega) hdv
    have hne0 : (stripDiv 5 18 t2 r2).1 ≠ 0 := fun h => ht2_ne0 (Nat.eq_zero_of_zero_dvd (h ▸ hdv))
    dsimp only
    rw [fast7_eq _ _ hne0 (by omega)
      (fun h => hno2 (dvd_trans h hdv)) (fun h => hno3 (dvd_trans h hdv)) (hnd ht2_ne0), htot]

private theorem fast3_eq (t1 r1 : ℕ) (ht1_ne0 : t1 ≠ 0) (ht1_hi : t1 < 196000)
    (hno2 : ¬ 2 ∣ t1) :
    fast3 t1 r1 = r1 * t1.totient := by
  simp only [fast3]
  cases hm : Nat.beq (Nat.mod t1 3) 0 with
  | false =>
    exact fast5_eq t1 r1 ht1_ne0 ht1_hi hno2 (fun h => beq_false hm (Nat.mod_eq_zero_of_dvd h))
  | true =>
    have hd : 3 ∣ t1 := Nat.dvd_of_mod_eq_zero (beq_true hm)
    have hsp := stripDiv_spec 3 18 t1 r1 Nat.prime_three hd (by omega)
    rcases hsp with ⟨htot, hdv, hnd⟩
    have hle : (stripDiv 3 18 t1 r1).1 ≤ t1 := Nat.le_of_dvd (by omega) hdv
    have hne0 : (stripDiv 3 18 t1 r1).1 ≠ 0 := fun h => ht1_ne0 (Nat.eq_zero_of_zero_dvd (h ▸ hdv))
    dsimp only
    rw [fast5_eq _ _ hne0 (by omega) (fun h => hno2 (dvd_trans h hdv)) (hnd ht1_ne0), htot]

private theorem fastTotient_eq (n : ℕ) (hlo : 2 ≤ n) (hhi : n < 196000) :
    fastTotient n = n.totient := by
  have hn0 : n ≠ 0 := by omega
  simp only [fastTotient]
  cases hm : Nat.beq (Nat.mod n 2) 0 with
  | false =>
    rw [fast3_eq n 1 hn0 hhi (fun h => beq_false hm (Nat.mod_eq_zero_of_dvd h)), one_mul]
  | true =>
    have hd : 2 ∣ n := Nat.dvd_of_mod_eq_zero (beq_true hm)
    have hsp := stripDiv_spec 2 18 n 1 Nat.prime_two hd (by omega)
    rcases hsp with ⟨htot, hdv, hnd⟩
    have hle : (stripDiv 2 18 n 1).1 ≤ n := Nat.le_of_dvd (by omega) hdv
    have hne0 : (stripDiv 2 18 n 1).1 ≠ 0 := fun h => hn0 (Nat.eq_zero_of_zero_dvd (h ▸ hdv))
    dsimp only
    rw [fast3_eq _ _ hne0 (by omega) (hnd hn0), htot, one_mul]

-- Sorted deduplicating merge-sort with fused mapTotWrap

private def mergeDedupAux : ℕ → List ℕ → List ℕ → List ℕ
  | 0, a, b => a ++ b
  | _, [], b => b
  | _, a, [] => a
  | fuel + 1, x :: xs, y :: ys =>
    match Nat.ble y x with
    | false => x :: mergeDedupAux fuel xs (y :: ys)
    | true =>
      match Nat.beq x y with
      | true => x :: mergeDedupAux fuel xs ys
      | false => y :: mergeDedupAux fuel (x :: xs) ys

private theorem mem_mergeDedupAux (fuel : ℕ) (a b : List ℕ) (z : ℕ)
    (h : z ∈ a ∨ z ∈ b) : z ∈ mergeDedupAux fuel a b := by
  induction fuel generalizing a b with
  | zero =>
    simp only [mergeDedupAux, List.mem_append]
    exact h
  | succ fuel ih =>
    cases a with
    | nil =>
      simp only [mergeDedupAux]
      rcases h with h1 | h2
      · simp at h1
      · exact h2
    | cons x xs =>
      cases b with
      | nil =>
        simp only [mergeDedupAux]
        rcases h with h1 | h2
        · exact h1
        · simp at h2
      | cons y ys =>
        simp only [mergeDedupAux]
        cases hle : Nat.ble y x with
        | false =>
          rcases h with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | hxs
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (ih xs (y :: ys) (Or.inl hxs))
          · exact List.mem_cons_of_mem _ (ih xs (y :: ys) (Or.inr h2))
        | true =>
          cases heq : Nat.beq x y with
          | true =>
            have hxy : x = y := beq_true heq
            rcases h with h1 | h2
            · rcases List.mem_cons.mp h1 with rfl | hxs
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih xs ys (Or.inl hxs))
            · rcases List.mem_cons.mp h2 with rfl | hys
              · rw [← hxy]; exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih xs ys (Or.inr hys))
          | false =>
            rcases h with h1 | h2
            · exact List.mem_cons_of_mem _ (ih (x :: xs) ys (Or.inl h1))
            · rcases List.mem_cons.mp h2 with rfl | hys
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih (x :: xs) ys (Or.inr hys))

private def sortDedupStep : List (List ℕ) → List (List ℕ)
  | [] => []
  | [a] => [a]
  | a :: b :: tl => mergeDedupAux 256 a b :: sortDedupStep tl

private theorem mem_sortDedupStep (ls : List (List ℕ)) (z : ℕ)
    (h : ∃ s ∈ ls, z ∈ s) : ∃ s ∈ sortDedupStep ls, z ∈ s := by
  match ls with
  | [] => rcases h with ⟨s, hs, _⟩; simp at hs
  | [a] => exact h
  | a :: b :: tl =>
    rcases h with ⟨s, hs, hzs⟩
    simp only [List.mem_cons] at hs
    rcases hs with rfl | rfl | htl
    · exact ⟨mergeDedupAux 256 s b, List.mem_cons_self .., mem_mergeDedupAux 256 s b z (Or.inl hzs)⟩
    · exact ⟨mergeDedupAux 256 a s, List.mem_cons_self .., mem_mergeDedupAux 256 a s z (Or.inr hzs)⟩
    · rcases mem_sortDedupStep tl z ⟨s, htl, hzs⟩ with ⟨s', hs', hzs'⟩
      exact ⟨s', List.mem_cons_of_mem _ hs', hzs'⟩

private def sortDedupLoop : ℕ → List (List ℕ) → List ℕ
  | _, [] => []
  | _, [a] => a
  | 0, a :: tl => a ++ tl.flatten
  | fuel + 1, ls => sortDedupLoop fuel (sortDedupStep ls)

private theorem mem_sortDedupLoop (fuel : ℕ) (ls : List (List ℕ)) (z : ℕ)
    (h : ∃ s ∈ ls, z ∈ s) : z ∈ sortDedupLoop fuel ls := by
  induction fuel generalizing ls with
  | zero =>
    cases ls with
    | nil => rcases h with ⟨s, hs, _⟩; simp at hs
    | cons a tl =>
      cases tl with
      | nil =>
        rcases h with ⟨s, hs, hzs⟩
        simp only [List.mem_singleton] at hs
        subst hs; exact hzs
      | cons b tl2 =>
        simp only [sortDedupLoop, List.mem_append, List.mem_flatten]
        rcases h with ⟨s, hs, hzs⟩
        rcases List.mem_cons.mp hs with rfl | htl
        · exact Or.inl hzs
        · exact Or.inr ⟨s, htl, hzs⟩
  | succ fuel ih =>
    cases ls with
    | nil => rcases h with ⟨s, hs, _⟩; simp at hs
    | cons a tl =>
      cases tl with
      | nil =>
        rcases h with ⟨s, hs, hzs⟩
        simp only [List.mem_singleton] at hs
        subst hs; exact hzs
      | cons b tl2 =>
        simp only [sortDedupLoop]
        exact ih (sortDedupStep (a :: b :: tl2)) (mem_sortDedupStep (a :: b :: tl2) z h)

private def allBounds (qk : ℕ) : List ℕ → Bool
  | [] => true
  | t :: tl =>
    let s := Nat.add qk t
    match Nat.ble 2 s with
    | false => false
    | true =>
      match Nat.ble s 195999 with
      | false => false
      | true => allBounds qk tl

private theorem allBounds_spec (qk : ℕ) (l : List ℕ) (h : allBounds qk l = true) :
    ∀ t ∈ l, 2 ≤ qk + t ∧ qk + t < 196000 := by
  induction l with
  | nil => intro t ht; simp at ht
  | cons a tl ih =>
    simp only [allBounds] at h
    cases h1 : Nat.ble 2 (Nat.add qk a) with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      cases h2 : Nat.ble (Nat.add qk a) 195999 with
      | false => rw [h2] at h; cases h
      | true =>
        rw [h2] at h
        intro t ht
        rcases List.mem_cons.mp ht with rfl | htl
        · exact ⟨ble_true h1, by have hle2 : qk + t ≤ 195999 := ble_true h2; omega⟩
        · exact ih h t htl

private def mapTotWrap (qk : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | t :: tl => [fastTotient (Nat.add qk t)] :: mapTotWrap qk tl

private theorem mem_mapTotWrap (qk : ℕ) (l : List ℕ) (t : ℕ) (ht : t ∈ l) :
    ∃ s ∈ mapTotWrap qk l, fastTotient (qk + t) ∈ s := by
  induction l with
  | nil => simp at ht
  | cons a tl ih =>
    rcases List.mem_cons.mp ht with rfl | htl
    · exact ⟨[fastTotient (qk + t)], List.mem_cons_self .., List.mem_singleton.mpr rfl⟩
    · rcases ih htl with ⟨s, hs, hmem⟩
      exact ⟨s, List.mem_cons_of_mem _ hs, hmem⟩

private def checkStep (qk : ℕ) (addZero : Bool) (src : List ℕ) : Option (List ℕ) :=
  let s0 := match addZero with | true => 0 :: src | false => src
  match allBounds qk s0 with
  | true => some (sortDedupLoop 8 (mapTotWrap qk s0))
  | false => none

private theorem checkStep_spec (qk : ℕ) (addZero : Bool) (src dst : List ℕ)
    (h : checkStep qk addZero src = some dst) :
    ∀ t, (if addZero then t = 0 ∨ t ∈ src else t ∈ src) → (qk + t).totient ∈ dst := by
  simp only [checkStep] at h
  set s0 := match addZero with | true => 0 :: src | false => src
  cases hall : allBounds qk s0 with
  | false => rw [hall] at h; cases h
  | true =>
    rw [hall] at h
    injection h with hdst
    subst hdst
    intro t ht
    have ht0 : t ∈ s0 := by
      cases addZero <;> simpa [s0] using ht
    have hbounds := allBounds_spec qk s0 hall t ht0
    rw [← fastTotient_eq (qk + t) hbounds.1 hbounds.2]
    exact mem_sortDedupLoop 8 _ _ (mem_mapTotWrap qk s0 t ht0)

private def runLevels (addZero : Bool) : List ℕ → List ℕ → Option (List ℕ)
  | [], s => some s
  | qk :: tl, s =>
    match checkStep qk addZero s with
    | none => none
    | some s' => runLevels addZero tl s'

private def eqList : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: xs, b :: ys =>
    match Nat.beq a b with
    | true => eqList xs ys
    | false => false
  | _, _ => false

private theorem eqList_eq (a b : List ℕ) (h : eqList a b = true) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp [eqList] at h
  | cons x xs ih =>
    cases b with
    | nil => simp [eqList] at h
    | cons y ys =>
      simp only [eqList] at h
      cases hxy : Nat.beq x y with
      | false => rw [hxy] at h; cases h
      | true =>
        rw [hxy] at h
        rw [beq_true hxy, ih ys h]

private def checkChunk (addZero : Bool) (qsRev src dst : List ℕ) : Bool :=
  match runLevels addZero qsRev src with
  | none => false
  | some s => eqList s dst

private theorem inner_step_at (n k : ℕ) (hk : k < n) :
    OMA.S_oeis_a380414.inner n (n - k) =
      (OMA.S_oeis_a380414.q k + OMA.S_oeis_a380414.inner n (n - (k + 1))).totient := by
  have h1 : n - k = (n - (k + 1)) + 1 := by omega
  have h2 : n - ((n - (k + 1)) + 1) = k := by omega
  conv_lhs => rw [h1, OMA.S_oeis_a380414.inner, h2]

private theorem checkChunk_false_aux (lo len : ℕ) (qs : List ℕ) (src dst : List ℕ)
    (hlen : qs.length = len)
    (hmap : (List.range' lo len).map OMA.S_oeis_a380414.q = qs)
    (hchk : runLevels false qs.reverse src = some dst) :
    ∀ n, lo + len ≤ n →
      OMA.S_oeis_a380414.inner n (n - (lo + len)) ∈ src →
      OMA.S_oeis_a380414.inner n (n - lo) ∈ dst := by
  induction len generalizing qs src dst with
  | zero =>
    have hnil : qs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp only [List.reverse_nil, runLevels, Option.some.injEq] at hchk
    subst hchk
    intro n _ hmem
    simpa using hmem
  | succ len ih =>
    have hsplit : List.range' lo (len + 1) = List.range' lo len ++ [lo + len] := by
      have h := List.range'_append (s := lo) (m := len) (n := 1) (step := 1)
      simp only [one_mul, List.range'_one] at h
      exact h.symm
    rw [hsplit, List.map_append, List.map_singleton] at hmap
    set qs' := (List.range' lo len).map OMA.S_oeis_a380414.q
    have hrev : qs.reverse = OMA.S_oeis_a380414.q (lo + len) :: qs'.reverse := by
      rw [← hmap, List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [hrev, runLevels] at hchk
    cases hst : checkStep (OMA.S_oeis_a380414.q (lo + len)) false src with
    | none => rw [hst] at hchk; cases hchk
    | some mid =>
      rw [hst] at hchk
      intro n hn hmem
      have hstep := checkStep_spec _ false src mid hst (OMA.S_oeis_a380414.inner n (n - (lo + len + 1))) (by
        simpa [add_assoc] using hmem)
      rw [← inner_step_at n (lo + len) (by omega)] at hstep
      exact ih qs' mid dst (by simp [qs']) rfl hchk n (by omega) hstep

private theorem checkChunk_false_spec (lo len : ℕ) (qs qsRev src dst : List ℕ)
    (hlen : qs.length = len) (hrev : qsRev = qs.reverse)
    (hmap : (List.range' lo len).map OMA.S_oeis_a380414.q = qs)
    (hchk : checkChunk false qsRev src dst = true) :
    ∀ n, lo + len ≤ n →
      OMA.S_oeis_a380414.inner n (n - (lo + len)) ∈ src →
      OMA.S_oeis_a380414.inner n (n - lo) ∈ dst := by
  rw [hrev] at hchk
  simp only [checkChunk] at hchk
  cases hrun : runLevels false qs.reverse src with
  | none => rw [hrun] at hchk; cases hchk
  | some s =>
    rw [hrun] at hchk
    have heq := eqList_eq s dst hchk
    subst heq
    exact checkChunk_false_aux lo len qs src s hlen hmap hrun

private theorem checkChunk_true_aux (lo len : ℕ) (qs : List ℕ) (src dst : List ℕ)
    (hlen : qs.length = len)
    (hmap : (List.range' lo len).map OMA.S_oeis_a380414.q = qs)
    (hchk : runLevels true qs.reverse src = some dst) :
    ∀ n, lo < n →
      (lo + len < n → OMA.S_oeis_a380414.inner n (n - (lo + len)) ∈ src) →
      OMA.S_oeis_a380414.inner n (n - lo) ∈ dst := by
  induction len generalizing qs src dst with
  | zero =>
    have hnil : qs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp only [List.reverse_nil, runLevels, Option.some.injEq] at hchk
    subst hchk
    intro n hlt hsrc
    exact hsrc (by simpa using hlt)
  | succ len ih =>
    have hsplit : List.range' lo (len + 1) = List.range' lo len ++ [lo + len] := by
      have h := List.range'_append (s := lo) (m := len) (n := 1) (step := 1)
      simp only [one_mul, List.range'_one] at h
      exact h.symm
    rw [hsplit, List.map_append, List.map_singleton] at hmap
    set qs' := (List.range' lo len).map OMA.S_oeis_a380414.q
    have hrev : qs.reverse = OMA.S_oeis_a380414.q (lo + len) :: qs'.reverse := by
      rw [← hmap, List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [hrev, runLevels] at hchk
    cases hst : checkStep (OMA.S_oeis_a380414.q (lo + len)) true src with
    | none => rw [hst] at hchk; cases hchk
    | some mid =>
      rw [hst] at hchk
      intro n hlt hsrc
      apply ih qs' mid dst (by simp [qs']) rfl hchk n hlt
      intro hgt
      by_cases hgt2 : lo + (len + 1) < n
      · have hmem := hsrc hgt2
        have hstep := checkStep_spec _ true src mid hst (OMA.S_oeis_a380414.inner n (n - (lo + len + 1))) (Or.inr (by simpa [add_assoc] using hmem))
        rwa [← inner_step_at n (lo + len) (by omega)] at hstep
      · have hne : n = lo + len + 1 := by omega
        have hzero : OMA.S_oeis_a380414.inner n (n - (lo + len + 1)) = 0 := by
          have : n - (lo + len + 1) = 0 := by omega
          rw [this]; rfl
        have hstep := checkStep_spec _ true src mid hst (OMA.S_oeis_a380414.inner n (n - (lo + len + 1))) (Or.inl hzero)
        rwa [← inner_step_at n (lo + len) (by omega)] at hstep

private theorem checkChunk_true_spec (lo len : ℕ) (qs qsRev src dst : List ℕ)
    (hlen : qs.length = len) (hrev : qsRev = qs.reverse)
    (hmap : (List.range' lo len).map OMA.S_oeis_a380414.q = qs)
    (hchk : checkChunk true qsRev src dst = true) :
    ∀ n, lo < n →
      (lo + len < n → OMA.S_oeis_a380414.inner n (n - (lo + len)) ∈ src) →
      OMA.S_oeis_a380414.inner n (n - lo) ∈ dst := by
  rw [hrev] at hchk
  simp only [checkChunk] at hchk
  cases hrun : runLevels true qs.reverse src with
  | none => rw [hrun] at hchk; cases hchk
  | some s =>
    rw [hrun] at hchk
    have heq := eqList_eq s dst hchk
    subst heq
    exact checkChunk_true_aux lo len qs src s hlen hmap hrun

-- Prime power chunks (100 chunks of 15 = 1500 prime powers)

private def qChunk0 : List ℕ := [2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27]
private def qRev0 : List ℕ := [27, 25, 23, 19, 17, 16, 13, 11, 9, 8, 7, 5, 4, 3, 2]
private def qChunk1 : List ℕ := [29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73]
private def qRev1 : List ℕ := [73, 71, 67, 64, 61, 59, 53, 49, 47, 43, 41, 37, 32, 31, 29]
private def qChunk2 : List ℕ := [79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 128, 131]
private def qRev2 : List ℕ := [131, 128, 127, 125, 121, 113, 109, 107, 103, 101, 97, 89, 83, 81, 79]
private def qChunk3 : List ℕ := [137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199]
private def qRev3 : List ℕ := [199, 197, 193, 191, 181, 179, 173, 169, 167, 163, 157, 151, 149, 139, 137]
private def qChunk4 : List ℕ := [211, 223, 227, 229, 233, 239, 241, 243, 251, 256, 257, 263, 269, 271, 277]
private def qRev4 : List ℕ := [277, 271, 269, 263, 257, 256, 251, 243, 241, 239, 233, 229, 227, 223, 211]
private def qChunk5 : List ℕ := [281, 283, 289, 293, 307, 311, 313, 317, 331, 337, 343, 347, 349, 353, 359]
private def qRev5 : List ℕ := [359, 353, 349, 347, 343, 337, 331, 317, 313, 311, 307, 293, 289, 283, 281]
private def qChunk6 : List ℕ := [361, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443]
private def qRev6 : List ℕ := [443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 361]
private def qChunk7 : List ℕ := [449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 512, 521, 523, 529]
private def qRev7 : List ℕ := [529, 523, 521, 512, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449]
private def qChunk8 : List ℕ := [541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619]
private def qRev8 : List ℕ := [619, 617, 613, 607, 601, 599, 593, 587, 577, 571, 569, 563, 557, 547, 541]
private def qChunk9 : List ℕ := [625, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719]
private def qRev9 : List ℕ := [719, 709, 701, 691, 683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 625]
private def qChunk10 : List ℕ := [727, 729, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821]
private def qRev10 : List ℕ := [821, 811, 809, 797, 787, 773, 769, 761, 757, 751, 743, 739, 733, 729, 727]
private def qChunk11 : List ℕ := [823, 827, 829, 839, 841, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911]
private def qRev11 : List ℕ := [911, 907, 887, 883, 881, 877, 863, 859, 857, 853, 841, 839, 829, 827, 823]
private def qChunk12 : List ℕ := [919, 929, 937, 941, 947, 953, 961, 967, 971, 977, 983, 991, 997, 1009, 1013]
private def qRev12 : List ℕ := [1013, 1009, 997, 991, 983, 977, 971, 967, 961, 953, 947, 941, 937, 929, 919]
private def qChunk13 : List ℕ := [1019, 1021, 1024, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097]
private def qRev13 : List ℕ := [1097, 1093, 1091, 1087, 1069, 1063, 1061, 1051, 1049, 1039, 1033, 1031, 1024, 1021, 1019]
private def qChunk14 : List ℕ := [1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217]
private def qRev14 : List ℕ := [1217, 1213, 1201, 1193, 1187, 1181, 1171, 1163, 1153, 1151, 1129, 1123, 1117, 1109, 1103]
private def qChunk15 : List ℕ := [1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307]
private def qRev15 : List ℕ := [1307, 1303, 1301, 1297, 1291, 1289, 1283, 1279, 1277, 1259, 1249, 1237, 1231, 1229, 1223]
private def qChunk16 : List ℕ := [1319, 1321, 1327, 1331, 1361, 1367, 1369, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433]
private def qRev16 : List ℕ := [1433, 1429, 1427, 1423, 1409, 1399, 1381, 1373, 1369, 1367, 1361, 1331, 1327, 1321, 1319]
private def qChunk17 : List ℕ := [1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531]
private def qRev17 : List ℕ := [1531, 1523, 1511, 1499, 1493, 1489, 1487, 1483, 1481, 1471, 1459, 1453, 1451, 1447, 1439]
private def qChunk18 : List ℕ := [1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621]
private def qRev18 : List ℕ := [1621, 1619, 1613, 1609, 1607, 1601, 1597, 1583, 1579, 1571, 1567, 1559, 1553, 1549, 1543]
private def qChunk19 : List ℕ := [1627, 1637, 1657, 1663, 1667, 1669, 1681, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741]
private def qRev19 : List ℕ := [1741, 1733, 1723, 1721, 1709, 1699, 1697, 1693, 1681, 1669, 1667, 1663, 1657, 1637, 1627]
private def qChunk20 : List ℕ := [1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1849, 1861, 1867]
private def qRev20 : List ℕ := [1867, 1861, 1849, 1847, 1831, 1823, 1811, 1801, 1789, 1787, 1783, 1777, 1759, 1753, 1747]
private def qChunk21 : List ℕ := [1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987]
private def qRev21 : List ℕ := [1987, 1979, 1973, 1951, 1949, 1933, 1931, 1913, 1907, 1901, 1889, 1879, 1877, 1873, 1871]
private def qChunk22 : List ℕ := [1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2048, 2053, 2063, 2069, 2081, 2083]
private def qRev22 : List ℕ := [2083, 2081, 2069, 2063, 2053, 2048, 2039, 2029, 2027, 2017, 2011, 2003, 1999, 1997, 1993]
private def qChunk23 : List ℕ := [2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2187, 2197]
private def qRev23 : List ℕ := [2197, 2187, 2179, 2161, 2153, 2143, 2141, 2137, 2131, 2129, 2113, 2111, 2099, 2089, 2087]
private def qChunk24 : List ℕ := [2203, 2207, 2209, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293]
private def qRev24 : List ℕ := [2293, 2287, 2281, 2273, 2269, 2267, 2251, 2243, 2239, 2237, 2221, 2213, 2209, 2207, 2203]
private def qChunk25 : List ℕ := [2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393]
private def qRev25 : List ℕ := [2393, 2389, 2383, 2381, 2377, 2371, 2357, 2351, 2347, 2341, 2339, 2333, 2311, 2309, 2297]
private def qChunk26 : List ℕ := [2399, 2401, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531]
private def qRev26 : List ℕ := [2531, 2521, 2503, 2477, 2473, 2467, 2459, 2447, 2441, 2437, 2423, 2417, 2411, 2401, 2399]
private def qChunk27 : List ℕ := [2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659]
private def qRev27 : List ℕ := [2659, 2657, 2647, 2633, 2621, 2617, 2609, 2593, 2591, 2579, 2557, 2551, 2549, 2543, 2539]
private def qChunk28 : List ℕ := [2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741]
private def qRev28 : List ℕ := [2741, 2731, 2729, 2719, 2713, 2711, 2707, 2699, 2693, 2689, 2687, 2683, 2677, 2671, 2663]
private def qChunk29 : List ℕ := [2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2809, 2819, 2833, 2837, 2843, 2851]
private def qRev29 : List ℕ := [2851, 2843, 2837, 2833, 2819, 2809, 2803, 2801, 2797, 2791, 2789, 2777, 2767, 2753, 2749]
private def qChunk30 : List ℕ := [2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971]
private def qRev30 : List ℕ := [2971, 2969, 2963, 2957, 2953, 2939, 2927, 2917, 2909, 2903, 2897, 2887, 2879, 2861, 2857]
private def qChunk31 : List ℕ := [2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119]
private def qRev31 : List ℕ := [3119, 3109, 3089, 3083, 3079, 3067, 3061, 3049, 3041, 3037, 3023, 3019, 3011, 3001, 2999]
private def qChunk32 : List ℕ := [3121, 3125, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251]
private def qRev32 : List ℕ := [3251, 3229, 3221, 3217, 3209, 3203, 3191, 3187, 3181, 3169, 3167, 3163, 3137, 3125, 3121]
private def qChunk33 : List ℕ := [3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359]
private def qRev33 : List ℕ := [3359, 3347, 3343, 3331, 3329, 3323, 3319, 3313, 3307, 3301, 3299, 3271, 3259, 3257, 3253]
private def qChunk34 : List ℕ := [3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3481]
private def qRev34 : List ℕ := [3481, 3469, 3467, 3463, 3461, 3457, 3449, 3433, 3413, 3407, 3391, 3389, 3373, 3371, 3361]
private def qChunk35 : List ℕ := [3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583]
private def qRev35 : List ℕ := [3583, 3581, 3571, 3559, 3557, 3547, 3541, 3539, 3533, 3529, 3527, 3517, 3511, 3499, 3491]
private def qChunk36 : List ℕ := [3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701]
private def qRev36 : List ℕ := [3701, 3697, 3691, 3677, 3673, 3671, 3659, 3643, 3637, 3631, 3623, 3617, 3613, 3607, 3593]
private def qChunk37 : List ℕ := [3709, 3719, 3721, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823]
private def qRev37 : List ℕ := [3823, 3821, 3803, 3797, 3793, 3779, 3769, 3767, 3761, 3739, 3733, 3727, 3721, 3719, 3709]
private def qChunk38 : List ℕ := [3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931]
private def qRev38 : List ℕ := [3931, 3929, 3923, 3919, 3917, 3911, 3907, 3889, 3881, 3877, 3863, 3853, 3851, 3847, 3833]
private def qChunk39 : List ℕ := [3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073]
private def qRev39 : List ℕ := [4073, 4057, 4051, 4049, 4027, 4021, 4019, 4013, 4007, 4003, 4001, 3989, 3967, 3947, 3943]
private def qChunk40 : List ℕ := [4079, 4091, 4093, 4096, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201]
private def qRev40 : List ℕ := [4201, 4177, 4159, 4157, 4153, 4139, 4133, 4129, 4127, 4111, 4099, 4096, 4093, 4091, 4079]
private def qChunk41 : List ℕ := [4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297]
private def qRev41 : List ℕ := [4297, 4289, 4283, 4273, 4271, 4261, 4259, 4253, 4243, 4241, 4231, 4229, 4219, 4217, 4211]
private def qChunk42 : List ℕ := [4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451]
private def qRev42 : List ℕ := [4451, 4447, 4441, 4423, 4421, 4409, 4397, 4391, 4373, 4363, 4357, 4349, 4339, 4337, 4327]
private def qChunk43 : List ℕ := [4457, 4463, 4481, 4483, 4489, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567]
private def qRev43 : List ℕ := [4567, 4561, 4549, 4547, 4523, 4519, 4517, 4513, 4507, 4493, 4489, 4483, 4481, 4463, 4457]
private def qChunk44 : List ℕ := [4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691]
private def qRev44 : List ℕ := [4691, 4679, 4673, 4663, 4657, 4651, 4649, 4643, 4639, 4637, 4621, 4603, 4597, 4591, 4583]
private def qChunk45 : List ℕ := [4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817]
private def qRev45 : List ℕ := [4817, 4813, 4801, 4799, 4793, 4789, 4787, 4783, 4759, 4751, 4733, 4729, 4723, 4721, 4703]
private def qChunk46 : List ℕ := [4831, 4861, 4871, 4877, 4889, 4903, 4909, 4913, 4919, 4931, 4933, 4937, 4943, 4951, 4957]
private def qRev46 : List ℕ := [4957, 4951, 4943, 4937, 4933, 4931, 4919, 4913, 4909, 4903, 4889, 4877, 4871, 4861, 4831]
private def qChunk47 : List ℕ := [4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5041, 5051, 5059]
private def qRev47 : List ℕ := [5059, 5051, 5041, 5039, 5023, 5021, 5011, 5009, 5003, 4999, 4993, 4987, 4973, 4969, 4967]
private def qChunk48 : List ℕ := [5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197]
private def qRev48 : List ℕ := [5197, 5189, 5179, 5171, 5167, 5153, 5147, 5119, 5113, 5107, 5101, 5099, 5087, 5081, 5077]
private def qChunk49 : List ℕ := [5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5329, 5333]
private def qRev49 : List ℕ := [5333, 5329, 5323, 5309, 5303, 5297, 5281, 5279, 5273, 5261, 5237, 5233, 5231, 5227, 5209]
private def qChunk50 : List ℕ := [5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449]
private def qRev50 : List ℕ := [5449, 5443, 5441, 5437, 5431, 5419, 5417, 5413, 5407, 5399, 5393, 5387, 5381, 5351, 5347]
private def qChunk51 : List ℕ := [5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573]
private def qRev51 : List ℕ := [5573, 5569, 5563, 5557, 5531, 5527, 5521, 5519, 5507, 5503, 5501, 5483, 5479, 5477, 5471]
private def qChunk52 : List ℕ := [5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701]
private def qRev52 : List ℕ := [5701, 5693, 5689, 5683, 5669, 5659, 5657, 5653, 5651, 5647, 5641, 5639, 5623, 5591, 5581]
private def qChunk53 : List ℕ := [5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839]
private def qRev53 : List ℕ := [5839, 5827, 5821, 5813, 5807, 5801, 5791, 5783, 5779, 5749, 5743, 5741, 5737, 5717, 5711]
private def qChunk54 : List ℕ := [5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953]
private def qRev54 : List ℕ := [5953, 5939, 5927, 5923, 5903, 5897, 5881, 5879, 5869, 5867, 5861, 5857, 5851, 5849, 5843]
private def qChunk55 : List ℕ := [5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101]
private def qRev55 : List ℕ := [6101, 6091, 6089, 6079, 6073, 6067, 6053, 6047, 6043, 6037, 6029, 6011, 6007, 5987, 5981]
private def qChunk56 : List ℕ := [6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229]
private def qRev56 : List ℕ := [6229, 6221, 6217, 6211, 6203, 6199, 6197, 6173, 6163, 6151, 6143, 6133, 6131, 6121, 6113]
private def qChunk57 : List ℕ := [6241, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337]
private def qRev57 : List ℕ := [6337, 6329, 6323, 6317, 6311, 6301, 6299, 6287, 6277, 6271, 6269, 6263, 6257, 6247, 6241]
private def qChunk58 : List ℕ := [6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473]
private def qRev58 : List ℕ := [6473, 6469, 6451, 6449, 6427, 6421, 6397, 6389, 6379, 6373, 6367, 6361, 6359, 6353, 6343]
private def qChunk59 : List ℕ := [6481, 6491, 6521, 6529, 6547, 6551, 6553, 6561, 6563, 6569, 6571, 6577, 6581, 6599, 6607]
private def qRev59 : List ℕ := [6607, 6599, 6581, 6577, 6571, 6569, 6563, 6561, 6553, 6551, 6547, 6529, 6521, 6491, 6481]
private def qChunk60 : List ℕ := [6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737]
private def qRev60 : List ℕ := [6737, 6733, 6719, 6709, 6703, 6701, 6691, 6689, 6679, 6673, 6661, 6659, 6653, 6637, 6619]
private def qChunk61 : List ℕ := [6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6859, 6863]
private def qRev61 : List ℕ := [6863, 6859, 6857, 6841, 6833, 6829, 6827, 6823, 6803, 6793, 6791, 6781, 6779, 6763, 6761]
private def qChunk62 : List ℕ := [6869, 6871, 6883, 6889, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977]
private def qRev62 : List ℕ := [6977, 6971, 6967, 6961, 6959, 6949, 6947, 6917, 6911, 6907, 6899, 6889, 6883, 6871, 6869]
private def qChunk63 : List ℕ := [6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121]
private def qRev63 : List ℕ := [7121, 7109, 7103, 7079, 7069, 7057, 7043, 7039, 7027, 7019, 7013, 7001, 6997, 6991, 6983]
private def qChunk64 : List ℕ := [7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247]
private def qRev64 : List ℕ := [7247, 7243, 7237, 7229, 7219, 7213, 7211, 7207, 7193, 7187, 7177, 7159, 7151, 7129, 7127]
private def qChunk65 : List ℕ := [7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433]
private def qRev65 : List ℕ := [7433, 7417, 7411, 7393, 7369, 7351, 7349, 7333, 7331, 7321, 7309, 7307, 7297, 7283, 7253]
private def qChunk66 : List ℕ := [7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547]
private def qRev66 : List ℕ := [7547, 7541, 7537, 7529, 7523, 7517, 7507, 7499, 7489, 7487, 7481, 7477, 7459, 7457, 7451]
private def qChunk67 : List ℕ := [7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669]
private def qRev67 : List ℕ := [7669, 7649, 7643, 7639, 7621, 7607, 7603, 7591, 7589, 7583, 7577, 7573, 7561, 7559, 7549]
private def qChunk68 : List ℕ := [7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793]
private def qRev68 : List ℕ := [7793, 7789, 7759, 7757, 7753, 7741, 7727, 7723, 7717, 7703, 7699, 7691, 7687, 7681, 7673]
private def qChunk69 : List ℕ := [7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7921, 7927]
private def qRev69 : List ℕ := [7927, 7921, 7919, 7907, 7901, 7883, 7879, 7877, 7873, 7867, 7853, 7841, 7829, 7823, 7817]
private def qChunk70 : List ℕ := [7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087]
private def qRev70 : List ℕ := [8087, 8081, 8069, 8059, 8053, 8039, 8017, 8011, 8009, 7993, 7963, 7951, 7949, 7937, 7933]
private def qChunk71 : List ℕ := [8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8192, 8209, 8219]
private def qRev71 : List ℕ := [8219, 8209, 8192, 8191, 8179, 8171, 8167, 8161, 8147, 8123, 8117, 8111, 8101, 8093, 8089]
private def qChunk72 : List ℕ := [8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329]
private def qRev72 : List ℕ := [8329, 8317, 8311, 8297, 8293, 8291, 8287, 8273, 8269, 8263, 8243, 8237, 8233, 8231, 8221]
private def qChunk73 : List ℕ := [8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501]
private def qRev73 : List ℕ := [8501, 8467, 8461, 8447, 8443, 8431, 8429, 8423, 8419, 8389, 8387, 8377, 8369, 8363, 8353]
private def qChunk74 : List ℕ := [8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629]
private def qRev74 : List ℕ := [8629, 8627, 8623, 8609, 8599, 8597, 8581, 8573, 8563, 8543, 8539, 8537, 8527, 8521, 8513]
private def qChunk75 : List ℕ := [8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741]
private def qRev75 : List ℕ := [8741, 8737, 8731, 8719, 8713, 8707, 8699, 8693, 8689, 8681, 8677, 8669, 8663, 8647, 8641]
private def qChunk76 : List ℕ := [8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863]
private def qRev76 : List ℕ := [8863, 8861, 8849, 8839, 8837, 8831, 8821, 8819, 8807, 8803, 8783, 8779, 8761, 8753, 8747]
private def qChunk77 : List ℕ := [8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011]
private def qRev77 : List ℕ := [9011, 9007, 9001, 8999, 8971, 8969, 8963, 8951, 8941, 8933, 8929, 8923, 8893, 8887, 8867]
private def qChunk78 : List ℕ := [9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157]
private def qRev78 : List ℕ := [9157, 9151, 9137, 9133, 9127, 9109, 9103, 9091, 9067, 9059, 9049, 9043, 9041, 9029, 9013]
private def qChunk79 : List ℕ := [9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283]
private def qRev79 : List ℕ := [9283, 9281, 9277, 9257, 9241, 9239, 9227, 9221, 9209, 9203, 9199, 9187, 9181, 9173, 9161]
private def qChunk80 : List ℕ := [9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9409, 9413]
private def qRev80 : List ℕ := [9413, 9409, 9403, 9397, 9391, 9377, 9371, 9349, 9343, 9341, 9337, 9323, 9319, 9311, 9293]
private def qChunk81 : List ℕ := [9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521]
private def qRev81 : List ℕ := [9521, 9511, 9497, 9491, 9479, 9473, 9467, 9463, 9461, 9439, 9437, 9433, 9431, 9421, 9419]
private def qChunk82 : List ℕ := [9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677]
private def qRev82 : List ℕ := [9677, 9661, 9649, 9643, 9631, 9629, 9623, 9619, 9613, 9601, 9587, 9551, 9547, 9539, 9533]
private def qChunk83 : List ℕ := [9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803]
private def qRev83 : List ℕ := [9803, 9791, 9787, 9781, 9769, 9767, 9749, 9743, 9739, 9733, 9721, 9719, 9697, 9689, 9679]
private def qChunk84 : List ℕ := [9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929]
private def qRev84 : List ℕ := [9929, 9923, 9907, 9901, 9887, 9883, 9871, 9859, 9857, 9851, 9839, 9833, 9829, 9817, 9811]
private def qChunk85 : List ℕ := [9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093]
private def qRev85 : List ℕ := [10093, 10091, 10079, 10069, 10067, 10061, 10039, 10037, 10009, 10007, 9973, 9967, 9949, 9941, 9931]
private def qChunk86 : List ℕ := [10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10201, 10211]
private def qRev86 : List ℕ := [10211, 10201, 10193, 10181, 10177, 10169, 10163, 10159, 10151, 10141, 10139, 10133, 10111, 10103, 10099]
private def qChunk87 : List ℕ := [10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333]
private def qRev87 : List ℕ := [10333, 10331, 10321, 10313, 10303, 10301, 10289, 10273, 10271, 10267, 10259, 10253, 10247, 10243, 10223]
private def qChunk88 : List ℕ := [10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487]
private def qRev88 : List ℕ := [10487, 10477, 10463, 10459, 10457, 10453, 10433, 10429, 10427, 10399, 10391, 10369, 10357, 10343, 10337]
private def qChunk89 : List ℕ := [10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10609, 10613, 10627, 10631]
private def qRev89 : List ℕ := [10631, 10627, 10613, 10609, 10607, 10601, 10597, 10589, 10567, 10559, 10531, 10529, 10513, 10501, 10499]
private def qChunk90 : List ℕ := [10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771]
private def qRev90 : List ℕ := [10771, 10753, 10739, 10733, 10729, 10723, 10711, 10709, 10691, 10687, 10667, 10663, 10657, 10651, 10639]
private def qChunk91 : List ℕ := [10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909]
private def qRev91 : List ℕ := [10909, 10903, 10891, 10889, 10883, 10867, 10861, 10859, 10853, 10847, 10837, 10831, 10799, 10789, 10781]
private def qChunk92 : List ℕ := [10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071]
private def qRev92 : List ℕ := [11071, 11069, 11059, 11057, 11047, 11027, 11003, 10993, 10987, 10979, 10973, 10957, 10949, 10939, 10937]
private def qChunk93 : List ℕ := [11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213]
private def qRev93 : List ℕ := [11213, 11197, 11177, 11173, 11171, 11161, 11159, 11149, 11131, 11119, 11117, 11113, 11093, 11087, 11083]
private def qChunk94 : List ℕ := [11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353]
private def qRev94 : List ℕ := [11353, 11351, 11329, 11321, 11317, 11311, 11299, 11287, 11279, 11273, 11261, 11257, 11251, 11243, 11239]
private def qChunk95 : List ℕ := [11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11449, 11467, 11471, 11483, 11489, 11491]
private def qRev95 : List ℕ := [11491, 11489, 11483, 11471, 11467, 11449, 11447, 11443, 11437, 11423, 11411, 11399, 11393, 11383, 11369]
private def qChunk96 : List ℕ := [11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677]
private def qRev96 : List ℕ := [11677, 11657, 11633, 11621, 11617, 11597, 11593, 11587, 11579, 11551, 11549, 11527, 11519, 11503, 11497]
private def qChunk97 : List ℕ := [11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813]
private def qRev97 : List ℕ := [11813, 11807, 11801, 11789, 11783, 11779, 11777, 11743, 11731, 11719, 11717, 11701, 11699, 11689, 11681]
private def qChunk98 : List ℕ := [11821, 11827, 11831, 11833, 11839, 11863, 11867, 11881, 11887, 11897, 11903, 11909, 11923, 11927, 11933]
private def qRev98 : List ℕ := [11933, 11927, 11923, 11909, 11903, 11897, 11887, 11881, 11867, 11863, 11839, 11833, 11831, 11827, 11821]
private def qChunk99 : List ℕ := [11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043, 12049, 12071]
private def qRev99 : List ℕ := [12071, 12049, 12043, 12041, 12037, 12011, 12007, 11987, 11981, 11971, 11969, 11959, 11953, 11941, 11939]

private theorem checkQ0 : checkQList 0 qChunk0 = true := by decide +kernel
private theorem checkQ1 : checkQList 27 qChunk1 = true := by decide +kernel
private theorem checkQ2 : checkQList 73 qChunk2 = true := by decide +kernel
private theorem checkQ3 : checkQList 131 qChunk3 = true := by decide +kernel
private theorem checkQ4 : checkQList 199 qChunk4 = true := by decide +kernel
private theorem checkQ5 : checkQList 277 qChunk5 = true := by decide +kernel
private theorem checkQ6 : checkQList 359 qChunk6 = true := by decide +kernel
private theorem checkQ7 : checkQList 443 qChunk7 = true := by decide +kernel
private theorem checkQ8 : checkQList 529 qChunk8 = true := by decide +kernel
private theorem checkQ9 : checkQList 619 qChunk9 = true := by decide +kernel
private theorem checkQ10 : checkQList 719 qChunk10 = true := by decide +kernel
private theorem checkQ11 : checkQList 821 qChunk11 = true := by decide +kernel
private theorem checkQ12 : checkQList 911 qChunk12 = true := by decide +kernel
private theorem checkQ13 : checkQList 1013 qChunk13 = true := by decide +kernel
private theorem checkQ14 : checkQList 1097 qChunk14 = true := by decide +kernel
private theorem checkQ15 : checkQList 1217 qChunk15 = true := by decide +kernel
private theorem checkQ16 : checkQList 1307 qChunk16 = true := by decide +kernel
private theorem checkQ17 : checkQList 1433 qChunk17 = true := by decide +kernel
private theorem checkQ18 : checkQList 1531 qChunk18 = true := by decide +kernel
private theorem checkQ19 : checkQList 1621 qChunk19 = true := by decide +kernel
private theorem checkQ20 : checkQList 1741 qChunk20 = true := by decide +kernel
private theorem checkQ21 : checkQList 1867 qChunk21 = true := by decide +kernel
private theorem checkQ22 : checkQList 1987 qChunk22 = true := by decide +kernel
private theorem checkQ23 : checkQList 2083 qChunk23 = true := by decide +kernel
private theorem checkQ24 : checkQList 2197 qChunk24 = true := by decide +kernel
private theorem checkQ25 : checkQList 2293 qChunk25 = true := by decide +kernel
private theorem checkQ26 : checkQList 2393 qChunk26 = true := by decide +kernel
private theorem checkQ27 : checkQList 2531 qChunk27 = true := by decide +kernel
private theorem checkQ28 : checkQList 2659 qChunk28 = true := by decide +kernel
private theorem checkQ29 : checkQList 2741 qChunk29 = true := by decide +kernel
private theorem checkQ30 : checkQList 2851 qChunk30 = true := by decide +kernel
private theorem checkQ31 : checkQList 2971 qChunk31 = true := by decide +kernel
private theorem checkQ32 : checkQList 3119 qChunk32 = true := by decide +kernel
private theorem checkQ33 : checkQList 3251 qChunk33 = true := by decide +kernel
private theorem checkQ34 : checkQList 3359 qChunk34 = true := by decide +kernel
private theorem checkQ35 : checkQList 3481 qChunk35 = true := by decide +kernel
private theorem checkQ36 : checkQList 3583 qChunk36 = true := by decide +kernel
private theorem checkQ37 : checkQList 3701 qChunk37 = true := by decide +kernel
private theorem checkQ38 : checkQList 3823 qChunk38 = true := by decide +kernel
private theorem checkQ39 : checkQList 3931 qChunk39 = true := by decide +kernel
private theorem checkQ40 : checkQList 4073 qChunk40 = true := by decide +kernel
private theorem checkQ41 : checkQList 4201 qChunk41 = true := by decide +kernel
private theorem checkQ42 : checkQList 4297 qChunk42 = true := by decide +kernel
private theorem checkQ43 : checkQList 4451 qChunk43 = true := by decide +kernel
private theorem checkQ44 : checkQList 4567 qChunk44 = true := by decide +kernel
private theorem checkQ45 : checkQList 4691 qChunk45 = true := by decide +kernel
private theorem checkQ46 : checkQList 4817 qChunk46 = true := by decide +kernel
private theorem checkQ47 : checkQList 4957 qChunk47 = true := by decide +kernel
private theorem checkQ48 : checkQList 5059 qChunk48 = true := by decide +kernel
private theorem checkQ49 : checkQList 5197 qChunk49 = true := by decide +kernel
private theorem checkQ50 : checkQList 5333 qChunk50 = true := by decide +kernel
private theorem checkQ51 : checkQList 5449 qChunk51 = true := by decide +kernel
private theorem checkQ52 : checkQList 5573 qChunk52 = true := by decide +kernel
private theorem checkQ53 : checkQList 5701 qChunk53 = true := by decide +kernel
private theorem checkQ54 : checkQList 5839 qChunk54 = true := by decide +kernel
private theorem checkQ55 : checkQList 5953 qChunk55 = true := by decide +kernel
private theorem checkQ56 : checkQList 6101 qChunk56 = true := by decide +kernel
private theorem checkQ57 : checkQList 6229 qChunk57 = true := by decide +kernel
private theorem checkQ58 : checkQList 6337 qChunk58 = true := by decide +kernel
private theorem checkQ59 : checkQList 6473 qChunk59 = true := by decide +kernel
private theorem checkQ60 : checkQList 6607 qChunk60 = true := by decide +kernel
private theorem checkQ61 : checkQList 6737 qChunk61 = true := by decide +kernel
private theorem checkQ62 : checkQList 6863 qChunk62 = true := by decide +kernel
private theorem checkQ63 : checkQList 6977 qChunk63 = true := by decide +kernel
private theorem checkQ64 : checkQList 7121 qChunk64 = true := by decide +kernel
private theorem checkQ65 : checkQList 7247 qChunk65 = true := by decide +kernel
private theorem checkQ66 : checkQList 7433 qChunk66 = true := by decide +kernel
private theorem checkQ67 : checkQList 7547 qChunk67 = true := by decide +kernel
private theorem checkQ68 : checkQList 7669 qChunk68 = true := by decide +kernel
private theorem checkQ69 : checkQList 7793 qChunk69 = true := by decide +kernel
private theorem checkQ70 : checkQList 7927 qChunk70 = true := by decide +kernel
private theorem checkQ71 : checkQList 8087 qChunk71 = true := by decide +kernel
private theorem checkQ72 : checkQList 8219 qChunk72 = true := by decide +kernel
private theorem checkQ73 : checkQList 8329 qChunk73 = true := by decide +kernel
private theorem checkQ74 : checkQList 8501 qChunk74 = true := by decide +kernel
private theorem checkQ75 : checkQList 8629 qChunk75 = true := by decide +kernel
private theorem checkQ76 : checkQList 8741 qChunk76 = true := by decide +kernel
private theorem checkQ77 : checkQList 8863 qChunk77 = true := by decide +kernel
private theorem checkQ78 : checkQList 9011 qChunk78 = true := by decide +kernel
private theorem checkQ79 : checkQList 9157 qChunk79 = true := by decide +kernel
private theorem checkQ80 : checkQList 9283 qChunk80 = true := by decide +kernel
private theorem checkQ81 : checkQList 9413 qChunk81 = true := by decide +kernel
private theorem checkQ82 : checkQList 9521 qChunk82 = true := by decide +kernel
private theorem checkQ83 : checkQList 9677 qChunk83 = true := by decide +kernel
private theorem checkQ84 : checkQList 9803 qChunk84 = true := by decide +kernel
private theorem checkQ85 : checkQList 9929 qChunk85 = true := by decide +kernel
private theorem checkQ86 : checkQList 10093 qChunk86 = true := by decide +kernel
private theorem checkQ87 : checkQList 10211 qChunk87 = true := by decide +kernel
private theorem checkQ88 : checkQList 10333 qChunk88 = true := by decide +kernel
private theorem checkQ89 : checkQList 10487 qChunk89 = true := by decide +kernel
private theorem checkQ90 : checkQList 10631 qChunk90 = true := by decide +kernel
private theorem checkQ91 : checkQList 10771 qChunk91 = true := by decide +kernel
private theorem checkQ92 : checkQList 10909 qChunk92 = true := by decide +kernel
private theorem checkQ93 : checkQList 11071 qChunk93 = true := by decide +kernel
private theorem checkQ94 : checkQList 11213 qChunk94 = true := by decide +kernel
private theorem checkQ95 : checkQList 11353 qChunk95 = true := by decide +kernel
private theorem checkQ96 : checkQList 11491 qChunk96 = true := by decide +kernel
private theorem checkQ97 : checkQList 11677 qChunk97 = true := by decide +kernel
private theorem checkQ98 : checkQList 11813 qChunk98 = true := by decide +kernel
private theorem checkQ99 : checkQList 11933 qChunk99 = true := by decide +kernel

private theorem hcnt_0 : Nat.count IsPrimePow (0 + 1) = 0 := by
  rw [Nat.count_succ, Nat.count_zero, if_neg not_isPrimePow_zero]

private theorem qStep0 : (List.range' 0 15).map OMA.S_oeis_a380414.q = qChunk0 ∧ Nat.count IsPrimePow (27 + 1) = 15 := by
  exact checkQList_map 0 0 15 27 qChunk0 rfl rfl hcnt_0 checkQ0
private theorem qStep1 : (List.range' 15 15).map OMA.S_oeis_a380414.q = qChunk1 ∧ Nat.count IsPrimePow (73 + 1) = 30 := by
  exact checkQList_map 27 15 15 73 qChunk1 rfl rfl qStep0.2 checkQ1
private theorem qStep2 : (List.range' 30 15).map OMA.S_oeis_a380414.q = qChunk2 ∧ Nat.count IsPrimePow (131 + 1) = 45 := by
  exact checkQList_map 73 30 15 131 qChunk2 rfl rfl qStep1.2 checkQ2
private theorem qStep3 : (List.range' 45 15).map OMA.S_oeis_a380414.q = qChunk3 ∧ Nat.count IsPrimePow (199 + 1) = 60 := by
  exact checkQList_map 131 45 15 199 qChunk3 rfl rfl qStep2.2 checkQ3
private theorem qStep4 : (List.range' 60 15).map OMA.S_oeis_a380414.q = qChunk4 ∧ Nat.count IsPrimePow (277 + 1) = 75 := by
  exact checkQList_map 199 60 15 277 qChunk4 rfl rfl qStep3.2 checkQ4
private theorem qStep5 : (List.range' 75 15).map OMA.S_oeis_a380414.q = qChunk5 ∧ Nat.count IsPrimePow (359 + 1) = 90 := by
  exact checkQList_map 277 75 15 359 qChunk5 rfl rfl qStep4.2 checkQ5
private theorem qStep6 : (List.range' 90 15).map OMA.S_oeis_a380414.q = qChunk6 ∧ Nat.count IsPrimePow (443 + 1) = 105 := by
  exact checkQList_map 359 90 15 443 qChunk6 rfl rfl qStep5.2 checkQ6
private theorem qStep7 : (List.range' 105 15).map OMA.S_oeis_a380414.q = qChunk7 ∧ Nat.count IsPrimePow (529 + 1) = 120 := by
  exact checkQList_map 443 105 15 529 qChunk7 rfl rfl qStep6.2 checkQ7
private theorem qStep8 : (List.range' 120 15).map OMA.S_oeis_a380414.q = qChunk8 ∧ Nat.count IsPrimePow (619 + 1) = 135 := by
  exact checkQList_map 529 120 15 619 qChunk8 rfl rfl qStep7.2 checkQ8
private theorem qStep9 : (List.range' 135 15).map OMA.S_oeis_a380414.q = qChunk9 ∧ Nat.count IsPrimePow (719 + 1) = 150 := by
  exact checkQList_map 619 135 15 719 qChunk9 rfl rfl qStep8.2 checkQ9
private theorem qStep10 : (List.range' 150 15).map OMA.S_oeis_a380414.q = qChunk10 ∧ Nat.count IsPrimePow (821 + 1) = 165 := by
  exact checkQList_map 719 150 15 821 qChunk10 rfl rfl qStep9.2 checkQ10
private theorem qStep11 : (List.range' 165 15).map OMA.S_oeis_a380414.q = qChunk11 ∧ Nat.count IsPrimePow (911 + 1) = 180 := by
  exact checkQList_map 821 165 15 911 qChunk11 rfl rfl qStep10.2 checkQ11
private theorem qStep12 : (List.range' 180 15).map OMA.S_oeis_a380414.q = qChunk12 ∧ Nat.count IsPrimePow (1013 + 1) = 195 := by
  exact checkQList_map 911 180 15 1013 qChunk12 rfl rfl qStep11.2 checkQ12
private theorem qStep13 : (List.range' 195 15).map OMA.S_oeis_a380414.q = qChunk13 ∧ Nat.count IsPrimePow (1097 + 1) = 210 := by
  exact checkQList_map 1013 195 15 1097 qChunk13 rfl rfl qStep12.2 checkQ13
private theorem qStep14 : (List.range' 210 15).map OMA.S_oeis_a380414.q = qChunk14 ∧ Nat.count IsPrimePow (1217 + 1) = 225 := by
  exact checkQList_map 1097 210 15 1217 qChunk14 rfl rfl qStep13.2 checkQ14
private theorem qStep15 : (List.range' 225 15).map OMA.S_oeis_a380414.q = qChunk15 ∧ Nat.count IsPrimePow (1307 + 1) = 240 := by
  exact checkQList_map 1217 225 15 1307 qChunk15 rfl rfl qStep14.2 checkQ15
private theorem qStep16 : (List.range' 240 15).map OMA.S_oeis_a380414.q = qChunk16 ∧ Nat.count IsPrimePow (1433 + 1) = 255 := by
  exact checkQList_map 1307 240 15 1433 qChunk16 rfl rfl qStep15.2 checkQ16
private theorem qStep17 : (List.range' 255 15).map OMA.S_oeis_a380414.q = qChunk17 ∧ Nat.count IsPrimePow (1531 + 1) = 270 := by
  exact checkQList_map 1433 255 15 1531 qChunk17 rfl rfl qStep16.2 checkQ17
private theorem qStep18 : (List.range' 270 15).map OMA.S_oeis_a380414.q = qChunk18 ∧ Nat.count IsPrimePow (1621 + 1) = 285 := by
  exact checkQList_map 1531 270 15 1621 qChunk18 rfl rfl qStep17.2 checkQ18
private theorem qStep19 : (List.range' 285 15).map OMA.S_oeis_a380414.q = qChunk19 ∧ Nat.count IsPrimePow (1741 + 1) = 300 := by
  exact checkQList_map 1621 285 15 1741 qChunk19 rfl rfl qStep18.2 checkQ19
private theorem qStep20 : (List.range' 300 15).map OMA.S_oeis_a380414.q = qChunk20 ∧ Nat.count IsPrimePow (1867 + 1) = 315 := by
  exact checkQList_map 1741 300 15 1867 qChunk20 rfl rfl qStep19.2 checkQ20
private theorem qStep21 : (List.range' 315 15).map OMA.S_oeis_a380414.q = qChunk21 ∧ Nat.count IsPrimePow (1987 + 1) = 330 := by
  exact checkQList_map 1867 315 15 1987 qChunk21 rfl rfl qStep20.2 checkQ21
private theorem qStep22 : (List.range' 330 15).map OMA.S_oeis_a380414.q = qChunk22 ∧ Nat.count IsPrimePow (2083 + 1) = 345 := by
  exact checkQList_map 1987 330 15 2083 qChunk22 rfl rfl qStep21.2 checkQ22
private theorem qStep23 : (List.range' 345 15).map OMA.S_oeis_a380414.q = qChunk23 ∧ Nat.count IsPrimePow (2197 + 1) = 360 := by
  exact checkQList_map 2083 345 15 2197 qChunk23 rfl rfl qStep22.2 checkQ23
private theorem qStep24 : (List.range' 360 15).map OMA.S_oeis_a380414.q = qChunk24 ∧ Nat.count IsPrimePow (2293 + 1) = 375 := by
  exact checkQList_map 2197 360 15 2293 qChunk24 rfl rfl qStep23.2 checkQ24
private theorem qStep25 : (List.range' 375 15).map OMA.S_oeis_a380414.q = qChunk25 ∧ Nat.count IsPrimePow (2393 + 1) = 390 := by
  exact checkQList_map 2293 375 15 2393 qChunk25 rfl rfl qStep24.2 checkQ25
private theorem qStep26 : (List.range' 390 15).map OMA.S_oeis_a380414.q = qChunk26 ∧ Nat.count IsPrimePow (2531 + 1) = 405 := by
  exact checkQList_map 2393 390 15 2531 qChunk26 rfl rfl qStep25.2 checkQ26
private theorem qStep27 : (List.range' 405 15).map OMA.S_oeis_a380414.q = qChunk27 ∧ Nat.count IsPrimePow (2659 + 1) = 420 := by
  exact checkQList_map 2531 405 15 2659 qChunk27 rfl rfl qStep26.2 checkQ27
private theorem qStep28 : (List.range' 420 15).map OMA.S_oeis_a380414.q = qChunk28 ∧ Nat.count IsPrimePow (2741 + 1) = 435 := by
  exact checkQList_map 2659 420 15 2741 qChunk28 rfl rfl qStep27.2 checkQ28
private theorem qStep29 : (List.range' 435 15).map OMA.S_oeis_a380414.q = qChunk29 ∧ Nat.count IsPrimePow (2851 + 1) = 450 := by
  exact checkQList_map 2741 435 15 2851 qChunk29 rfl rfl qStep28.2 checkQ29
private theorem qStep30 : (List.range' 450 15).map OMA.S_oeis_a380414.q = qChunk30 ∧ Nat.count IsPrimePow (2971 + 1) = 465 := by
  exact checkQList_map 2851 450 15 2971 qChunk30 rfl rfl qStep29.2 checkQ30
private theorem qStep31 : (List.range' 465 15).map OMA.S_oeis_a380414.q = qChunk31 ∧ Nat.count IsPrimePow (3119 + 1) = 480 := by
  exact checkQList_map 2971 465 15 3119 qChunk31 rfl rfl qStep30.2 checkQ31
private theorem qStep32 : (List.range' 480 15).map OMA.S_oeis_a380414.q = qChunk32 ∧ Nat.count IsPrimePow (3251 + 1) = 495 := by
  exact checkQList_map 3119 480 15 3251 qChunk32 rfl rfl qStep31.2 checkQ32
private theorem qStep33 : (List.range' 495 15).map OMA.S_oeis_a380414.q = qChunk33 ∧ Nat.count IsPrimePow (3359 + 1) = 510 := by
  exact checkQList_map 3251 495 15 3359 qChunk33 rfl rfl qStep32.2 checkQ33
private theorem qStep34 : (List.range' 510 15).map OMA.S_oeis_a380414.q = qChunk34 ∧ Nat.count IsPrimePow (3481 + 1) = 525 := by
  exact checkQList_map 3359 510 15 3481 qChunk34 rfl rfl qStep33.2 checkQ34
private theorem qStep35 : (List.range' 525 15).map OMA.S_oeis_a380414.q = qChunk35 ∧ Nat.count IsPrimePow (3583 + 1) = 540 := by
  exact checkQList_map 3481 525 15 3583 qChunk35 rfl rfl qStep34.2 checkQ35
private theorem qStep36 : (List.range' 540 15).map OMA.S_oeis_a380414.q = qChunk36 ∧ Nat.count IsPrimePow (3701 + 1) = 555 := by
  exact checkQList_map 3583 540 15 3701 qChunk36 rfl rfl qStep35.2 checkQ36
private theorem qStep37 : (List.range' 555 15).map OMA.S_oeis_a380414.q = qChunk37 ∧ Nat.count IsPrimePow (3823 + 1) = 570 := by
  exact checkQList_map 3701 555 15 3823 qChunk37 rfl rfl qStep36.2 checkQ37
private theorem qStep38 : (List.range' 570 15).map OMA.S_oeis_a380414.q = qChunk38 ∧ Nat.count IsPrimePow (3931 + 1) = 585 := by
  exact checkQList_map 3823 570 15 3931 qChunk38 rfl rfl qStep37.2 checkQ38
private theorem qStep39 : (List.range' 585 15).map OMA.S_oeis_a380414.q = qChunk39 ∧ Nat.count IsPrimePow (4073 + 1) = 600 := by
  exact checkQList_map 3931 585 15 4073 qChunk39 rfl rfl qStep38.2 checkQ39
private theorem qStep40 : (List.range' 600 15).map OMA.S_oeis_a380414.q = qChunk40 ∧ Nat.count IsPrimePow (4201 + 1) = 615 := by
  exact checkQList_map 4073 600 15 4201 qChunk40 rfl rfl qStep39.2 checkQ40
private theorem qStep41 : (List.range' 615 15).map OMA.S_oeis_a380414.q = qChunk41 ∧ Nat.count IsPrimePow (4297 + 1) = 630 := by
  exact checkQList_map 4201 615 15 4297 qChunk41 rfl rfl qStep40.2 checkQ41
private theorem qStep42 : (List.range' 630 15).map OMA.S_oeis_a380414.q = qChunk42 ∧ Nat.count IsPrimePow (4451 + 1) = 645 := by
  exact checkQList_map 4297 630 15 4451 qChunk42 rfl rfl qStep41.2 checkQ42
private theorem qStep43 : (List.range' 645 15).map OMA.S_oeis_a380414.q = qChunk43 ∧ Nat.count IsPrimePow (4567 + 1) = 660 := by
  exact checkQList_map 4451 645 15 4567 qChunk43 rfl rfl qStep42.2 checkQ43
private theorem qStep44 : (List.range' 660 15).map OMA.S_oeis_a380414.q = qChunk44 ∧ Nat.count IsPrimePow (4691 + 1) = 675 := by
  exact checkQList_map 4567 660 15 4691 qChunk44 rfl rfl qStep43.2 checkQ44
private theorem qStep45 : (List.range' 675 15).map OMA.S_oeis_a380414.q = qChunk45 ∧ Nat.count IsPrimePow (4817 + 1) = 690 := by
  exact checkQList_map 4691 675 15 4817 qChunk45 rfl rfl qStep44.2 checkQ45
private theorem qStep46 : (List.range' 690 15).map OMA.S_oeis_a380414.q = qChunk46 ∧ Nat.count IsPrimePow (4957 + 1) = 705 := by
  exact checkQList_map 4817 690 15 4957 qChunk46 rfl rfl qStep45.2 checkQ46
private theorem qStep47 : (List.range' 705 15).map OMA.S_oeis_a380414.q = qChunk47 ∧ Nat.count IsPrimePow (5059 + 1) = 720 := by
  exact checkQList_map 4957 705 15 5059 qChunk47 rfl rfl qStep46.2 checkQ47
private theorem qStep48 : (List.range' 720 15).map OMA.S_oeis_a380414.q = qChunk48 ∧ Nat.count IsPrimePow (5197 + 1) = 735 := by
  exact checkQList_map 5059 720 15 5197 qChunk48 rfl rfl qStep47.2 checkQ48
private theorem qStep49 : (List.range' 735 15).map OMA.S_oeis_a380414.q = qChunk49 ∧ Nat.count IsPrimePow (5333 + 1) = 750 := by
  exact checkQList_map 5197 735 15 5333 qChunk49 rfl rfl qStep48.2 checkQ49
private theorem qStep50 : (List.range' 750 15).map OMA.S_oeis_a380414.q = qChunk50 ∧ Nat.count IsPrimePow (5449 + 1) = 765 := by
  exact checkQList_map 5333 750 15 5449 qChunk50 rfl rfl qStep49.2 checkQ50
private theorem qStep51 : (List.range' 765 15).map OMA.S_oeis_a380414.q = qChunk51 ∧ Nat.count IsPrimePow (5573 + 1) = 780 := by
  exact checkQList_map 5449 765 15 5573 qChunk51 rfl rfl qStep50.2 checkQ51
private theorem qStep52 : (List.range' 780 15).map OMA.S_oeis_a380414.q = qChunk52 ∧ Nat.count IsPrimePow (5701 + 1) = 795 := by
  exact checkQList_map 5573 780 15 5701 qChunk52 rfl rfl qStep51.2 checkQ52
private theorem qStep53 : (List.range' 795 15).map OMA.S_oeis_a380414.q = qChunk53 ∧ Nat.count IsPrimePow (5839 + 1) = 810 := by
  exact checkQList_map 5701 795 15 5839 qChunk53 rfl rfl qStep52.2 checkQ53
private theorem qStep54 : (List.range' 810 15).map OMA.S_oeis_a380414.q = qChunk54 ∧ Nat.count IsPrimePow (5953 + 1) = 825 := by
  exact checkQList_map 5839 810 15 5953 qChunk54 rfl rfl qStep53.2 checkQ54
private theorem qStep55 : (List.range' 825 15).map OMA.S_oeis_a380414.q = qChunk55 ∧ Nat.count IsPrimePow (6101 + 1) = 840 := by
  exact checkQList_map 5953 825 15 6101 qChunk55 rfl rfl qStep54.2 checkQ55
private theorem qStep56 : (List.range' 840 15).map OMA.S_oeis_a380414.q = qChunk56 ∧ Nat.count IsPrimePow (6229 + 1) = 855 := by
  exact checkQList_map 6101 840 15 6229 qChunk56 rfl rfl qStep55.2 checkQ56
private theorem qStep57 : (List.range' 855 15).map OMA.S_oeis_a380414.q = qChunk57 ∧ Nat.count IsPrimePow (6337 + 1) = 870 := by
  exact checkQList_map 6229 855 15 6337 qChunk57 rfl rfl qStep56.2 checkQ57
private theorem qStep58 : (List.range' 870 15).map OMA.S_oeis_a380414.q = qChunk58 ∧ Nat.count IsPrimePow (6473 + 1) = 885 := by
  exact checkQList_map 6337 870 15 6473 qChunk58 rfl rfl qStep57.2 checkQ58
private theorem qStep59 : (List.range' 885 15).map OMA.S_oeis_a380414.q = qChunk59 ∧ Nat.count IsPrimePow (6607 + 1) = 900 := by
  exact checkQList_map 6473 885 15 6607 qChunk59 rfl rfl qStep58.2 checkQ59
private theorem qStep60 : (List.range' 900 15).map OMA.S_oeis_a380414.q = qChunk60 ∧ Nat.count IsPrimePow (6737 + 1) = 915 := by
  exact checkQList_map 6607 900 15 6737 qChunk60 rfl rfl qStep59.2 checkQ60
private theorem qStep61 : (List.range' 915 15).map OMA.S_oeis_a380414.q = qChunk61 ∧ Nat.count IsPrimePow (6863 + 1) = 930 := by
  exact checkQList_map 6737 915 15 6863 qChunk61 rfl rfl qStep60.2 checkQ61
private theorem qStep62 : (List.range' 930 15).map OMA.S_oeis_a380414.q = qChunk62 ∧ Nat.count IsPrimePow (6977 + 1) = 945 := by
  exact checkQList_map 6863 930 15 6977 qChunk62 rfl rfl qStep61.2 checkQ62
private theorem qStep63 : (List.range' 945 15).map OMA.S_oeis_a380414.q = qChunk63 ∧ Nat.count IsPrimePow (7121 + 1) = 960 := by
  exact checkQList_map 6977 945 15 7121 qChunk63 rfl rfl qStep62.2 checkQ63
private theorem qStep64 : (List.range' 960 15).map OMA.S_oeis_a380414.q = qChunk64 ∧ Nat.count IsPrimePow (7247 + 1) = 975 := by
  exact checkQList_map 7121 960 15 7247 qChunk64 rfl rfl qStep63.2 checkQ64
private theorem qStep65 : (List.range' 975 15).map OMA.S_oeis_a380414.q = qChunk65 ∧ Nat.count IsPrimePow (7433 + 1) = 990 := by
  exact checkQList_map 7247 975 15 7433 qChunk65 rfl rfl qStep64.2 checkQ65
private theorem qStep66 : (List.range' 990 15).map OMA.S_oeis_a380414.q = qChunk66 ∧ Nat.count IsPrimePow (7547 + 1) = 1005 := by
  exact checkQList_map 7433 990 15 7547 qChunk66 rfl rfl qStep65.2 checkQ66
private theorem qStep67 : (List.range' 1005 15).map OMA.S_oeis_a380414.q = qChunk67 ∧ Nat.count IsPrimePow (7669 + 1) = 1020 := by
  exact checkQList_map 7547 1005 15 7669 qChunk67 rfl rfl qStep66.2 checkQ67
private theorem qStep68 : (List.range' 1020 15).map OMA.S_oeis_a380414.q = qChunk68 ∧ Nat.count IsPrimePow (7793 + 1) = 1035 := by
  exact checkQList_map 7669 1020 15 7793 qChunk68 rfl rfl qStep67.2 checkQ68
private theorem qStep69 : (List.range' 1035 15).map OMA.S_oeis_a380414.q = qChunk69 ∧ Nat.count IsPrimePow (7927 + 1) = 1050 := by
  exact checkQList_map 7793 1035 15 7927 qChunk69 rfl rfl qStep68.2 checkQ69
private theorem qStep70 : (List.range' 1050 15).map OMA.S_oeis_a380414.q = qChunk70 ∧ Nat.count IsPrimePow (8087 + 1) = 1065 := by
  exact checkQList_map 7927 1050 15 8087 qChunk70 rfl rfl qStep69.2 checkQ70
private theorem qStep71 : (List.range' 1065 15).map OMA.S_oeis_a380414.q = qChunk71 ∧ Nat.count IsPrimePow (8219 + 1) = 1080 := by
  exact checkQList_map 8087 1065 15 8219 qChunk71 rfl rfl qStep70.2 checkQ71
private theorem qStep72 : (List.range' 1080 15).map OMA.S_oeis_a380414.q = qChunk72 ∧ Nat.count IsPrimePow (8329 + 1) = 1095 := by
  exact checkQList_map 8219 1080 15 8329 qChunk72 rfl rfl qStep71.2 checkQ72
private theorem qStep73 : (List.range' 1095 15).map OMA.S_oeis_a380414.q = qChunk73 ∧ Nat.count IsPrimePow (8501 + 1) = 1110 := by
  exact checkQList_map 8329 1095 15 8501 qChunk73 rfl rfl qStep72.2 checkQ73
private theorem qStep74 : (List.range' 1110 15).map OMA.S_oeis_a380414.q = qChunk74 ∧ Nat.count IsPrimePow (8629 + 1) = 1125 := by
  exact checkQList_map 8501 1110 15 8629 qChunk74 rfl rfl qStep73.2 checkQ74
private theorem qStep75 : (List.range' 1125 15).map OMA.S_oeis_a380414.q = qChunk75 ∧ Nat.count IsPrimePow (8741 + 1) = 1140 := by
  exact checkQList_map 8629 1125 15 8741 qChunk75 rfl rfl qStep74.2 checkQ75
private theorem qStep76 : (List.range' 1140 15).map OMA.S_oeis_a380414.q = qChunk76 ∧ Nat.count IsPrimePow (8863 + 1) = 1155 := by
  exact checkQList_map 8741 1140 15 8863 qChunk76 rfl rfl qStep75.2 checkQ76
private theorem qStep77 : (List.range' 1155 15).map OMA.S_oeis_a380414.q = qChunk77 ∧ Nat.count IsPrimePow (9011 + 1) = 1170 := by
  exact checkQList_map 8863 1155 15 9011 qChunk77 rfl rfl qStep76.2 checkQ77
private theorem qStep78 : (List.range' 1170 15).map OMA.S_oeis_a380414.q = qChunk78 ∧ Nat.count IsPrimePow (9157 + 1) = 1185 := by
  exact checkQList_map 9011 1170 15 9157 qChunk78 rfl rfl qStep77.2 checkQ78
private theorem qStep79 : (List.range' 1185 15).map OMA.S_oeis_a380414.q = qChunk79 ∧ Nat.count IsPrimePow (9283 + 1) = 1200 := by
  exact checkQList_map 9157 1185 15 9283 qChunk79 rfl rfl qStep78.2 checkQ79
private theorem qStep80 : (List.range' 1200 15).map OMA.S_oeis_a380414.q = qChunk80 ∧ Nat.count IsPrimePow (9413 + 1) = 1215 := by
  exact checkQList_map 9283 1200 15 9413 qChunk80 rfl rfl qStep79.2 checkQ80
private theorem qStep81 : (List.range' 1215 15).map OMA.S_oeis_a380414.q = qChunk81 ∧ Nat.count IsPrimePow (9521 + 1) = 1230 := by
  exact checkQList_map 9413 1215 15 9521 qChunk81 rfl rfl qStep80.2 checkQ81
private theorem qStep82 : (List.range' 1230 15).map OMA.S_oeis_a380414.q = qChunk82 ∧ Nat.count IsPrimePow (9677 + 1) = 1245 := by
  exact checkQList_map 9521 1230 15 9677 qChunk82 rfl rfl qStep81.2 checkQ82
private theorem qStep83 : (List.range' 1245 15).map OMA.S_oeis_a380414.q = qChunk83 ∧ Nat.count IsPrimePow (9803 + 1) = 1260 := by
  exact checkQList_map 9677 1245 15 9803 qChunk83 rfl rfl qStep82.2 checkQ83
private theorem qStep84 : (List.range' 1260 15).map OMA.S_oeis_a380414.q = qChunk84 ∧ Nat.count IsPrimePow (9929 + 1) = 1275 := by
  exact checkQList_map 9803 1260 15 9929 qChunk84 rfl rfl qStep83.2 checkQ84
private theorem qStep85 : (List.range' 1275 15).map OMA.S_oeis_a380414.q = qChunk85 ∧ Nat.count IsPrimePow (10093 + 1) = 1290 := by
  exact checkQList_map 9929 1275 15 10093 qChunk85 rfl rfl qStep84.2 checkQ85
private theorem qStep86 : (List.range' 1290 15).map OMA.S_oeis_a380414.q = qChunk86 ∧ Nat.count IsPrimePow (10211 + 1) = 1305 := by
  exact checkQList_map 10093 1290 15 10211 qChunk86 rfl rfl qStep85.2 checkQ86
private theorem qStep87 : (List.range' 1305 15).map OMA.S_oeis_a380414.q = qChunk87 ∧ Nat.count IsPrimePow (10333 + 1) = 1320 := by
  exact checkQList_map 10211 1305 15 10333 qChunk87 rfl rfl qStep86.2 checkQ87
private theorem qStep88 : (List.range' 1320 15).map OMA.S_oeis_a380414.q = qChunk88 ∧ Nat.count IsPrimePow (10487 + 1) = 1335 := by
  exact checkQList_map 10333 1320 15 10487 qChunk88 rfl rfl qStep87.2 checkQ88
private theorem qStep89 : (List.range' 1335 15).map OMA.S_oeis_a380414.q = qChunk89 ∧ Nat.count IsPrimePow (10631 + 1) = 1350 := by
  exact checkQList_map 10487 1335 15 10631 qChunk89 rfl rfl qStep88.2 checkQ89
private theorem qStep90 : (List.range' 1350 15).map OMA.S_oeis_a380414.q = qChunk90 ∧ Nat.count IsPrimePow (10771 + 1) = 1365 := by
  exact checkQList_map 10631 1350 15 10771 qChunk90 rfl rfl qStep89.2 checkQ90
private theorem qStep91 : (List.range' 1365 15).map OMA.S_oeis_a380414.q = qChunk91 ∧ Nat.count IsPrimePow (10909 + 1) = 1380 := by
  exact checkQList_map 10771 1365 15 10909 qChunk91 rfl rfl qStep90.2 checkQ91
private theorem qStep92 : (List.range' 1380 15).map OMA.S_oeis_a380414.q = qChunk92 ∧ Nat.count IsPrimePow (11071 + 1) = 1395 := by
  exact checkQList_map 10909 1380 15 11071 qChunk92 rfl rfl qStep91.2 checkQ92
private theorem qStep93 : (List.range' 1395 15).map OMA.S_oeis_a380414.q = qChunk93 ∧ Nat.count IsPrimePow (11213 + 1) = 1410 := by
  exact checkQList_map 11071 1395 15 11213 qChunk93 rfl rfl qStep92.2 checkQ93
private theorem qStep94 : (List.range' 1410 15).map OMA.S_oeis_a380414.q = qChunk94 ∧ Nat.count IsPrimePow (11353 + 1) = 1425 := by
  exact checkQList_map 11213 1410 15 11353 qChunk94 rfl rfl qStep93.2 checkQ94
private theorem qStep95 : (List.range' 1425 15).map OMA.S_oeis_a380414.q = qChunk95 ∧ Nat.count IsPrimePow (11491 + 1) = 1440 := by
  exact checkQList_map 11353 1425 15 11491 qChunk95 rfl rfl qStep94.2 checkQ95
private theorem qStep96 : (List.range' 1440 15).map OMA.S_oeis_a380414.q = qChunk96 ∧ Nat.count IsPrimePow (11677 + 1) = 1455 := by
  exact checkQList_map 11491 1440 15 11677 qChunk96 rfl rfl qStep95.2 checkQ96
private theorem qStep97 : (List.range' 1455 15).map OMA.S_oeis_a380414.q = qChunk97 ∧ Nat.count IsPrimePow (11813 + 1) = 1470 := by
  exact checkQList_map 11677 1455 15 11813 qChunk97 rfl rfl qStep96.2 checkQ97
private theorem qStep98 : (List.range' 1470 15).map OMA.S_oeis_a380414.q = qChunk98 ∧ Nat.count IsPrimePow (11933 + 1) = 1485 := by
  exact checkQList_map 11813 1470 15 11933 qChunk98 rfl rfl qStep97.2 checkQ98
private theorem qStep99 : (List.range' 1485 15).map OMA.S_oeis_a380414.q = qChunk99 ∧ Nat.count IsPrimePow (12071 + 1) = 1500 := by
  exact checkQList_map 11933 1485 15 12071 qChunk99 rfl rfl qStep98.2 checkQ99

-- Chain 1 checkpoints and verification (1110 <= n < 1500 -> a n = 4)

private def s1_0 : List ℕ := [4]
private def s1_1 : List ℕ := [108]
private def s1_2 : List ℕ := [366, 598]
private def s1_3 : List ℕ := [792, 1216]
private def s1_4 : List ℕ := [1008, 1866]
private def s1_5 : List ℕ := [1232, 2244]
private def s1_6 : List ℕ := [1840, 2100, 3384]
private def s1_7 : List ℕ := [1940, 2448, 3616]
private def s1_8 : List ℕ := [2368, 5002, 5086]
private def s1_9 : List ℕ := [3432, 4566, 4816]
private def s1_10 : List ℕ := [3016, 3606, 3672]
private def s1_11 : List ℕ := [3672, 5646, 7120]
private def s1_12 : List ℕ := [3168, 6600, 7158]
private def s1_13 : List ℕ := [2720, 6010, 6760]
private def s1_14 : List ℕ := [6144, 6512, 8542]
private def s1_15 : List ℕ := [6432, 7640, 12456]
private def s1_16 : List ℕ := [5504, 9600, 10368, 14758]
private def s1_17 : List ℕ := [6120, 7896, 8998, 10032]
private def s1_18 : List ℕ := [3264, 9000, 12960, 16338]
private def s1_19 : List ℕ := [7856, 9546, 14106, 14518]
private def s1_20 : List ℕ := [8200, 9520, 11616, 19864]
private def s1_21 : List ℕ := [6648, 7944, 9790, 10032]
private def s1_22 : List ℕ := [5400, 7872, 9000, 15240]
private def s1_23 : List ℕ := [9280, 11376, 15550, 19040]
private def s1_24 : List ℕ := [8844, 15120, 15912, 22972, 25344]
private def s1_25 : List ℕ := [13440, 19072, 21120, 23800, 24676]
private def s1_26 : List ℕ := [10222, 13200, 14360, 17080, 21576]
private def s1_27 : List ℕ := [12960, 16896, 17496, 18720, 20512]
private def s1_28 : List ℕ := [11456, 14520, 14700, 20040, 24808]
private def s1_29 : List ℕ := [15120, 17632, 19536, 20160, 31104]
private def s1_30 : List ℕ := [6096, 9360, 13872, 26220, 35460]
private def s1_31 : List ℕ := [12000, 18118, 19008, 24824, 35196, 37800]
private def s1_32 : List ℕ := [11520, 11664, 19600, 28548, 31200, 37632]
private def s1_33 : List ℕ := [15820, 21696, 24288, 25116, 26172, 31584]
private def s1_34 : List ℕ := [16400, 20146, 21480, 22420, 27540, 38400, 39238]
private def s1_35 : List ℕ := [13920, 16228, 16800, 27432, 30240, 31416, 32002, 32640, 35746]
private def s1_36 : List ℕ := [18772, 22224, 25380, 30516, 31824, 32304, 33118, 35640, 41608]
private def s1_37 : List ℕ := [14400, 16380, 19440, 21216, 28572, 29548, 33660, 35460, 44320]
private def s1_38 : List ℕ := [17424, 22680, 24768, 27736, 31740, 32256, 36252, 38692, 42624]
private def s1_39 : List ℕ := [17622, 22176, 23142, 24120, 24480, 25056, 26632, 44008, 44080]
private def s1_40 : List ℕ := [13824, 14400, 14688, 16968, 17640, 17976, 21252, 25918, 28392, 34678]
private def s1_41 : List ℕ := [14256, 16768, 16800, 17806, 24192, 27426, 27552, 28402, 32760, 43512]
private def s1_42 : List ℕ := [15552, 23040, 25200, 25600, 27520, 29190, 31680, 35880, 36120, 38038, 43560]
private def s1_43 : List ℕ := [22136, 27600, 30096, 32296, 33264, 34776, 36496, 36612, 38160, 38448, 58176]
private def s1_44 : List ℕ := [21772, 23868, 25848, 27360, 28548, 28728, 28800, 36288, 38038, 44110, 46888, 48370]
private def s1_45 : List ℕ := [14336, 16720, 19840, 22400, 25776, 26360, 27742, 29400, 29824, 30072, 34582, 63742]
private def s1_46 : List ℕ := [17712, 26080, 28098, 30616, 31680, 33810, 35322, 42984, 44100, 44542, 44592, 62752]
private def s1_47 : List ℕ := [21960, 25746, 26880, 28056, 29878, 33358, 35544, 36790, 38784, 39022, 41046, 54384]
private def s1_48 : List ℕ := [18780, 20160, 22396, 22624, 27240, 29268, 31680, 33088, 33636, 37056, 37996, 42156, 42636]
private def s1_49 : List ℕ := [20304, 20752, 21192, 25760, 26640, 29400, 34452, 36792, 37996, 39024, 41380, 41920, 47628, 65436]
private def s1_50 : List ℕ := [22680, 28160, 29992, 30800, 31668, 33040, 33108, 36000, 38160, 40392, 43992, 45666, 46170, 52290]
private def s1_51 : List ℕ := [21720, 22906, 24096, 25704, 29230, 30144, 31232, 31390, 31640, 31680, 31968, 32576, 35830, 37870]
private def s1_52 : List ℕ := [23232, 25872, 32652, 33280, 36720, 40320, 40572, 41152, 41472, 42756, 47200, 48600, 49788, 67072]
private def s1_53 : List ℕ := [17568, 23760, 32496, 33106, 34920, 35712, 35950, 37224, 38184, 39960, 43200, 45600, 45888, 49896, 52992, 54058, 56712]
private def s1_54 : List ℕ := [24960, 25024, 28866, 31200, 33840, 35520, 37416, 39816, 41842, 43056, 43426, 43724, 44026, 44482, 44520, 45528, 49738]
private def s1_55 : List ℕ := [29480, 29988, 34500, 34560, 38448, 40320, 41096, 45312, 45504, 46180, 47520, 50880, 51456, 51580, 53600, 56892, 72076]
private def s1_56 : List ℕ := [18740, 22464, 24000, 24592, 28820, 29296, 38000, 40464, 40752, 42468, 50992, 52416, 53196, 58224, 66240, 66816, 106656]
private def s1_57 : List ℕ := [32112, 32692, 36288, 36972, 38280, 40392, 41392, 41808, 42640, 43476, 43576, 47040, 49920, 50340, 55200, 67392, 70416]
private def s1_58 : List ℕ := [30720, 31200, 37158, 38752, 39432, 41240, 41592, 41982, 42336, 42400, 45258, 48312, 54432, 54982, 56728, 60102, 63840, 66358, 80862]
private def s1_59 : List ℕ := [22320, 32016, 32512, 33120, 34276, 37044, 38890, 40200, 41350, 41760, 44464, 44544, 45480, 46620, 47248, 51720, 52080, 58056, 71482]
private def s1_60 : List ℕ := [36432, 36922, 39198, 39238, 41760, 43680, 44698, 46176, 48920, 49056, 52360, 54138, 55488, 56232, 56832, 59160, 59688, 61666, 64512, 70890, 79920, 106330]
private def s1_61 : List ℕ := [25920, 26196, 27216, 27924, 31572, 32400, 35080, 36288, 38448, 40740, 46400, 50176, 51252, 52452, 55440, 58212, 58772, 62920, 63936, 66352, 66568, 75640, 96400]
private def s1_62 : List ℕ := [26568, 32400, 33264, 35616, 36840, 37164, 38460, 40276, 40320, 41440, 43596, 44720, 45868, 47376, 48360, 53244, 54778, 55880, 56500, 57172, 57420, 57816, 61920, 66628, 66700, 70588, 84000, 84868]
private def s1_63 : List ℕ := [21600, 24984, 30336, 30960, 31078, 32326, 32760, 34640, 34920, 38640, 38880, 40608, 41088, 42240, 43944, 48000, 48168, 49080, 49296, 49822, 51096, 51528, 54240, 57372, 57624, 61380, 64296, 65088, 72670, 97612]
private def s1_64 : List ℕ := [26280, 27144, 28000, 31104, 33192, 34256, 35422, 35840, 35880, 36852, 37400, 37870, 38446, 38640, 44640, 46464, 49366, 51704, 52200, 52488, 53200, 54600, 54646, 55680, 58426, 58786, 63840, 66046, 77256, 89518]
private def s1_65 : List ℕ := [26160, 32424, 32832, 33120, 36720, 36820, 37296, 38280, 38932, 39600, 40064, 43972, 44928, 47092, 54780, 55488, 56448, 58228, 59028, 59092, 59668, 62988, 68640, 71452, 71520, 79492, 82420, 84960, 87132, 110220]
private def s1_66 : List ℕ := [23160, 23352, 25704, 26952, 32856, 32944, 34832, 36480, 38080, 38664, 38688, 39672, 40176, 40920, 40992, 42624, 42960, 43008, 46618, 46656, 46920, 47818, 49498, 50110, 50290, 51240, 52360, 59784, 59904, 61056, 73546, 77290, 81192]
private def s1_67 : List ℕ := [29160, 32016, 36240, 36400, 37996, 38400, 38556, 42112, 43200, 43296, 44160, 48156, 50176, 50706, 52860, 55680, 55872, 55932, 55980, 56148, 57024, 59220, 59724, 60696, 60984, 61740, 62140, 62986, 67056, 69952, 71640, 73906, 74868, 77868, 89280, 92400]
private def s1_68 : List ℕ := [23760, 30000, 33040, 37584, 39072, 39140, 40848, 43920, 43962, 45020, 46768, 48180, 49968, 50400, 51072, 51860, 53180, 53460, 53992, 54288, 56632, 56880, 57540, 57600, 57744, 60240, 64944, 65128, 66000, 67048, 68304, 68398, 69232, 69984, 72420, 73008, 76492, 76980, 82368, 98800]
private def s1_69 : List ℕ := [26688, 29472, 29904, 29952, 30960, 31320, 31392, 32480, 32696, 33312, 33600, 34176, 35076, 35520, 37584, 37856, 39060, 39424, 41500, 41680, 42088, 42756, 43544, 44100, 44688, 46648, 47124, 47292, 48804, 49496, 49920, 50400, 54528, 55356, 56100, 57600, 58176, 58216, 59796, 60648, 61716, 62416, 66976, 69120, 69472, 71760]
private def s1_70 : List ℕ := [30960, 33184, 33408, 36380, 39708, 42240, 43824, 44892, 45264, 45612, 45820, 45900, 45948, 46800, 48160, 48756, 48972, 49280, 50052, 50988, 51132, 51592, 53200, 53904, 55920, 56508, 62944, 64192, 64236, 65016, 65052, 65232, 66156, 67992, 68400, 69840, 73008, 75348, 80316, 80556, 80676, 81440, 81648, 82332, 83388, 84084, 93948, 108012, 119676]
private def s1_71 : List ℕ := [21600, 24588, 28416, 28980, 30552, 30708, 31460, 31680, 32892, 33576, 33840, 38556, 39424, 39936, 40500, 42156, 42720, 43008, 45368, 45672, 46852, 48640, 48756, 49368, 50568, 51568, 52416, 52560, 52780, 52888, 52900, 54180, 56160, 56472, 56592, 56896, 57312, 57600, 58608, 59532, 60928, 61656, 63916, 64812, 64900, 65296, 65340, 68992, 70720, 72088, 77584, 80524, 86016, 86196]
private def s1_72 : List ℕ := [28080, 28800, 28812, 30240, 30876, 31776, 34336, 34400, 35440, 36972, 38400, 38844, 40800, 42364, 42588, 44156, 45612, 46720, 47380, 48312, 48540, 48640, 49500, 51828, 51840, 53020, 53452, 54418, 55180, 56224, 56952, 57072, 57376, 57600, 58450, 58908, 59304, 60720, 60760, 64152, 64332, 65520, 65740, 65772, 66816, 67648, 68040, 70222, 71424, 72420, 73260, 76080, 76440, 77760, 78600, 80640, 81420, 81760, 82020, 84480, 84700, 92380, 103042]
private def s1_73 : List ℕ := [25584, 28800, 30464, 32580, 33264, 34992, 36672, 37440, 40320, 40500, 40608, 41616, 41760, 42504, 42948, 44928, 45528, 45952, 46560, 46968, 47520, 47748, 47776, 48960, 49312, 50800, 51520, 52248, 52704, 52882, 53284, 53424, 54648, 54712, 55032, 56500, 56896, 57348, 57472, 57840, 59136, 59328, 59760, 59770, 59796, 59824, 60100, 60340, 61152, 61236, 62064, 62784, 62832, 63360, 65098, 65472, 66136, 67800, 69840, 70392, 70560, 71460, 71592, 71712, 73440, 74256, 74424, 75348, 75552, 85080, 90792, 94468, 101268, 105358]
private def s1_74 : List ℕ := [8512, 17032, 22800, 25080, 26580, 28480, 29492, 29520, 29664, 30464, 31012, 32340, 33088, 34320, 34560, 35280, 35556, 35904, 36288, 37460, 37800, 38240, 38896, 39980, 41892, 42064, 42420, 42452, 43056, 44064, 44208, 46464, 46800, 47520, 48708, 49200, 49832, 50592, 50820, 51540, 51744, 52944, 53844, 54520, 54660, 54720, 55360, 55860, 57324, 57900, 58612, 59808, 59920, 60016, 60048, 61260, 61488, 62016, 62160, 64318, 64560, 65064, 66304, 66528, 67536, 68388, 68488, 69720, 70836, 71924, 72912, 73920, 74340, 74580, 75352, 75648, 78540, 78712, 78808, 79552, 84084, 84300, 85092, 85260, 85428, 86388, 87828, 90358, 90660, 96096, 96696, 104800, 115440]
private def s1_75 : List ℕ := [8640, 16936, 20688, 21332, 22560, 24700, 27984, 30000, 30672, 31572, 32352, 32580, 33792, 34992, 35200, 36400, 36480, 37380, 37536, 38164, 39216, 39664, 39840, 40900, 40932, 41172, 42120, 44064, 44784, 46536, 47632, 47844, 49120, 49200, 51216, 51480, 51588, 52560, 52816, 52936, 53280, 53784, 53860, 54000, 54832, 54868, 55456, 55800, 55920, 55984, 57100, 57120, 57240, 57486, 57600, 59664, 61000, 61056, 61128, 61680, 62208, 63360, 63648, 63700, 63856, 64272, 64624, 65296, 67320, 67396, 67708, 67776, 69120, 70326, 71104, 71280, 73008, 73140, 75184, 75600, 76038, 77760, 78256, 78608, 79360, 79872, 84564, 87540, 90112, 93492, 95272, 97812, 98928, 102240, 105456, 110320, 114480]
private def s1_76 : List ℕ := [8746, 11016, 17280, 23760, 24816, 25616, 27900, 29352, 29600, 29952, 31760, 32616, 33920, 34176, 34440, 34666, 35326, 36000, 36720, 37752, 38000, 38920, 40320, 40560, 41280, 41544, 41878, 42456, 43066, 43560, 44064, 44266, 44622, 45240, 45246, 45288, 45416, 45696, 45760, 45888, 47040, 47544, 47808, 48072, 48456, 49200, 49450, 49536, 53160, 53760, 54432, 55102, 55360, 56160, 57130, 57440, 57466, 58304, 59496, 59950, 61560, 62160, 62400, 63466, 64080, 64288, 65002, 65040, 65664, 66000, 66216, 66920, 67056, 68040, 70378, 70606, 71016, 71200, 72096, 72250, 74686, 75888, 76606, 77292, 78624, 78696, 78760, 80456, 96178, 120096, 120960]
private def s1_77 : List ℕ := [8866, 14760, 17280, 19200, 20520, 22848, 25160, 27264, 28728, 30368, 31584, 31632, 33346, 33408, 34536, 35904, 38448, 38664, 39864, 41808, 44506, 45306, 45864, 46440, 46760, 47320, 47338, 49608, 50280, 50688, 50808, 51200, 51456, 51504, 52416, 53516, 53600, 54288, 54384, 54720, 55320, 55328, 57960, 58042, 58272, 58528, 58762, 59280, 60922, 62916, 62928, 62976, 63298, 63720, 64200, 64640, 64776, 65688, 65962, 66000, 66466, 67426, 67618, 68544, 68816, 69096, 69264, 69592, 70560, 70836, 71984, 72072, 73296, 73524, 73546, 74520, 77280, 77812, 78202, 78540, 81120, 83520, 85176, 89320, 92950, 93888, 97656, 98736, 98988, 103348, 105756, 111936, 114472]
private def s1_78 : List ℕ := [9012, 18040, 20016, 20388, 24140, 24780, 27712, 28080, 30096, 35280, 36884, 37504, 38052, 38544, 40608, 41084, 42432, 43056, 43780, 44460, 45900, 47808, 48160, 48320, 48972, 50568, 51040, 51520, 51600, 52160, 52768, 53120, 53460, 55104, 56112, 56148, 56320, 56952, 57300, 57772, 58056, 58380, 58560, 59796, 60760, 61200, 61308, 61776, 62020, 62052, 62400, 62868, 63360, 64480, 64692, 66096, 68320, 68352, 68788, 69492, 69552, 70668, 71136, 72000, 72324, 73440, 73920, 74160, 74592, 74880, 75012, 75348, 75820, 75936, 76872, 78220, 79408, 81504, 81648, 82000, 82080, 82992, 84564, 85120, 86836, 88240, 91812, 94800, 95232, 106704, 110160, 113740, 116208, 122400, 135936, 139296]
private def s1_79 : List ℕ := [9160, 10368, 18324, 21024, 22000, 22560, 25560, 26880, 29276, 29712, 30912, 32832, 33456, 33696, 34932, 34992, 35112, 36792, 37520, 37632, 37800, 37812, 38976, 39168, 39600, 40572, 42120, 42900, 43560, 43720, 44016, 44712, 45360, 45840, 46356, 46512, 48960, 49248, 49320, 49680, 51072, 52272, 52368, 52416, 52688, 52936, 53128, 53196, 53568, 54096, 55620, 56016, 56784, 57240, 57520, 58212, 58216, 58740, 58752, 59472, 59796, 60688, 60792, 61000, 61168, 61248, 61600, 61644, 62208, 62272, 62376, 64512, 64600, 65364, 66164, 66180, 67240, 71260, 71548, 71940, 72960, 73212, 73740, 74868, 75160, 75900, 77460, 84240, 93060, 98592, 115920, 117016]
private def s1_80 : List ℕ := [9292, 11232, 22960, 23040, 23904, 25996, 29160, 30240, 31200, 34252, 34992, 35580, 35628, 37200, 37392, 38144, 38784, 38976, 39440, 41276, 41280, 41744, 44928, 44960, 45552, 46112, 46368, 47520, 47808, 47980, 48000, 48912, 49612, 49740, 49956, 49968, 51840, 52128, 52240, 52416, 52732, 53760, 54720, 54864, 55176, 56064, 57024, 57120, 57600, 58000, 58476, 59136, 59692, 60588, 60616, 61200, 61596, 63360, 63420, 63744, 63936, 64944, 65356, 66300, 67492, 67968, 69196, 74188, 74464, 75532, 75600, 78816, 79396, 79680, 80640, 82176, 82348, 83716, 86080, 86688, 88000, 92820, 98560, 107692, 109672, 121012]
private def s1_81 : List ℕ := [9418, 18838, 19400, 20160, 22912, 25056, 25344, 26088, 27720, 29064, 29304, 29880, 31680, 32292, 33696, 35264, 35616, 37024, 37224, 37800, 38184, 38230, 38232, 38640, 39000, 42552, 42912, 43920, 45240, 45696, 45706, 47376, 48760, 50400, 51480, 51598, 51600, 51744, 51840, 52344, 53856, 54216, 54418, 55272, 55764, 56160, 57600, 57672, 57802, 58698, 59040, 59158, 59616, 59640, 59904, 59976, 60024, 60106, 60480, 60720, 61800, 61870, 62568, 64680, 66358, 66456, 68890, 69240, 69600, 69898, 70056, 73600, 74218, 74698, 74758, 74760, 74880, 78058, 79776, 80352, 81238, 85198, 87958, 90058, 91080, 92362, 108190, 108600]
private def s1_82 : List ℕ := [9532, 11664, 13104, 22464, 29664, 30784, 31464, 33432, 36192, 36348, 37440, 37584, 38880, 38976, 39600, 39888, 40176, 42228, 42624, 43680, 44688, 44736, 44780, 46140, 48000, 48384, 49440, 49852, 49888, 50160, 50880, 51648, 52668, 52704, 52800, 53916, 55312, 56028, 56448, 57592, 57792, 59692, 60508, 60544, 61612, 61780, 61836, 63196, 63936, 64944, 65728, 66528, 66960, 67392, 67788, 67968, 68640, 68668, 72660, 74360, 75180, 77280, 77440, 78172, 78436, 78652, 78912, 79968, 80316, 82620, 83476, 86812, 87868, 90300, 90532, 91872, 92356, 92424, 93420, 93580, 93600, 100612, 104508, 104596, 115584, 122304, 126172, 129112, 133852]
private def s1_83 : List ℕ := [9678, 19080, 21600, 25056, 25182, 28160, 28704, 29520, 30080, 32184, 33840, 34184, 35088, 35616, 42520, 42552, 42624, 43680, 43990, 44640, 47118, 48352, 48846, 49248, 50512, 52440, 52488, 52624, 52878, 53240, 53592, 53760, 54558, 55048, 55218, 55720, 56016, 56344, 56778, 57384, 59724, 59790, 60264, 61480, 61740, 63000, 63504, 63568, 63720, 64008, 65598, 65838, 67000, 67160, 67200, 68400, 68976, 70878, 71502, 72000, 73080, 73344, 75900, 76680, 78166, 79966, 81438, 83520, 84498, 86584, 87582, 88590, 88776, 89856, 90400, 90720, 92950, 95040, 95256, 95496, 96430, 99102, 102816, 105618, 106962, 108798, 132738, 168448]
private def s1_84 : List ℕ := [9810, 18576, 25522, 30240, 31680, 32058, 32992, 36480, 41886, 43360, 46600, 48186, 49920, 50400, 51352, 52488, 52608, 53808, 54600, 54832, 55170, 56358, 56610, 57408, 58000, 58392, 58968, 59358, 59400, 59616, 59706, 59800, 60448, 60696, 61602, 61632, 61650, 61776, 61986, 62712, 62850, 63000, 63072, 63184, 64320, 65586, 65664, 65730, 66024, 66240, 68040, 68686, 73726, 74526, 75570, 76824, 76896, 77184, 80526, 80802, 81144, 81216, 81618, 81672, 84000, 85560, 88032, 88080, 88776, 89352, 90016, 90120, 90438, 94536, 95400, 95526, 97170, 97632, 100290, 101088, 105490, 106632, 108136, 109386, 113904, 117000, 117702, 117810, 130536, 133672, 138078]
private def s1_85 : List ℕ := [9930, 19200, 29818, 30096, 30952, 31104, 34020, 37536, 39720, 41466, 42336, 43008, 46446, 47400, 47562, 48600, 49002, 49312, 49338, 49530, 50040, 51690, 52456, 53664, 54432, 54600, 54864, 54880, 55776, 55930, 57096, 57432, 57960, 58968, 58992, 59328, 61338, 61600, 62850, 62920, 63360, 63702, 66528, 66816, 67392, 67566, 68224, 68682, 68824, 69288, 70560, 71104, 71200, 71952, 72420, 73128, 74070, 75592, 76432, 77280, 77322, 78030, 78904, 79530, 79912, 81576, 81792, 81966, 82080, 82230, 84040, 84222, 85530, 85960, 88704, 89758, 90720, 91080, 91800, 92106, 92232, 92790, 94746, 96040, 96930, 98280, 99144, 101770, 102312, 102384, 102960, 103248, 108126, 114400, 119226, 123418, 124696, 150664]
private def s1_86 : List ℕ := [10098, 20200, 23472, 24576, 28018, 29264, 32400, 32640, 33312, 33696, 33960, 34266, 35040, 35640, 39760, 39816, 39840, 40498, 40608, 40680, 41760, 41910, 42160, 43120, 44928, 45400, 47058, 54072, 54666, 54720, 55080, 55476, 55680, 56466, 56610, 58032, 58200, 59800, 59904, 60520, 63252, 63504, 65448, 65706, 65736, 65800, 66600, 67200, 67218, 67392, 67698, 67896, 69258, 69984, 70488, 71280, 72018, 72138, 72306, 73720, 75208, 75618, 76480, 77200, 79960, 80626, 80818, 81000, 83664, 84978, 85800, 87600, 89430, 90400, 91872, 92976, 93280, 93978, 94770, 95832, 97578, 97920, 101680, 103440, 110920, 112018, 112164, 114258, 125796, 134226, 134838]
private def s1_87 : List ℕ := [10222, 16368, 24024, 27778, 29568, 32362, 33960, 35928, 36120, 36288, 36800, 37584, 37760, 38336, 38400, 38512, 39080, 39240, 39320, 39360, 39432, 39480, 39720, 41400, 43486, 43560, 43992, 44552, 44760, 44880, 46360, 47938, 48120, 48216, 48360, 50184, 50328, 50400, 51048, 51240, 51568, 52836, 53544, 53808, 54720, 56000, 56038, 56280, 56376, 57400, 58080, 58240, 58248, 58990, 59242, 59568, 60600, 60622, 61272, 61320, 61760, 65304, 65518, 65842, 68566, 68736, 70104, 70704, 71832, 72430, 72622, 72672, 73920, 74304, 76728, 76920, 77880, 79480, 82800, 84142, 87600, 87910, 89112, 91582, 96432, 96696, 99360, 102648, 107242, 107760, 108000, 108826, 109000, 109920]
private def s1_88 : List ℕ := [10336, 13440, 24192, 24824, 27588, 27648, 37296, 37872, 38544, 38880, 39600, 39648, 41600, 41904, 42336, 42768, 43152, 43200, 44352, 44568, 45120, 46200, 46600, 47360, 47712, 49680, 49860, 50064, 50196, 52672, 52812, 53144, 53760, 54496, 55776, 56040, 56580, 56880, 57600, 58336, 58368, 58968, 60048, 60736, 61440, 61600, 61672, 62256, 62400, 63360, 63616, 64936, 67216, 67480, 67716, 67976, 68960, 70528, 71316, 74064, 74580, 75600, 76596, 79348, 79888, 81300, 81400, 81600, 82800, 82824, 82912, 83232, 83398, 85680, 88336, 89416, 90000, 94116, 95008, 99396, 100368, 105156, 111744, 114540, 115536, 116536, 117360, 119952, 135396, 147216, 147400]
private def s1_89 : List ℕ := [10498, 18040, 31400, 31510, 32648, 32856, 33264, 33320, 38040, 39816, 40040, 42240, 42840, 43296, 43920, 44220, 44818, 45490, 45600, 45760, 46784, 46800, 47160, 48400, 48672, 48960, 49016, 49392, 50424, 51464, 52000, 52008, 52304, 52570, 54560, 55176, 55992, 56160, 56952, 57024, 58008, 58464, 59400, 61616, 61920, 63310, 63336, 64680, 66824, 68952, 69800, 69864, 72360, 72576, 74278, 74770, 74880, 76544, 78600, 78706, 78744, 80050, 82176, 82800, 83520, 87360, 87552, 87718, 88116, 89600, 89856, 90720, 91320, 92398, 95040, 96432, 98280, 104328, 104400, 106080, 107098, 108000, 108358, 108360, 115320, 115632, 116098, 119266, 128520, 145272, 163240]
private def s1_90 : List ℕ := [10638, 20880, 24336, 30424, 33520, 33678, 35640, 41040, 44544, 46888, 47844, 48672, 50256, 50656, 53406, 54936, 55680, 56256, 56320, 56502, 57600, 59136, 59800, 60858, 63438, 63798, 65400, 65718, 66180, 66744, 67270, 67320, 67968, 68280, 68542, 70288, 71392, 73920, 73998, 74520, 75238, 76680, 77760, 78276, 78652, 78952, 79480, 80406, 80448, 80640, 81516, 81936, 82558, 84096, 84712, 85360, 85830, 86200, 87696, 88956, 90576, 91440, 91800, 95040, 96526, 96664, 96720, 96822, 99456, 100044, 102424, 104860, 106504, 107790, 107838, 108438, 109336, 111048, 113248, 114342, 114798, 116968, 121176, 128118, 129048, 133918, 134838, 135240, 136848]
private def s1_91 : List ℕ := [10780, 21568, 21576, 33852, 36864, 37200, 40292, 42300, 44512, 45120, 45888, 46080, 46860, 47952, 50112, 50760, 51840, 52360, 52800, 53180, 55104, 56100, 56784, 57600, 57792, 58212, 59340, 59452, 59580, 60048, 60480, 60540, 60672, 61152, 62140, 62160, 62556, 62968, 64176, 65032, 65196, 66936, 67452, 69120, 69340, 69696, 70180, 71520, 72708, 72896, 72912, 75940, 77328, 77620, 79120, 81040, 81540, 81600, 81744, 82368, 82512, 86296, 87300, 87696, 88704, 90000, 90576, 90720, 91440, 92880, 93184, 95172, 95772, 96796, 97168, 98560, 99600, 101952, 103768, 104448, 110400, 117612, 120584, 127276, 136600]
private def s1_92 : List ℕ := [10936, 15000, 26768, 31668, 31680, 33120, 34272, 36000, 36612, 37092, 37368, 37716, 38528, 39888, 39956, 40800, 42504, 45360, 46368, 47520, 48404, 48960, 49280, 49380, 49896, 50064, 51058, 51840, 53280, 54400, 54720, 55160, 55456, 56100, 57624, 57808, 58320, 58992, 61120, 63252, 64080, 65400, 65536, 66000, 66240, 66376, 66528, 66720, 68080, 68244, 68336, 69108, 69520, 69760, 69856, 69984, 71760, 72600, 73140, 75168, 75600, 76160, 77952, 78900, 78920, 80640, 86500, 87780, 90616, 90816, 92736, 99456, 101960, 102592, 105952, 120560, 121776, 138142]
private def s1_93 : List ℕ := [11082, 18996, 25866, 25872, 26400, 34668, 35040, 35280, 37044, 38000, 38832, 40888, 45864, 49440, 49890, 50760, 50922, 52800, 53322, 53376, 53418, 55440, 56056, 57504, 59242, 60840, 61824, 62136, 62320, 62400, 62826, 65202, 66408, 66528, 66640, 68040, 68840, 69480, 70002, 71128, 71344, 72160, 73290, 73432, 74272, 74418, 75402, 75882, 76122, 76384, 76602, 78282, 79200, 79500, 80640, 82320, 83160, 89856, 92080, 92880, 93738, 97770, 98104, 98442, 100698, 102762, 102856, 103722, 109720, 135720, 141618, 145588]
private def s1_94 : List ℕ := [11238, 22480, 26520, 29536, 32200, 38118, 41760, 46944, 47520, 50598, 51864, 53460, 53800, 54720, 54850, 54912, 56710, 57600, 57864, 59724, 59840, 60216, 60424, 62128, 62772, 64230, 65784, 66096, 66640, 67936, 69768, 70000, 70576, 71800, 72864, 75096, 76800, 77112, 79552, 80496, 82218, 82720, 84672, 85176, 86200, 88920, 89712, 91000, 91776, 91938, 93832, 94902, 95442, 97038, 100452, 106488, 107800, 107952, 109816, 112240, 113652, 119416, 120738, 122616, 122976, 127480, 128118, 133500, 133690, 135366, 147568, 156240]
private def s1_95 : List ℕ := [11368, 22750, 27136, 29568, 34272, 35136, 36000, 41608, 42180, 42720, 42932, 44400, 44496, 44776, 45360, 46212, 46740, 47204, 47232, 48320, 48384, 48952, 51408, 53316, 54960, 59752, 61140, 63058, 63112, 65032, 65508, 66456, 68112, 68952, 69120, 69156, 69432, 69696, 69744, 70936, 71136, 72046, 72384, 73080, 74064, 74728, 76640, 77368, 81648, 82176, 83776, 83872, 85080, 90288, 93250, 93696, 94960, 99792, 102180, 104784, 108946, 114264, 116968, 123910, 125710]
private def s1_96 : List ℕ := [11496, 22680, 26448, 29580, 33396, 36720, 43200, 43980, 45136, 47124, 47136, 49716, 51132, 52536, 52800, 54972, 57600, 57942, 58656, 58740, 60720, 60844, 62652, 62880, 64320, 64944, 65008, 65088, 65556, 67840, 69696, 71920, 72480, 72576, 73356, 79278, 82288, 82800, 83520, 89088, 89380, 90120, 92016, 93492, 95040, 100240, 100416, 103936, 104320, 107520, 109638, 130656]
private def s1_97 : List ℕ := [11680, 23368, 27596, 30112, 31968, 35376, 35604, 38160, 40656, 43824, 50820, 51040, 51592, 53352, 56376, 56460, 61920, 63648, 67120, 70560, 70884, 72108, 72420, 73008, 76272, 76948, 78016, 82360, 82788, 83272, 85600, 87264, 87360, 88176, 90944, 100716, 104544, 110500, 114160, 124500, 135496]
private def s1_98 : List ℕ := [11820, 20352, 31344, 34300, 40812, 43740, 46332, 57792, 64288, 64960, 73872, 75600, 76560, 77190, 79728, 79740, 83160, 87012, 90432, 101244, 106288, 108420, 109740, 113212, 114840, 115920, 130000, 141036, 142560]
private def s1_99 : List ℕ := [11938, 23878, 30456, 35830, 40640, 40956, 47520, 56832, 57192, 58488, 60984, 64680, 68992, 70680, 90860]
private def s1_100 : List ℕ := []

private theorem check1_99 : checkChunk true qRev99 s1_100 s1_99 = true := by decide +kernel
private theorem check1_98 : checkChunk true qRev98 s1_99 s1_98 = true := by decide +kernel
private theorem check1_97 : checkChunk true qRev97 s1_98 s1_97 = true := by decide +kernel
private theorem check1_96 : checkChunk true qRev96 s1_97 s1_96 = true := by decide +kernel
private theorem check1_95 : checkChunk true qRev95 s1_96 s1_95 = true := by decide +kernel
private theorem check1_94 : checkChunk true qRev94 s1_95 s1_94 = true := by decide +kernel
private theorem check1_93 : checkChunk true qRev93 s1_94 s1_93 = true := by decide +kernel
private theorem check1_92 : checkChunk true qRev92 s1_93 s1_92 = true := by decide +kernel
private theorem check1_91 : checkChunk true qRev91 s1_92 s1_91 = true := by decide +kernel
private theorem check1_90 : checkChunk true qRev90 s1_91 s1_90 = true := by decide +kernel
private theorem check1_89 : checkChunk true qRev89 s1_90 s1_89 = true := by decide +kernel
private theorem check1_88 : checkChunk true qRev88 s1_89 s1_88 = true := by decide +kernel
private theorem check1_87 : checkChunk true qRev87 s1_88 s1_87 = true := by decide +kernel
private theorem check1_86 : checkChunk true qRev86 s1_87 s1_86 = true := by decide +kernel
private theorem check1_85 : checkChunk true qRev85 s1_86 s1_85 = true := by decide +kernel
private theorem check1_84 : checkChunk true qRev84 s1_85 s1_84 = true := by decide +kernel
private theorem check1_83 : checkChunk true qRev83 s1_84 s1_83 = true := by decide +kernel
private theorem check1_82 : checkChunk true qRev82 s1_83 s1_82 = true := by decide +kernel
private theorem check1_81 : checkChunk true qRev81 s1_82 s1_81 = true := by decide +kernel
private theorem check1_80 : checkChunk true qRev80 s1_81 s1_80 = true := by decide +kernel
private theorem check1_79 : checkChunk true qRev79 s1_80 s1_79 = true := by decide +kernel
private theorem check1_78 : checkChunk true qRev78 s1_79 s1_78 = true := by decide +kernel
private theorem check1_77 : checkChunk true qRev77 s1_78 s1_77 = true := by decide +kernel
private theorem check1_76 : checkChunk true qRev76 s1_77 s1_76 = true := by decide +kernel
private theorem check1_75 : checkChunk true qRev75 s1_76 s1_75 = true := by decide +kernel
private theorem check1_74 : checkChunk true qRev74 s1_75 s1_74 = true := by decide +kernel
private theorem check1_73 : checkChunk false qRev73 (0 :: s1_74) s1_73 = true := by decide +kernel
private theorem check1_72 : checkChunk false qRev72 s1_73 s1_72 = true := by decide +kernel
private theorem check1_71 : checkChunk false qRev71 s1_72 s1_71 = true := by decide +kernel
private theorem check1_70 : checkChunk false qRev70 s1_71 s1_70 = true := by decide +kernel
private theorem check1_69 : checkChunk false qRev69 s1_70 s1_69 = true := by decide +kernel
private theorem check1_68 : checkChunk false qRev68 s1_69 s1_68 = true := by decide +kernel
private theorem check1_67 : checkChunk false qRev67 s1_68 s1_67 = true := by decide +kernel
private theorem check1_66 : checkChunk false qRev66 s1_67 s1_66 = true := by decide +kernel
private theorem check1_65 : checkChunk false qRev65 s1_66 s1_65 = true := by decide +kernel
private theorem check1_64 : checkChunk false qRev64 s1_65 s1_64 = true := by decide +kernel
private theorem check1_63 : checkChunk false qRev63 s1_64 s1_63 = true := by decide +kernel
private theorem check1_62 : checkChunk false qRev62 s1_63 s1_62 = true := by decide +kernel
private theorem check1_61 : checkChunk false qRev61 s1_62 s1_61 = true := by decide +kernel
private theorem check1_60 : checkChunk false qRev60 s1_61 s1_60 = true := by decide +kernel
private theorem check1_59 : checkChunk false qRev59 s1_60 s1_59 = true := by decide +kernel
private theorem check1_58 : checkChunk false qRev58 s1_59 s1_58 = true := by decide +kernel
private theorem check1_57 : checkChunk false qRev57 s1_58 s1_57 = true := by decide +kernel
private theorem check1_56 : checkChunk false qRev56 s1_57 s1_56 = true := by decide +kernel
private theorem check1_55 : checkChunk false qRev55 s1_56 s1_55 = true := by decide +kernel
private theorem check1_54 : checkChunk false qRev54 s1_55 s1_54 = true := by decide +kernel
private theorem check1_53 : checkChunk false qRev53 s1_54 s1_53 = true := by decide +kernel
private theorem check1_52 : checkChunk false qRev52 s1_53 s1_52 = true := by decide +kernel
private theorem check1_51 : checkChunk false qRev51 s1_52 s1_51 = true := by decide +kernel
private theorem check1_50 : checkChunk false qRev50 s1_51 s1_50 = true := by decide +kernel
private theorem check1_49 : checkChunk false qRev49 s1_50 s1_49 = true := by decide +kernel
private theorem check1_48 : checkChunk false qRev48 s1_49 s1_48 = true := by decide +kernel
private theorem check1_47 : checkChunk false qRev47 s1_48 s1_47 = true := by decide +kernel
private theorem check1_46 : checkChunk false qRev46 s1_47 s1_46 = true := by decide +kernel
private theorem check1_45 : checkChunk false qRev45 s1_46 s1_45 = true := by decide +kernel
private theorem check1_44 : checkChunk false qRev44 s1_45 s1_44 = true := by decide +kernel
private theorem check1_43 : checkChunk false qRev43 s1_44 s1_43 = true := by decide +kernel
private theorem check1_42 : checkChunk false qRev42 s1_43 s1_42 = true := by decide +kernel
private theorem check1_41 : checkChunk false qRev41 s1_42 s1_41 = true := by decide +kernel
private theorem check1_40 : checkChunk false qRev40 s1_41 s1_40 = true := by decide +kernel
private theorem check1_39 : checkChunk false qRev39 s1_40 s1_39 = true := by decide +kernel
private theorem check1_38 : checkChunk false qRev38 s1_39 s1_38 = true := by decide +kernel
private theorem check1_37 : checkChunk false qRev37 s1_38 s1_37 = true := by decide +kernel
private theorem check1_36 : checkChunk false qRev36 s1_37 s1_36 = true := by decide +kernel
private theorem check1_35 : checkChunk false qRev35 s1_36 s1_35 = true := by decide +kernel
private theorem check1_34 : checkChunk false qRev34 s1_35 s1_34 = true := by decide +kernel
private theorem check1_33 : checkChunk false qRev33 s1_34 s1_33 = true := by decide +kernel
private theorem check1_32 : checkChunk false qRev32 s1_33 s1_32 = true := by decide +kernel
private theorem check1_31 : checkChunk false qRev31 s1_32 s1_31 = true := by decide +kernel
private theorem check1_30 : checkChunk false qRev30 s1_31 s1_30 = true := by decide +kernel
private theorem check1_29 : checkChunk false qRev29 s1_30 s1_29 = true := by decide +kernel
private theorem check1_28 : checkChunk false qRev28 s1_29 s1_28 = true := by decide +kernel
private theorem check1_27 : checkChunk false qRev27 s1_28 s1_27 = true := by decide +kernel
private theorem check1_26 : checkChunk false qRev26 s1_27 s1_26 = true := by decide +kernel
private theorem check1_25 : checkChunk false qRev25 s1_26 s1_25 = true := by decide +kernel
private theorem check1_24 : checkChunk false qRev24 s1_25 s1_24 = true := by decide +kernel
private theorem check1_23 : checkChunk false qRev23 s1_24 s1_23 = true := by decide +kernel
private theorem check1_22 : checkChunk false qRev22 s1_23 s1_22 = true := by decide +kernel
private theorem check1_21 : checkChunk false qRev21 s1_22 s1_21 = true := by decide +kernel
private theorem check1_20 : checkChunk false qRev20 s1_21 s1_20 = true := by decide +kernel
private theorem check1_19 : checkChunk false qRev19 s1_20 s1_19 = true := by decide +kernel
private theorem check1_18 : checkChunk false qRev18 s1_19 s1_18 = true := by decide +kernel
private theorem check1_17 : checkChunk false qRev17 s1_18 s1_17 = true := by decide +kernel
private theorem check1_16 : checkChunk false qRev16 s1_17 s1_16 = true := by decide +kernel
private theorem check1_15 : checkChunk false qRev15 s1_16 s1_15 = true := by decide +kernel
private theorem check1_14 : checkChunk false qRev14 s1_15 s1_14 = true := by decide +kernel
private theorem check1_13 : checkChunk false qRev13 s1_14 s1_13 = true := by decide +kernel
private theorem check1_12 : checkChunk false qRev12 s1_13 s1_12 = true := by decide +kernel
private theorem check1_11 : checkChunk false qRev11 s1_12 s1_11 = true := by decide +kernel
private theorem check1_10 : checkChunk false qRev10 s1_11 s1_10 = true := by decide +kernel
private theorem check1_9 : checkChunk false qRev9 s1_10 s1_9 = true := by decide +kernel
private theorem check1_8 : checkChunk false qRev8 s1_9 s1_8 = true := by decide +kernel
private theorem check1_7 : checkChunk false qRev7 s1_8 s1_7 = true := by decide +kernel
private theorem check1_6 : checkChunk false qRev6 s1_7 s1_6 = true := by decide +kernel
private theorem check1_5 : checkChunk false qRev5 s1_6 s1_5 = true := by decide +kernel
private theorem check1_4 : checkChunk false qRev4 s1_5 s1_4 = true := by decide +kernel
private theorem check1_3 : checkChunk false qRev3 s1_4 s1_3 = true := by decide +kernel
private theorem check1_2 : checkChunk false qRev2 s1_3 s1_2 = true := by decide +kernel
private theorem check1_1 : checkChunk false qRev1 s1_2 s1_1 = true := by decide +kernel
private theorem check1_0 : checkChunk false qRev0 s1_1 s1_0 = true := by decide +kernel

private theorem chain1 (n : ℕ) (hlo : 1110 ≤ n) (hhi : n < 1500) :
    OMA.S_oeis_a380414.a n = 4 := by
  have h100 : 1500 < n → OMA.S_oeis_a380414.inner n (n - 1500) ∈ s1_100 := fun h => by omega
  have h99 : 1485 < n → OMA.S_oeis_a380414.inner n (n - 1485) ∈ s1_99 := fun hlt =>
    checkChunk_true_spec 1485 15 qChunk99 qRev99 s1_100 s1_99 rfl rfl qStep99.1 check1_99 n hlt h100
  have h98 : 1470 < n → OMA.S_oeis_a380414.inner n (n - 1470) ∈ s1_98 := fun hlt =>
    checkChunk_true_spec 1470 15 qChunk98 qRev98 s1_99 s1_98 rfl rfl qStep98.1 check1_98 n hlt h99
  have h97 : 1455 < n → OMA.S_oeis_a380414.inner n (n - 1455) ∈ s1_97 := fun hlt =>
    checkChunk_true_spec 1455 15 qChunk97 qRev97 s1_98 s1_97 rfl rfl qStep97.1 check1_97 n hlt h98
  have h96 : 1440 < n → OMA.S_oeis_a380414.inner n (n - 1440) ∈ s1_96 := fun hlt =>
    checkChunk_true_spec 1440 15 qChunk96 qRev96 s1_97 s1_96 rfl rfl qStep96.1 check1_96 n hlt h97
  have h95 : 1425 < n → OMA.S_oeis_a380414.inner n (n - 1425) ∈ s1_95 := fun hlt =>
    checkChunk_true_spec 1425 15 qChunk95 qRev95 s1_96 s1_95 rfl rfl qStep95.1 check1_95 n hlt h96
  have h94 : 1410 < n → OMA.S_oeis_a380414.inner n (n - 1410) ∈ s1_94 := fun hlt =>
    checkChunk_true_spec 1410 15 qChunk94 qRev94 s1_95 s1_94 rfl rfl qStep94.1 check1_94 n hlt h95
  have h93 : 1395 < n → OMA.S_oeis_a380414.inner n (n - 1395) ∈ s1_93 := fun hlt =>
    checkChunk_true_spec 1395 15 qChunk93 qRev93 s1_94 s1_93 rfl rfl qStep93.1 check1_93 n hlt h94
  have h92 : 1380 < n → OMA.S_oeis_a380414.inner n (n - 1380) ∈ s1_92 := fun hlt =>
    checkChunk_true_spec 1380 15 qChunk92 qRev92 s1_93 s1_92 rfl rfl qStep92.1 check1_92 n hlt h93
  have h91 : 1365 < n → OMA.S_oeis_a380414.inner n (n - 1365) ∈ s1_91 := fun hlt =>
    checkChunk_true_spec 1365 15 qChunk91 qRev91 s1_92 s1_91 rfl rfl qStep91.1 check1_91 n hlt h92
  have h90 : 1350 < n → OMA.S_oeis_a380414.inner n (n - 1350) ∈ s1_90 := fun hlt =>
    checkChunk_true_spec 1350 15 qChunk90 qRev90 s1_91 s1_90 rfl rfl qStep90.1 check1_90 n hlt h91
  have h89 : 1335 < n → OMA.S_oeis_a380414.inner n (n - 1335) ∈ s1_89 := fun hlt =>
    checkChunk_true_spec 1335 15 qChunk89 qRev89 s1_90 s1_89 rfl rfl qStep89.1 check1_89 n hlt h90
  have h88 : 1320 < n → OMA.S_oeis_a380414.inner n (n - 1320) ∈ s1_88 := fun hlt =>
    checkChunk_true_spec 1320 15 qChunk88 qRev88 s1_89 s1_88 rfl rfl qStep88.1 check1_88 n hlt h89
  have h87 : 1305 < n → OMA.S_oeis_a380414.inner n (n - 1305) ∈ s1_87 := fun hlt =>
    checkChunk_true_spec 1305 15 qChunk87 qRev87 s1_88 s1_87 rfl rfl qStep87.1 check1_87 n hlt h88
  have h86 : 1290 < n → OMA.S_oeis_a380414.inner n (n - 1290) ∈ s1_86 := fun hlt =>
    checkChunk_true_spec 1290 15 qChunk86 qRev86 s1_87 s1_86 rfl rfl qStep86.1 check1_86 n hlt h87
  have h85 : 1275 < n → OMA.S_oeis_a380414.inner n (n - 1275) ∈ s1_85 := fun hlt =>
    checkChunk_true_spec 1275 15 qChunk85 qRev85 s1_86 s1_85 rfl rfl qStep85.1 check1_85 n hlt h86
  have h84 : 1260 < n → OMA.S_oeis_a380414.inner n (n - 1260) ∈ s1_84 := fun hlt =>
    checkChunk_true_spec 1260 15 qChunk84 qRev84 s1_85 s1_84 rfl rfl qStep84.1 check1_84 n hlt h85
  have h83 : 1245 < n → OMA.S_oeis_a380414.inner n (n - 1245) ∈ s1_83 := fun hlt =>
    checkChunk_true_spec 1245 15 qChunk83 qRev83 s1_84 s1_83 rfl rfl qStep83.1 check1_83 n hlt h84
  have h82 : 1230 < n → OMA.S_oeis_a380414.inner n (n - 1230) ∈ s1_82 := fun hlt =>
    checkChunk_true_spec 1230 15 qChunk82 qRev82 s1_83 s1_82 rfl rfl qStep82.1 check1_82 n hlt h83
  have h81 : 1215 < n → OMA.S_oeis_a380414.inner n (n - 1215) ∈ s1_81 := fun hlt =>
    checkChunk_true_spec 1215 15 qChunk81 qRev81 s1_82 s1_81 rfl rfl qStep81.1 check1_81 n hlt h82
  have h80 : 1200 < n → OMA.S_oeis_a380414.inner n (n - 1200) ∈ s1_80 := fun hlt =>
    checkChunk_true_spec 1200 15 qChunk80 qRev80 s1_81 s1_80 rfl rfl qStep80.1 check1_80 n hlt h81
  have h79 : 1185 < n → OMA.S_oeis_a380414.inner n (n - 1185) ∈ s1_79 := fun hlt =>
    checkChunk_true_spec 1185 15 qChunk79 qRev79 s1_80 s1_79 rfl rfl qStep79.1 check1_79 n hlt h80
  have h78 : 1170 < n → OMA.S_oeis_a380414.inner n (n - 1170) ∈ s1_78 := fun hlt =>
    checkChunk_true_spec 1170 15 qChunk78 qRev78 s1_79 s1_78 rfl rfl qStep78.1 check1_78 n hlt h79
  have h77 : 1155 < n → OMA.S_oeis_a380414.inner n (n - 1155) ∈ s1_77 := fun hlt =>
    checkChunk_true_spec 1155 15 qChunk77 qRev77 s1_78 s1_77 rfl rfl qStep77.1 check1_77 n hlt h78
  have h76 : 1140 < n → OMA.S_oeis_a380414.inner n (n - 1140) ∈ s1_76 := fun hlt =>
    checkChunk_true_spec 1140 15 qChunk76 qRev76 s1_77 s1_76 rfl rfl qStep76.1 check1_76 n hlt h77
  have h75 : 1125 < n → OMA.S_oeis_a380414.inner n (n - 1125) ∈ s1_75 := fun hlt =>
    checkChunk_true_spec 1125 15 qChunk75 qRev75 s1_76 s1_75 rfl rfl qStep75.1 check1_75 n hlt h76
  have h74 : 1110 < n → OMA.S_oeis_a380414.inner n (n - 1110) ∈ s1_74 := fun hlt =>
    checkChunk_true_spec 1110 15 qChunk74 qRev74 s1_75 s1_74 rfl rfl qStep74.1 check1_74 n hlt h75
  have h74' : OMA.S_oeis_a380414.inner n (n - 1110) ∈ 0 :: s1_74 := by
    by_cases hgt : 1110 < n
    · exact List.mem_cons_of_mem 0 (h74 hgt)
    · have heq : n - 1110 = 0 := by omega
      rw [heq]; exact List.mem_cons_self ..
  have h73' : OMA.S_oeis_a380414.inner n (n - 1095) ∈ s1_73 :=
    checkChunk_false_spec 1095 15 qChunk73 qRev73 (0 :: s1_74) s1_73 rfl rfl qStep73.1 check1_73 n (by omega) h74'
  have h72' : OMA.S_oeis_a380414.inner n (n - 1080) ∈ s1_72 :=
    checkChunk_false_spec 1080 15 qChunk72 qRev72 s1_73 s1_72 rfl rfl qStep72.1 check1_72 n (by omega) h73'
  have h71' : OMA.S_oeis_a380414.inner n (n - 1065) ∈ s1_71 :=
    checkChunk_false_spec 1065 15 qChunk71 qRev71 s1_72 s1_71 rfl rfl qStep71.1 check1_71 n (by omega) h72'
  have h70' : OMA.S_oeis_a380414.inner n (n - 1050) ∈ s1_70 :=
    checkChunk_false_spec 1050 15 qChunk70 qRev70 s1_71 s1_70 rfl rfl qStep70.1 check1_70 n (by omega) h71'
  have h69' : OMA.S_oeis_a380414.inner n (n - 1035) ∈ s1_69 :=
    checkChunk_false_spec 1035 15 qChunk69 qRev69 s1_70 s1_69 rfl rfl qStep69.1 check1_69 n (by omega) h70'
  have h68' : OMA.S_oeis_a380414.inner n (n - 1020) ∈ s1_68 :=
    checkChunk_false_spec 1020 15 qChunk68 qRev68 s1_69 s1_68 rfl rfl qStep68.1 check1_68 n (by omega) h69'
  have h67' : OMA.S_oeis_a380414.inner n (n - 1005) ∈ s1_67 :=
    checkChunk_false_spec 1005 15 qChunk67 qRev67 s1_68 s1_67 rfl rfl qStep67.1 check1_67 n (by omega) h68'
  have h66' : OMA.S_oeis_a380414.inner n (n - 990) ∈ s1_66 :=
    checkChunk_false_spec 990 15 qChunk66 qRev66 s1_67 s1_66 rfl rfl qStep66.1 check1_66 n (by omega) h67'
  have h65' : OMA.S_oeis_a380414.inner n (n - 975) ∈ s1_65 :=
    checkChunk_false_spec 975 15 qChunk65 qRev65 s1_66 s1_65 rfl rfl qStep65.1 check1_65 n (by omega) h66'
  have h64' : OMA.S_oeis_a380414.inner n (n - 960) ∈ s1_64 :=
    checkChunk_false_spec 960 15 qChunk64 qRev64 s1_65 s1_64 rfl rfl qStep64.1 check1_64 n (by omega) h65'
  have h63' : OMA.S_oeis_a380414.inner n (n - 945) ∈ s1_63 :=
    checkChunk_false_spec 945 15 qChunk63 qRev63 s1_64 s1_63 rfl rfl qStep63.1 check1_63 n (by omega) h64'
  have h62' : OMA.S_oeis_a380414.inner n (n - 930) ∈ s1_62 :=
    checkChunk_false_spec 930 15 qChunk62 qRev62 s1_63 s1_62 rfl rfl qStep62.1 check1_62 n (by omega) h63'
  have h61' : OMA.S_oeis_a380414.inner n (n - 915) ∈ s1_61 :=
    checkChunk_false_spec 915 15 qChunk61 qRev61 s1_62 s1_61 rfl rfl qStep61.1 check1_61 n (by omega) h62'
  have h60' : OMA.S_oeis_a380414.inner n (n - 900) ∈ s1_60 :=
    checkChunk_false_spec 900 15 qChunk60 qRev60 s1_61 s1_60 rfl rfl qStep60.1 check1_60 n (by omega) h61'
  have h59' : OMA.S_oeis_a380414.inner n (n - 885) ∈ s1_59 :=
    checkChunk_false_spec 885 15 qChunk59 qRev59 s1_60 s1_59 rfl rfl qStep59.1 check1_59 n (by omega) h60'
  have h58' : OMA.S_oeis_a380414.inner n (n - 870) ∈ s1_58 :=
    checkChunk_false_spec 870 15 qChunk58 qRev58 s1_59 s1_58 rfl rfl qStep58.1 check1_58 n (by omega) h59'
  have h57' : OMA.S_oeis_a380414.inner n (n - 855) ∈ s1_57 :=
    checkChunk_false_spec 855 15 qChunk57 qRev57 s1_58 s1_57 rfl rfl qStep57.1 check1_57 n (by omega) h58'
  have h56' : OMA.S_oeis_a380414.inner n (n - 840) ∈ s1_56 :=
    checkChunk_false_spec 840 15 qChunk56 qRev56 s1_57 s1_56 rfl rfl qStep56.1 check1_56 n (by omega) h57'
  have h55' : OMA.S_oeis_a380414.inner n (n - 825) ∈ s1_55 :=
    checkChunk_false_spec 825 15 qChunk55 qRev55 s1_56 s1_55 rfl rfl qStep55.1 check1_55 n (by omega) h56'
  have h54' : OMA.S_oeis_a380414.inner n (n - 810) ∈ s1_54 :=
    checkChunk_false_spec 810 15 qChunk54 qRev54 s1_55 s1_54 rfl rfl qStep54.1 check1_54 n (by omega) h55'
  have h53' : OMA.S_oeis_a380414.inner n (n - 795) ∈ s1_53 :=
    checkChunk_false_spec 795 15 qChunk53 qRev53 s1_54 s1_53 rfl rfl qStep53.1 check1_53 n (by omega) h54'
  have h52' : OMA.S_oeis_a380414.inner n (n - 780) ∈ s1_52 :=
    checkChunk_false_spec 780 15 qChunk52 qRev52 s1_53 s1_52 rfl rfl qStep52.1 check1_52 n (by omega) h53'
  have h51' : OMA.S_oeis_a380414.inner n (n - 765) ∈ s1_51 :=
    checkChunk_false_spec 765 15 qChunk51 qRev51 s1_52 s1_51 rfl rfl qStep51.1 check1_51 n (by omega) h52'
  have h50' : OMA.S_oeis_a380414.inner n (n - 750) ∈ s1_50 :=
    checkChunk_false_spec 750 15 qChunk50 qRev50 s1_51 s1_50 rfl rfl qStep50.1 check1_50 n (by omega) h51'
  have h49' : OMA.S_oeis_a380414.inner n (n - 735) ∈ s1_49 :=
    checkChunk_false_spec 735 15 qChunk49 qRev49 s1_50 s1_49 rfl rfl qStep49.1 check1_49 n (by omega) h50'
  have h48' : OMA.S_oeis_a380414.inner n (n - 720) ∈ s1_48 :=
    checkChunk_false_spec 720 15 qChunk48 qRev48 s1_49 s1_48 rfl rfl qStep48.1 check1_48 n (by omega) h49'
  have h47' : OMA.S_oeis_a380414.inner n (n - 705) ∈ s1_47 :=
    checkChunk_false_spec 705 15 qChunk47 qRev47 s1_48 s1_47 rfl rfl qStep47.1 check1_47 n (by omega) h48'
  have h46' : OMA.S_oeis_a380414.inner n (n - 690) ∈ s1_46 :=
    checkChunk_false_spec 690 15 qChunk46 qRev46 s1_47 s1_46 rfl rfl qStep46.1 check1_46 n (by omega) h47'
  have h45' : OMA.S_oeis_a380414.inner n (n - 675) ∈ s1_45 :=
    checkChunk_false_spec 675 15 qChunk45 qRev45 s1_46 s1_45 rfl rfl qStep45.1 check1_45 n (by omega) h46'
  have h44' : OMA.S_oeis_a380414.inner n (n - 660) ∈ s1_44 :=
    checkChunk_false_spec 660 15 qChunk44 qRev44 s1_45 s1_44 rfl rfl qStep44.1 check1_44 n (by omega) h45'
  have h43' : OMA.S_oeis_a380414.inner n (n - 645) ∈ s1_43 :=
    checkChunk_false_spec 645 15 qChunk43 qRev43 s1_44 s1_43 rfl rfl qStep43.1 check1_43 n (by omega) h44'
  have h42' : OMA.S_oeis_a380414.inner n (n - 630) ∈ s1_42 :=
    checkChunk_false_spec 630 15 qChunk42 qRev42 s1_43 s1_42 rfl rfl qStep42.1 check1_42 n (by omega) h43'
  have h41' : OMA.S_oeis_a380414.inner n (n - 615) ∈ s1_41 :=
    checkChunk_false_spec 615 15 qChunk41 qRev41 s1_42 s1_41 rfl rfl qStep41.1 check1_41 n (by omega) h42'
  have h40' : OMA.S_oeis_a380414.inner n (n - 600) ∈ s1_40 :=
    checkChunk_false_spec 600 15 qChunk40 qRev40 s1_41 s1_40 rfl rfl qStep40.1 check1_40 n (by omega) h41'
  have h39' : OMA.S_oeis_a380414.inner n (n - 585) ∈ s1_39 :=
    checkChunk_false_spec 585 15 qChunk39 qRev39 s1_40 s1_39 rfl rfl qStep39.1 check1_39 n (by omega) h40'
  have h38' : OMA.S_oeis_a380414.inner n (n - 570) ∈ s1_38 :=
    checkChunk_false_spec 570 15 qChunk38 qRev38 s1_39 s1_38 rfl rfl qStep38.1 check1_38 n (by omega) h39'
  have h37' : OMA.S_oeis_a380414.inner n (n - 555) ∈ s1_37 :=
    checkChunk_false_spec 555 15 qChunk37 qRev37 s1_38 s1_37 rfl rfl qStep37.1 check1_37 n (by omega) h38'
  have h36' : OMA.S_oeis_a380414.inner n (n - 540) ∈ s1_36 :=
    checkChunk_false_spec 540 15 qChunk36 qRev36 s1_37 s1_36 rfl rfl qStep36.1 check1_36 n (by omega) h37'
  have h35' : OMA.S_oeis_a380414.inner n (n - 525) ∈ s1_35 :=
    checkChunk_false_spec 525 15 qChunk35 qRev35 s1_36 s1_35 rfl rfl qStep35.1 check1_35 n (by omega) h36'
  have h34' : OMA.S_oeis_a380414.inner n (n - 510) ∈ s1_34 :=
    checkChunk_false_spec 510 15 qChunk34 qRev34 s1_35 s1_34 rfl rfl qStep34.1 check1_34 n (by omega) h35'
  have h33' : OMA.S_oeis_a380414.inner n (n - 495) ∈ s1_33 :=
    checkChunk_false_spec 495 15 qChunk33 qRev33 s1_34 s1_33 rfl rfl qStep33.1 check1_33 n (by omega) h34'
  have h32' : OMA.S_oeis_a380414.inner n (n - 480) ∈ s1_32 :=
    checkChunk_false_spec 480 15 qChunk32 qRev32 s1_33 s1_32 rfl rfl qStep32.1 check1_32 n (by omega) h33'
  have h31' : OMA.S_oeis_a380414.inner n (n - 465) ∈ s1_31 :=
    checkChunk_false_spec 465 15 qChunk31 qRev31 s1_32 s1_31 rfl rfl qStep31.1 check1_31 n (by omega) h32'
  have h30' : OMA.S_oeis_a380414.inner n (n - 450) ∈ s1_30 :=
    checkChunk_false_spec 450 15 qChunk30 qRev30 s1_31 s1_30 rfl rfl qStep30.1 check1_30 n (by omega) h31'
  have h29' : OMA.S_oeis_a380414.inner n (n - 435) ∈ s1_29 :=
    checkChunk_false_spec 435 15 qChunk29 qRev29 s1_30 s1_29 rfl rfl qStep29.1 check1_29 n (by omega) h30'
  have h28' : OMA.S_oeis_a380414.inner n (n - 420) ∈ s1_28 :=
    checkChunk_false_spec 420 15 qChunk28 qRev28 s1_29 s1_28 rfl rfl qStep28.1 check1_28 n (by omega) h29'
  have h27' : OMA.S_oeis_a380414.inner n (n - 405) ∈ s1_27 :=
    checkChunk_false_spec 405 15 qChunk27 qRev27 s1_28 s1_27 rfl rfl qStep27.1 check1_27 n (by omega) h28'
  have h26' : OMA.S_oeis_a380414.inner n (n - 390) ∈ s1_26 :=
    checkChunk_false_spec 390 15 qChunk26 qRev26 s1_27 s1_26 rfl rfl qStep26.1 check1_26 n (by omega) h27'
  have h25' : OMA.S_oeis_a380414.inner n (n - 375) ∈ s1_25 :=
    checkChunk_false_spec 375 15 qChunk25 qRev25 s1_26 s1_25 rfl rfl qStep25.1 check1_25 n (by omega) h26'
  have h24' : OMA.S_oeis_a380414.inner n (n - 360) ∈ s1_24 :=
    checkChunk_false_spec 360 15 qChunk24 qRev24 s1_25 s1_24 rfl rfl qStep24.1 check1_24 n (by omega) h25'
  have h23' : OMA.S_oeis_a380414.inner n (n - 345) ∈ s1_23 :=
    checkChunk_false_spec 345 15 qChunk23 qRev23 s1_24 s1_23 rfl rfl qStep23.1 check1_23 n (by omega) h24'
  have h22' : OMA.S_oeis_a380414.inner n (n - 330) ∈ s1_22 :=
    checkChunk_false_spec 330 15 qChunk22 qRev22 s1_23 s1_22 rfl rfl qStep22.1 check1_22 n (by omega) h23'
  have h21' : OMA.S_oeis_a380414.inner n (n - 315) ∈ s1_21 :=
    checkChunk_false_spec 315 15 qChunk21 qRev21 s1_22 s1_21 rfl rfl qStep21.1 check1_21 n (by omega) h22'
  have h20' : OMA.S_oeis_a380414.inner n (n - 300) ∈ s1_20 :=
    checkChunk_false_spec 300 15 qChunk20 qRev20 s1_21 s1_20 rfl rfl qStep20.1 check1_20 n (by omega) h21'
  have h19' : OMA.S_oeis_a380414.inner n (n - 285) ∈ s1_19 :=
    checkChunk_false_spec 285 15 qChunk19 qRev19 s1_20 s1_19 rfl rfl qStep19.1 check1_19 n (by omega) h20'
  have h18' : OMA.S_oeis_a380414.inner n (n - 270) ∈ s1_18 :=
    checkChunk_false_spec 270 15 qChunk18 qRev18 s1_19 s1_18 rfl rfl qStep18.1 check1_18 n (by omega) h19'
  have h17' : OMA.S_oeis_a380414.inner n (n - 255) ∈ s1_17 :=
    checkChunk_false_spec 255 15 qChunk17 qRev17 s1_18 s1_17 rfl rfl qStep17.1 check1_17 n (by omega) h18'
  have h16' : OMA.S_oeis_a380414.inner n (n - 240) ∈ s1_16 :=
    checkChunk_false_spec 240 15 qChunk16 qRev16 s1_17 s1_16 rfl rfl qStep16.1 check1_16 n (by omega) h17'
  have h15' : OMA.S_oeis_a380414.inner n (n - 225) ∈ s1_15 :=
    checkChunk_false_spec 225 15 qChunk15 qRev15 s1_16 s1_15 rfl rfl qStep15.1 check1_15 n (by omega) h16'
  have h14' : OMA.S_oeis_a380414.inner n (n - 210) ∈ s1_14 :=
    checkChunk_false_spec 210 15 qChunk14 qRev14 s1_15 s1_14 rfl rfl qStep14.1 check1_14 n (by omega) h15'
  have h13' : OMA.S_oeis_a380414.inner n (n - 195) ∈ s1_13 :=
    checkChunk_false_spec 195 15 qChunk13 qRev13 s1_14 s1_13 rfl rfl qStep13.1 check1_13 n (by omega) h14'
  have h12' : OMA.S_oeis_a380414.inner n (n - 180) ∈ s1_12 :=
    checkChunk_false_spec 180 15 qChunk12 qRev12 s1_13 s1_12 rfl rfl qStep12.1 check1_12 n (by omega) h13'
  have h11' : OMA.S_oeis_a380414.inner n (n - 165) ∈ s1_11 :=
    checkChunk_false_spec 165 15 qChunk11 qRev11 s1_12 s1_11 rfl rfl qStep11.1 check1_11 n (by omega) h12'
  have h10' : OMA.S_oeis_a380414.inner n (n - 150) ∈ s1_10 :=
    checkChunk_false_spec 150 15 qChunk10 qRev10 s1_11 s1_10 rfl rfl qStep10.1 check1_10 n (by omega) h11'
  have h9' : OMA.S_oeis_a380414.inner n (n - 135) ∈ s1_9 :=
    checkChunk_false_spec 135 15 qChunk9 qRev9 s1_10 s1_9 rfl rfl qStep9.1 check1_9 n (by omega) h10'
  have h8' : OMA.S_oeis_a380414.inner n (n - 120) ∈ s1_8 :=
    checkChunk_false_spec 120 15 qChunk8 qRev8 s1_9 s1_8 rfl rfl qStep8.1 check1_8 n (by omega) h9'
  have h7' : OMA.S_oeis_a380414.inner n (n - 105) ∈ s1_7 :=
    checkChunk_false_spec 105 15 qChunk7 qRev7 s1_8 s1_7 rfl rfl qStep7.1 check1_7 n (by omega) h8'
  have h6' : OMA.S_oeis_a380414.inner n (n - 90) ∈ s1_6 :=
    checkChunk_false_spec 90 15 qChunk6 qRev6 s1_7 s1_6 rfl rfl qStep6.1 check1_6 n (by omega) h7'
  have h5' : OMA.S_oeis_a380414.inner n (n - 75) ∈ s1_5 :=
    checkChunk_false_spec 75 15 qChunk5 qRev5 s1_6 s1_5 rfl rfl qStep5.1 check1_5 n (by omega) h6'
  have h4' : OMA.S_oeis_a380414.inner n (n - 60) ∈ s1_4 :=
    checkChunk_false_spec 60 15 qChunk4 qRev4 s1_5 s1_4 rfl rfl qStep4.1 check1_4 n (by omega) h5'
  have h3' : OMA.S_oeis_a380414.inner n (n - 45) ∈ s1_3 :=
    checkChunk_false_spec 45 15 qChunk3 qRev3 s1_4 s1_3 rfl rfl qStep3.1 check1_3 n (by omega) h4'
  have h2' : OMA.S_oeis_a380414.inner n (n - 30) ∈ s1_2 :=
    checkChunk_false_spec 30 15 qChunk2 qRev2 s1_3 s1_2 rfl rfl qStep2.1 check1_2 n (by omega) h3'
  have h1' : OMA.S_oeis_a380414.inner n (n - 15) ∈ s1_1 :=
    checkChunk_false_spec 15 15 qChunk1 qRev1 s1_2 s1_1 rfl rfl qStep1.1 check1_1 n (by omega) h2'
  have h0' : OMA.S_oeis_a380414.inner n (n - 0) ∈ s1_0 :=
    checkChunk_false_spec 0 15 qChunk0 qRev0 s1_1 s1_0 rfl rfl qStep0.1 check1_0 n (by omega) h1'
  simpa [OMA.S_oeis_a380414.a, s1_0] using h0'

-- Chain 2 checkpoints and verification (1 <= n < 1110 -> a n in [1,2,4,6,8])

private def s2_0 : List ℕ := [1, 2, 4, 6, 8]
private def s2_1 : List ℕ := [28, 40, 44, 48, 58, 72, 84, 100, 106, 108, 120, 144, 148, 166, 178, 226]
private def s2_2 : List ℕ := [78, 108, 160, 216, 232, 240, 276, 280, 330, 348, 360, 366, 372, 432, 498, 500, 504, 576, 598, 600, 658, 756]
private def s2_3 : List ℕ := [136, 200, 336, 420, 432, 480, 600, 624, 640, 658, 660, 792, 828, 836, 1008, 1018, 1020, 1044, 1080, 1102, 1104, 1176, 1216, 1612]
private def s2_4 : List ℕ := [210, 432, 600, 642, 658, 786, 858, 906, 928, 1008, 1032, 1080, 1090, 1120, 1128, 1144, 1288, 1300, 1318, 1408, 1512, 1608, 1746, 1752, 1866, 1950, 2340]
private def s2_5 : List ℕ := [280, 562, 568, 720, 880, 940, 1188, 1232, 1276, 1318, 1360, 1392, 1432, 1488, 1558, 1560, 1570, 1632, 1792, 1888, 2244, 2296, 2372, 2420, 2508, 2580, 3358]
private def s2_6 : List ℕ := [342, 726, 936, 1152, 1260, 1656, 1680, 1720, 1758, 1800, 1840, 2100, 2112, 2240, 2272, 2296, 2376, 2464, 2472, 2520, 2670, 3016, 3204, 3240, 3300, 3312, 3384]
private def s2_7 : List ℕ := [448, 720, 960, 1228, 1392, 1584, 1620, 1680, 1740, 1760, 1824, 1908, 1940, 2016, 2096, 2160, 2240, 2292, 2448, 2496, 2608, 2752, 2768, 2836, 3040, 3328, 3440, 3444, 3616, 3700]
private def s2_8 : List ℕ := [540, 1086, 1260, 1292, 1552, 1560, 1830, 2028, 2206, 2352, 2368, 2380, 2752, 2836, 3040, 3080, 3136, 3184, 3390, 3580, 3606, 3772, 3796, 3820, 4032, 4284, 4296, 4536, 4620, 5002, 5060, 5086, 5256, 5952, 6268]
private def s2_9 : List ℕ := [500, 1000, 1440, 1512, 1764, 2152, 2240, 2436, 2712, 2720, 2832, 3100, 3120, 3200, 3270, 3312, 3408, 3432, 3460, 3840, 4152, 4390, 4440, 4464, 4566, 4608, 4624, 4672, 4816, 4908, 5128, 5896, 6142, 6528, 6672, 7726]
private def s2_10 : List ℕ := [726, 1212, 1698, 1872, 2320, 2384, 2592, 2808, 2940, 3016, 3300, 3318, 3360, 3606, 3672, 3690, 3726, 3930, 3942, 4048, 4050, 4072, 4800, 4902, 4960, 4968, 5010, 5346, 5616, 5760, 5838, 7072, 8422, 11616]
private def s2_11 : List ℕ := [822, 1536, 1584, 2142, 2376, 2424, 2728, 2808, 2904, 3036, 3240, 3312, 3480, 3672, 3988, 4032, 4272, 4288, 4536, 4662, 4950, 4956, 5022, 5106, 5184, 5460, 5526, 5580, 5646, 6088, 6328, 6762, 7120, 7948, 7960, 10764, 11004, 11280, 11872]
private def s2_12 : List ℕ := [918, 1464, 1846, 2296, 2304, 3078, 3168, 3264, 3360, 3456, 3498, 3606, 3640, 3726, 3846, 3880, 4072, 4362, 4422, 4608, 4680, 4704, 4930, 4968, 4986, 4998, 5032, 5512, 5526, 5800, 5806, 6120, 6198, 6328, 6600, 6696, 7026, 7158, 8446, 8448, 11736]
private def s2_13 : List ℕ := [1018, 1608, 1872, 2038, 2232, 2280, 2304, 2400, 2436, 2472, 2580, 2720, 2856, 3336, 3360, 3384, 3432, 3520, 3552, 3588, 3600, 3766, 3816, 3840, 4000, 4248, 4536, 4584, 4704, 4968, 5040, 5240, 5302, 5496, 5576, 5878, 5928, 6010, 6202, 6744, 6760]
private def s2_14 : List ℕ := [1102, 1320, 2448, 2964, 3200, 3960, 4224, 4576, 5240, 5312, 5350, 5518, 5536, 5710, 5712, 5720, 5856, 5880, 6108, 6120, 6144, 6200, 6270, 6286, 6288, 6336, 6480, 6496, 6504, 6512, 6562, 7352, 7476, 7642, 7728, 7822, 8242, 8280, 8542, 9696, 10480, 11000, 12262]
private def s2_15 : List ℕ := [1222, 1512, 2448, 3320, 3648, 3718, 3744, 4536, 4752, 5040, 5096, 5184, 5532, 5544, 5742, 5760, 6262, 6288, 6328, 6432, 6784, 6984, 7200, 7522, 7558, 7560, 7640, 8280, 8422, 8544, 8838, 8840, 9490, 9504, 9600, 10608, 10920, 11088, 11398, 11902, 12456, 12742, 13608, 14242, 16800]
private def s2_16 : List ℕ := [1318, 2016, 2880, 3960, 4582, 4752, 4824, 4992, 5040, 5120, 5376, 5460, 5504, 6624, 6804, 7018, 7200, 7224, 7464, 7680, 8040, 8064, 8184, 8424, 8568, 8592, 8640, 8712, 9360, 9600, 9744, 9800, 9936, 10080, 10176, 10344, 10368, 10558, 10872, 11160, 11232, 11880, 12118, 12538, 13752, 14280, 14360, 14758]
private def s2_17 : List ℕ := [1438, 2176, 2304, 3520, 3696, 3852, 4416, 4664, 4736, 5160, 5248, 5460, 5928, 6072, 6120, 6720, 7008, 7350, 7360, 7488, 7632, 7640, 7832, 7840, 7896, 7980, 8424, 8998, 9072, 9238, 9560, 9660, 9718, 9744, 9936, 10032, 10558, 10560, 10616, 10920, 10956, 11520, 11664, 11806, 12600, 13040, 13776, 13798, 14206, 15048, 15960, 16020, 16222, 18958]
private def s2_18 : List ℕ := [1542, 2800, 3024, 3264, 3352, 3636, 3936, 5010, 5760, 5976, 7384, 7680, 7840, 7878, 7992, 8200, 8262, 8280, 8400, 8424, 8520, 8598, 8802, 8886, 8928, 8962, 9000, 9288, 9432, 9462, 9720, 9858, 10260, 10392, 10440, 10920, 11040, 11088, 11368, 11382, 11592, 11718, 12120, 12408, 12960, 13860, 14872, 15618, 16338, 16728, 17158, 17682, 20550]
private def s2_19 : List ℕ := [1626, 3000, 3264, 3360, 4320, 4872, 5328, 5400, 5616, 5760, 6570, 6906, 6984, 7216, 7288, 7336, 7488, 7856, 8432, 8712, 9510, 9546, 9592, 9864, 10056, 10080, 10152, 10656, 10798, 10846, 10986, 11424, 11512, 11760, 12006, 12376, 13146, 13680, 13728, 14040, 14106, 14446, 14518, 14982, 16698, 16746, 17280, 19008, 19182, 20542, 22542]
private def s2_20 : List ℕ := [1746, 3498, 4500, 5208, 5536, 6072, 6240, 6432, 6552, 6920, 7160, 7200, 7560, 7776, 8200, 9424, 9520, 9600, 10080, 10626, 11040, 11616, 11826, 12000, 12168, 12538, 12600, 12672, 13002, 13720, 13824, 13920, 14866, 15120, 15606, 15696, 15858, 16192, 16200, 16450, 17256, 17658, 18760, 19864, 20608, 21528, 22170]
private def s2_21 : List ℕ := [1870, 3528, 4176, 4344, 4536, 5832, 6648, 6720, 6824, 6912, 6920, 6982, 7020, 7152, 7330, 7548, 7944, 8400, 8880, 9790, 10032, 10080, 10258, 10320, 10368, 10560, 10690, 10824, 10980, 11088, 11340, 11806, 12000, 12600, 12610, 13020, 13080, 13882, 14256, 15466, 15624, 15730, 15840, 17806, 18442, 19582, 23038, 23062]
private def s2_22 : List ℕ := [1992, 3988, 4608, 4936, 5040, 5400, 5448, 5824, 6228, 6240, 6336, 6832, 7116, 7436, 7668, 7752, 7872, 8160, 8620, 9000, 9108, 9732, 9740, 9744, 9856, 10000, 10100, 10816, 10880, 11352, 11988, 12072, 12720, 13032, 13068, 13392, 13596, 13728, 14256, 14592, 14784, 15192, 15240, 15444, 16860, 16896, 17424, 20068]
private def s2_23 : List ℕ := [2086, 3320, 4320, 4544, 5152, 5472, 5544, 5920, 6142, 6400, 6600, 6870, 7200, 7488, 7896, 8064, 9020, 9272, 9280, 9420, 9912, 10486, 10752, 10800, 10896, 10920, 11376, 11446, 11520, 11784, 12142, 12320, 12384, 12910, 12980, 13800, 13858, 14640, 14820, 15226, 15262, 15550, 16008, 16096, 17386, 17470, 17976, 18216, 18600, 18768, 19040, 19078, 19462, 20182, 22366, 23446, 24532]
private def s2_24 : List ℕ := [2202, 4320, 4408, 4872, 5616, 6240, 6298, 6360, 6528, 6840, 7200, 7288, 8000, 8640, 8844, 9160, 10224, 10824, 10872, 11232, 11520, 12000, 12296, 12456, 12888, 13002, 13320, 13920, 14056, 14082, 14280, 15120, 15642, 15912, 16800, 17496, 17512, 17856, 18042, 18088, 18210, 18360, 18592, 18976, 18978, 19140, 19440, 19482, 19698, 20442, 21120, 22020, 22972, 25212, 25344, 27448]
private def s2_25 : List ℕ := [2296, 2448, 6160, 6256, 6736, 6768, 7244, 7344, 7760, 8592, 8648, 8676, 9472, 9520, 10116, 10704, 10752, 10800, 10896, 11040, 11088, 11368, 11520, 11856, 12240, 13104, 13240, 13260, 13416, 13440, 13488, 13556, 13696, 13728, 13780, 13968, 14220, 14592, 14784, 15300, 15360, 15780, 16656, 17280, 17712, 18048, 18240, 18960, 19072, 19344, 19536, 19824, 20440, 21120, 21840, 22876, 23416, 23800, 24676, 26632]
private def s2_26 : List ℕ := [2398, 4456, 4752, 5760, 6552, 6910, 7150, 7752, 7908, 8320, 8800, 9032, 9120, 9504, 9560, 9576, 10222, 10692, 10752, 11400, 11424, 11760, 12040, 12478, 12512, 12910, 12960, 13150, 13200, 13224, 13320, 13440, 13464, 13618, 13824, 14040, 14080, 14280, 14360, 15000, 15384, 15624, 15682, 16656, 16760, 16800, 17080, 17256, 17326, 17518, 17880, 18072, 20542, 21190, 21216, 21406, 21576, 22152, 22750, 23038, 23664, 24670, 25390, 27742]
private def s2_27 : List ℕ := [2538, 3948, 5080, 5676, 6088, 7200, 8064, 8912, 9632, 10008, 10360, 10560, 10692, 11184, 11440, 11442, 12040, 12042, 12480, 12768, 12960, 12978, 13146, 13472, 13608, 13632, 14082, 14536, 14544, 14616, 14800, 14922, 15168, 15306, 15400, 15552, 15618, 16120, 16128, 16740, 16896, 17496, 17538, 17736, 18378, 18450, 18720, 18978, 19156, 19962, 20160, 20512, 20680, 20776, 20848, 21384, 22120, 22512, 23100, 23818, 24120, 26416, 27060, 28218, 32680]
private def s2_28 : List ℕ := [2662, 5332, 7896, 8008, 8316, 8400, 8640, 8862, 9504, 9600, 10080, 10612, 11456, 12000, 12512, 12528, 13200, 13248, 13440, 13464, 13560, 13824, 13912, 13964, 14400, 14520, 14688, 14700, 15120, 15744, 15912, 15984, 16000, 16200, 16702, 16872, 16942, 17040, 17712, 17760, 18142, 18502, 18772, 19440, 20040, 20062, 20436, 20460, 20736, 21024, 21260, 21384, 22132, 22400, 23052, 23280, 23878, 24000, 24658, 24808, 29640, 30240, 34846]
private def s2_29 : List ℕ := [2748, 5500, 7080, 7920, 9168, 10476, 10656, 10752, 10860, 11148, 11548, 11760, 11804, 12736, 13024, 13104, 13596, 13600, 13840, 14076, 14196, 14224, 14400, 14616, 14880, 15120, 15580, 16128, 16272, 16476, 16632, 17448, 17596, 17632, 17820, 17920, 18816, 19180, 19264, 19536, 20028, 20160, 20268, 20460, 20928, 21600, 22036, 22140, 22716, 22720, 23040, 23584, 25740, 27280, 28980, 29304, 29580, 29808, 31104, 31164, 34020]
private def s2_30 : List ℕ := [2856, 4160, 5716, 6096, 6912, 7380, 8400, 8448, 9360, 9828, 9840, 10240, 10692, 11088, 11344, 11700, 11760, 12276, 12288, 12320, 12500, 13200, 13404, 13872, 14652, 15276, 15600, 15732, 15736, 15796, 15876, 16002, 16020, 16896, 17280, 17860, 17976, 18456, 18868, 18916, 19080, 19248, 19360, 20260, 21228, 21268, 21952, 21996, 22920, 23016, 23376, 24168, 25056, 25536, 26220, 27216, 27540, 35460]
private def s2_31 : List ℕ := [2998, 4320, 5136, 7560, 8832, 9384, 10368, 10584, 10656, 10800, 12000, 13464, 14340, 14352, 14640, 14664, 16104, 16200, 16256, 16896, 17136, 17376, 17696, 18040, 18118, 18400, 18640, 18768, 18792, 18838, 19008, 19080, 19224, 20806, 21142, 21168, 21598, 22056, 22704, 23040, 23278, 23664, 24358, 24418, 24824, 25438, 25704, 26400, 27384, 28536, 29400, 33120, 34776, 35196, 37800, 38280, 40200, 41350]
private def s2_32 : List ℕ := [3120, 3840, 4320, 7504, 9216, 9280, 10080, 11124, 11268, 11520, 11664, 11760, 12960, 13552, 13632, 14532, 14832, 15120, 16128, 16368, 16624, 16860, 17136, 17340, 17500, 17580, 17820, 18636, 19060, 19200, 19308, 19600, 19680, 20160, 20772, 21936, 21960, 22032, 22080, 22500, 23652, 23700, 23920, 23992, 24048, 24492, 24588, 24640, 25120, 25732, 25792, 25968, 25980, 27360, 28548, 29100, 29680, 30268, 31200, 31396, 32480, 37632]
private def s2_33 : List ℕ := [3252, 6204, 8460, 10596, 10764, 11700, 13104, 13428, 14352, 14796, 14848, 15040, 15820, 16060, 16080, 17100, 17808, 18000, 19332, 20100, 20712, 20764, 20800, 20880, 21000, 21600, 21696, 21756, 21840, 22852, 23040, 23100, 23628, 23688, 23916, 24000, 24288, 24940, 25116, 26172, 26832, 27180, 27648, 28560, 28620, 29172, 30268, 30660, 31500, 31584, 34620, 35592, 36792, 37308, 37536, 37788, 37812, 38400, 41268, 42816]
private def s2_34 : List ℕ := [3360, 6552, 8480, 8964, 10008, 10080, 11700, 12264, 12372, 13920, 15568, 15776, 16172, 16400, 16704, 16848, 17280, 17664, 17880, 18096, 18452, 18720, 18742, 18900, 18928, 19182, 19620, 19752, 19920, 20146, 20280, 20640, 20880, 21480, 21492, 21780, 22052, 22090, 22368, 22420, 22660, 23592, 25920, 26904, 27360, 27540, 28296, 28692, 28980, 29530, 29818, 29952, 30132, 30240, 31360, 31872, 33600, 36130, 38400, 39238, 44206, 50400]
private def s2_35 : List ℕ := [3490, 6720, 7840, 10120, 10560, 12160, 12384, 12456, 13272, 13848, 13920, 14050, 14448, 16080, 16228, 16320, 16800, 17928, 18216, 18250, 18288, 18480, 19200, 19392, 19440, 19584, 20770, 21888, 22112, 22618, 22680, 24108, 24550, 24552, 25164, 26472, 27430, 27432, 27936, 28660, 29410, 29480, 29640, 30028, 30240, 30336, 30970, 31416, 32002, 32640, 34018, 34738, 34776, 35712, 35746, 36790, 37690, 39358, 40750]
private def s2_36 : List ℕ := [3592, 6864, 7344, 10008, 10224, 10296, 11040, 11072, 12096, 12144, 12960, 13284, 14832, 14900, 15480, 16760, 16860, 18576, 18712, 18720, 18772, 19536, 19620, 20400, 21168, 21200, 21616, 21736, 21840, 22224, 23040, 23752, 24000, 24328, 24336, 24480, 24528, 25200, 25380, 25728, 28000, 28068, 28152, 28288, 28702, 29124, 29580, 30088, 30288, 30516, 30556, 31248, 31390, 31824, 32304, 33118, 33936, 34588, 35640, 37632, 38016, 39232, 41608, 42298]
private def s2_37 : List ℕ := [3708, 6360, 7104, 7440, 8568, 14340, 14400, 15120, 15360, 15840, 16380, 16800, 16864, 17388, 17496, 18216, 18540, 19440, 19708, 19836, 20700, 21120, 21216, 21280, 21780, 22560, 22800, 23026, 23184, 23352, 23580, 24480, 24640, 25080, 25200, 25308, 25780, 27108, 27328, 27676, 27840, 27936, 28068, 28416, 28572, 28788, 28908, 29386, 29548, 30852, 31104, 31180, 31776, 32320, 33348, 33660, 33984, 35460, 35508, 38820, 43716, 44320, 49332, 50160, 55180]
private def s2_38 : List ℕ := [3832, 6576, 10248, 10980, 11004, 11072, 11840, 12096, 13080, 13108, 13176, 14040, 14496, 14612, 14736, 16128, 16340, 17424, 17460, 18240, 18552, 19584, 20000, 20248, 20600, 20800, 20904, 21228, 21552, 21732, 22464, 22680, 22920, 23124, 23352, 23400, 23700, 23878, 24180, 24240, 24744, 24768, 25296, 26736, 27060, 27736, 28112, 28630, 29592, 30096, 31440, 31740, 32212, 32256, 33396, 33568, 34456, 35760, 36016, 36252, 37096, 38692, 40788, 41520, 42624]
private def s2_39 : List ℕ := [3942, 6468, 7200, 8000, 11368, 11502, 12408, 13440, 13728, 14688, 14920, 15624, 15972, 16936, 17160, 17280, 17320, 17550, 17622, 17800, 17862, 18144, 18720, 18816, 19296, 20120, 20322, 20760, 21870, 22176, 22246, 22360, 22680, 23142, 23920, 24120, 24480, 24576, 24912, 25056, 26224, 26632, 27688, 27744, 28000, 28560, 28662, 29080, 29610, 30186, 30670, 30960, 31662, 32472, 35328, 35568, 37048, 37086, 41400, 44008, 44080, 47622]
private def s2_40 : List ℕ := [4078, 4656, 8856, 9072, 9984, 10152, 10600, 10752, 12040, 12396, 12456, 12528, 12672, 12920, 12960, 13024, 13796, 13798, 13800, 13824, 13920, 14064, 14112, 14400, 14638, 14664, 14688, 14904, 15120, 15164, 15276, 15552, 16172, 16512, 16704, 16968, 17324, 17520, 17640, 17800, 17976, 18096, 18240, 18404, 18502, 18838, 19390, 19558, 19968, 20856, 21252, 22200, 22680, 23136, 23608, 23878, 25918, 25920, 27048, 27238, 28392, 28750, 29280, 31200, 33384, 34678]
private def s2_41 : List ℕ := [4210, 5512, 9048, 9856, 12780, 12960, 13032, 14256, 15442, 15468, 15840, 16200, 16450, 16768, 16800, 16882, 17182, 17206, 17480, 17688, 17806, 18072, 18096, 18720, 18984, 19488, 19762, 20736, 21012, 21024, 21120, 21490, 21504, 21888, 22528, 22800, 22810, 23328, 23880, 24192, 24358, 25280, 25784, 26710, 26892, 27426, 27552, 27720, 28402, 29530, 30264, 31000, 31080, 32760, 33000, 34272, 34368, 36000, 37296, 37618, 40128, 42070, 43512, 46102, 54502]
private def s2_42 : List ℕ := [4326, 7128, 8662, 12000, 13440, 13962, 14256, 14784, 15136, 15552, 15912, 16360, 16656, 17184, 17992, 18424, 18600, 19224, 19446, 19640, 19926, 20062, 20800, 21528, 22038, 22302, 23040, 24192, 24336, 24640, 24856, 25086, 25200, 25600, 25704, 26040, 26640, 26838, 27366, 27448, 27504, 27520, 28360, 28462, 29190, 29344, 30726, 31626, 31680, 32184, 32760, 33622, 34440, 34600, 34776, 34960, 35526, 35862, 35880, 36120, 36150, 37960, 38038, 39960, 41536, 42838, 43560, 43680, 46722, 59976]
private def s2_43 : List ℕ := [4456, 5940, 7232, 9856, 11232, 15540, 16560, 18216, 18232, 18320, 19536, 20496, 21168, 21320, 21736, 22136, 22260, 23184, 23840, 23856, 23872, 24200, 24276, 24624, 24864, 25440, 25620, 26040, 26172, 27600, 27984, 28032, 28056, 28068, 28560, 28648, 29264, 29952, 30096, 30660, 30996, 31040, 32296, 33264, 33840, 33936, 34216, 34776, 36136, 36432, 36480, 36496, 36612, 36712, 36816, 37276, 38160, 38448, 40020, 41184, 41680, 42420, 45864, 48238, 49860, 51448, 53760, 55440, 58176]
private def s2_44 : List ℕ := [4582, 9172, 10400, 11760, 14952, 15044, 15936, 16000, 18370, 19872, 20496, 20736, 21120, 21264, 21772, 22356, 23062, 23868, 25344, 25848, 26208, 26532, 26640, 26686, 27360, 27384, 28152, 28548, 28600, 28728, 28800, 30000, 30624, 30768, 31104, 31200, 32400, 32880, 32932, 33892, 34486, 35052, 36288, 36360, 37604, 38038, 38556, 39144, 40320, 40980, 41518, 41832, 41976, 42840, 43296, 43836, 43896, 44110, 45588, 46888, 47638, 48370, 50122, 50220, 50752, 51238]
private def s2_45 : List ℕ := [4702, 6264, 12262, 12960, 13280, 14336, 14688, 14880, 14976, 15048, 15360, 16608, 16720, 18742, 19568, 19840, 19872, 20360, 21528, 22400, 22464, 22752, 22968, 23184, 23276, 25368, 25776, 25920, 26184, 26360, 26760, 27456, 27742, 28896, 29328, 29400, 29824, 30072, 30240, 30272, 30792, 31582, 32062, 32782, 34440, 34582, 35940, 36432, 36526, 37080, 38016, 38808, 39600, 41064, 42718, 42766, 45152, 46200, 46368, 47064, 47542, 48022, 58080, 63742]
private def s2_46 : List ℕ := [4830, 8800, 13408, 14848, 15096, 15712, 17280, 17352, 17712, 19512, 21216, 21480, 21720, 21960, 22032, 22392, 23310, 25080, 25642, 26080, 27000, 28098, 29530, 30616, 31032, 31464, 31680, 31752, 32184, 32370, 32616, 33000, 33810, 34100, 34128, 34200, 34560, 34600, 35322, 35800, 36186, 36570, 38238, 38664, 40590, 42336, 42672, 42984, 43260, 43800, 44100, 44496, 44542, 44592, 46872, 49200, 50800, 62752, 71760]
private def s2_47 : List ℕ := [4966, 7944, 9936, 10872, 15744, 16800, 17280, 19872, 20320, 21276, 21960, 22906, 24550, 25746, 25872, 26346, 26400, 26448, 26856, 26880, 28056, 28680, 29280, 29878, 30240, 30360, 30400, 30744, 30876, 31050, 31642, 32422, 32506, 33358, 33800, 35544, 36790, 37618, 37798, 38542, 38784, 38880, 39022, 39432, 40032, 40308, 40320, 40416, 40558, 41046, 41244, 41542, 45760, 46510, 47520, 48840, 54384, 55800, 56806]
private def s2_48 : List ℕ := [5076, 7884, 8700, 11420, 11808, 14476, 16800, 17280, 18780, 19200, 19980, 20160, 21580, 21600, 21780, 21996, 22396, 22624, 23484, 23760, 23976, 23980, 25236, 25872, 25920, 26112, 26448, 26980, 27240, 27600, 27664, 28080, 28836, 29268, 29952, 30688, 31572, 31680, 32076, 32568, 33036, 33088, 33636, 34560, 34728, 35424, 35532, 35784, 36288, 36720, 37056, 37996, 41260, 41760, 41940, 42156, 42636, 44928, 44940, 46132, 48480, 48640, 59076]
private def s2_49 : List ℕ := [5208, 8344, 8640, 11520, 14064, 17424, 19600, 19800, 20304, 20752, 21120, 21192, 21360, 22080, 23760, 25200, 25760, 25776, 25920, 25984, 26640, 26880, 29268, 29400, 29520, 30132, 31488, 31768, 32088, 32868, 33168, 34276, 34452, 34560, 35448, 35808, 35856, 36096, 36432, 36480, 36736, 36792, 36832, 37584, 37840, 37996, 38800, 39024, 39840, 40320, 41080, 41380, 41796, 41920, 42186, 42456, 42840, 43392, 44088, 45360, 46116, 46980, 47628, 49504, 52248, 52528, 65436]
private def s2_50 : List ℕ := [5346, 8736, 10116, 15360, 16704, 17608, 18600, 18616, 19536, 20160, 20776, 21186, 21240, 21672, 21880, 22050, 22680, 22920, 23184, 23376, 23608, 24568, 25344, 25938, 27000, 27520, 28160, 28386, 28408, 28896, 29680, 29992, 30600, 30672, 30800, 31128, 31380, 31668, 32202, 32296, 32536, 32970, 33040, 33108, 33328, 33600, 33696, 34080, 34920, 35148, 35464, 35856, 36000, 38160, 38872, 38880, 38920, 39312, 40392, 40626, 41848, 43344, 43848, 43992, 44096, 45666, 46170, 47040, 48000, 48400, 48906, 52290, 53064, 53856, 54546, 64996]
private def s2_51 : List ℕ := [5470, 7040, 12958, 14460, 15272, 15936, 16746, 18840, 20040, 21528, 21598, 21720, 22304, 22366, 22656, 22906, 23976, 24012, 24096, 24360, 24528, 25056, 25152, 25696, 25704, 26208, 26360, 26892, 27000, 27520, 28152, 28392, 28512, 28878, 29016, 29230, 29376, 29400, 29496, 30144, 30240, 31232, 31390, 31640, 31680, 31968, 32576, 33720, 35422, 35830, 35904, 36886, 37152, 37870, 40000, 40992, 41592, 41770, 42240, 42682, 42720, 44110, 44520, 45144, 48238, 48730, 49464, 50400, 51070, 52836, 56856, 67630]
private def s2_52 : List ℕ := [5580, 10440, 11170, 14388, 15520, 16060, 19440, 21840, 22060, 23232, 23472, 24658, 25344, 25872, 26292, 27500, 27520, 27600, 28296, 29376, 29988, 30672, 30696, 30840, 32400, 32532, 32652, 33156, 33280, 34540, 34548, 34992, 35392, 35676, 36036, 36064, 36288, 36652, 36720, 37378, 39112, 39408, 40308, 40320, 40572, 41152, 41182, 41220, 41472, 42156, 42336, 42720, 42756, 43824, 44544, 45900, 47200, 47458, 48600, 48840, 48924, 49500, 49788, 50436, 50688, 56212, 57744, 58312, 58972, 61378, 65026, 67072, 68476, 79192]
private def s2_53 : List ℕ := [5710, 7008, 14904, 15120, 15912, 16192, 16224, 17504, 17568, 17688, 18480, 18864, 19992, 22992, 23760, 24640, 24846, 25164, 25344, 26400, 26520, 27192, 27360, 27720, 28188, 29016, 29160, 29242, 30240, 30970, 31632, 31944, 32496, 33106, 33144, 34846, 34920, 35376, 35576, 35712, 35880, 35950, 35952, 36306, 36656, 37152, 37198, 37224, 37870, 38184, 38350, 38520, 38568, 39960, 42432, 43056, 43200, 43920, 44350, 44616, 44800, 45600, 45888, 46032, 47488, 48178, 49896, 51408, 52992, 54058, 56712, 56840, 58240, 59566, 61032, 63840, 66850, 70606]
private def s2_54 : List ℕ := [5842, 7776, 8800, 11688, 16752, 19800, 19920, 21600, 22566, 24192, 24448, 24480, 24640, 24960, 25024, 25410, 26136, 26400, 26880, 27144, 27168, 27720, 28438, 28776, 28866, 29808, 30240, 30552, 31104, 31200, 31642, 32384, 32520, 32842, 33040, 33120, 33312, 33840, 34416, 34512, 34560, 34776, 35280, 35520, 36082, 36642, 37260, 37416, 37782, 39778, 39816, 40128, 40282, 40342, 40592, 40656, 41842, 42000, 42624, 42922, 43056, 43200, 43426, 43724, 44026, 44482, 44520, 45456, 45528, 47564, 48620, 49160, 49738, 49776, 51802, 53088, 53698, 57346, 64680, 66178]
private def s2_55 : List ℕ := [5980, 7976, 14080, 14360, 14976, 17728, 19260, 19660, 19932, 20664, 21360, 21760, 21948, 23100, 23280, 23520, 23612, 23864, 24192, 25344, 25692, 26136, 26208, 29480, 29592, 29740, 29988, 30012, 30228, 30240, 32448, 32520, 32696, 33280, 33900, 34500, 34560, 34944, 35160, 35192, 35712, 36288, 36300, 37500, 37728, 37996, 38182, 38448, 39416, 40040, 40320, 41040, 41096, 41196, 41340, 44620, 44640, 45312, 45504, 46180, 46300, 47328, 47520, 49956, 50880, 51324, 51456, 51580, 51612, 52516, 52900, 53460, 53600, 54540, 56892, 60780, 63352, 63646, 65280, 72076, 77040, 77092]
private def s2_56 : List ℕ := [6112, 11280, 12240, 18624, 18740, 19072, 21168, 21744, 21888, 22464, 22768, 23184, 23520, 23536, 23872, 24000, 24192, 24592, 25076, 27072, 27952, 28080, 28272, 28464, 28480, 28820, 29152, 29296, 29376, 30448, 31104, 32256, 32400, 32760, 32800, 32868, 33600, 33740, 34416, 34800, 34992, 36720, 37440, 38000, 38016, 38332, 38692, 40464, 40752, 40824, 41580, 41892, 41952, 42420, 42468, 43008, 43200, 43312, 44016, 44688, 45588, 45812, 49104, 50820, 50992, 52416, 53196, 55104, 58224, 58608, 60288, 61140, 63856, 64432, 65776, 66240, 66816, 71280, 106656]
private def s2_57 : List ℕ := [6162, 12486, 17400, 18742, 21636, 24328, 24832, 25812, 26416, 27492, 28080, 28180, 28560, 29700, 30192, 30360, 30936, 32112, 32580, 32692, 33352, 34164, 34720, 35200, 35496, 36288, 36290, 36972, 37560, 37584, 37620, 38272, 38280, 38560, 38656, 39208, 39856, 40392, 40656, 41148, 41392, 41472, 41808, 41860, 42588, 42640, 43476, 43576, 45892, 46102, 46326, 47040, 47460, 48480, 49200, 49536, 49920, 50340, 51120, 51712, 51732, 52272, 53320, 53526, 55200, 58128, 63316, 65728, 67360, 67392, 70416, 73170]
private def s2_58 : List ℕ := [6342, 10152, 11040, 20436, 22392, 22632, 22968, 26784, 27108, 27190, 28122, 30210, 30720, 31200, 31680, 32368, 32520, 32560, 33320, 33600, 33864, 37158, 38280, 38752, 39208, 39432, 40264, 40760, 41240, 41592, 41926, 41982, 42070, 42336, 44208, 45258, 46200, 46432, 47480, 47622, 48312, 49056, 49248, 49312, 49320, 49990, 51612, 52488, 52920, 54432, 54582, 54906, 54982, 56262, 56280, 57750, 57984, 58728, 59062, 59960, 60102, 62160, 63288, 63840, 64560, 66358, 67002, 80862, 90582]
private def s2_59 : List ℕ := [6480, 10100, 10368, 18432, 22320, 23568, 24500, 24624, 26400, 29120, 29808, 30960, 31120, 31656, 32016, 32272, 32400, 32512, 32580, 33072, 33120, 33520, 33984, 34020, 34032, 34144, 34276, 35200, 36960, 37044, 37896, 38400, 38890, 39664, 40180, 40200, 40528, 41182, 41350, 41760, 41770, 43380, 43440, 44464, 44544, 45220, 46620, 47248, 48588, 49368, 49992, 50832, 51720, 52080, 52836, 53230, 53248, 55060, 55440, 55680, 58056, 59940, 60792, 61320, 65616, 68350, 83200]
private def s2_60 : List ℕ := [6618, 9600, 15720, 21018, 23898, 24856, 25200, 26400, 29280, 30240, 30858, 31320, 31800, 32760, 34176, 34792, 34944, 35160, 36568, 36922, 38298, 38760, 38880, 39018, 39168, 39198, 39238, 40320, 40680, 41600, 41760, 43680, 44202, 44698, 44886, 46176, 46560, 48040, 48240, 48552, 48920, 49018, 49056, 49536, 49776, 50550, 51040, 52056, 52360, 52800, 52920, 53280, 54138, 55488, 55818, 56232, 57360, 58752, 59160, 59688, 60456, 61666, 64512, 64744, 65040, 65146, 66346, 67818, 70890, 79920, 106330]
private def s2_61 : List ℕ := [6760, 13522, 16296, 20200, 21480, 22464, 23856, 24178, 24464, 26196, 26292, 27216, 27924, 28288, 29124, 30096, 31572, 31680, 31824, 32400, 32640, 33060, 34320, 35080, 35472, 36288, 36900, 37716, 37800, 38448, 40740, 41242, 41520, 41602, 41904, 42228, 42912, 44112, 46072, 46172, 46400, 47016, 47280, 48946, 49042, 49152, 49480, 50176, 50752, 51252, 52162, 52452, 53380, 53844, 54418, 54496, 55440, 55476, 57684, 58212, 58772, 59122, 60288, 62640, 62860, 62920, 63352, 63600, 63936, 66568, 75640, 96400]
private def s2_62 : List ℕ := [6868, 12480, 13196, 14028, 22736, 24140, 24300, 25800, 26560, 26568, 29146, 29160, 32972, 33264, 33580, 35520, 35552, 35616, 36840, 36900, 37120, 37164, 38460, 39480, 39528, 40276, 40320, 40812, 41140, 41440, 41548, 42504, 42840, 43260, 43596, 44720, 45792, 45868, 47256, 47292, 47338, 47376, 48240, 48360, 48868, 52224, 53244, 54778, 54868, 55880, 56160, 56500, 57172, 57360, 57816, 60024, 61546, 61920, 63180, 63316, 65100, 66628, 66700, 68500, 70156, 70588, 70980, 71820, 79344, 79800, 81628, 84000, 84672, 84868, 91176, 91756, 104796]
private def s2_63 : List ℕ := [6982, 13464, 13728, 20800, 21600, 22008, 22632, 23760, 24984, 25440, 26928, 28512, 28800, 29232, 29568, 30336, 30960, 31078, 31080, 31968, 32240, 32760, 33022, 33264, 33480, 34640, 34848, 34920, 35640, 35856, 36120, 36168, 36984, 37152, 38220, 38256, 38376, 38600, 38640, 38880, 39000, 39480, 40000, 40040, 40608, 41024, 41088, 41400, 42240, 42358, 43080, 43596, 43944, 45152, 46080, 47808, 48000, 48168, 48240, 49080, 49296, 50542, 51096, 51528, 52582, 53808, 54120, 54240, 54888, 55584, 56520, 56872, 57372, 57624, 61632, 64296, 65088, 68224, 72670, 80308, 83640, 97612]
private def s2_64 : List ℕ := [7126, 11400, 20304, 20760, 21780, 22008, 22240, 22296, 24406, 25728, 25920, 26496, 27144, 27512, 28000, 28320, 31104, 33672, 33792, 33936, 34256, 34896, 34920, 35256, 35412, 35422, 35880, 36152, 36288, 37400, 37870, 38196, 38400, 38446, 39672, 40096, 40150, 40560, 41040, 41184, 41832, 42432, 42840, 43120, 44640, 44824, 45336, 45888, 46368, 46464, 48804, 49366, 49522, 50688, 51704, 52200, 52488, 52726, 53160, 53200, 53280, 54600, 54646, 55680, 58426, 58786, 59182, 59400, 60000, 60480, 63840, 64944, 66046, 67510, 68976, 69720, 69960, 70536, 77256, 77880, 78760, 85200, 89518]
private def s2_65 : List ℕ := [6912, 7252, 18840, 19440, 21120, 21920, 22896, 26000, 26160, 26988, 27196, 27992, 29808, 30096, 32424, 32720, 33036, 33120, 34368, 34760, 35008, 35040, 35520, 36156, 36720, 36820, 37296, 37492, 38080, 38156, 38208, 38280, 38808, 38932, 39192, 39600, 40032, 40064, 40320, 41676, 41940, 42228, 42292, 43344, 44160, 44928, 45340, 47092, 48360, 51624, 54292, 55488, 56160, 56448, 58228, 59028, 59092, 59668, 59760, 61056, 62988, 63388, 64372, 65472, 67060, 67600, 68640, 71452, 71520, 72052, 72340, 72828, 75772, 79492, 82420, 86112, 87132]
private def s2_66 : List ℕ := [7450, 9936, 14976, 17280, 18480, 21120, 23160, 23352, 25344, 25704, 26952, 28392, 29482, 29856, 29960, 30240, 32856, 32944, 33600, 34632, 34832, 35840, 35856, 35950, 36480, 37152, 38080, 38304, 38688, 39672, 40352, 40740, 40992, 41050, 41184, 41242, 41280, 41760, 42400, 42720, 43008, 43232, 43512, 43890, 46618, 46656, 46750, 46920, 47818, 48768, 49498, 49870, 50110, 50290, 51240, 51802, 52128, 52360, 52480, 52510, 53050, 53064, 54216, 55050, 59784, 59904, 61056, 61546, 61992, 67342, 75096, 77290, 81192, 82030, 93120, 96000]
private def s2_67 : List ℕ := [7548, 15106, 21492, 21840, 23200, 25080, 27216, 29160, 30000, 31356, 32784, 33804, 34320, 35904, 36240, 36400, 37728, 38400, 38556, 38628, 39996, 40392, 41208, 41760, 42112, 42700, 43036, 43296, 43456, 43920, 44160, 45778, 46548, 47600, 48000, 48156, 48732, 49788, 50176, 50400, 50706, 51888, 52666, 52860, 53280, 53980, 55536, 55680, 55932, 56148, 56508, 57024, 58240, 59616, 59724, 60696, 60844, 61740, 62140, 62986, 65172, 65500, 67056, 71640, 72046, 73906, 74868, 74880, 76258, 77868, 77976, 78016, 79426, 80988, 89280]
private def s2_68 : List ℕ := [7672, 14160, 19008, 20484, 21120, 23100, 23760, 26880, 28080, 30000, 32304, 33040, 34500, 34652, 35520, 37584, 37990, 38304, 38940, 39140, 39936, 40848, 41600, 42900, 43920, 43962, 44544, 45840, 46648, 46768, 49680, 49968, 51072, 51860, 53040, 53180, 53992, 54288, 55216, 55440, 56392, 56632, 56784, 56820, 56880, 56952, 57600, 58308, 60240, 60480, 60768, 61672, 64944, 66000, 68304, 68398, 69232, 69984, 71120, 72420, 73008, 76492, 77680, 79860, 80868, 83088, 91372, 101272, 101376, 119032]
private def s2_69 : List ℕ := [7816, 9600, 16416, 17280, 22008, 24640, 25476, 25920, 26100, 26208, 28116, 28256, 29336, 29472, 29952, 30448, 31320, 31392, 31824, 32296, 32480, 32760, 33312, 34176, 35520, 35536, 36432, 37584, 37856, 38176, 38920, 39204, 39600, 41712, 41728, 43544, 44100, 44640, 44688, 44752, 45060, 45568, 48000, 48804, 50400, 52360, 53040, 54528, 54880, 55356, 56100, 58176, 59796, 60448, 62416, 62916, 67536, 71760, 74608, 82072]
private def s2_70 : List ℕ := [7932, 13596, 16380, 20688, 29808, 33168, 33408, 33600, 35280, 35532, 36400, 37200, 38556, 39480, 39708, 39744, 40464, 43824, 45264, 45432, 45948, 47248, 48160, 48672, 48756, 51132, 53020, 53904, 54240, 55120, 55312, 56736, 56988, 59580, 64192, 64512, 64752, 65016, 66880, 68328, 69840, 70836, 78400, 81648, 82332, 84060, 89424, 89980, 93948, 95760, 119676]
private def s2_71 : List ℕ := [8088, 14700, 17160, 19440, 24192, 24280, 25848, 29232, 30552, 36036, 36676, 36852, 40824, 41760, 42108, 44448, 44604, 47292, 47512, 47632, 48108, 48588, 48756, 49140, 50568, 50892, 52416, 52780, 52900, 54544, 55536, 61656, 64812, 64900, 66088, 68992, 70720, 71880]
private def s2_72 : List ℕ := [8220, 16200, 16450, 17640, 24420, 28080, 30016, 30492, 31552, 38544, 39312, 43008, 44044, 49504, 52080, 52800, 53344, 53788, 53820, 57376, 58450, 59976, 60720, 64200, 65950, 66240, 68992, 70236, 75012]
private def s2_73 : List ℕ := [8352, 13368, 15488, 17712, 18468, 22848, 28980, 32712, 40608, 40788, 44500, 51280, 56280, 59940, 74424]
private def s2_74 : List ℕ := []

private theorem check2_73 : checkChunk true qRev73 s2_74 s2_73 = true := by decide +kernel
private theorem check2_72 : checkChunk true qRev72 s2_73 s2_72 = true := by decide +kernel
private theorem check2_71 : checkChunk true qRev71 s2_72 s2_71 = true := by decide +kernel
private theorem check2_70 : checkChunk true qRev70 s2_71 s2_70 = true := by decide +kernel
private theorem check2_69 : checkChunk true qRev69 s2_70 s2_69 = true := by decide +kernel
private theorem check2_68 : checkChunk true qRev68 s2_69 s2_68 = true := by decide +kernel
private theorem check2_67 : checkChunk true qRev67 s2_68 s2_67 = true := by decide +kernel
private theorem check2_66 : checkChunk true qRev66 s2_67 s2_66 = true := by decide +kernel
private theorem check2_65 : checkChunk true qRev65 s2_66 s2_65 = true := by decide +kernel
private theorem check2_64 : checkChunk true qRev64 s2_65 s2_64 = true := by decide +kernel
private theorem check2_63 : checkChunk true qRev63 s2_64 s2_63 = true := by decide +kernel
private theorem check2_62 : checkChunk true qRev62 s2_63 s2_62 = true := by decide +kernel
private theorem check2_61 : checkChunk true qRev61 s2_62 s2_61 = true := by decide +kernel
private theorem check2_60 : checkChunk true qRev60 s2_61 s2_60 = true := by decide +kernel
private theorem check2_59 : checkChunk true qRev59 s2_60 s2_59 = true := by decide +kernel
private theorem check2_58 : checkChunk true qRev58 s2_59 s2_58 = true := by decide +kernel
private theorem check2_57 : checkChunk true qRev57 s2_58 s2_57 = true := by decide +kernel
private theorem check2_56 : checkChunk true qRev56 s2_57 s2_56 = true := by decide +kernel
private theorem check2_55 : checkChunk true qRev55 s2_56 s2_55 = true := by decide +kernel
private theorem check2_54 : checkChunk true qRev54 s2_55 s2_54 = true := by decide +kernel
private theorem check2_53 : checkChunk true qRev53 s2_54 s2_53 = true := by decide +kernel
private theorem check2_52 : checkChunk true qRev52 s2_53 s2_52 = true := by decide +kernel
private theorem check2_51 : checkChunk true qRev51 s2_52 s2_51 = true := by decide +kernel
private theorem check2_50 : checkChunk true qRev50 s2_51 s2_50 = true := by decide +kernel
private theorem check2_49 : checkChunk true qRev49 s2_50 s2_49 = true := by decide +kernel
private theorem check2_48 : checkChunk true qRev48 s2_49 s2_48 = true := by decide +kernel
private theorem check2_47 : checkChunk true qRev47 s2_48 s2_47 = true := by decide +kernel
private theorem check2_46 : checkChunk true qRev46 s2_47 s2_46 = true := by decide +kernel
private theorem check2_45 : checkChunk true qRev45 s2_46 s2_45 = true := by decide +kernel
private theorem check2_44 : checkChunk true qRev44 s2_45 s2_44 = true := by decide +kernel
private theorem check2_43 : checkChunk true qRev43 s2_44 s2_43 = true := by decide +kernel
private theorem check2_42 : checkChunk true qRev42 s2_43 s2_42 = true := by decide +kernel
private theorem check2_41 : checkChunk true qRev41 s2_42 s2_41 = true := by decide +kernel
private theorem check2_40 : checkChunk true qRev40 s2_41 s2_40 = true := by decide +kernel
private theorem check2_39 : checkChunk true qRev39 s2_40 s2_39 = true := by decide +kernel
private theorem check2_38 : checkChunk true qRev38 s2_39 s2_38 = true := by decide +kernel
private theorem check2_37 : checkChunk true qRev37 s2_38 s2_37 = true := by decide +kernel
private theorem check2_36 : checkChunk true qRev36 s2_37 s2_36 = true := by decide +kernel
private theorem check2_35 : checkChunk true qRev35 s2_36 s2_35 = true := by decide +kernel
private theorem check2_34 : checkChunk true qRev34 s2_35 s2_34 = true := by decide +kernel
private theorem check2_33 : checkChunk true qRev33 s2_34 s2_33 = true := by decide +kernel
private theorem check2_32 : checkChunk true qRev32 s2_33 s2_32 = true := by decide +kernel
private theorem check2_31 : checkChunk true qRev31 s2_32 s2_31 = true := by decide +kernel
private theorem check2_30 : checkChunk true qRev30 s2_31 s2_30 = true := by decide +kernel
private theorem check2_29 : checkChunk true qRev29 s2_30 s2_29 = true := by decide +kernel
private theorem check2_28 : checkChunk true qRev28 s2_29 s2_28 = true := by decide +kernel
private theorem check2_27 : checkChunk true qRev27 s2_28 s2_27 = true := by decide +kernel
private theorem check2_26 : checkChunk true qRev26 s2_27 s2_26 = true := by decide +kernel
private theorem check2_25 : checkChunk true qRev25 s2_26 s2_25 = true := by decide +kernel
private theorem check2_24 : checkChunk true qRev24 s2_25 s2_24 = true := by decide +kernel
private theorem check2_23 : checkChunk true qRev23 s2_24 s2_23 = true := by decide +kernel
private theorem check2_22 : checkChunk true qRev22 s2_23 s2_22 = true := by decide +kernel
private theorem check2_21 : checkChunk true qRev21 s2_22 s2_21 = true := by decide +kernel
private theorem check2_20 : checkChunk true qRev20 s2_21 s2_20 = true := by decide +kernel
private theorem check2_19 : checkChunk true qRev19 s2_20 s2_19 = true := by decide +kernel
private theorem check2_18 : checkChunk true qRev18 s2_19 s2_18 = true := by decide +kernel
private theorem check2_17 : checkChunk true qRev17 s2_18 s2_17 = true := by decide +kernel
private theorem check2_16 : checkChunk true qRev16 s2_17 s2_16 = true := by decide +kernel
private theorem check2_15 : checkChunk true qRev15 s2_16 s2_15 = true := by decide +kernel
private theorem check2_14 : checkChunk true qRev14 s2_15 s2_14 = true := by decide +kernel
private theorem check2_13 : checkChunk true qRev13 s2_14 s2_13 = true := by decide +kernel
private theorem check2_12 : checkChunk true qRev12 s2_13 s2_12 = true := by decide +kernel
private theorem check2_11 : checkChunk true qRev11 s2_12 s2_11 = true := by decide +kernel
private theorem check2_10 : checkChunk true qRev10 s2_11 s2_10 = true := by decide +kernel
private theorem check2_9 : checkChunk true qRev9 s2_10 s2_9 = true := by decide +kernel
private theorem check2_8 : checkChunk true qRev8 s2_9 s2_8 = true := by decide +kernel
private theorem check2_7 : checkChunk true qRev7 s2_8 s2_7 = true := by decide +kernel
private theorem check2_6 : checkChunk true qRev6 s2_7 s2_6 = true := by decide +kernel
private theorem check2_5 : checkChunk true qRev5 s2_6 s2_5 = true := by decide +kernel
private theorem check2_4 : checkChunk true qRev4 s2_5 s2_4 = true := by decide +kernel
private theorem check2_3 : checkChunk true qRev3 s2_4 s2_3 = true := by decide +kernel
private theorem check2_2 : checkChunk true qRev2 s2_3 s2_2 = true := by decide +kernel
private theorem check2_1 : checkChunk true qRev1 s2_2 s2_1 = true := by decide +kernel
private theorem check2_0 : checkChunk true qRev0 s2_1 s2_0 = true := by decide +kernel

private theorem chain2 (n : ℕ) (hlo : 1 ≤ n) (hhi : n < 1110) :
    OMA.S_oeis_a380414.a n ∈ ([1, 2, 4, 6, 8] : List ℕ) := by
  have h74 : 1110 < n → OMA.S_oeis_a380414.inner n (n - 1110) ∈ s2_74 := fun h => by omega
  have h73 : 1095 < n → OMA.S_oeis_a380414.inner n (n - 1095) ∈ s2_73 := fun hlt =>
    checkChunk_true_spec 1095 15 qChunk73 qRev73 s2_74 s2_73 rfl rfl qStep73.1 check2_73 n hlt h74
  have h72 : 1080 < n → OMA.S_oeis_a380414.inner n (n - 1080) ∈ s2_72 := fun hlt =>
    checkChunk_true_spec 1080 15 qChunk72 qRev72 s2_73 s2_72 rfl rfl qStep72.1 check2_72 n hlt h73
  have h71 : 1065 < n → OMA.S_oeis_a380414.inner n (n - 1065) ∈ s2_71 := fun hlt =>
    checkChunk_true_spec 1065 15 qChunk71 qRev71 s2_72 s2_71 rfl rfl qStep71.1 check2_71 n hlt h72
  have h70 : 1050 < n → OMA.S_oeis_a380414.inner n (n - 1050) ∈ s2_70 := fun hlt =>
    checkChunk_true_spec 1050 15 qChunk70 qRev70 s2_71 s2_70 rfl rfl qStep70.1 check2_70 n hlt h71
  have h69 : 1035 < n → OMA.S_oeis_a380414.inner n (n - 1035) ∈ s2_69 := fun hlt =>
    checkChunk_true_spec 1035 15 qChunk69 qRev69 s2_70 s2_69 rfl rfl qStep69.1 check2_69 n hlt h70
  have h68 : 1020 < n → OMA.S_oeis_a380414.inner n (n - 1020) ∈ s2_68 := fun hlt =>
    checkChunk_true_spec 1020 15 qChunk68 qRev68 s2_69 s2_68 rfl rfl qStep68.1 check2_68 n hlt h69
  have h67 : 1005 < n → OMA.S_oeis_a380414.inner n (n - 1005) ∈ s2_67 := fun hlt =>
    checkChunk_true_spec 1005 15 qChunk67 qRev67 s2_68 s2_67 rfl rfl qStep67.1 check2_67 n hlt h68
  have h66 : 990 < n → OMA.S_oeis_a380414.inner n (n - 990) ∈ s2_66 := fun hlt =>
    checkChunk_true_spec 990 15 qChunk66 qRev66 s2_67 s2_66 rfl rfl qStep66.1 check2_66 n hlt h67
  have h65 : 975 < n → OMA.S_oeis_a380414.inner n (n - 975) ∈ s2_65 := fun hlt =>
    checkChunk_true_spec 975 15 qChunk65 qRev65 s2_66 s2_65 rfl rfl qStep65.1 check2_65 n hlt h66
  have h64 : 960 < n → OMA.S_oeis_a380414.inner n (n - 960) ∈ s2_64 := fun hlt =>
    checkChunk_true_spec 960 15 qChunk64 qRev64 s2_65 s2_64 rfl rfl qStep64.1 check2_64 n hlt h65
  have h63 : 945 < n → OMA.S_oeis_a380414.inner n (n - 945) ∈ s2_63 := fun hlt =>
    checkChunk_true_spec 945 15 qChunk63 qRev63 s2_64 s2_63 rfl rfl qStep63.1 check2_63 n hlt h64
  have h62 : 930 < n → OMA.S_oeis_a380414.inner n (n - 930) ∈ s2_62 := fun hlt =>
    checkChunk_true_spec 930 15 qChunk62 qRev62 s2_63 s2_62 rfl rfl qStep62.1 check2_62 n hlt h63
  have h61 : 915 < n → OMA.S_oeis_a380414.inner n (n - 915) ∈ s2_61 := fun hlt =>
    checkChunk_true_spec 915 15 qChunk61 qRev61 s2_62 s2_61 rfl rfl qStep61.1 check2_61 n hlt h62
  have h60 : 900 < n → OMA.S_oeis_a380414.inner n (n - 900) ∈ s2_60 := fun hlt =>
    checkChunk_true_spec 900 15 qChunk60 qRev60 s2_61 s2_60 rfl rfl qStep60.1 check2_60 n hlt h61
  have h59 : 885 < n → OMA.S_oeis_a380414.inner n (n - 885) ∈ s2_59 := fun hlt =>
    checkChunk_true_spec 885 15 qChunk59 qRev59 s2_60 s2_59 rfl rfl qStep59.1 check2_59 n hlt h60
  have h58 : 870 < n → OMA.S_oeis_a380414.inner n (n - 870) ∈ s2_58 := fun hlt =>
    checkChunk_true_spec 870 15 qChunk58 qRev58 s2_59 s2_58 rfl rfl qStep58.1 check2_58 n hlt h59
  have h57 : 855 < n → OMA.S_oeis_a380414.inner n (n - 855) ∈ s2_57 := fun hlt =>
    checkChunk_true_spec 855 15 qChunk57 qRev57 s2_58 s2_57 rfl rfl qStep57.1 check2_57 n hlt h58
  have h56 : 840 < n → OMA.S_oeis_a380414.inner n (n - 840) ∈ s2_56 := fun hlt =>
    checkChunk_true_spec 840 15 qChunk56 qRev56 s2_57 s2_56 rfl rfl qStep56.1 check2_56 n hlt h57
  have h55 : 825 < n → OMA.S_oeis_a380414.inner n (n - 825) ∈ s2_55 := fun hlt =>
    checkChunk_true_spec 825 15 qChunk55 qRev55 s2_56 s2_55 rfl rfl qStep55.1 check2_55 n hlt h56
  have h54 : 810 < n → OMA.S_oeis_a380414.inner n (n - 810) ∈ s2_54 := fun hlt =>
    checkChunk_true_spec 810 15 qChunk54 qRev54 s2_55 s2_54 rfl rfl qStep54.1 check2_54 n hlt h55
  have h53 : 795 < n → OMA.S_oeis_a380414.inner n (n - 795) ∈ s2_53 := fun hlt =>
    checkChunk_true_spec 795 15 qChunk53 qRev53 s2_54 s2_53 rfl rfl qStep53.1 check2_53 n hlt h54
  have h52 : 780 < n → OMA.S_oeis_a380414.inner n (n - 780) ∈ s2_52 := fun hlt =>
    checkChunk_true_spec 780 15 qChunk52 qRev52 s2_53 s2_52 rfl rfl qStep52.1 check2_52 n hlt h53
  have h51 : 765 < n → OMA.S_oeis_a380414.inner n (n - 765) ∈ s2_51 := fun hlt =>
    checkChunk_true_spec 765 15 qChunk51 qRev51 s2_52 s2_51 rfl rfl qStep51.1 check2_51 n hlt h52
  have h50 : 750 < n → OMA.S_oeis_a380414.inner n (n - 750) ∈ s2_50 := fun hlt =>
    checkChunk_true_spec 750 15 qChunk50 qRev50 s2_51 s2_50 rfl rfl qStep50.1 check2_50 n hlt h51
  have h49 : 735 < n → OMA.S_oeis_a380414.inner n (n - 735) ∈ s2_49 := fun hlt =>
    checkChunk_true_spec 735 15 qChunk49 qRev49 s2_50 s2_49 rfl rfl qStep49.1 check2_49 n hlt h50
  have h48 : 720 < n → OMA.S_oeis_a380414.inner n (n - 720) ∈ s2_48 := fun hlt =>
    checkChunk_true_spec 720 15 qChunk48 qRev48 s2_49 s2_48 rfl rfl qStep48.1 check2_48 n hlt h49
  have h47 : 705 < n → OMA.S_oeis_a380414.inner n (n - 705) ∈ s2_47 := fun hlt =>
    checkChunk_true_spec 705 15 qChunk47 qRev47 s2_48 s2_47 rfl rfl qStep47.1 check2_47 n hlt h48
  have h46 : 690 < n → OMA.S_oeis_a380414.inner n (n - 690) ∈ s2_46 := fun hlt =>
    checkChunk_true_spec 690 15 qChunk46 qRev46 s2_47 s2_46 rfl rfl qStep46.1 check2_46 n hlt h47
  have h45 : 675 < n → OMA.S_oeis_a380414.inner n (n - 675) ∈ s2_45 := fun hlt =>
    checkChunk_true_spec 675 15 qChunk45 qRev45 s2_46 s2_45 rfl rfl qStep45.1 check2_45 n hlt h46
  have h44 : 660 < n → OMA.S_oeis_a380414.inner n (n - 660) ∈ s2_44 := fun hlt =>
    checkChunk_true_spec 660 15 qChunk44 qRev44 s2_45 s2_44 rfl rfl qStep44.1 check2_44 n hlt h45
  have h43 : 645 < n → OMA.S_oeis_a380414.inner n (n - 645) ∈ s2_43 := fun hlt =>
    checkChunk_true_spec 645 15 qChunk43 qRev43 s2_44 s2_43 rfl rfl qStep43.1 check2_43 n hlt h44
  have h42 : 630 < n → OMA.S_oeis_a380414.inner n (n - 630) ∈ s2_42 := fun hlt =>
    checkChunk_true_spec 630 15 qChunk42 qRev42 s2_43 s2_42 rfl rfl qStep42.1 check2_42 n hlt h43
  have h41 : 615 < n → OMA.S_oeis_a380414.inner n (n - 615) ∈ s2_41 := fun hlt =>
    checkChunk_true_spec 615 15 qChunk41 qRev41 s2_42 s2_41 rfl rfl qStep41.1 check2_41 n hlt h42
  have h40 : 600 < n → OMA.S_oeis_a380414.inner n (n - 600) ∈ s2_40 := fun hlt =>
    checkChunk_true_spec 600 15 qChunk40 qRev40 s2_41 s2_40 rfl rfl qStep40.1 check2_40 n hlt h41
  have h39 : 585 < n → OMA.S_oeis_a380414.inner n (n - 585) ∈ s2_39 := fun hlt =>
    checkChunk_true_spec 585 15 qChunk39 qRev39 s2_40 s2_39 rfl rfl qStep39.1 check2_39 n hlt h40
  have h38 : 570 < n → OMA.S_oeis_a380414.inner n (n - 570) ∈ s2_38 := fun hlt =>
    checkChunk_true_spec 570 15 qChunk38 qRev38 s2_39 s2_38 rfl rfl qStep38.1 check2_38 n hlt h39
  have h37 : 555 < n → OMA.S_oeis_a380414.inner n (n - 555) ∈ s2_37 := fun hlt =>
    checkChunk_true_spec 555 15 qChunk37 qRev37 s2_38 s2_37 rfl rfl qStep37.1 check2_37 n hlt h38
  have h36 : 540 < n → OMA.S_oeis_a380414.inner n (n - 540) ∈ s2_36 := fun hlt =>
    checkChunk_true_spec 540 15 qChunk36 qRev36 s2_37 s2_36 rfl rfl qStep36.1 check2_36 n hlt h37
  have h35 : 525 < n → OMA.S_oeis_a380414.inner n (n - 525) ∈ s2_35 := fun hlt =>
    checkChunk_true_spec 525 15 qChunk35 qRev35 s2_36 s2_35 rfl rfl qStep35.1 check2_35 n hlt h36
  have h34 : 510 < n → OMA.S_oeis_a380414.inner n (n - 510) ∈ s2_34 := fun hlt =>
    checkChunk_true_spec 510 15 qChunk34 qRev34 s2_35 s2_34 rfl rfl qStep34.1 check2_34 n hlt h35
  have h33 : 495 < n → OMA.S_oeis_a380414.inner n (n - 495) ∈ s2_33 := fun hlt =>
    checkChunk_true_spec 495 15 qChunk33 qRev33 s2_34 s2_33 rfl rfl qStep33.1 check2_33 n hlt h34
  have h32 : 480 < n → OMA.S_oeis_a380414.inner n (n - 480) ∈ s2_32 := fun hlt =>
    checkChunk_true_spec 480 15 qChunk32 qRev32 s2_33 s2_32 rfl rfl qStep32.1 check2_32 n hlt h33
  have h31 : 465 < n → OMA.S_oeis_a380414.inner n (n - 465) ∈ s2_31 := fun hlt =>
    checkChunk_true_spec 465 15 qChunk31 qRev31 s2_32 s2_31 rfl rfl qStep31.1 check2_31 n hlt h32
  have h30 : 450 < n → OMA.S_oeis_a380414.inner n (n - 450) ∈ s2_30 := fun hlt =>
    checkChunk_true_spec 450 15 qChunk30 qRev30 s2_31 s2_30 rfl rfl qStep30.1 check2_30 n hlt h31
  have h29 : 435 < n → OMA.S_oeis_a380414.inner n (n - 435) ∈ s2_29 := fun hlt =>
    checkChunk_true_spec 435 15 qChunk29 qRev29 s2_30 s2_29 rfl rfl qStep29.1 check2_29 n hlt h30
  have h28 : 420 < n → OMA.S_oeis_a380414.inner n (n - 420) ∈ s2_28 := fun hlt =>
    checkChunk_true_spec 420 15 qChunk28 qRev28 s2_29 s2_28 rfl rfl qStep28.1 check2_28 n hlt h29
  have h27 : 405 < n → OMA.S_oeis_a380414.inner n (n - 405) ∈ s2_27 := fun hlt =>
    checkChunk_true_spec 405 15 qChunk27 qRev27 s2_28 s2_27 rfl rfl qStep27.1 check2_27 n hlt h28
  have h26 : 390 < n → OMA.S_oeis_a380414.inner n (n - 390) ∈ s2_26 := fun hlt =>
    checkChunk_true_spec 390 15 qChunk26 qRev26 s2_27 s2_26 rfl rfl qStep26.1 check2_26 n hlt h27
  have h25 : 375 < n → OMA.S_oeis_a380414.inner n (n - 375) ∈ s2_25 := fun hlt =>
    checkChunk_true_spec 375 15 qChunk25 qRev25 s2_26 s2_25 rfl rfl qStep25.1 check2_25 n hlt h26
  have h24 : 360 < n → OMA.S_oeis_a380414.inner n (n - 360) ∈ s2_24 := fun hlt =>
    checkChunk_true_spec 360 15 qChunk24 qRev24 s2_25 s2_24 rfl rfl qStep24.1 check2_24 n hlt h25
  have h23 : 345 < n → OMA.S_oeis_a380414.inner n (n - 345) ∈ s2_23 := fun hlt =>
    checkChunk_true_spec 345 15 qChunk23 qRev23 s2_24 s2_23 rfl rfl qStep23.1 check2_23 n hlt h24
  have h22 : 330 < n → OMA.S_oeis_a380414.inner n (n - 330) ∈ s2_22 := fun hlt =>
    checkChunk_true_spec 330 15 qChunk22 qRev22 s2_23 s2_22 rfl rfl qStep22.1 check2_22 n hlt h23
  have h21 : 315 < n → OMA.S_oeis_a380414.inner n (n - 315) ∈ s2_21 := fun hlt =>
    checkChunk_true_spec 315 15 qChunk21 qRev21 s2_22 s2_21 rfl rfl qStep21.1 check2_21 n hlt h22
  have h20 : 300 < n → OMA.S_oeis_a380414.inner n (n - 300) ∈ s2_20 := fun hlt =>
    checkChunk_true_spec 300 15 qChunk20 qRev20 s2_21 s2_20 rfl rfl qStep20.1 check2_20 n hlt h21
  have h19 : 285 < n → OMA.S_oeis_a380414.inner n (n - 285) ∈ s2_19 := fun hlt =>
    checkChunk_true_spec 285 15 qChunk19 qRev19 s2_20 s2_19 rfl rfl qStep19.1 check2_19 n hlt h20
  have h18 : 270 < n → OMA.S_oeis_a380414.inner n (n - 270) ∈ s2_18 := fun hlt =>
    checkChunk_true_spec 270 15 qChunk18 qRev18 s2_19 s2_18 rfl rfl qStep18.1 check2_18 n hlt h19
  have h17 : 255 < n → OMA.S_oeis_a380414.inner n (n - 255) ∈ s2_17 := fun hlt =>
    checkChunk_true_spec 255 15 qChunk17 qRev17 s2_18 s2_17 rfl rfl qStep17.1 check2_17 n hlt h18
  have h16 : 240 < n → OMA.S_oeis_a380414.inner n (n - 240) ∈ s2_16 := fun hlt =>
    checkChunk_true_spec 240 15 qChunk16 qRev16 s2_17 s2_16 rfl rfl qStep16.1 check2_16 n hlt h17
  have h15 : 225 < n → OMA.S_oeis_a380414.inner n (n - 225) ∈ s2_15 := fun hlt =>
    checkChunk_true_spec 225 15 qChunk15 qRev15 s2_16 s2_15 rfl rfl qStep15.1 check2_15 n hlt h16
  have h14 : 210 < n → OMA.S_oeis_a380414.inner n (n - 210) ∈ s2_14 := fun hlt =>
    checkChunk_true_spec 210 15 qChunk14 qRev14 s2_15 s2_14 rfl rfl qStep14.1 check2_14 n hlt h15
  have h13 : 195 < n → OMA.S_oeis_a380414.inner n (n - 195) ∈ s2_13 := fun hlt =>
    checkChunk_true_spec 195 15 qChunk13 qRev13 s2_14 s2_13 rfl rfl qStep13.1 check2_13 n hlt h14
  have h12 : 180 < n → OMA.S_oeis_a380414.inner n (n - 180) ∈ s2_12 := fun hlt =>
    checkChunk_true_spec 180 15 qChunk12 qRev12 s2_13 s2_12 rfl rfl qStep12.1 check2_12 n hlt h13
  have h11 : 165 < n → OMA.S_oeis_a380414.inner n (n - 165) ∈ s2_11 := fun hlt =>
    checkChunk_true_spec 165 15 qChunk11 qRev11 s2_12 s2_11 rfl rfl qStep11.1 check2_11 n hlt h12
  have h10 : 150 < n → OMA.S_oeis_a380414.inner n (n - 150) ∈ s2_10 := fun hlt =>
    checkChunk_true_spec 150 15 qChunk10 qRev10 s2_11 s2_10 rfl rfl qStep10.1 check2_10 n hlt h11
  have h9 : 135 < n → OMA.S_oeis_a380414.inner n (n - 135) ∈ s2_9 := fun hlt =>
    checkChunk_true_spec 135 15 qChunk9 qRev9 s2_10 s2_9 rfl rfl qStep9.1 check2_9 n hlt h10
  have h8 : 120 < n → OMA.S_oeis_a380414.inner n (n - 120) ∈ s2_8 := fun hlt =>
    checkChunk_true_spec 120 15 qChunk8 qRev8 s2_9 s2_8 rfl rfl qStep8.1 check2_8 n hlt h9
  have h7 : 105 < n → OMA.S_oeis_a380414.inner n (n - 105) ∈ s2_7 := fun hlt =>
    checkChunk_true_spec 105 15 qChunk7 qRev7 s2_8 s2_7 rfl rfl qStep7.1 check2_7 n hlt h8
  have h6 : 90 < n → OMA.S_oeis_a380414.inner n (n - 90) ∈ s2_6 := fun hlt =>
    checkChunk_true_spec 90 15 qChunk6 qRev6 s2_7 s2_6 rfl rfl qStep6.1 check2_6 n hlt h7
  have h5 : 75 < n → OMA.S_oeis_a380414.inner n (n - 75) ∈ s2_5 := fun hlt =>
    checkChunk_true_spec 75 15 qChunk5 qRev5 s2_6 s2_5 rfl rfl qStep5.1 check2_5 n hlt h6
  have h4 : 60 < n → OMA.S_oeis_a380414.inner n (n - 60) ∈ s2_4 := fun hlt =>
    checkChunk_true_spec 60 15 qChunk4 qRev4 s2_5 s2_4 rfl rfl qStep4.1 check2_4 n hlt h5
  have h3 : 45 < n → OMA.S_oeis_a380414.inner n (n - 45) ∈ s2_3 := fun hlt =>
    checkChunk_true_spec 45 15 qChunk3 qRev3 s2_4 s2_3 rfl rfl qStep3.1 check2_3 n hlt h4
  have h2 : 30 < n → OMA.S_oeis_a380414.inner n (n - 30) ∈ s2_2 := fun hlt =>
    checkChunk_true_spec 30 15 qChunk2 qRev2 s2_3 s2_2 rfl rfl qStep2.1 check2_2 n hlt h3
  have h1 : 15 < n → OMA.S_oeis_a380414.inner n (n - 15) ∈ s2_1 := fun hlt =>
    checkChunk_true_spec 15 15 qChunk1 qRev1 s2_2 s2_1 rfl rfl qStep1.1 check2_1 n hlt h2
  have h0 : 0 < n → OMA.S_oeis_a380414.inner n (n - 0) ∈ s2_0 := fun hlt =>
    checkChunk_true_spec 0 15 qChunk0 qRev0 s2_1 s2_0 rfl rfl qStep0.1 check2_0 n hlt h1
  simpa [OMA.S_oeis_a380414.a, s2_0] using h0 (by omega)

end OMA.P_oeis_a380414_H2

theorem OMA.solution : OMA.R_oeis_a380414_R2.H2 := by
  intro n h1 hlt
  by_cases h1110 : 1110 ≤ n
  · have ha4 : OMA.S_oeis_a380414.a n = 4 := OMA.P_oeis_a380414_H2.chain1 n h1110 hlt
    exact ⟨by rw [ha4]; decide, fun _ => ha4⟩
  · have hmem : OMA.S_oeis_a380414.a n ∈ ([1, 2, 4, 6, 8] : List ℕ) :=
      OMA.P_oeis_a380414_H2.chain2 n h1 (by omega)
    refine ⟨?_, fun h => absurd h h1110⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h <;> rw [h] <;> decide
