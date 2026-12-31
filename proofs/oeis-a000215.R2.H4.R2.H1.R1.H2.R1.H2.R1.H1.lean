import OMAReductions.R_oeis_a000215_R2_H4_R2_H1_R1_H2_R1_H2_R1

namespace OMA.P_oeis_a000215_s1200

private def isPrimeAux (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeAux n (d + 1) fuel

private def isPrimeB (n : ℕ) : Bool :=
  if n < 2 then false else isPrimeAux n 2 n

private theorem isPrimeAux_iff (n : ℕ) : ∀ fuel d, 2 ≤ d → n ≤ d + fuel →
    (isPrimeAux n d fuel = true ↔ ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n)
  | 0, d, hd, hle => by
    simp only [isPrimeAux, true_iff]
    intro k hk hkk _
    have : d * d ≤ k * k := Nat.mul_le_mul hk hk
    nlinarith
  | fuel + 1, d, hd, hle => by
    simp only [isPrimeAux]
    by_cases hgt : d * d > n
    · simp only [hgt, ↓reduceIte, true_iff]
      intro k hk hkk _
      have : d * d ≤ k * k := Nat.mul_le_mul hk hk
      omega
    · simp only [hgt, ↓reduceIte]
      by_cases hdvd : n % d = 0
      · simp only [hdvd, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hall
        exact hall d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero hdvd)
      · have hbeq : (n % d == 0) = false := beq_false_of_ne hdvd
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [isPrimeAux_iff n fuel (d + 1) (by omega) (by omega)]
        constructor
        · intro h k hk hkk hkd
          rcases eq_or_lt_of_le hk with rfl | hlt
          · exact hdvd (Nat.mod_eq_zero_of_dvd hkd)
          · exact h k (by omega) hkk hkd
        · intro h k hk hkk hkd
          exact h k (by omega) hkk hkd

private theorem isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  unfold isPrimeB
  by_cases h2 : n < 2
  · simp only [h2, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hp
    have := hp.two_le
    omega
  · simp only [h2, ↓reduceIte]
    rw [isPrimeAux_iff n n 2 (by omega) (by omega)]
    rw [Nat.prime_def_lt']
    constructor
    · intro h
      refine ⟨by omega, fun m hm hlt hdvd => ?_⟩
      rcases hdvd with ⟨r, hr⟩
      by_cases hmm : m * m ≤ n
      · exact h m hm hmm ⟨r, hr⟩
      · have hrm : r < m := by nlinarith
        have hr2 : 2 ≤ r := by nlinarith
        have hrr : r * r ≤ n := by nlinarith
        exact h r hr2 hrr ⟨m, by linarith⟩
    · rintro ⟨_, h⟩ k hk hkk hdvd
      have hlt : k < n := by nlinarith
      exact h k hk hlt hdvd

private def pow2Mod (e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
    if e == 0 then 1 % m
    else
      let half := pow2Mod (e / 2) m fuel
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * 2) % m else sq

private theorem pow2Mod_eq (m : ℕ) : ∀ fuel e, e < 2 ^ fuel → pow2Mod e m fuel = 2 ^ e % m
  | 0, e, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [pow2Mod]
  | fuel + 1, e, he => by
    simp only [pow2Mod]
    by_cases he0 : e = 0
    · subst he0; simp
    · have hbeq0 : (e == 0) = false := beq_false_of_ne he0
      simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
      have hhalf_lt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      rw [pow2Mod_eq m fuel (e / 2) hhalf_lt]
      have hsq : (2 ^ (e / 2) % m * (2 ^ (e / 2) % m)) % m = 2 ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      rw [hsq]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        rw [Nat.mod_mul_mod, ← pow_succ]
        have hexp : 2 * (e / 2) + 1 = e := by omega
        rw [hexp]
      · have hbeq1 : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hbeq1, Bool.false_eq_true, ↓reduceIte]
        have hexp : 2 * (e / 2) = e := by omega
        rw [hexp]

private def pow2Mod16 (e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
    if e == 0 then 1 % m
    else
      let q := pow2Mod16 (e / 16) m fuel
      let q2 := (q * q) % m
      let q4 := (q2 * q2) % m
      let q8 := (q4 * q4) % m
      let q16 := (q8 * q8) % m
      (q16 * (1 <<< (e % 16))) % m

private theorem pow2Mod16_eq (m : ℕ) : ∀ fuel e, e < 16 ^ fuel → pow2Mod16 e m fuel = 2 ^ e % m
  | 0, e, he => by
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp [pow2Mod16]
  | fuel + 1, e, he => by
    simp only [pow2Mod16]
    by_cases he0 : e = 0
    · subst he0; simp
    · have hbeq0 : (e == 0) = false := beq_false_of_ne he0
      simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
      have hq_lt : e / 16 < 16 ^ fuel := by
        rw [pow_succ] at he
        omega
      rw [pow2Mod16_eq m fuel (e / 16) hq_lt]
      have h2 : (2 ^ (e / 16) % m * (2 ^ (e / 16) % m)) % m = 2 ^ (2 * (e / 16)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      have h4 : (2 ^ (2 * (e / 16)) % m * (2 ^ (2 * (e / 16)) % m)) % m = 2 ^ (4 * (e / 16)) % m := by
        rw [← Nat.mul_mod, ← pow_add]
        congr 2; ring
      have h8 : (2 ^ (4 * (e / 16)) % m * (2 ^ (4 * (e / 16)) % m)) % m = 2 ^ (8 * (e / 16)) % m := by
        rw [← Nat.mul_mod, ← pow_add]
        congr 2; ring
      have h16 : (2 ^ (8 * (e / 16)) % m * (2 ^ (8 * (e / 16)) % m)) % m = 2 ^ (16 * (e / 16)) % m := by
        rw [← Nat.mul_mod, ← pow_add]
        congr 2; ring
      rw [h2, h4, h8, h16, Nat.shiftLeft_eq, one_mul, Nat.mod_mul_mod, ← pow_add]
      have hexp : 16 * (e / 16) + e % 16 = e := Nat.div_add_mod e 16
      rw [hexp]

private theorem dvd_mod_eq_one (n m : ℕ) (hm : 1 < m) (hdvd : m ∣ 2 ^ n - 1) :
    2 ^ n % m = 1 := by
  rcases hdvd with ⟨t, ht⟩
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have heq : 2 ^ n = m * t + 1 := by omega
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]

private theorem not_dvd_of_pow2Mod16 (n : ℕ) (hn3 : 3 ≤ n) (hnlt : n < 16 ^ 6)
    (hbad : pow2Mod16 n (n - 1) 6 ≠ 1 ∨ pow2Mod16 n (n + 1) 6 ≠ 1 ∨
      pow2Mod16 n (n * n + 1) 6 ≠ 1) : ¬ n ^ 4 - 1 ∣ 2 ^ n - 1 := by
  intro hdvd
  have hn1 : 1 ≤ n := by omega
  have hn4 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
  have hsub : (n - 1) * (n + 1) * (n * n + 1) = n ^ 4 - 1 := by
    zify [hn1, hn4]
    ring
  rcases hbad with h1 | h2 | h3
  · apply h1
    rw [pow2Mod16_eq (n - 1) 6 n hnlt]
    apply dvd_mod_eq_one n (n - 1) (by omega)
    refine dvd_trans ?_ hdvd
    exact ⟨(n + 1) * (n * n + 1), by rw [← hsub]; ring⟩
  · apply h2
    rw [pow2Mod16_eq (n + 1) 6 n hnlt]
    apply dvd_mod_eq_one n (n + 1) (by omega)
    refine dvd_trans ?_ hdvd
    exact ⟨(n - 1) * (n * n + 1), by rw [← hsub]; ring⟩
  · apply h3
    rw [pow2Mod16_eq (n * n + 1) 6 n hnlt]
    apply dvd_mod_eq_one n (n * n + 1) (by nlinarith)
    refine dvd_trans ?_ hdvd
    exact ⟨(n - 1) * (n + 1), by rw [← hsub]; ring⟩

private def smallPrimeKill (n r d : ℕ) : Bool :=
  let x := n % r
  let x2 := (x * x) % r
  (x2 * x2) % r == 1 && n % d != 0

private def checkOrdAux (r : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | k + 1 => pow2Mod k r 6 != 1 && checkOrdAux r k

private theorem checkOrdAux_sound (r : ℕ) : ∀ d, d ≤ 64 → checkOrdAux r d = true →
    ∀ k, k < d → k ≠ 0 → 2 ^ k % r ≠ 1
  | 0, _, _, _, hk, _ => by omega
  | 1, _, _, _, hk, hk0 => by omega
  | m + 2, hd, h, k, hk, hk0 => by
    simp only [checkOrdAux, Bool.and_eq_true, bne_iff_ne] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · rw [← pow2Mod_eq r 6 (m + 1) (by omega)]
      exact h.1
    · exact checkOrdAux_sound r (m + 1) (by omega) h.2 k hlt hk0

private def validSmallPair (p : ℕ × ℕ) : Bool :=
  decide (1 < p.1) && decide (0 < p.2) && decide (p.2 < 64) &&
    (pow2Mod p.2 p.1 6 == 1) && checkOrdAux p.1 p.2

private theorem not_dvd_of_smallPrimeKill (n r d : ℕ) (hn1 : 1 ≤ n)
    (hvp : validSmallPair (r, d) = true) (hkill : smallPrimeKill n r d = true) :
    ¬ n ^ 4 - 1 ∣ 2 ^ n - 1 := by
  unfold validSmallPair at hvp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvp
  rcases hvp with ⟨⟨⟨⟨hr, hd⟩, hd64⟩, hordp⟩, hminp⟩
  have hord : 2 ^ d % r = 1 := by
    rw [← pow2Mod_eq r 6 d (by omega)]
    exact hordp
  have hmin : ∀ k < d, k ≠ 0 → 2 ^ k % r ≠ 1 := checkOrdAux_sound r d (by omega) hminp
  intro hdvd
  unfold smallPrimeKill at hkill
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hkill
  rcases hkill with ⟨h4, hnd⟩
  have hn4mod : n ^ 4 % r = 1 := by
    have h1 : n ^ 4 = (n * n) * (n * n) := by ring
    rw [h1, Nat.mul_mod]
    have h2 : (n * n) % r = ((n % r) * (n % r)) % r := Nat.mul_mod n n r
    rw [h2]
    exact h4
  have hr_dvd4 : r ∣ n ^ 4 - 1 := by
    have hpos4 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
    have hdiv : n ^ 4 = r * (n ^ 4 / r) + n ^ 4 % r := (Nat.div_add_mod (n ^ 4) r).symm
    exact ⟨n ^ 4 / r, by omega⟩
  have h2n : 2 ^ n % r = 1 := dvd_mod_eq_one n r hr (dvd_trans hr_dvd4 hdvd)
  have h2rem : 2 ^ (n % d) % r = 1 := by
    have hsplit : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
    rw [hsplit, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hord, one_pow,
      Nat.mod_eq_of_lt hr, one_mul, Nat.mod_mod] at h2n
    exact h2n
  exact hmin (n % d) (Nat.mod_lt n hd) hnd h2rem

private def smallPrimes : List (ℕ × ℕ) :=
  [(13, 12), (7, 3), (17, 8), (11, 10), (29, 28), (37, 36), (19, 18), (41, 20),
   (23, 11), (53, 52), (61, 60), (31, 5), (73, 9), (43, 14), (89, 11), (47, 23)]

private theorem h_smallPrimes_ok : smallPrimes.all validSmallPair = true := by decide

private def anySmallKill (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | p :: ps => smallPrimeKill n p.1 p.2 || anySmallKill n ps

private theorem anySmallKill_sound (n : ℕ) (hn1 : 1 ≤ n) : ∀ ps,
    ps.all validSmallPair = true → anySmallKill n ps = true → ¬ n ^ 4 - 1 ∣ 2 ^ n - 1
  | [], _, h => by simp [anySmallKill] at h
  | p :: ps, hall, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [anySmallKill, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact not_dvd_of_smallPrimeKill n p.1 p.2 hn1 hall.1 h1
    · exact anySmallKill_sound n hn1 ps hall.2 h2

private def badN (n : ℕ) : Bool :=
  anySmallKill n smallPrimes ||
    (pow2Mod16 n (n - 1) 6 != 1 || pow2Mod16 n (n + 1) 6 != 1 || pow2Mod16 n (n * n + 1) 6 != 1)

private theorem badN_sound (n : ℕ) (hn3 : 3 ≤ n) (hnlt : n < 16 ^ 6) (hbad : badN n = true) :
    ¬ n ^ 4 - 1 ∣ 2 ^ n - 1 := by
  unfold badN at hbad
  simp only [Bool.or_eq_true, bne_iff_ne] at hbad
  rcases hbad with hsmall | ((h1 | h2) | h3)
  · exact anySmallKill_sound n (by omega) smallPrimes h_smallPrimes_ok hsmall
  · exact not_dvd_of_pow2Mod16 n hn3 hnlt (Or.inl h1)
  · exact not_dvd_of_pow2Mod16 n hn3 hnlt (Or.inr (Or.inl h2))
  · exact not_dvd_of_pow2Mod16 n hn3 hnlt (Or.inr (Or.inr h3))

private def primeMask : ℕ :=
  136654109761630856983105233340549790672319768750815193820921612339565241445679313124807791101248951508290710158220081975066218653531451536804080000791390744857357728385669274051536574391815745889151074209668407671000377880850113218096499788908515145702606510159901823745536214713388887987684380227441084933824133256379597515893427059585269275090120232562993320

private def checkMaskTree (hi lo : ℕ) : ℕ → Bool
  | 0 => if lo > hi then true else if lo != 2 && isPrimeB lo then primeMask.testBit lo else true
  | d + 1 =>
    if lo > hi then true
    else checkMaskTree hi lo d && checkMaskTree hi (lo + 2 ^ d) d

private theorem checkMaskTree_sound (hi : ℕ) : ∀ d lo, checkMaskTree hi lo d = true →
    ∀ p, lo ≤ p → p < lo + 2 ^ d → p ≤ hi → p.Prime → p ≠ 2 → primeMask.testBit p = true
  | 0, lo, h, p, hlo, hhi, hphi, hp, hp2 => by
    have : p = lo := by omega
    subst this
    have hnotgt : ¬ p > hi := by omega
    have hpb : isPrimeB p = true := (isPrimeB_iff p).mpr hp
    have hne : (p != 2) = true := bne_iff_ne.mpr hp2
    simpa [checkMaskTree, hnotgt, hpb, hne] using h
  | d + 1, lo, h, p, hlo, hhi, hphi, hp, hp2 => by
    simp only [checkMaskTree] at h
    have hnotgt : ¬ lo > hi := by omega
    simp only [hnotgt, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : p < lo + 2 ^ d
    · exact checkMaskTree_sound hi d lo h.1 p hlo hlt hphi hp hp2
    · exact checkMaskTree_sound hi d (lo + 2 ^ d) h.2 p (by omega)
        (by rw [pow_succ] at hhi; omega) hphi hp hp2

private theorem h_mask : checkMaskTree 1200 0 11 = true := by decide

private def bigPrimeFacAux (n d : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 =>
    if d * d > n then n
    else if n % d == 0 then bigPrimeFacAux (n / d) d fuel
    else bigPrimeFacAux n (d + 1) fuel

private def bigPrimeFac (s : ℕ) : ℕ :=
  bigPrimeFacAux s 2 45

private def checkOddPTree (s hi klo : ℕ) : ℕ → Bool
  | 0 =>
    let p := 2 * klo + 1
    if decide (p ≤ hi) && primeMask.testBit p then badN (4 * s * p) else true
  | d + 1 =>
    if 2 * klo + 1 > hi then true
    else checkOddPTree s hi klo d && checkOddPTree s hi (klo + 2 ^ d) d

private theorem checkOddPTree_sound (s hi : ℕ) : ∀ d klo, checkOddPTree s hi klo d = true →
    ∀ k, klo ≤ k → k < klo + 2 ^ d → 2 * k + 1 ≤ hi → primeMask.testBit (2 * k + 1) = true →
      badN (4 * s * (2 * k + 1)) = true
  | 0, klo, h, k, hlo, hhi, hphi, hbit => by
    have : k = klo := by omega
    subst this
    simpa [checkOddPTree, hphi, hbit] using h
  | d + 1, klo, h, k, hlo, hhi, hphi, hbit => by
    simp only [checkOddPTree] at h
    have hnotgt : ¬ 2 * klo + 1 > hi := by omega
    simp only [hnotgt, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : k < klo + 2 ^ d
    · exact checkOddPTree_sound s hi d klo h.1 k hlo hlt hphi hbit
    · exact checkOddPTree_sound s hi d (klo + 2 ^ d) h.2 k (by omega)
        (by rw [pow_succ] at hhi; omega) hphi hbit

private def checkS (s : ℕ) : Bool :=
  let q := bigPrimeFac s
  isPrimeB q && (s % q == 0) && checkOddPTree s s (q / 2) 10

private theorem checkS_sound (s p : ℕ) (hhi : s ≤ 1200) (hp : p.Prime) (hp2 : p ≠ 2)
    (hps : p ≤ s) (hmax : ∀ q : ℕ, q.Prime → q ∣ 4 * s * p → q ≤ p)
    (hchk : checkS s = true) : ¬ (4 * s * p) ^ 4 - 1 ∣ 2 ^ (4 * s * p) - 1 := by
  unfold checkS at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hqpb, hqmod⟩, hcp⟩
  set q := bigPrimeFac s
  have hqp : q.Prime := (isPrimeB_iff q).mp hqpb
  have hqdvd : q ∣ 4 * s * p := by
    have hqs : q ∣ s := Nat.dvd_of_mod_eq_zero hqmod
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqs 4) p
  have hqp_le : q ≤ p := hmax q hqp hqdvd
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hp2
    · exact hodd
  have hp_eq : p = 2 * (p / 2) + 1 := by omega
  have hbit : primeMask.testBit p = true :=
    checkMaskTree_sound 1200 11 0 h_mask p (Nat.zero_le _) (by omega) (by omega) hp hp2
  have hbad : badN (4 * s * p) = true := by
    have h := checkOddPTree_sound s s 10 (q / 2) hcp (p / 2) (by omega) (by omega)
      (by omega) (by rw [← hp_eq]; exact hbit)
    rw [← hp_eq] at h
    exact h
  have hn3 : 3 ≤ 4 * s * p := by
    have := hp.two_le
    nlinarith
  have hnlt : 4 * s * p < 16 ^ 6 := by nlinarith
  exact badN_sound (4 * s * p) hn3 hnlt hbad

private def checkSTree (hi lo : ℕ) : ℕ → Bool
  | 0 => if lo > hi then true else checkS lo
  | d + 1 =>
    if lo > hi then true
    else checkSTree hi lo d && checkSTree hi (lo + 2 ^ d) d

private theorem checkSTree_sound (hi : ℕ) : ∀ d lo, checkSTree hi lo d = true →
    ∀ s, lo ≤ s → s < lo + 2 ^ d → s ≤ hi → checkS s = true
  | 0, lo, h, s, hlo, hhi, hshi => by
    have : s = lo := by omega
    subst this
    have hnotgt : ¬ s > hi := by omega
    simpa [checkSTree, hnotgt] using h
  | d + 1, lo, h, s, hlo, hhi, hshi => by
    simp only [checkSTree] at h
    have hnotgt : ¬ lo > hi := by omega
    simp only [hnotgt, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : s < lo + 2 ^ d
    · exact checkSTree_sound hi d lo h.1 s hlo hlt hshi
    · exact checkSTree_sound hi d (lo + 2 ^ d) h.2 s (by omega)
        (by rw [pow_succ] at hhi; omega) hshi

private theorem h_chk01 : checkSTree 1200 601 4 = true := by decide
private theorem h_chk02 : checkSTree 1200 617 4 = true := by decide
private theorem h_chk03 : checkSTree 1200 633 4 = true := by decide
private theorem h_chk04 : checkSTree 1200 649 4 = true := by decide
private theorem h_chk05 : checkSTree 1200 665 4 = true := by decide
private theorem h_chk06 : checkSTree 1200 681 4 = true := by decide
private theorem h_chk07 : checkSTree 1200 697 4 = true := by decide
private theorem h_chk08 : checkSTree 1200 713 4 = true := by decide
private theorem h_chk09 : checkSTree 1200 729 4 = true := by decide
private theorem h_chk10 : checkSTree 1200 745 4 = true := by decide
private theorem h_chk11 : checkSTree 1200 761 4 = true := by decide
private theorem h_chk12 : checkSTree 1200 777 4 = true := by decide
private theorem h_chk13 : checkSTree 1200 793 4 = true := by decide
private theorem h_chk14 : checkSTree 1200 809 4 = true := by decide
private theorem h_chk15 : checkSTree 1200 825 4 = true := by decide
private theorem h_chk16 : checkSTree 1200 841 4 = true := by decide
private theorem h_chk17 : checkSTree 1200 857 4 = true := by decide
private theorem h_chk18 : checkSTree 1200 873 4 = true := by decide
private theorem h_chk19 : checkSTree 1200 889 4 = true := by decide
private theorem h_chk20 : checkSTree 1200 905 4 = true := by decide
private theorem h_chk21 : checkSTree 1200 921 4 = true := by decide
private theorem h_chk22 : checkSTree 1200 937 4 = true := by decide
private theorem h_chk23 : checkSTree 1200 953 4 = true := by decide
private theorem h_chk24 : checkSTree 1200 969 4 = true := by decide
private theorem h_chk25 : checkSTree 1200 985 4 = true := by decide
private theorem h_chk26 : checkSTree 1200 1001 4 = true := by decide
private theorem h_chk27 : checkSTree 1200 1017 4 = true := by decide
private theorem h_chk28 : checkSTree 1200 1033 4 = true := by decide
private theorem h_chk29 : checkSTree 1200 1049 4 = true := by decide
private theorem h_chk30 : checkSTree 1200 1065 4 = true := by decide
private theorem h_chk31 : checkSTree 1200 1081 4 = true := by decide
private theorem h_chk32 : checkSTree 1200 1097 4 = true := by decide
private theorem h_chk33 : checkSTree 1200 1113 4 = true := by decide
private theorem h_chk34 : checkSTree 1200 1129 4 = true := by decide
private theorem h_chk35 : checkSTree 1200 1145 4 = true := by decide
private theorem h_chk36 : checkSTree 1200 1161 4 = true := by decide
private theorem h_chk37 : checkSTree 1200 1177 4 = true := by decide
private theorem h_chk38 : checkSTree 1200 1193 4 = true := by decide

private theorem checkS_601_904 (s : ℕ) (hlo : 601 ≤ s) (hhi : s ≤ 904) : checkS s = true := by
  have hs1200 : s ≤ 1200 := by omega
  by_cases h1 : s < 617
  · exact checkSTree_sound 1200 4 601 h_chk01 s hlo h1 hs1200
  · by_cases h2 : s < 633
    · exact checkSTree_sound 1200 4 617 h_chk02 s (by omega) h2 hs1200
    · by_cases h3 : s < 649
      · exact checkSTree_sound 1200 4 633 h_chk03 s (by omega) h3 hs1200
      · by_cases h4 : s < 665
        · exact checkSTree_sound 1200 4 649 h_chk04 s (by omega) h4 hs1200
        · by_cases h5 : s < 681
          · exact checkSTree_sound 1200 4 665 h_chk05 s (by omega) h5 hs1200
          · by_cases h6 : s < 697
            · exact checkSTree_sound 1200 4 681 h_chk06 s (by omega) h6 hs1200
            · by_cases h7 : s < 713
              · exact checkSTree_sound 1200 4 697 h_chk07 s (by omega) h7 hs1200
              · by_cases h8 : s < 729
                · exact checkSTree_sound 1200 4 713 h_chk08 s (by omega) h8 hs1200
                · by_cases h9 : s < 745
                  · exact checkSTree_sound 1200 4 729 h_chk09 s (by omega) h9 hs1200
                  · by_cases h10 : s < 761
                    · exact checkSTree_sound 1200 4 745 h_chk10 s (by omega) h10 hs1200
                    · by_cases h11 : s < 777
                      · exact checkSTree_sound 1200 4 761 h_chk11 s (by omega) h11 hs1200
                      · by_cases h12 : s < 793
                        · exact checkSTree_sound 1200 4 777 h_chk12 s (by omega) h12 hs1200
                        · by_cases h13 : s < 809
                          · exact checkSTree_sound 1200 4 793 h_chk13 s (by omega) h13 hs1200
                          · by_cases h14 : s < 825
                            · exact checkSTree_sound 1200 4 809 h_chk14 s (by omega) h14 hs1200
                            · by_cases h15 : s < 841
                              · exact checkSTree_sound 1200 4 825 h_chk15 s (by omega) h15 hs1200
                              · by_cases h16 : s < 857
                                · exact checkSTree_sound 1200 4 841 h_chk16 s (by omega) h16 hs1200
                                · by_cases h17 : s < 873
                                  · exact checkSTree_sound 1200 4 857 h_chk17 s (by omega) h17 hs1200
                                  · by_cases h18 : s < 889
                                    · exact checkSTree_sound 1200 4 873 h_chk18 s (by omega) h18 hs1200
                                    · exact checkSTree_sound 1200 4 889 h_chk19 s (by omega) (by omega) hs1200

private theorem checkS_905_1200 (s : ℕ) (hlo : 905 ≤ s) (hhi : s ≤ 1200) : checkS s = true := by
  by_cases h1 : s < 921
  · exact checkSTree_sound 1200 4 905 h_chk20 s hlo h1 hhi
  · by_cases h2 : s < 937
    · exact checkSTree_sound 1200 4 921 h_chk21 s (by omega) h2 hhi
    · by_cases h3 : s < 953
      · exact checkSTree_sound 1200 4 937 h_chk22 s (by omega) h3 hhi
      · by_cases h4 : s < 969
        · exact checkSTree_sound 1200 4 953 h_chk23 s (by omega) h4 hhi
        · by_cases h5 : s < 985
          · exact checkSTree_sound 1200 4 969 h_chk24 s (by omega) h5 hhi
          · by_cases h6 : s < 1001
            · exact checkSTree_sound 1200 4 985 h_chk25 s (by omega) h6 hhi
            · by_cases h7 : s < 1017
              · exact checkSTree_sound 1200 4 1001 h_chk26 s (by omega) h7 hhi
              · by_cases h8 : s < 1033
                · exact checkSTree_sound 1200 4 1017 h_chk27 s (by omega) h8 hhi
                · by_cases h9 : s < 1049
                  · exact checkSTree_sound 1200 4 1033 h_chk28 s (by omega) h9 hhi
                  · by_cases h10 : s < 1065
                    · exact checkSTree_sound 1200 4 1049 h_chk29 s (by omega) h10 hhi
                    · by_cases h11 : s < 1081
                      · exact checkSTree_sound 1200 4 1065 h_chk30 s (by omega) h11 hhi
                      · by_cases h12 : s < 1097
                        · exact checkSTree_sound 1200 4 1081 h_chk31 s (by omega) h12 hhi
                        · by_cases h13 : s < 1113
                          · exact checkSTree_sound 1200 4 1097 h_chk32 s (by omega) h13 hhi
                          · by_cases h14 : s < 1129
                            · exact checkSTree_sound 1200 4 1113 h_chk33 s (by omega) h14 hhi
                            · by_cases h15 : s < 1145
                              · exact checkSTree_sound 1200 4 1129 h_chk34 s (by omega) h15 hhi
                              · by_cases h16 : s < 1161
                                · exact checkSTree_sound 1200 4 1145 h_chk35 s (by omega) h16 hhi
                                · by_cases h17 : s < 1177
                                  · exact checkSTree_sound 1200 4 1161 h_chk36 s (by omega) h17 hhi
                                  · by_cases h18 : s < 1193
                                    · exact checkSTree_sound 1200 4 1177 h_chk37 s (by omega) h18 hhi
                                    · exact checkSTree_sound 1200 4 1193 h_chk38 s (by omega) (by omega) hhi

theorem solve : OMA.R_oeis_a000215_R2_H4_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro s p hlo hhi _ hp hp2 hps hmax
  have hcs : checkS s = true := by
    by_cases h : s ≤ 904
    · exact checkS_601_904 s (by omega) h
    · exact checkS_905_1200 s (by omega) hhi
  exact checkS_sound s p hhi hp hp2 hps hmax hcs

end OMA.P_oeis_a000215_s1200

theorem OMA.solution : OMA.R_oeis_a000215_R2_H4_R2_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.P_oeis_a000215_s1200.solve
