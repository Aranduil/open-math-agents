import OMAReductions.R_oeis_a269230_R1_H1_R1

/-!
Proof of oeis-a269230.R1.H1.R1.H1: for every 1 <= n <= 500, there exists a prime q
with exactly n decimal zeros and q < 10^(n+3).

For each n we exhibit a prime q = a * 10^(n+2) + b * 10^k + 1 with 1 <= a, b <= 9
and ceil((n+3)/2) <= k <= n+1. Then q < 10^(n+3), (Nat.digits 10 q).count 0 = n
uniformly, and F = 10^k divides q - 1 with F^2 >= 10^(n+3) > q, so primality follows
from Pocklington's criterion using only the prime factors 2 and 5 of F and fast
base-10 modular exponentiation.
-/

namespace A269230H1Proof

private def cand (n a b k : ℕ) : ℕ :=
  a * 10 ^ (n + 2) + b * 10 ^ k + 1

private lemma cand_lt {n a b k : ℕ} (ha : a ≤ 9) (hb : b ≤ 9) (hk : k ≤ n + 1) :
    cand n a b k < 10 ^ (n + 3) := by
  unfold cand
  have h1 : 10 ^ k ≤ 10 ^ (n + 1) := Nat.pow_le_pow_right (by decide) hk
  have h2 : 10 ^ (n + 2) = 10 * 10 ^ (n + 1) := by ring
  have h3 : 10 ^ (n + 3) = 10 * 10 ^ (n + 2) := by ring
  have h4 : 1 ≤ 10 ^ (n + 1) := Nat.one_le_pow _ _ (by decide)
  have ha' : a * 10 ^ (n + 2) ≤ 9 * 10 ^ (n + 2) := Nat.mul_le_mul_right _ ha
  have hb' : b * 10 ^ k ≤ 9 * 10 ^ (n + 1) := Nat.mul_le_mul hb h1
  omega

private lemma digits_count_zero_mul_pow10 (x : ℕ) (hx : 0 < x) :
    ∀ m : ℕ, (Nat.digits 10 (x * 10 ^ m)).count 0 = (Nat.digits 10 x).count 0 + m
  | 0 => by simp
  | m + 1 => by
    have hpos : 0 < x * 10 ^ (m + 1) := by positivity
    rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) hpos]
    have hmul : x * 10 ^ (m + 1) = (x * 10 ^ m) * 10 := by ring
    rw [hmul, Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide : 0 < 10)]
    simp [digits_count_zero_mul_pow10 x hx m]
    omega

private lemma digits_count_zero_add_digit (x d : ℕ) (hx : 0 < x) (hd1 : 1 ≤ d) (hd9 : d ≤ 9) :
    (Nat.digits 10 (x * 10 + d)).count 0 = (Nat.digits 10 x).count 0 := by
  have hpos : 0 < x * 10 + d := by omega
  rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) hpos]
  have hmod : (x * 10 + d) % 10 = d := by omega
  have hdiv : (x * 10 + d) / 10 = x := by omega
  rw [hmod, hdiv]
  have hd0 : d ≠ 0 := by omega
  simp [hd0]

private lemma cand_count_zero {n a b k : ℕ}
    (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hb1 : 1 ≤ b) (hb9 : b ≤ 9)
    (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    (Nat.digits 10 (cand n a b k)).count 0 = n := by
  set r := n + 1 - k
  set s := k - 1
  have hsplit : cand n a b k = (((a * 10 ^ r) * 10 + b) * 10 ^ s) * 10 + 1 := by
    unfold cand
    have h1 : n + 2 = (r + 1) + (s + 1) := by omega
    have h2 : k = s + 1 := by omega
    rw [h1, h2]
    ring
  rw [hsplit]
  have hpos1 : 0 < a * 10 ^ r := by positivity
  have hpos2 : 0 < (a * 10 ^ r) * 10 + b := by omega
  have hpos3 : 0 < ((a * 10 ^ r) * 10 + b) * 10 ^ s := by positivity
  rw [digits_count_zero_add_digit _ 1 hpos3 (by omega) (by omega)]
  rw [digits_count_zero_mul_pow10 _ hpos2 s]
  rw [digits_count_zero_add_digit _ b hpos1 hb1 hb9]
  rw [digits_count_zero_mul_pow10 a (by omega) r]
  have ha_dig : Nat.digits 10 a = [a] := Nat.digits_of_lt 10 a (by omega) (by omega)
  have ha0 : a ≠ 0 := by omega
  rw [ha_dig]
  simp [ha0]
  omega

private def rep (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => rep f k (f x)

private def pow10Fast (m : ℕ) : ℕ :=
  let p100 := 10 ^ 100
  rep (fun z => z * p100) (m / 100) (10 ^ (m % 100))

private lemma rep_mul (B : ℕ) : ∀ r x : ℕ, rep (fun z => z * B) r x = x * B ^ r
  | 0, x => by simp [rep]
  | r + 1, x => by
    change rep (fun z => z * B) r (x * B) = _
    rw [rep_mul B r (x * B), pow_succ']
    ring

private lemma pow10Fast_eq (m : ℕ) : pow10Fast m = 10 ^ m := by
  dsimp only [pow10Fast]
  rw [rep_mul, ← pow_mul, ← pow_add]
  congr 1
  omega

private def pow10Mod (q x : ℕ) : ℕ :=
  let x2 := (x * x) % q
  let x4 := (x2 * x2) % q
  let x8 := (x4 * x4) % q
  (x8 * x2) % q

private def pow100Mod (q x : ℕ) : ℕ := rep (pow10Mod q) 10 (x % q)
private def pow1000Mod (q x : ℕ) : ℕ := rep (pow100Mod q) 10 (x % q)

private def iterPow10 (q x d : ℕ) : ℕ :=
  let x1 := rep (pow10Mod q) (d % 10) (x % q)
  let x2 := rep (pow100Mod q) ((d / 10) % 10) x1
  rep (pow1000Mod q) (d / 100) x2

private def powSmall (g q : ℕ) : ℕ → ℕ
  | 0 => 1 % q
  | e + 1 => (g * powSmall g q e) % q

private lemma powSmall_eq (g q : ℕ) : ∀ e : ℕ, powSmall g q e = g ^ e % q
  | 0 => by simp [powSmall]
  | e + 1 => by
    simp [powSmall, powSmall_eq g q e, pow_succ', Nat.mul_mod]

private lemma pow10Mod_eq (q x : ℕ) : pow10Mod q x = x ^ 10 % q := by
  dsimp only [pow10Mod]
  have h : x ^ 10 = (((x * x) * (x * x)) * ((x * x) * (x * x))) * (x * x) := by ring
  rw [h]
  simp only [Nat.mul_mod, Nat.mod_mod]

private lemma rep_pow (q B : ℕ) (f : ℕ → ℕ) (hf : ∀ y, f y = y ^ B % q) :
    ∀ r x : ℕ, rep f r (x % q) = x ^ (B ^ r) % q
  | 0, x => by simp [rep]
  | r + 1, x => by
    change rep f r (f (x % q)) = _
    rw [hf, ← Nat.pow_mod, rep_pow q B f hf r (x ^ B), ← pow_mul, ← pow_succ']

private lemma pow100Mod_eq (q x : ℕ) : pow100Mod q x = x ^ (10 ^ 10) % q :=
  rep_pow q 10 (pow10Mod q) (pow10Mod_eq q) 10 x

private lemma pow1000Mod_eq (q x : ℕ) : pow1000Mod q x = x ^ (10 ^ 100) % q := by
  have h := rep_pow q (10 ^ 10) (pow100Mod q) (pow100Mod_eq q) 10 x
  simpa only [pow1000Mod, ← pow_mul] using h

private lemma iterPow10_eq (q x d : ℕ) : iterPow10 q x d = x ^ (10 ^ d) % q := by
  dsimp only [iterPow10]
  rw [rep_pow q 10 (pow10Mod q) (pow10Mod_eq q) (d % 10) x]
  rw [rep_pow q (10 ^ 10) (pow100Mod q) (pow100Mod_eq q) ((d / 10) % 10) (x ^ (10 ^ (d % 10)))]
  rw [rep_pow q (10 ^ 100) (pow1000Mod q) (pow1000Mod_eq q) (d / 100)]
  congr 1
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 2
  omega

private def checkWitness (n a b k g : ℕ) : Bool :=
  if !(1 ≤ a && a ≤ 9 && 1 ≤ b && b ≤ 9 && 1 ≤ k && k ≤ n + 1 && n + 3 ≤ 2 * k) then false
  else
    let q := a * pow10Fast (n + 2) + b * pow10Fast k + 1
    let u := iterPow10 q (powSmall g q a) (n + 2 - k)
    let y := (u * powSmall g q b) % q
    let x := iterPow10 q y (k - 1)
    let x2 := (x * x) % q
    let x5 := (((x2 * x2) % q) * x) % q
    x5 == q - 1 && 1 ≤ x2 && Nat.gcd (x2 - 1) q == 1

private lemma pocklington_ten {q k m g : ℕ}
    (hq1 : 1 < q)
    (h10 : 10 * m = q - 1)
    (hdvd : 10 ^ k ∣ q - 1)
    (hsq : q < 10 ^ (2 * k))
    (hx5 : g ^ (5 * m) % q = q - 1)
    (hx2_ge : 1 ≤ g ^ (2 * m) % q)
    (hgcd : Nat.gcd (g ^ (2 * m) % q - 1) q = 1) :
    q.Prime := by
  by_contra hnp
  have hp : q.minFac.Prime := Nat.minFac_prime (by omega)
  have : Fact q.minFac.Prime := ⟨hp⟩
  set p := q.minFac
  have hp_dvd : p ∣ q := Nat.minFac_dvd q
  have hp_sq : p * p ≤ q := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hcast_q : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff q p).mpr hp_dvd
  have hcast_mod : ∀ t : ℕ, ((t % q : ℕ) : ZMod p) = (t : ZMod p) := by
    intro t
    have h := Nat.div_add_mod t q
    have hc := congrArg (fun z : ℕ => (z : ZMod p)) h
    simp only [Nat.cast_add, Nat.cast_mul, hcast_q, zero_mul, zero_add] at hc
    exact hc
  set u : ZMod p := (g : ZMod p)
  have hu5 : u ^ (5 * m) = -1 := by
    have h1 : ((g ^ (5 * m) % q : ℕ) : ZMod p) = ((q - 1 : ℕ) : ZMod p) := by rw [hx5]
    rw [hcast_mod, Nat.cast_pow] at h1
    have hqsub : ((q - 1 : ℕ) : ZMod p) + 1 = 0 := by
      have : (q - 1) + 1 = q := by omega
      exact_mod_cast (by rw [this]; exact hcast_q : (((q - 1) + 1 : ℕ) : ZMod p) = 0)
    rw [h1]
    exact eq_neg_of_add_eq_zero_left hqsub
  have hu10 : u ^ (q - 1) = 1 := by
    rw [← h10]
    have : 10 * m = 5 * m * 2 := by ring
    rw [this, pow_mul, hu5]
    norm_num
  have hu_ne : u ≠ 0 := by
    intro hz
    have hqpos : 0 < q - 1 := by omega
    rw [hz, zero_pow hqpos.ne'] at hu10
    exact zero_ne_one hu10
  have hfermat : u ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu_ne
  set d := orderOf u
  have hd_dvd_q : d ∣ q - 1 := orderOf_dvd_of_pow_eq_one hu10
  have hd_dvd_p : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hfermat
  obtain ⟨c, hc⟩ := hd_dvd_q
  have h2_not_dvd_c : ¬ (2 ∣ c) := by
    intro h2c
    obtain ⟨c', rfl⟩ := h2c
    have hd_dvd_5m : d ∣ 5 * m := by
      refine ⟨c', ?_⟩
      have hmul : 2 * (5 * m) = 2 * (d * c') := by
        calc 2 * (5 * m) = 10 * m := by ring
          _ = q - 1 := h10
          _ = d * (2 * c') := hc
          _ = 2 * (d * c') := by ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul
    obtain ⟨t, ht⟩ := hd_dvd_5m
    have hu5_one : u ^ (5 * m) = 1 := by
      rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
    rw [hu5] at hu5_one
    have htwo : (2 : ZMod p) = 0 := by
      have hadd : (1 : ZMod p) + (-1) = 0 := add_neg_cancel 1
      rw [hu5_one] at hadd
      simpa [one_add_one_eq_two] using hadd
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using htwo)
    have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    have h2q : 2 ∣ q := hpeq ▸ hp_dvd
    have h2qm1 : 2 ∣ q - 1 := ⟨5 * m, by omega⟩
    have h21 : 2 ∣ 1 := by
      have := Nat.dvd_sub h2q h2qm1
      have hsub : q - (q - 1) = 1 := by omega
      rwa [hsub] at this
    omega
  have h5_not_dvd_c : ¬ (5 ∣ c) := by
    intro h5c
    obtain ⟨c', rfl⟩ := h5c
    have hd_dvd_2m : d ∣ 2 * m := by
      refine ⟨c', ?_⟩
      have hmul : 5 * (2 * m) = 5 * (d * c') := by
        calc 5 * (2 * m) = 10 * m := by ring
          _ = q - 1 := h10
          _ = d * (5 * c') := hc
          _ = 5 * (d * c') := by ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) hmul
    obtain ⟨t, ht⟩ := hd_dvd_2m
    have hu2_one : u ^ (2 * m) = 1 := by
      rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
    have hcast2 : ((g ^ (2 * m) % q : ℕ) : ZMod p) = 1 := by
      rw [hcast_mod, Nat.cast_pow]
      exact hu2_one
    have hsub0 : (((g ^ (2 * m) % q - 1 : ℕ) : ZMod p)) = 0 := by
      have hadd : (g ^ (2 * m) % q - 1) + 1 = g ^ (2 * m) % q := by omega
      have hca : ((g ^ (2 * m) % q - 1 : ℕ) : ZMod p) + 1 = 1 := by
        have := congrArg (fun z : ℕ => (z : ZMod p)) hadd
        simp only [Nat.cast_add, Nat.cast_one] at this
        rw [this, hcast2]
      exact add_right_cancel (hca.trans (zero_add 1).symm)
    have hp_dvd_sub : p ∣ g ^ (2 * m) % q - 1 := (ZMod.natCast_eq_zero_iff _ p).mp hsub0
    have hp_dvd_gcd : p ∣ Nat.gcd (g ^ (2 * m) % q - 1) q := Nat.dvd_gcd hp_dvd_sub hp_dvd
    rw [hgcd] at hp_dvd_gcd
    have := Nat.le_of_dvd (by decide) hp_dvd_gcd
    have := hp.two_le
    omega
  have h2k_dvd_q : 2 ^ k ∣ q - 1 := dvd_trans (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) k) hdvd
  have h5k_dvd_q : 5 ^ k ∣ q - 1 := dvd_trans (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) k) hdvd
  have hcop2 : Nat.Coprime (2 ^ k) c :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr h2_not_dvd_c).pow_left k
  have hcop5 : Nat.Coprime (5 ^ k) c :=
    ((Nat.prime_five.coprime_iff_not_dvd).mpr h5_not_dvd_c).pow_left k
  have h2k_dvd_d : 2 ^ k ∣ d := hcop2.dvd_of_dvd_mul_right (hc ▸ h2k_dvd_q)
  have h5k_dvd_d : 5 ^ k ∣ d := hcop5.dvd_of_dvd_mul_right (hc ▸ h5k_dvd_q)
  have hcop25 : Nat.Coprime (2 ^ k) (5 ^ k) := (by decide : Nat.Coprime 2 5).pow k k
  have h10k_dvd_d : 10 ^ k ∣ d := by
    have hmul10 : (2 ^ k) * (5 ^ k) = 10 ^ k := by rw [← mul_pow]; rfl
    rw [← hmul10]
    exact hcop25.mul_dvd_of_dvd_of_dvd h2k_dvd_d h5k_dvd_d
  have h10k_dvd_p : 10 ^ k ∣ p - 1 := dvd_trans h10k_dvd_d hd_dvd_p
  have hp1_pos : 0 < p - 1 := by have := hp.two_le; omega
  have h10k_le : 10 ^ k ≤ p - 1 := Nat.le_of_dvd hp1_pos h10k_dvd_p
  have h10k_lt_p : 10 ^ k < p := by omega
  have hpow2 : 10 ^ (2 * k) = 10 ^ k * 10 ^ k := by rw [two_mul, pow_add]
  have hlt_sq : 10 ^ (2 * k) < p * p := by
    rw [hpow2]
    exact Nat.mul_lt_mul'' h10k_lt_p h10k_lt_p
  omega

private lemma cand_prime_of_checkWitness {n a b k g : ℕ} (h : checkWitness n a b k g = true) :
    (cand n a b k).Prime ∧ (Nat.digits 10 (cand n a b k)).count 0 = n ∧ cand n a b k < 10 ^ (n + 3) := by
  unfold checkWitness at h
  split at h
  · simp at h
  · rename_i hcond
    simp only [Bool.not_eq_true'] at hcond
    have htrue : (1 ≤ a && a ≤ 9 && 1 ≤ b && b ≤ 9 && 1 ≤ k && k ≤ n + 1 && n + 3 ≤ 2 * k) = true := by
      cases h' : (1 ≤ a && a ≤ 9 && 1 ≤ b && b ≤ 9 && 1 ≤ k && k ≤ n + 1 && n + 3 ≤ 2 * k)
      · exact (hcond h').elim
      · rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue
    obtain ⟨⟨⟨⟨⟨⟨ha1, ha9⟩, hb1⟩, hb9⟩, hk1⟩, hkn⟩, h2k⟩ := htrue
    simp only [pow10Fast_eq] at h
    change ((((iterPow10 (cand n a b k) ((iterPow10 (cand n a b k) (powSmall g (cand n a b k) a) (n + 2 - k) * powSmall g (cand n a b k) b) % cand n a b k) (k - 1) *
      iterPow10 (cand n a b k) ((iterPow10 (cand n a b k) (powSmall g (cand n a b k) a) (n + 2 - k) * powSmall g (cand n a b k) b) % cand n a b k) (k - 1)) % cand n a b k *
      ((iterPow10 (cand n a b k) ((iterPow10 (cand n a b k) (powSmall g (cand n a b k) a) (n + 2 - k) * powSmall g (cand n a b k) b) % cand n a b k) (k - 1) *
      iterPow10 (cand n a b k) ((iterPow10 (cand n a b k) (powSmall g (cand n a b k) a) (n + 2 - k) * powSmall g (cand n a b k) b) % cand n a b k) (k - 1)) % cand n a b k)) % cand n a b k *
      iterPow10 (cand n a b k) ((iterPow10 (cand n a b k) (powSmall g (cand n a b k) a) (n + 2 - k) * powSmall g (cand n a b k) b) % cand n a b k) (k - 1)) % cand n a b k == cand n a b k - 1 &&
      1 ≤ (iterPow10 (cand n a b k) ((iterPow10 (cand n a b k) (powSmall g (cand n a b k) a) (n + 2 - k) * powSmall g (cand n a b k) b) % cand n a b k) (k - 1) *
      iterPow10 (cand n a b k) ((iterPow10 (cand n a b k) (powSmall g (cand n a b k) a) (n + 2 - k) * powSmall g (cand n a b k) b) % cand n a b k) (k - 1)) % cand n a b k &&
      Nat.gcd ((iterPow10 (cand n a b k) ((iterPow10 (cand n a b k) (powSmall g (cand n a b k) a) (n + 2 - k) * powSmall g (cand n a b k) b) % cand n a b k) (k - 1) *
      iterPow10 (cand n a b k) ((iterPow10 (cand n a b k) (powSmall g (cand n a b k) a) (n + 2 - k) * powSmall g (cand n a b k) b) % cand n a b k) (k - 1)) % cand n a b k - 1) (cand n a b k) == 1) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hx5_eq, hx2_ge⟩, hgcd_eq⟩ := h
    set q := cand n a b k
    set m := (a * 10 ^ (n + 2 - k) + b) * 10 ^ (k - 1)
    have hq_lt : q < 10 ^ (n + 3) := cand_lt ha9 hb9 hkn
    have h10m : 10 * m = q - 1 := by
      dsimp only [m, q, cand]
      have hk_sub : (k - 1) + 1 = k := by omega
      have hnk : (n + 2 - k) + k = n + 2 := by omega
      calc 10 * ((a * 10 ^ (n + 2 - k) + b) * 10 ^ (k - 1))
          = (a * 10 ^ (n + 2 - k) + b) * (10 ^ (k - 1) * 10) := by ring
        _ = (a * 10 ^ (n + 2 - k) + b) * 10 ^ k := by rw [← pow_succ, hk_sub]
        _ = a * (10 ^ (n + 2 - k) * 10 ^ k) + b * 10 ^ k := by ring
        _ = a * 10 ^ (n + 2) + b * 10 ^ k := by rw [← pow_add, hnk]
        _ = a * 10 ^ (n + 2) + b * 10 ^ k + 1 - 1 := by omega
    have hdvd : 10 ^ k ∣ q - 1 := by
      refine ⟨a * 10 ^ (n + 2 - k) + b, ?_⟩
      dsimp only [q, cand]
      have hnk : (n + 2 - k) + k = n + 2 := by omega
      calc a * 10 ^ (n + 2) + b * 10 ^ k + 1 - 1
          = a * 10 ^ ((n + 2 - k) + k) + b * 10 ^ k := by rw [hnk]; omega
        _ = 10 ^ k * (a * 10 ^ (n + 2 - k) + b) := by rw [pow_add]; ring
    have hq1 : 1 < q := by
      dsimp only [q, cand]
      have h1 : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ b * 10 ^ k := Nat.mul_le_mul hb1 h1
      omega
    have hsq : q < 10 ^ (2 * k) :=
      lt_of_lt_of_le hq_lt (Nat.pow_le_pow_right (by decide) h2k)
    have hx_val : iterPow10 q ((iterPow10 q (powSmall g q a) (n + 2 - k) * powSmall g q b) % q) (k - 1) = g ^ m % q := by
      rw [powSmall_eq, powSmall_eq, iterPow10_eq, iterPow10_eq]
      have hstep1 : (g ^ a % q) ^ 10 ^ (n + 2 - k) % q = g ^ (a * 10 ^ (n + 2 - k)) % q := by
        rw [← Nat.pow_mod, ← pow_mul]
      rw [hstep1]
      have hstep2 : (g ^ (a * 10 ^ (n + 2 - k)) % q * (g ^ b % q)) % q = g ^ (a * 10 ^ (n + 2 - k) + b) % q := by
        rw [← Nat.mul_mod, ← pow_add]
      rw [hstep2, ← Nat.pow_mod, ← pow_mul]
    have hx2_val : ((iterPow10 q ((iterPow10 q (powSmall g q a) (n + 2 - k) * powSmall g q b) % q) (k - 1)) *
        (iterPow10 q ((iterPow10 q (powSmall g q a) (n + 2 - k) * powSmall g q b) % q) (k - 1))) % q = g ^ (2 * m) % q := by
      rw [hx_val, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_add, ← two_mul]
    have hx5_val : (((((iterPow10 q ((iterPow10 q (powSmall g q a) (n + 2 - k) * powSmall g q b) % q) (k - 1)) *
        (iterPow10 q ((iterPow10 q (powSmall g q a) (n + 2 - k) * powSmall g q b) % q) (k - 1))) % q) *
        (((iterPow10 q ((iterPow10 q (powSmall g q a) (n + 2 - k) * powSmall g q b) % q) (k - 1)) *
        (iterPow10 q ((iterPow10 q (powSmall g q a) (n + 2 - k) * powSmall g q b) % q) (k - 1))) % q)) % q *
        (iterPow10 q ((iterPow10 q (powSmall g q a) (n + 2 - k) * powSmall g q b) % q) (k - 1))) % q = g ^ (5 * m) % q := by
      rw [hx2_val, hx_val]
      have h5 : 5 * m = 2 * m + 2 * m + m := by ring
      rw [h5, pow_add, pow_add]
      simp only [Nat.mul_mod, Nat.mod_mod]
    rw [hx5_val] at hx5_eq
    rw [hx2_val] at hx2_ge hgcd_eq
    exact ⟨pocklington_ten hq1 h10m hdvd hsq hx5_eq hx2_ge hgcd_eq,
      cand_count_zero ha1 ha9 hb1 hb9 hk1 hkn, hq_lt⟩

private def checkList : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, (a, b, k, g) :: rest => checkWitness n a b k g && checkList (n + 1) rest

private lemma exists_of_checkList :
    ∀ (start : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)),
      checkList start L = true →
      ∀ n : ℕ, start ≤ n → n < start + L.length →
        ∃ q : ℕ, q.Prime ∧ (Nat.digits 10 q).count 0 = n ∧ q < 10 ^ (n + 3)
  | _, [], _, _, hlo, hhi => by simp at hhi; omega
  | start, (a, b, k, g) :: rest, h, n, hlo, hhi => by
    simp only [checkList, Bool.and_eq_true] at h
    by_cases heq : n = start
    · subst heq
      exact ⟨cand n a b k, cand_prime_of_checkWitness h.1⟩
    · exact exists_of_checkList (start + 1) rest h.2 n (by omega) (by simp at hhi; omega)

private def chunk_0 : List (ℕ × ℕ × ℕ × ℕ) := [(1, 2, 2, 11), (1, 3, 3, 3), (1, 5, 4, 7), (2, 1, 5, 11), (2, 2, 6, 3), (1, 3, 7, 3), (1, 5, 8, 7), (1, 8, 9, 19), (2, 2, 10, 3), (1, 9, 11, 6)]
set_option maxRecDepth 20000 in
private lemma ok_0 : checkList 1 chunk_0 = true := by decide

private def chunk_1 : List (ℕ × ℕ × ℕ × ℕ) := [(1, 8, 12, 7), (4, 2, 13, 19), (3, 9, 14, 11), (6, 9, 15, 19), (1, 3, 16, 3), (3, 7, 17, 3), (1, 5, 18, 17), (1, 5, 19, 11), (9, 6, 20, 13), (1, 6, 21, 3)]
set_option maxRecDepth 20000 in
private lemma ok_1 : checkList 11 chunk_1 = true := by decide

private def chunk_2 : List (ℕ × ℕ × ℕ × ℕ) := [(2, 8, 22, 3), (9, 6, 23, 7), (6, 1, 24, 3), (1, 9, 25, 3), (3, 4, 26, 3), (6, 3, 27, 17), (5, 1, 28, 11), (3, 3, 29, 14), (6, 3, 30, 17), (5, 7, 31, 11)]
set_option maxRecDepth 20000 in
private lemma ok_2 : checkList 21 chunk_2 = true := by decide

private def chunk_3 : List (ℕ × ℕ × ℕ × ℕ) := [(6, 1, 31, 3), (5, 5, 33, 6), (4, 9, 34, 3), (5, 8, 35, 6), (1, 6, 36, 3), (2, 8, 37, 6), (1, 2, 38, 11), (4, 2, 39, 13), (2, 4, 40, 7), (3, 6, 41, 7)]
set_option maxRecDepth 20000 in
private lemma ok_3 : checkList 31 chunk_3 = true := by decide

private def chunk_4 : List (ℕ × ℕ × ℕ × ℕ) := [(7, 2, 42, 7), (2, 1, 43, 11), (6, 3, 44, 19), (2, 1, 45, 11), (2, 4, 46, 7), (3, 3, 47, 7), (6, 1, 48, 3), (2, 1, 49, 17), (8, 5, 50, 3), (3, 1, 51, 6)]
set_option maxRecDepth 20000 in
private lemma ok_4 : checkList 41 chunk_4 = true := by decide

private def chunk_5 : List (ℕ × ℕ × ℕ × ℕ) := [(4, 9, 52, 3), (1, 3, 53, 3), (9, 3, 54, 7), (1, 8, 55, 7), (1, 3, 55, 3), (2, 7, 55, 11), (1, 6, 58, 3), (2, 4, 58, 7), (1, 9, 60, 3), (5, 5, 61, 3)]
set_option maxRecDepth 20000 in
private lemma ok_5 : checkList 51 chunk_5 = true := by decide

private def chunk_6 : List (ℕ × ℕ × ℕ × ℕ) := [(4, 2, 62, 11), (5, 8, 60, 13), (6, 6, 64, 7), (3, 1, 65, 3), (7, 9, 66, 3), (3, 6, 67, 17), (1, 6, 68, 3), (1, 6, 67, 3), (2, 4, 68, 7), (1, 9, 71, 3)]
set_option maxRecDepth 20000 in
private lemma ok_6 : checkList 61 chunk_6 = true := by decide

private def chunk_7 : List (ℕ × ℕ × ℕ × ℕ) := [(9, 9, 72, 23), (1, 5, 73, 11), (3, 6, 73, 13), (2, 4, 74, 7), (4, 2, 76, 11), (7, 2, 77, 11), (1, 6, 78, 6), (4, 2, 79, 23), (1, 2, 80, 11), (8, 2, 81, 3)]
set_option maxRecDepth 20000 in
private lemma ok_7 : checkList 71 chunk_7 = true := by decide

private def chunk_8 : List (ℕ × ℕ × ℕ × ℕ) := [(8, 8, 82, 3), (6, 3, 83, 13), (1, 6, 84, 3), (1, 9, 85, 3), (1, 3, 83, 3), (2, 2, 85, 3), (7, 8, 88, 7), (7, 9, 88, 3), (2, 5, 86, 3), (4, 3, 91, 3)]
set_option maxRecDepth 20000 in
private lemma ok_8 : checkList 81 chunk_8 = true := by decide

private def chunk_9 : List (ℕ × ℕ × ℕ × ℕ) := [(6, 3, 92, 19), (5, 5, 93, 3), (1, 6, 94, 6), (1, 3, 95, 3), (9, 4, 96, 3), (2, 7, 97, 7), (7, 2, 98, 14), (8, 2, 99, 6), (6, 7, 99, 3), (6, 1, 99, 3)]
set_option maxRecDepth 20000 in
private lemma ok_9 : checkList 91 chunk_9 = true := by decide

private def chunk_10 : List (ℕ × ℕ × ℕ × ℕ) := [(2, 2, 102, 6), (4, 2, 101, 7), (8, 4, 104, 19), (1, 3, 105, 3), (8, 8, 106, 3), (4, 8, 107, 7), (2, 5, 107, 3), (4, 2, 109, 13), (1, 3, 108, 6), (2, 7, 109, 11)]
set_option maxRecDepth 20000 in
private lemma ok_10 : checkList 101 chunk_10 = true := by decide

private def chunk_11 : List (ℕ × ℕ × ℕ × ℕ) := [(5, 5, 112, 3), (2, 7, 111, 11), (3, 9, 114, 7), (2, 5, 114, 3), (3, 4, 116, 3), (4, 6, 117, 3), (4, 5, 118, 7), (9, 7, 119, 3), (3, 7, 120, 3), (6, 4, 121, 3)]
set_option maxRecDepth 20000 in
private lemma ok_11 : checkList 111 chunk_11 = true := by decide

private def chunk_12 : List (ℕ × ℕ × ℕ × ℕ) := [(8, 5, 122, 3), (6, 3, 121, 7), (2, 7, 122, 13), (1, 3, 125, 7), (7, 9, 126, 3), (8, 1, 123, 11), (4, 8, 128, 7), (9, 7, 129, 3), (7, 5, 128, 11), (7, 3, 131, 6)]
set_option maxRecDepth 20000 in
private lemma ok_12 : checkList 121 chunk_12 = true := by decide

private def chunk_13 : List (ℕ × ℕ × ℕ × ℕ) := [(7, 8, 132, 11), (9, 9, 131, 19), (5, 7, 132, 7), (4, 3, 133, 3), (9, 4, 136, 3), (1, 6, 135, 3), (3, 9, 138, 7), (2, 1, 138, 7), (9, 4, 139, 3), (8, 1, 141, 11)]
set_option maxRecDepth 20000 in
private lemma ok_13 : checkList 131 chunk_13 = true := by decide

private def chunk_14 : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 141, 3), (1, 5, 143, 14), (8, 1, 140, 7), (3, 3, 145, 13), (2, 2, 146, 3), (8, 8, 147, 3), (1, 9, 147, 3), (3, 6, 149, 13), (1, 6, 150, 3), (1, 6, 149, 3)]
set_option maxRecDepth 20000 in
private lemma ok_14 : checkList 141 chunk_14 = true := by decide

private def chunk_15 : List (ℕ × ℕ × ℕ × ℕ) := [(5, 1, 152, 7), (5, 2, 153, 3), (2, 5, 153, 3), (9, 6, 154, 7), (5, 8, 154, 6), (2, 1, 155, 7), (6, 1, 156, 3), (4, 8, 157, 7), (3, 3, 157, 11), (3, 1, 160, 3)]
set_option maxRecDepth 20000 in
private lemma ok_15 : checkList 151 chunk_15 = true := by decide

private def chunk_16 : List (ℕ × ℕ × ℕ × ℕ) := [(3, 4, 161, 3), (1, 3, 163, 3), (3, 6, 163, 13), (7, 5, 164, 11), (8, 8, 164, 3), (2, 5, 165, 7), (1, 9, 168, 3), (5, 1, 167, 26), (2, 8, 169, 3), (9, 3, 164, 17)]
set_option maxRecDepth 20000 in
private lemma ok_16 : checkList 161 chunk_16 = true := by decide

private def chunk_17 : List (ℕ × ℕ × ℕ × ℕ) := [(8, 8, 170, 3), (9, 6, 172, 14), (4, 5, 173, 7), (3, 9, 174, 11), (6, 9, 176, 7), (7, 5, 173, 7), (1, 6, 178, 3), (2, 5, 175, 6), (4, 9, 180, 3), (5, 7, 178, 11)]
set_option maxRecDepth 20000 in
private lemma ok_17 : checkList 171 chunk_17 = true := by decide

private def chunk_18 : List (ℕ × ℕ × ℕ × ℕ) := [(1, 9, 177, 3), (8, 7, 182, 7), (4, 2, 184, 17), (9, 3, 184, 11), (2, 2, 184, 3), (9, 7, 182, 6), (8, 2, 188, 3), (7, 2, 183, 7), (1, 6, 190, 3), (8, 2, 191, 7)]
set_option maxRecDepth 20000 in
private lemma ok_18 : checkList 181 chunk_18 = true := by decide

private def chunk_19 : List (ℕ × ℕ × ℕ × ℕ) := [(1, 5, 192, 31), (3, 4, 192, 3), (3, 9, 194, 11), (9, 9, 194, 13), (1, 3, 195, 3), (7, 2, 197, 11), (7, 2, 195, 7), (2, 4, 199, 7), (9, 9, 200, 7), (9, 4, 195, 3)]
set_option maxRecDepth 20000 in
private lemma ok_19 : checkList 191 chunk_19 = true := by decide

private def chunk_20 : List (ℕ × ℕ × ℕ × ℕ) := [(8, 4, 198, 7), (1, 8, 201, 19), (6, 1, 202, 3), (3, 3, 205, 13), (4, 9, 201, 3), (5, 4, 197, 7), (8, 5, 207, 3), (2, 5, 205, 6), (6, 9, 209, 11), (1, 3, 205, 3)]
set_option maxRecDepth 20000 in
private lemma ok_20 : checkList 201 chunk_20 = true := by decide

private def chunk_21 : List (ℕ × ℕ × ℕ × ℕ) := [(9, 4, 211, 3), (9, 6, 211, 14), (2, 7, 213, 13), (7, 6, 213, 3), (9, 9, 215, 7), (7, 5, 217, 19), (1, 8, 214, 11), (3, 6, 217, 7), (3, 7, 218, 3), (2, 1, 219, 11)]
set_option maxRecDepth 20000 in
private lemma ok_21 : checkList 211 chunk_21 = true := by decide

private def chunk_22 : List (ℕ × ℕ × ℕ × ℕ) := [(4, 2, 222, 11), (8, 4, 223, 17), (8, 1, 224, 17), (7, 6, 225, 3), (7, 6, 223, 3), (3, 3, 227, 7), (9, 6, 228, 13), (3, 1, 227, 3), (9, 7, 229, 6), (9, 9, 229, 17)]
set_option maxRecDepth 20000 in
private lemma ok_22 : checkList 221 chunk_22 = true := by decide

private def chunk_23 : List (ℕ × ℕ × ℕ × ℕ) := [(8, 1, 231, 7), (2, 1, 231, 11), (4, 5, 220, 11), (6, 1, 232, 3), (8, 4, 234, 17), (1, 9, 235, 3), (4, 9, 238, 3), (7, 2, 233, 11), (8, 5, 239, 3), (4, 3, 237, 3)]
set_option maxRecDepth 20000 in
private lemma ok_23 : checkList 231 chunk_23 = true := by decide

private def chunk_24 : List (ℕ × ℕ × ℕ × ℕ) := [(6, 1, 241, 3), (5, 2, 239, 6), (1, 3, 240, 3), (4, 3, 242, 3), (6, 7, 246, 3), (7, 9, 246, 3), (6, 7, 248, 15), (7, 2, 238, 11), (8, 4, 246, 7), (9, 7, 248, 6)]
set_option maxRecDepth 20000 in
private lemma ok_24 : checkList 241 chunk_24 = true := by decide

private def chunk_25 : List (ℕ × ℕ × ℕ × ℕ) := [(1, 3, 251, 3), (7, 5, 243, 7), (3, 3, 249, 13), (2, 5, 255, 3), (3, 7, 256, 3), (7, 6, 254, 3), (6, 3, 257, 14), (4, 9, 258, 6), (2, 8, 250, 6), (3, 3, 260, 11)]
set_option maxRecDepth 20000 in
private lemma ok_25 : checkList 251 chunk_25 = true := by decide

private def chunk_26 : List (ℕ × ℕ × ℕ × ℕ) := [(8, 1, 259, 19), (8, 1, 262, 7), (8, 1, 257, 13), (4, 2, 265, 13), (5, 7, 262, 7), (1, 8, 261, 31), (5, 7, 258, 7), (2, 2, 265, 3), (7, 8, 265, 11), (6, 6, 270, 7)]
set_option maxRecDepth 20000 in
private lemma ok_26 : checkList 261 chunk_26 = true := by decide

private def chunk_27 : List (ℕ × ℕ × ℕ × ℕ) := [(2, 1, 267, 7), (6, 3, 271, 14), (7, 9, 272, 3), (5, 2, 275, 3), (5, 8, 270, 3), (5, 5, 275, 3), (9, 3, 276, 13), (9, 6, 271, 14), (4, 3, 279, 6), (9, 4, 280, 6)]
set_option maxRecDepth 20000 in
private lemma ok_27 : checkList 271 chunk_27 = true := by decide

private def chunk_28 : List (ℕ × ℕ × ℕ × ℕ) := [(2, 8, 281, 3), (1, 6, 282, 6), (5, 5, 284, 3), (1, 9, 285, 3), (3, 1, 285, 3), (4, 8, 286, 11), (7, 5, 282, 7), (9, 7, 286, 3), (4, 3, 287, 6), (1, 5, 284, 11)]
set_option maxRecDepth 20000 in
private lemma ok_28 : checkList 281 chunk_28 = true := by decide

private def chunk_29 : List (ℕ × ℕ × ℕ × ℕ) := [(4, 6, 290, 3), (9, 7, 291, 3), (2, 1, 291, 7), (9, 7, 295, 3), (2, 2, 296, 3), (3, 3, 296, 11), (5, 4, 293, 13), (6, 9, 297, 13), (7, 9, 296, 6), (6, 4, 301, 3)]
set_option maxRecDepth 20000 in
private lemma ok_29 : checkList 291 chunk_29 = true := by decide

private def chunk_30 : List (ℕ × ℕ × ℕ × ℕ) := [(8, 5, 302, 3), (2, 1, 292, 7), (6, 4, 303, 6), (8, 1, 302, 11), (9, 1, 293, 3), (1, 8, 307, 7), (3, 4, 307, 3), (9, 1, 307, 3), (3, 1, 308, 3), (5, 7, 303, 11)]
set_option maxRecDepth 20000 in
private lemma ok_30 : checkList 301 chunk_30 = true := by decide

private def chunk_31 : List (ℕ × ℕ × ℕ × ℕ) := [(1, 3, 310, 3), (7, 3, 313, 3), (8, 8, 309, 3), (7, 2, 306, 7), (9, 7, 315, 3), (7, 6, 307, 3), (2, 5, 316, 3), (9, 9, 314, 13), (2, 5, 320, 3), (1, 6, 318, 3)]
set_option maxRecDepth 20000 in
private lemma ok_31 : checkList 311 chunk_31 = true := by decide

private def chunk_32 : List (ℕ × ℕ × ℕ × ℕ) := [(3, 4, 320, 3), (8, 1, 312, 7), (6, 4, 323, 3), (2, 5, 324, 3), (7, 2, 324, 11), (3, 7, 323, 3), (3, 3, 326, 41), (7, 8, 328, 7), (2, 5, 329, 3), (4, 6, 331, 3)]
set_option maxRecDepth 20000 in
private lemma ok_32 : checkList 321 chunk_32 = true := by decide

private def chunk_33 : List (ℕ × ℕ × ℕ × ℕ) := [(1, 8, 332, 13), (3, 7, 329, 3), (8, 8, 334, 3), (3, 6, 317, 7), (3, 1, 336, 3), (4, 3, 333, 3), (9, 7, 336, 3), (2, 4, 335, 11), (6, 9, 337, 11), (1, 6, 337, 3)]
set_option maxRecDepth 20000 in
private lemma ok_33 : checkList 331 chunk_33 = true := by decide

private def chunk_34 : List (ℕ × ℕ × ℕ × ℕ) := [(3, 6, 323, 7), (6, 9, 343, 7), (7, 5, 342, 7), (5, 8, 345, 3), (6, 4, 345, 7), (3, 9, 346, 7), (6, 7, 348, 3), (4, 3, 342, 3), (4, 6, 347, 3), (8, 2, 349, 3)]
set_option maxRecDepth 20000 in
private lemma ok_34 : checkList 341 chunk_34 = true := by decide

private def chunk_35 : List (ℕ × ℕ × ℕ × ℕ) := [(8, 2, 348, 3), (3, 7, 353, 3), (7, 2, 347, 17), (3, 1, 345, 3), (8, 5, 352, 6), (5, 2, 356, 3), (1, 3, 358, 15), (9, 9, 359, 7), (2, 2, 358, 3), (4, 8, 351, 11)]
set_option maxRecDepth 20000 in
private lemma ok_35 : checkList 351 chunk_35 = true := by decide

private def chunk_36 : List (ℕ × ℕ × ℕ × ℕ) := [(9, 7, 362, 3), (4, 2, 355, 13), (1, 3, 363, 3), (2, 4, 365, 13), (3, 1, 363, 3), (5, 1, 366, 7), (5, 5, 362, 3), (2, 1, 369, 13), (4, 2, 370, 11), (8, 1, 369, 13)]
set_option maxRecDepth 20000 in
private lemma ok_36 : checkList 361 chunk_36 = true := by decide

private def chunk_37 : List (ℕ × ℕ × ℕ × ℕ) := [(7, 9, 352, 3), (1, 9, 369, 3), (7, 8, 370, 11), (7, 6, 374, 3), (1, 9, 374, 3), (5, 7, 377, 7), (7, 5, 362, 11), (5, 1, 372, 7), (6, 7, 369, 3), (3, 9, 375, 11)]
set_option maxRecDepth 20000 in
private lemma ok_37 : checkList 371 chunk_37 = true := by decide

private def chunk_38 : List (ℕ × ℕ × ℕ × ℕ) := [(3, 1, 375, 6), (6, 1, 380, 3), (2, 5, 382, 6), (3, 3, 384, 11), (4, 5, 384, 17), (9, 7, 387, 3), (1, 8, 388, 7), (6, 1, 381, 3), (1, 5, 389, 11), (8, 7, 389, 7)]
set_option maxRecDepth 20000 in
private lemma ok_38 : checkList 381 chunk_38 = true := by decide

private def chunk_39 : List (ℕ × ℕ × ℕ × ℕ) := [(3, 3, 376, 13), (9, 3, 385, 11), (6, 9, 393, 17), (7, 6, 387, 3), (4, 9, 391, 3), (5, 2, 386, 3), (5, 5, 397, 3), (1, 3, 396, 3), (7, 8, 397, 11), (4, 5, 398, 11)]
set_option maxRecDepth 20000 in
private lemma ok_39 : checkList 391 chunk_39 = true := by decide

private def chunk_40 : List (ℕ × ℕ × ℕ × ℕ) := [(1, 9, 386, 6), (6, 3, 398, 7), (3, 1, 396, 3), (9, 3, 403, 11), (7, 2, 400, 22), (1, 6, 405, 3), (1, 5, 408, 17), (7, 6, 406, 3), (1, 8, 396, 11), (8, 7, 411, 11)]
set_option maxRecDepth 20000 in
private lemma ok_40 : checkList 401 chunk_40 = true := by decide

private def chunk_41 : List (ℕ × ℕ × ℕ × ℕ) := [(1, 3, 410, 3), (8, 1, 399, 11), (3, 4, 413, 3), (2, 1, 414, 7), (4, 2, 393, 11), (6, 7, 416, 3), (9, 7, 417, 6), (6, 1, 410, 6), (7, 9, 412, 3), (3, 9, 418, 11)]
set_option maxRecDepth 20000 in
private lemma ok_41 : checkList 411 chunk_41 = true := by decide

private def chunk_42 : List (ℕ × ℕ × ℕ × ℕ) := [(2, 1, 419, 19), (1, 3, 423, 3), (9, 1, 419, 3), (8, 7, 417, 11), (8, 8, 425, 3), (2, 4, 422, 7), (5, 1, 426, 11), (5, 2, 425, 6), (8, 8, 428, 3), (6, 9, 429, 7)]
set_option maxRecDepth 20000 in
private lemma ok_42 : checkList 421 chunk_42 = true := by decide

private def chunk_43 : List (ℕ × ℕ × ℕ × ℕ) := [(9, 3, 422, 7), (9, 4, 421, 6), (9, 9, 431, 13), (2, 7, 426, 11), (4, 5, 432, 7), (3, 6, 433, 17), (8, 2, 435, 3), (8, 7, 437, 7), (1, 3, 438, 3), (9, 3, 438, 7)]
set_option maxRecDepth 20000 in
private lemma ok_43 : checkList 431 chunk_43 = true := by decide

private def chunk_44 : List (ℕ × ℕ × ℕ × ℕ) := [(1, 2, 439, 7), (9, 7, 433, 3), (4, 9, 441, 6), (3, 6, 444, 7), (1, 9, 445, 3), (5, 1, 443, 7), (9, 6, 441, 7), (4, 9, 446, 3), (2, 1, 443, 7), (2, 1, 450, 14)]
set_option maxRecDepth 20000 in
private lemma ok_44 : checkList 441 chunk_44 = true := by decide

private def chunk_45 : List (ℕ × ℕ × ℕ × ℕ) := [(6, 9, 452, 7), (1, 9, 449, 3), (9, 9, 454, 7), (5, 1, 454, 7), (6, 3, 442, 14), (7, 2, 455, 11), (7, 6, 455, 3), (2, 4, 454, 13), (9, 1, 456, 3), (5, 1, 461, 19)]
set_option maxRecDepth 20000 in
private lemma ok_45 : checkList 451 chunk_45 = true := by decide

private def chunk_46 : List (ℕ × ℕ × ℕ × ℕ) := [(2, 5, 460, 3), (6, 6, 462, 7), (9, 9, 461, 13), (3, 9, 450, 11), (5, 1, 459, 11), (3, 9, 458, 17), (9, 6, 468, 7), (4, 9, 468, 3), (7, 6, 463, 3), (7, 9, 466, 3)]
set_option maxRecDepth 20000 in
private lemma ok_46 : checkList 461 chunk_46 = true := by decide

private def chunk_47 : List (ℕ × ℕ × ℕ × ℕ) := [(3, 9, 470, 11), (7, 8, 468, 19), (2, 4, 469, 7), (5, 4, 474, 11), (8, 5, 466, 3), (9, 6, 475, 7), (4, 5, 478, 11), (8, 8, 478, 3), (3, 7, 480, 3), (4, 9, 476, 3)]
set_option maxRecDepth 20000 in
private lemma ok_47 : checkList 471 chunk_47 = true := by decide

private def chunk_48 : List (ℕ × ℕ × ℕ × ℕ) := [(7, 2, 479, 23), (3, 9, 479, 11), (3, 9, 484, 7), (4, 5, 484, 11), (3, 4, 484, 3), (4, 3, 474, 3), (3, 3, 486, 19), (9, 4, 484, 6), (3, 7, 487, 3), (4, 3, 491, 3)]
set_option maxRecDepth 20000 in
private lemma ok_48 : checkList 481 chunk_48 = true := by decide

private def chunk_49 : List (ℕ × ℕ × ℕ × ℕ) := [(9, 4, 491, 3), (2, 7, 489, 7), (2, 8, 487, 6), (8, 2, 485, 3), (5, 8, 481, 3), (3, 6, 485, 13), (4, 5, 485, 7), (2, 8, 483, 3), (4, 9, 495, 3), (9, 3, 494, 11)]
set_option maxRecDepth 20000 in
private lemma ok_49 : checkList 491 chunk_49 = true := by decide

end A269230H1Proof

theorem OMA.solution : OMA.R_oeis_a269230_R1_H1_R1.H1 := by
  intro n hn1 hn500
  have hdiv : (n - 1) / 10 < 50 := by omega
  match hq : (n - 1) / 10 with
  | 0 => exact A269230H1Proof.exists_of_checkList 1 A269230H1Proof.chunk_0 A269230H1Proof.ok_0 n (by omega) (by dsimp [A269230H1Proof.chunk_0]; omega)
  | 1 => exact A269230H1Proof.exists_of_checkList 11 A269230H1Proof.chunk_1 A269230H1Proof.ok_1 n (by omega) (by dsimp [A269230H1Proof.chunk_1]; omega)
  | 2 => exact A269230H1Proof.exists_of_checkList 21 A269230H1Proof.chunk_2 A269230H1Proof.ok_2 n (by omega) (by dsimp [A269230H1Proof.chunk_2]; omega)
  | 3 => exact A269230H1Proof.exists_of_checkList 31 A269230H1Proof.chunk_3 A269230H1Proof.ok_3 n (by omega) (by dsimp [A269230H1Proof.chunk_3]; omega)
  | 4 => exact A269230H1Proof.exists_of_checkList 41 A269230H1Proof.chunk_4 A269230H1Proof.ok_4 n (by omega) (by dsimp [A269230H1Proof.chunk_4]; omega)
  | 5 => exact A269230H1Proof.exists_of_checkList 51 A269230H1Proof.chunk_5 A269230H1Proof.ok_5 n (by omega) (by dsimp [A269230H1Proof.chunk_5]; omega)
  | 6 => exact A269230H1Proof.exists_of_checkList 61 A269230H1Proof.chunk_6 A269230H1Proof.ok_6 n (by omega) (by dsimp [A269230H1Proof.chunk_6]; omega)
  | 7 => exact A269230H1Proof.exists_of_checkList 71 A269230H1Proof.chunk_7 A269230H1Proof.ok_7 n (by omega) (by dsimp [A269230H1Proof.chunk_7]; omega)
  | 8 => exact A269230H1Proof.exists_of_checkList 81 A269230H1Proof.chunk_8 A269230H1Proof.ok_8 n (by omega) (by dsimp [A269230H1Proof.chunk_8]; omega)
  | 9 => exact A269230H1Proof.exists_of_checkList 91 A269230H1Proof.chunk_9 A269230H1Proof.ok_9 n (by omega) (by dsimp [A269230H1Proof.chunk_9]; omega)
  | 10 => exact A269230H1Proof.exists_of_checkList 101 A269230H1Proof.chunk_10 A269230H1Proof.ok_10 n (by omega) (by dsimp [A269230H1Proof.chunk_10]; omega)
  | 11 => exact A269230H1Proof.exists_of_checkList 111 A269230H1Proof.chunk_11 A269230H1Proof.ok_11 n (by omega) (by dsimp [A269230H1Proof.chunk_11]; omega)
  | 12 => exact A269230H1Proof.exists_of_checkList 121 A269230H1Proof.chunk_12 A269230H1Proof.ok_12 n (by omega) (by dsimp [A269230H1Proof.chunk_12]; omega)
  | 13 => exact A269230H1Proof.exists_of_checkList 131 A269230H1Proof.chunk_13 A269230H1Proof.ok_13 n (by omega) (by dsimp [A269230H1Proof.chunk_13]; omega)
  | 14 => exact A269230H1Proof.exists_of_checkList 141 A269230H1Proof.chunk_14 A269230H1Proof.ok_14 n (by omega) (by dsimp [A269230H1Proof.chunk_14]; omega)
  | 15 => exact A269230H1Proof.exists_of_checkList 151 A269230H1Proof.chunk_15 A269230H1Proof.ok_15 n (by omega) (by dsimp [A269230H1Proof.chunk_15]; omega)
  | 16 => exact A269230H1Proof.exists_of_checkList 161 A269230H1Proof.chunk_16 A269230H1Proof.ok_16 n (by omega) (by dsimp [A269230H1Proof.chunk_16]; omega)
  | 17 => exact A269230H1Proof.exists_of_checkList 171 A269230H1Proof.chunk_17 A269230H1Proof.ok_17 n (by omega) (by dsimp [A269230H1Proof.chunk_17]; omega)
  | 18 => exact A269230H1Proof.exists_of_checkList 181 A269230H1Proof.chunk_18 A269230H1Proof.ok_18 n (by omega) (by dsimp [A269230H1Proof.chunk_18]; omega)
  | 19 => exact A269230H1Proof.exists_of_checkList 191 A269230H1Proof.chunk_19 A269230H1Proof.ok_19 n (by omega) (by dsimp [A269230H1Proof.chunk_19]; omega)
  | 20 => exact A269230H1Proof.exists_of_checkList 201 A269230H1Proof.chunk_20 A269230H1Proof.ok_20 n (by omega) (by dsimp [A269230H1Proof.chunk_20]; omega)
  | 21 => exact A269230H1Proof.exists_of_checkList 211 A269230H1Proof.chunk_21 A269230H1Proof.ok_21 n (by omega) (by dsimp [A269230H1Proof.chunk_21]; omega)
  | 22 => exact A269230H1Proof.exists_of_checkList 221 A269230H1Proof.chunk_22 A269230H1Proof.ok_22 n (by omega) (by dsimp [A269230H1Proof.chunk_22]; omega)
  | 23 => exact A269230H1Proof.exists_of_checkList 231 A269230H1Proof.chunk_23 A269230H1Proof.ok_23 n (by omega) (by dsimp [A269230H1Proof.chunk_23]; omega)
  | 24 => exact A269230H1Proof.exists_of_checkList 241 A269230H1Proof.chunk_24 A269230H1Proof.ok_24 n (by omega) (by dsimp [A269230H1Proof.chunk_24]; omega)
  | 25 => exact A269230H1Proof.exists_of_checkList 251 A269230H1Proof.chunk_25 A269230H1Proof.ok_25 n (by omega) (by dsimp [A269230H1Proof.chunk_25]; omega)
  | 26 => exact A269230H1Proof.exists_of_checkList 261 A269230H1Proof.chunk_26 A269230H1Proof.ok_26 n (by omega) (by dsimp [A269230H1Proof.chunk_26]; omega)
  | 27 => exact A269230H1Proof.exists_of_checkList 271 A269230H1Proof.chunk_27 A269230H1Proof.ok_27 n (by omega) (by dsimp [A269230H1Proof.chunk_27]; omega)
  | 28 => exact A269230H1Proof.exists_of_checkList 281 A269230H1Proof.chunk_28 A269230H1Proof.ok_28 n (by omega) (by dsimp [A269230H1Proof.chunk_28]; omega)
  | 29 => exact A269230H1Proof.exists_of_checkList 291 A269230H1Proof.chunk_29 A269230H1Proof.ok_29 n (by omega) (by dsimp [A269230H1Proof.chunk_29]; omega)
  | 30 => exact A269230H1Proof.exists_of_checkList 301 A269230H1Proof.chunk_30 A269230H1Proof.ok_30 n (by omega) (by dsimp [A269230H1Proof.chunk_30]; omega)
  | 31 => exact A269230H1Proof.exists_of_checkList 311 A269230H1Proof.chunk_31 A269230H1Proof.ok_31 n (by omega) (by dsimp [A269230H1Proof.chunk_31]; omega)
  | 32 => exact A269230H1Proof.exists_of_checkList 321 A269230H1Proof.chunk_32 A269230H1Proof.ok_32 n (by omega) (by dsimp [A269230H1Proof.chunk_32]; omega)
  | 33 => exact A269230H1Proof.exists_of_checkList 331 A269230H1Proof.chunk_33 A269230H1Proof.ok_33 n (by omega) (by dsimp [A269230H1Proof.chunk_33]; omega)
  | 34 => exact A269230H1Proof.exists_of_checkList 341 A269230H1Proof.chunk_34 A269230H1Proof.ok_34 n (by omega) (by dsimp [A269230H1Proof.chunk_34]; omega)
  | 35 => exact A269230H1Proof.exists_of_checkList 351 A269230H1Proof.chunk_35 A269230H1Proof.ok_35 n (by omega) (by dsimp [A269230H1Proof.chunk_35]; omega)
  | 36 => exact A269230H1Proof.exists_of_checkList 361 A269230H1Proof.chunk_36 A269230H1Proof.ok_36 n (by omega) (by dsimp [A269230H1Proof.chunk_36]; omega)
  | 37 => exact A269230H1Proof.exists_of_checkList 371 A269230H1Proof.chunk_37 A269230H1Proof.ok_37 n (by omega) (by dsimp [A269230H1Proof.chunk_37]; omega)
  | 38 => exact A269230H1Proof.exists_of_checkList 381 A269230H1Proof.chunk_38 A269230H1Proof.ok_38 n (by omega) (by dsimp [A269230H1Proof.chunk_38]; omega)
  | 39 => exact A269230H1Proof.exists_of_checkList 391 A269230H1Proof.chunk_39 A269230H1Proof.ok_39 n (by omega) (by dsimp [A269230H1Proof.chunk_39]; omega)
  | 40 => exact A269230H1Proof.exists_of_checkList 401 A269230H1Proof.chunk_40 A269230H1Proof.ok_40 n (by omega) (by dsimp [A269230H1Proof.chunk_40]; omega)
  | 41 => exact A269230H1Proof.exists_of_checkList 411 A269230H1Proof.chunk_41 A269230H1Proof.ok_41 n (by omega) (by dsimp [A269230H1Proof.chunk_41]; omega)
  | 42 => exact A269230H1Proof.exists_of_checkList 421 A269230H1Proof.chunk_42 A269230H1Proof.ok_42 n (by omega) (by dsimp [A269230H1Proof.chunk_42]; omega)
  | 43 => exact A269230H1Proof.exists_of_checkList 431 A269230H1Proof.chunk_43 A269230H1Proof.ok_43 n (by omega) (by dsimp [A269230H1Proof.chunk_43]; omega)
  | 44 => exact A269230H1Proof.exists_of_checkList 441 A269230H1Proof.chunk_44 A269230H1Proof.ok_44 n (by omega) (by dsimp [A269230H1Proof.chunk_44]; omega)
  | 45 => exact A269230H1Proof.exists_of_checkList 451 A269230H1Proof.chunk_45 A269230H1Proof.ok_45 n (by omega) (by dsimp [A269230H1Proof.chunk_45]; omega)
  | 46 => exact A269230H1Proof.exists_of_checkList 461 A269230H1Proof.chunk_46 A269230H1Proof.ok_46 n (by omega) (by dsimp [A269230H1Proof.chunk_46]; omega)
  | 47 => exact A269230H1Proof.exists_of_checkList 471 A269230H1Proof.chunk_47 A269230H1Proof.ok_47 n (by omega) (by dsimp [A269230H1Proof.chunk_47]; omega)
  | 48 => exact A269230H1Proof.exists_of_checkList 481 A269230H1Proof.chunk_48 A269230H1Proof.ok_48 n (by omega) (by dsimp [A269230H1Proof.chunk_48]; omega)
  | 49 => exact A269230H1Proof.exists_of_checkList 491 A269230H1Proof.chunk_49 A269230H1Proof.ok_49 n (by omega) (by dsimp [A269230H1Proof.chunk_49]; omega)
  | k + 50 => omega
