import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1

-- Credit: @Cylonyx

/-!
# Radical bound for a power-of-two output

With exponents at least five and seven, the bases contribute at most
`1/5 + 1/7` to the bound on the logarithm of the radical relative to
the output. The fixed base 2 contributes at most `1/12`. A finite check
excludes heights below 24 before the radical bounds are applied.
The heights and the two prime supports also satisfy the prime-residue conditions below.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1

open UniqueFactorizationMonoid

private def primeAt (i : Fin 7) : ℕ :=
  (![5, 7, 11, 13, 17, 19, 23] : Fin 7 → ℕ) i

private theorem short_prime_index {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) (h24 : r < 24) :
    ∃ i, primeAt i = r := by
  interval_cases r <;> first | decide | norm_num at hr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem short_table :
    ∀ (a : Fin 13) (b : Fin 4) (i j : Fin 7), i < j →
      let s := (2 * a.val + 3) ^ primeAt i + (2 * b.val + 3) ^ primeAt j
      s ≠ 2 ^ s.log2 := by decide

private theorem no_short_output {a b p q k : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hao : a % 2 = 1) (hbo : b % 2 = 1)
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hq7 : 7 ≤ q)
    (hk : k < 24) : a ^ p + b ^ q ≠ 2 ^ k := by
  intro heq
  have haPow : a ^ p < 2 ^ k := by
    have := pow_pos (by omega : 0 < b) q
    omega
  have hbPow : b ^ q < 2 ^ k := by
    have := pow_pos (by omega : 0 < a) p
    omega
  have hkPow : (2 : ℕ) ^ k < 2 ^ 24 := Nat.pow_lt_pow_right (by decide) hk
  have ha28 : a < 28 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left h 5
    have hpow' := Nat.pow_le_pow_right (by omega : 0 < a) hp5
    omega
  have hb11 : b < 11 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left h 7
    have hpow' := Nat.pow_le_pow_right (by omega : 0 < b) hq7
    omega
  have hqk : q < k := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : 2 ≤ b) q) hbPow
  obtain ⟨i, hi⟩ := short_prime_index hp hp5 (by omega)
  obtain ⟨j, hj⟩ := short_prime_index hq (by omega) (by omega)
  have increasing_index : ∀ i j : Fin 7, primeAt i < primeAt j → i < j := by decide
  have hi_lt_j : i < j := increasing_index i j (by simpa only [hi, hj] using hpq)
  let a' : Fin 13 := ⟨(a - 3) / 2, by omega⟩
  let b' : Fin 4 := ⟨(b - 3) / 2, by omega⟩
  have ha' : 2 * a'.val + 3 = a := by dsimp [a']; omega
  have hb' : 2 * b'.val + 3 = b := by dsimp [b']; omega
  have htable := short_table a' b' i j hi_lt_j
  dsimp only at htable
  rw [ha', hb', hi, hj, heq, Nat.log2_two_pow] at htable
  exact htable rfl

private theorem radical_power_lt {a b p q k u v m n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) (hm : 0 < m)
    (hup : u ≤ p) (hvq : v ≤ q)
    (hcoeff : (u * v + k * (v + u)) * m ≤ k * n * (u * v))
    (heq : a ^ p + b ^ q = 2 ^ k) :
    radical (2 * a * b) ^ m < (2 ^ k) ^ n := by
  have hau : a ^ u < 2 ^ k := by
    have hle := Nat.pow_le_pow_right ha hup
    have hpos := pow_pos hb q
    omega
  have hbv : b ^ v < 2 ^ k := by
    have hle := Nat.pow_le_pow_right hb hvq
    have hpos := pow_pos ha p
    omega
  let R := radical (2 * a * b)
  have hR : R ≤ 2 * a * b :=
    Nat.le_of_dvd (by positivity) (radical_dvd_self)
  have hprod : R ^ (u * v) < 2 ^ (u * v + k * (v + u)) := by
    calc
      R ^ (u * v) ≤ (2 * a * b) ^ (u * v) := Nat.pow_le_pow_left hR _
      _ = 2 ^ (u * v) * ((a ^ u) ^ v * (b ^ v) ^ u) := by
        rw [mul_pow, mul_pow, pow_mul a u v, ← pow_mul b v u, Nat.mul_comm v u]
        ring
      _ < 2 ^ (u * v) * ((2 ^ k) ^ v * (2 ^ k) ^ u) := by
        exact Nat.mul_lt_mul_of_pos_left
          (Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left hau hv.ne')
            (Nat.pow_lt_pow_left hbv hu.ne')) (by positivity)
      _ = 2 ^ (u * v + k * (v + u)) := by rw [← pow_add, ← pow_mul, ← pow_add]
  have hraised : (R ^ m) ^ (u * v) < ((2 ^ k) ^ n) ^ (u * v) := by
    calc
      (R ^ m) ^ (u * v) = (R ^ (u * v)) ^ m := pow_right_comm _ _ _
      _ < (2 ^ (u * v + k * (v + u))) ^ m := Nat.pow_lt_pow_left hprod hm.ne'
      _ = 2 ^ ((u * v + k * (v + u)) * m) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (k * n * (u * v)) := Nat.pow_le_pow_right (by decide) hcoeff
      _ = ((2 ^ k) ^ n) ^ (u * v) := by simp only [← pow_mul]
  exact (Nat.pow_lt_pow_iff_left (Nat.mul_ne_zero hu.ne' hv.ne')).mp hraised

private theorem prime_dvd_dyadic_height_of_nonpower {r a b q k ℓ : ℕ}
    (hr : r.Prime) (hℓ : ℓ.Prime) (hdiv : r ∣ ℓ - 1)
    (h2 : (2 : ZMod ℓ) ^ ((ℓ - 1) / r) ≠ 1)
    (hq : 0 < q) (hb : ℓ ∣ b) (he : a ^ r + b ^ q = 2 ^ k) : r ∣ k := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Fact r.Prime := ⟨hr⟩
  have hdegree : r * ((ℓ - 1) / r) = ℓ - 1 := by
    rw [Nat.mul_comm, Nat.div_mul_cancel hdiv]
  have htwo : (2 : ZMod ℓ) ≠ 0 := by
    change ((2 : ℕ) : ZMod ℓ) ≠ 0
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hdvd
    have hℓ2 := hℓ.two_le
    have hr2 := hr.two_le
    have := Nat.le_of_dvd (by omega : 0 < ℓ - 1) hdiv
    omega
  have hb0 : (b : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff b ℓ).mpr hb
  have hc := congrArg (fun n : ℕ => (n : ZMod ℓ)) he
  push_cast at hc
  rw [hb0, zero_pow hq.ne', add_zero] at hc
  have ha0 : (a : ZMod ℓ) ≠ 0 := by
    intro ha
    rw [ha, zero_pow hr.ne_zero] at hc
    exact pow_ne_zero k htwo hc.symm
  have horder : orderOf ((2 : ZMod ℓ) ^ ((ℓ - 1) / r)) = r := by
    apply orderOf_eq_prime _ h2
    rw [← pow_mul, mul_comm, hdegree]
    exact ZMod.pow_card_sub_one_eq_one htwo
  have hpower : ((2 : ZMod ℓ) ^ ((ℓ - 1) / r)) ^ k = 1 := by
    rw [pow_right_comm, ← hc, ← pow_mul, hdegree]
    exact ZMod.pow_card_sub_one_eq_one ha0
  exact horder ▸ orderOf_dvd_of_pow_eq_one hpower

/-- The least prime pair at height at least 24, with the seventh-power bound. -/
def H1 : Prop :=
  ∀ a b k : ℕ, 3 ≤ a → 3 ≤ b → a % 2 = 1 → b % 2 = 1 →
    Nat.gcd a b = 1 → a % 8 + b % 8 = 8 → 24 ≤ k →
    ((k % 2 = 0 ∧ (a + b) % 3 = 1) ∨ (k % 2 = 1 ∧ (a + b) % 3 = 2)) →
    (a ^ 5 + b ^ 7) % 16 = 0 → a ^ 5 % 16 + b ^ 7 % 16 = 16 →
    4096 ∣ a ^ 5 + b ^ 7 → radical (2 * a * b) ^ 7 < (2 ^ k) ^ 3 →
    (¬ 5 ∣ k → ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ b → 5 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 5) = 1) →
    (¬ 7 ∣ k → ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a → 7 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 7) = 1) →
    a ^ 5 + b ^ 7 ≠ 2 ^ k

/-- The remaining heights and exponents satisfy the stronger cube bound. -/
def H2 : Prop :=
  ∀ a b p q k : ℕ, 3 ≤ a → 3 ≤ b → a % 2 = 1 → b % 2 = 1 →
    Nat.gcd a b = 1 → a % 8 + b % 8 = 8 →
    p.Prime → q.Prime → 5 ≤ p → p < q → 7 ≤ q → 12 ≤ k →
    ((k % 2 = 0 ∧ (a + b) % 3 = 1) ∨ (k % 2 = 1 ∧ (a + b) % 3 = 2)) →
    (a ^ p + b ^ q) % 16 = 0 → a ^ p % 16 + b ^ q % 16 = 16 →
    4096 ∣ a ^ p + b ^ q → 24 ≤ k → 11 ≤ q →
    radical (2 * a * b) ^ 3 < 2 ^ k →
    (¬ p ∣ k → ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ b → p ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / p) = 1) →
    (¬ q ∣ k → ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a → q ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / q) = 1) →
    a ^ p + b ^ q ≠ 2 ^ k

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 a b p q k ha hb hao hbo hab h8 hp hq hp5 hpq hq7 hk h3 h16 hres hd heq
  by_cases hshort : k < 24
  · exact no_short_output ha hb hao hbo hp hq hp5 hpq hq7 hshort heq
  have hk24 : 24 ≤ k := by omega
  have residue_b (hpk : ¬ p ∣ k) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓb : ℓ ∣ b)
      (hℓp : p ∣ ℓ - 1) : (2 : ZMod ℓ) ^ ((ℓ - 1) / p) = 1 := by
    by_contra hn
    exact hpk (prime_dvd_dyadic_height_of_nonpower hp hℓ hℓp hn hq.pos hℓb heq)
  have residue_a (hqk : ¬ q ∣ k) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓa : ℓ ∣ a)
      (hℓq : q ∣ ℓ - 1) : (2 : ZMod ℓ) ^ ((ℓ - 1) / q) = 1 := by
    by_contra hn
    exact hqk (prime_dvd_dyadic_height_of_nonpower hq hℓ hℓq hn hp.pos hℓa
      ((Nat.add_comm _ _).trans heq))
  by_cases hpair : p = 5 ∧ q = 7
  · obtain ⟨rfl, rfl⟩ := hpair
    exact h1 a b k ha hb hao hbo hab h8 hk24 h3 h16 hres hd
      (radical_power_lt (u := 5) (v := 7) (by omega) (by omega) (by decide) (by decide)
        (by decide) hp5 hq7 (by omega) heq) residue_b residue_a heq
  have hq11 : 11 ≤ q := by
    by_contra! hsmall
    have hqeq : q = 7 := by interval_cases q <;> first | rfl | norm_num at hq
    have hpeq : p = 5 := by
      rw [hqeq] at hpq
      interval_cases p <;> first | rfl | norm_num at hp
    exact hpair ⟨hpeq, hqeq⟩
  exact h2 a b p q k ha hb hao hbo hab h8 hp hq hp5 hpq hq7 hk h3 h16 hres hd hk24 hq11
    (by
      simpa using radical_power_lt (u := 5) (v := 11) (m := 3) (n := 1)
        (by omega) (by omega) (by decide) (by decide) (by decide) hp5 hq11 (by omega) heq) residue_b residue_a heq

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
