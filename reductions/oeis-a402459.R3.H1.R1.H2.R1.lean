import OMAReductions.R_oeis_a402459_R3_H1_R1

-- Reduction oeis-a402459.R3.H1.R1.H2.R1 of step oeis-a402459.R3.H1.R1.H2
-- Credit: @Magicalliuning

/-!
# High-valuation zero-remainder branch of OEIS A402459 (`R3.H1.R1.H2`):
# mod-24 quadratic-reciprocity prime obstruction, 2-adic conservation law, and `8 ≤ m`

Source: https://oeis.org/A402459, `oeis-a402459.R3` of @mn4wdrvvbk-concorde, and
`oeis-a402459.R3.H1.R1` of @Magicalliuning. This reduces the high-valuation
zero-remainder branch `oeis-a402459.R3.H1.R1.H2` (`n ≤ 2 * v`, `b = 0`, `m = n - v`).

Let `M = 2 * (3^m + u0)^2 + 3 * 3^(2 * m)`. We prove unconditionally:
* **Exact quotient identity and congruences**: `2 * y^2 + 1 = 3^(2 * v) * M`,
  `M % 24 = 11`, `y % 2 = 1`, `4 ∣ (e - d)`, and `2 * 3^v ∣ (e - d)`.
* **Universal mod-24 prime obstruction (quadratic reciprocity)**: every prime divisor
  `p ∣ M` must satisfy `IsSquare (-2 : ZMod p)` (from `p ∣ 2 * y^2 + 1`) AND
  `IsSquare (-6 : ZMod p)` (from `p ∣ 2 * (3^m + u0)^2 + 3 * (3^m)^2` with `p ≠ 3`),
  hence `IsSquare (3 : ZMod p)` and `p % 24 = 1 ∨ p % 24 = 11`. This forbids 75% of all
  primes from dividing `M`, even to an even power.
* **Exact 2-adic conservation law**: comparing `2 * y^2 + 1 ≡ 3 (mod 16)` against
  `3^(2 * v) * M (mod 16)` cancels `m` identically and locks `v % 2 = 0 ↔ u0 % 4 = 3`
  (`M % 16 = 3` for even `v`, `M % 16 = 11` for odd `v`).
* **Mod-27 digit lock**: since `u0^2 % 27` has only `{0, 1}` base-3 digits,
  `u0 % 27 ∈ {1, 2, 8, 11, 16, 19, 25, 26}`.
* **All-`v` kernel elimination of `m ≤ 7` and `m = 10`**: combining the `{0, 1}`-digit
  constraint on `u0^2 + 2 * 3^m * u0` with the forbidden prime divisors `5, 7, 79 ∤ M`
  eliminates `m ∈ {3, 4, 5, 6, 7, 10}` for **all** `v` simultaneously, proving
  `8 ≤ m`, `v + 8 ≤ n`, `8 ≤ v`, and `m ≠ 10`.

We split by the parity of `v` into `H1` (`v = 2 * j`, `4 ≤ j`, `u0 % 4 = 3`, `M % 16 = 3`)
and `H2` (`v = 2 * j + 1`, `4 ≤ j`, `u0 % 4 = 1`, `M % 16 = 11`). Both remain open.
-/

namespace OMA.R_oeis_a402459_R3_H1_R1_H2_R1

/-! ### Exact quotient factorization, mod-24 prime obstruction, and 2-adic lock -/

private lemma pow3_mod2 (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma pow3_mod4 (k : ℕ) : 3 ^ k % 4 = 1 ∨ 3 ^ k % 4 = 3 := by
  induction k with
  | zero => left; decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

private lemma pow9_mod16_even (k : ℕ) : 3 ^ (4 * k) % 16 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  have : (3 ^ 4) % 16 = 1 := by decide
  rw [this, one_pow]; decide

private lemma pow9_mod16_odd (k : ℕ) : 3 ^ (4 * k + 2) % 16 = 9 := by
  rw [pow_add, Nat.mul_mod, pow9_mod16_even k]; decide

private lemma quotient_factor {n v u0 y : ℕ} (hvn : v + 3 ≤ n)
    (hxy : 2 * y ^ 2 + 1 = 2 * (3 ^ n + 3 ^ v * u0) ^ 2 + 3 * (3 ^ n) ^ 2) :
    2 * y ^ 2 + 1 = 3 ^ (2 * v) * (2 * (3 ^ (n - v) + u0) ^ 2 + 3 * 3 ^ (2 * (n - v))) := by
  have h1 : 3 ^ n = 3 ^ v * 3 ^ (n - v) := by
    rw [← pow_add, show v + (n - v) = n by omega]
  have h2 : (3 ^ v) ^ 2 = 3 ^ (2 * v) := by rw [← pow_mul, mul_comm v 2]
  have h3 : (3 ^ (n - v)) ^ 2 = 3 ^ (2 * (n - v)) := by rw [← pow_mul, mul_comm (n - v) 2]
  rw [h1] at hxy
  calc 2 * y ^ 2 + 1
      = 2 * (3 ^ v * 3 ^ (n - v) + 3 ^ v * u0) ^ 2 + 3 * (3 ^ v * 3 ^ (n - v)) ^ 2 := hxy
    _ = (3 ^ v) ^ 2 * (2 * (3 ^ (n - v) + u0) ^ 2 + 3 * (3 ^ (n - v)) ^ 2) := by ring
    _ = 3 ^ (2 * v) * (2 * (3 ^ (n - v) + u0) ^ 2 + 3 * 3 ^ (2 * (n - v))) := by rw [h2, h3]

private lemma M_mod24 {m u0 : ℕ} (hm3 : 3 ≤ m) (hu0_3 : u0 % 3 ≠ 0) (hu0_odd : u0 % 2 = 1) :
    (2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m)) % 24 = 11 := by
  have h3m_odd : 3 ^ m % 2 = 1 := pow3_mod2 m
  have hsum_even : 2 ∣ 3 ^ m + u0 := by omega
  obtain ⟨r, hr⟩ := hsum_even
  have h3m2_mod8 : 3 ^ (2 * m) % 8 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    have : (3 ^ 2) % 8 = 1 := by decide
    rw [this, one_pow]; decide
  have hM8 : (2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m)) % 8 = 3 := by
    rw [hr, show 2 * (2 * r) ^ 2 + 3 * 3 ^ (2 * m) = 3 * 3 ^ (2 * m) + 8 * r ^ 2 by ring,
      Nat.add_mul_mod_self_left, Nat.mul_mod, h3m2_mod8]
  have h3m_dvd : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
  obtain ⟨q, hq⟩ := h3m_dvd
  have hM3 : (2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m)) % 3 = 2 := by
    rw [hq, show 2 * (3 * q + u0) ^ 2 + 3 * 3 ^ (2 * m) =
      2 * u0 ^ 2 + 3 * (6 * q ^ 2 + 4 * q * u0 + 3 ^ (2 * m)) by ring,
      Nat.add_mul_mod_self_left, Nat.mul_mod, Nat.pow_mod]
    rcases (show u0 % 3 = 1 ∨ u0 % 3 = 2 by omega) with h | h <;> rw [h]
  have h8 : (2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m)) % 24 % 8 = 3 := by
    rw [Nat.mod_mod_of_dvd _ (by decide), hM8]
  have h3 : (2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m)) % 24 % 3 = 2 := by
    rw [Nat.mod_mod_of_dvd _ (by decide), hM3]
  omega

private lemma zmod3_not_sq_two : ¬ IsSquare (2 : ZMod 3) := by
  rintro ⟨x, hx⟩
  fin_cases x <;> exact absurd hx (by decide)

private lemma prime_dvd_M_mod24 {m v u0 y p : ℕ} (hm3 : 3 ≤ m)
    (hu0_3 : u0 % 3 ≠ 0) (hu0_odd : u0 % 2 = 1)
    (hfac : 2 * y ^ 2 + 1 = 3 ^ (2 * v) * (2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m)))
    (hp : p.Prime) (hpM : p ∣ 2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m)) :
    p % 24 = 1 ∨ p % 24 = 11 := by
  let M := 2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m)
  have hM24 : M % 24 = 11 := M_mod24 hm3 hu0_3 hu0_odd
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : M % 2 = 0 := Nat.mod_eq_zero_of_dvd hpM
    omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    have : M % 3 = 0 := Nat.mod_eq_zero_of_dvd hpM
    omega
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hM0 : (M : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hpM
  have hp_dvd_y : p ∣ 2 * y ^ 2 + 1 := by
    rw [hfac]; exact dvd_mul_of_dvd_right hpM _
  have hy0 : ((2 * y ^ 2 + 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (2 * y ^ 2 + 1) p).mpr hp_dvd_y
  have hy0' : (2 : ZMod p) * (y : ZMod p) ^ 2 + 1 = 0 := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hy0
  have h2y_sq : (2 * (y : ZMod p)) * (2 * (y : ZMod p)) = (-2 : ZMod p) := by
    linear_combination 2 * hy0'
  have hsq_neg2 : IsSquare (-2 : ZMod p) := ⟨2 * (y : ZMod p), h2y_sq.symm⟩
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 := (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq_neg2
  have hM0' : (2 : ZMod p) * ((3 ^ m + u0 : ℕ) : ZMod p) ^ 2 +
      (3 : ZMod p) * ((3 ^ m : ℕ) : ZMod p) ^ 2 = 0 := by
    have hpow : 3 ^ (2 * m) = (3 ^ m) ^ 2 := by rw [← pow_mul, mul_comm m 2]
    have hMcast : (M : ZMod p) =
        (2 : ZMod p) * ((3 ^ m + u0 : ℕ) : ZMod p) ^ 2 +
        (3 : ZMod p) * ((3 ^ m : ℕ) : ZMod p) ^ 2 := by
      dsimp only [M]; rw [hpow]; push_cast; rfl
    rw [← hMcast]; exact hM0
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hd
    have hp2' := hp.two_le
    omega
  have h3m_ne : ((3 ^ m : ℕ) : ZMod p) ≠ 0 := by
    rw [Nat.cast_pow]; exact pow_ne_zero m h3_ne
  let s : ZMod p := (2 * ((3 ^ m + u0 : ℕ) : ZMod p)) * (((3 ^ m : ℕ) : ZMod p))⁻¹
  have hs_sq : s * s = (-6 : ZMod p) := by
    have hnum : (2 * ((3 ^ m + u0 : ℕ) : ZMod p)) ^ 2 =
        (-6 : ZMod p) * ((3 ^ m : ℕ) : ZMod p) ^ 2 := by
      linear_combination 2 * hM0'
    dsimp only [s]
    have hinv : (((3 ^ m : ℕ) : ZMod p) ^ 2) * ((((3 ^ m : ℕ) : ZMod p))⁻¹ ^ 2) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ h3m_ne, one_pow]
    calc (2 * ((3 ^ m + u0 : ℕ) : ZMod p)) * (((3 ^ m : ℕ) : ZMod p))⁻¹ *
          ((2 * ((3 ^ m + u0 : ℕ) : ZMod p)) * (((3 ^ m : ℕ) : ZMod p))⁻¹)
        = (2 * ((3 ^ m + u0 : ℕ) : ZMod p)) ^ 2 * ((((3 ^ m : ℕ) : ZMod p))⁻¹ ^ 2) := by ring
      _ = (-6 : ZMod p) * (((3 ^ m : ℕ) : ZMod p) ^ 2 * ((((3 ^ m : ℕ) : ZMod p))⁻¹ ^ 2)) := by
          rw [hnum]; ring
      _ = (-6 : ZMod p) := by rw [hinv, mul_one]
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hd
    have hp2' := hp.two_le
    omega
  have h2y_ne : (2 * (y : ZMod p)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h2y_sq
    exact h2_ne (by linear_combination h2y_sq)
  let t : ZMod p := s * (2 * (y : ZMod p))⁻¹
  have ht_sq : t * t = (3 : ZMod p) := by
    dsimp only [t]
    have hmul : (2 * (y : ZMod p)) * (2 * (y : ZMod p))⁻¹ = 1 := mul_inv_cancel₀ h2y_ne
    have hinv2 : (-2 : ZMod p) * ((2 * (y : ZMod p))⁻¹ * (2 * (y : ZMod p))⁻¹) = 1 := by
      rw [← h2y_sq]
      calc (2 * (y : ZMod p)) * (2 * (y : ZMod p)) *
            ((2 * (y : ZMod p))⁻¹ * (2 * (y : ZMod p))⁻¹)
          = ((2 * (y : ZMod p)) * (2 * (y : ZMod p))⁻¹) *
            ((2 * (y : ZMod p)) * (2 * (y : ZMod p))⁻¹) := by ring
        _ = 1 := by rw [hmul, mul_one]
    calc s * (2 * (y : ZMod p))⁻¹ * (s * (2 * (y : ZMod p))⁻¹)
        = (s * s) * ((2 * (y : ZMod p))⁻¹ * (2 * (y : ZMod p))⁻¹) := by ring
      _ = 3 * ((-2 : ZMod p) * ((2 * (y : ZMod p))⁻¹ * (2 * (y : ZMod p))⁻¹)) := by
          rw [hs_sq]; ring
      _ = 3 := by rw [hinv2, mul_one]
  have hsq3 : IsSquare ((3 : ℕ) : ZMod p) := ⟨t, by simpa using ht_sq.symm⟩
  have hp_mod3_ne0 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have hp3_cast : (p : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := by
    conv_lhs => rw [← Nat.div_add_mod p 3]
    push_cast
    have : (3 : ZMod 3) = 0 := rfl
    simp [this]
  rcases hp8 with hp8_1 | hp8_3
  · have hsq_p3 : IsSquare (p : ZMod 3) :=
      (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) (by decide : (3 : ℕ) ≠ 2)).mp hsq3
    have hp3_1 : p % 3 = 1 := by
      rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h
      · exact h
      · rw [hp3_cast, h] at hsq_p3
        exact False.elim (zmod3_not_sq_two (by simpa using hsq_p3))
    have h8 : p % 24 % 8 = 1 := by rw [Nat.mod_mod_of_dvd p (by decide), hp8_1]
    have h3 : p % 24 % 3 = 1 := by rw [Nat.mod_mod_of_dvd p (by decide), hp3_1]
    left; omega
  · have hnsq_p3 : ¬ IsSquare (p : ZMod 3) :=
      (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (by omega) (by decide) hp3).mp hsq3
    have hp3_2 : p % 3 = 2 := by
      rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h
      · rw [hp3_cast, h] at hnsq_p3
        exact False.elim (hnsq_p3 ⟨1, by norm_num⟩)
      · exact h
    have h8 : p % 24 % 8 = 3 := by rw [Nat.mod_mod_of_dvd p (by decide), hp8_3]
    have h3 : p % 24 % 3 = 2 := by rw [Nat.mod_mod_of_dvd p (by decide), hp3_2]
    right; omega

private lemma two_adic_conservation {m v u0 y : ℕ} (hm3 : 3 ≤ m)
    (hu0_3 : u0 % 3 ≠ 0) (hu0_odd : u0 % 2 = 1)
    (hfac : 2 * y ^ 2 + 1 = 3 ^ (2 * v) * (2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m))) :
    y % 2 = 1 ∧
    ((v % 2 = 0 ∧ u0 % 4 = 3 ∧ (2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m)) % 16 = 3) ∨
     (v % 2 = 1 ∧ u0 % 4 = 1 ∧ (2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m)) % 16 = 11)) := by
  let M := 2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m)
  have hM24 : M % 24 = 11 := M_mod24 hm3 hu0_3 hu0_odd
  have h3v_mod8 : 3 ^ (2 * v) % 8 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    have : (3 ^ 2) % 8 = 1 := by decide
    rw [this, one_pow]; decide
  have hy_odd : y % 2 = 1 := by
    have h8 : (2 * y ^ 2 + 1) % 8 = 3 := by
      rw [hfac, Nat.mul_mod, h3v_mod8]
      have hM8 : M % 8 = 3 := by
        have := Nat.mod_mod_of_dvd M (by decide : 8 ∣ 24); omega
      rw [hM8]
    by_contra heven
    obtain ⟨k, hk⟩ : 2 ∣ y := Nat.dvd_of_mod_eq_zero (by omega)
    rw [hk, show 2 * (2 * k) ^ 2 + 1 = 1 + 8 * k ^ 2 by ring, Nat.add_mul_mod_self_left] at h8
    omega
  have hy16 : (2 * y ^ 2 + 1) % 16 = 3 := by
    obtain ⟨k, hk⟩ : ∃ k, y = 2 * k + 1 := ⟨y / 2, by omega⟩
    have hev : 2 ∣ k * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact ⟨a * (2 * a + 1), by rw [ha]; ring⟩
      · exact ⟨(2 * a + 1) * (a + 1), by rw [ha]; ring⟩
    obtain ⟨q, hq⟩ := hev
    rw [hk, show 2 * (2 * k + 1) ^ 2 + 1 = 3 + 8 * (k * (k + 1)) by ring, hq,
      show 3 + 8 * (2 * q) = 3 + 16 * q by ring, Nat.add_mul_mod_self_left]
  have hM16 : (u0 % 4 = 3 → M % 16 = 3) ∧ (u0 % 4 = 1 → M % 16 = 11) := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hm_eq : m = 2 * k := by omega
      have h3m4 : 3 ^ m % 4 = 1 := by
        rw [hm_eq, pow_mul, Nat.pow_mod]
        have : (3 ^ 2) % 4 = 1 := by decide
        rw [this, one_pow]; decide
      have h3_2m16 : 3 ^ (2 * m) % 16 = 1 := by
        rw [show 2 * m = 4 * k by omega]; exact pow9_mod16_even k
      constructor
      · intro hu3
        obtain ⟨q, hq⟩ : 4 ∣ 3 ^ m + u0 := Nat.dvd_of_mod_eq_zero (by omega)
        dsimp only [M]
        rw [hq, show 2 * (4 * q) ^ 2 + 3 * 3 ^ (2 * m) = 3 * 3 ^ (2 * m) + 16 * (2 * q ^ 2) by ring,
          Nat.add_mul_mod_self_left, Nat.mul_mod, h3_2m16]
      · intro hu1
        obtain ⟨q, hq⟩ : ∃ q, 3 ^ m + u0 = 4 * q + 2 := ⟨(3 ^ m + u0) / 4, by omega⟩
        dsimp only [M]
        rw [hq, show 2 * (4 * q + 2) ^ 2 + 3 * 3 ^ (2 * m) =
            8 + 3 * 3 ^ (2 * m) + 16 * (2 * q ^ 2 + 2 * q) by ring,
          Nat.add_mul_mod_self_left, Nat.add_mod, Nat.mul_mod, h3_2m16]
    · have hm_eq : m = 2 * k + 1 := by omega
      have h3m4 : 3 ^ m % 4 = 3 := by
        rw [hm_eq, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
        have : (3 ^ 2) % 4 = 1 := by decide
        rw [this, one_pow]; decide
      have h3_2m16 : 3 ^ (2 * m) % 16 = 9 := by
        rw [show 2 * m = 4 * k + 2 by omega]; exact pow9_mod16_odd k
      constructor
      · intro hu3
        obtain ⟨q, hq⟩ : ∃ q, 3 ^ m + u0 = 4 * q + 2 := ⟨(3 ^ m + u0) / 4, by omega⟩
        dsimp only [M]
        rw [hq, show 2 * (4 * q + 2) ^ 2 + 3 * 3 ^ (2 * m) =
            8 + 3 * 3 ^ (2 * m) + 16 * (2 * q ^ 2 + 2 * q) by ring,
          Nat.add_mul_mod_self_left, Nat.add_mod, Nat.mul_mod, h3_2m16]
      · intro hu1
        obtain ⟨q, hq⟩ : 4 ∣ 3 ^ m + u0 := Nat.dvd_of_mod_eq_zero (by omega)
        dsimp only [M]
        rw [hq, show 2 * (4 * q) ^ 2 + 3 * 3 ^ (2 * m) = 3 * 3 ^ (2 * m) + 16 * (2 * q ^ 2) by ring,
          Nat.add_mul_mod_self_left, Nat.mul_mod, h3_2m16]
  refine ⟨hy_odd, ?_⟩
  rcases Nat.even_or_odd v with ⟨j, hj⟩ | ⟨j, hj⟩
  · have h3v16 : 3 ^ (2 * v) % 16 = 1 := by
      rw [show 2 * v = 4 * j by omega]; exact pow9_mod16_even j
    have hM16_eq : M % 16 = 3 := by
      have h1 : (3 ^ (2 * v) * M) % 16 = 3 := by rw [← hfac]; exact hy16
      rw [Nat.mul_mod, h3v16] at h1
      omega
    have hu3 : u0 % 4 = 3 := by
      rcases (show u0 % 4 = 1 ∨ u0 % 4 = 3 by omega) with h | h
      · have := hM16.2 h; omega
      · exact h
    exact Or.inl ⟨by omega, hu3, hM16_eq⟩
  · have h3v16 : 3 ^ (2 * v) % 16 = 9 := by
      rw [show 2 * v = 4 * j + 2 by omega]; exact pow9_mod16_odd j
    have hM16_eq : M % 16 = 11 := by
      have h1 : (3 ^ (2 * v) * M) % 16 = 3 := by rw [← hfac]; exact hy16
      rw [Nat.mul_mod, h3v16] at h1
      have hchk : ∀ r ∈ List.range 16, (9 * r) % 16 = 3 → r = 11 := by decide
      exact hchk (M % 16) (List.mem_range.mpr (Nat.mod_lt M (by decide))) (by simpa using h1)
    have hu1 : u0 % 4 = 1 := by
      rcases (show u0 % 4 = 1 ∨ u0 % 4 = 3 by omega) with h | h
      · exact h
      · have := hM16.1 h; omega
    exact Or.inr ⟨by omega, hu1, hM16_eq⟩

/-! ### Mod-27 digit lock and all-`v` kernel elimination of `m ≤ 7` and `m = 10` -/

private lemma u0_mod27_lock {m u0 : ℕ} (hm3 : 3 ≤ m) (hu0_3 : u0 % 3 ≠ 0)
    (hdig : ∀ i : ℕ, (u0 ^ 2 + 2 * 3 ^ m * u0) / 3 ^ i % 3 ≤ 1) :
    u0 % 27 = 1 ∨ u0 % 27 = 2 ∨ u0 % 27 = 8 ∨ u0 % 27 = 11 ∨
    u0 % 27 = 16 ∨ u0 % 27 = 19 ∨ u0 % 27 = 25 ∨ u0 % 27 = 26 := by
  have hdvd27 : 27 ∣ 2 * 3 ^ m * u0 := by
    have h27 : 3 ^ 3 ∣ 3 ^ m := pow_dvd_pow 3 hm3
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h27 2) u0
  obtain ⟨q, hq⟩ := hdvd27
  have h1 : (u0 ^ 2 % 27) / 3 % 3 ≤ 1 := by
    have hd1 := hdig 1
    rw [hq, pow_one, show u0 ^ 2 + 27 * q = u0 ^ 2 + 3 * (9 * q) by ring,
      Nat.add_mul_div_left _ _ (by decide : 0 < 3),
      show u0 ^ 2 / 3 + 9 * q = u0 ^ 2 / 3 + 3 * (3 * q) by ring,
      Nat.add_mul_mod_self_left] at hd1
    have hmod : (u0 ^ 2 % 27) / 3 % 3 = u0 ^ 2 / 3 % 3 := by
      rw [show (27 : ℕ) = 3 * 9 by decide, Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
    simpa [hmod] using hd1
  have h2 : (u0 ^ 2 % 27) / 9 % 3 ≤ 1 := by
    have hd2 := hdig 2
    rw [hq, show (3 ^ 2 : ℕ) = 9 by decide,
      show u0 ^ 2 + 27 * q = u0 ^ 2 + 9 * (3 * q) by ring,
      Nat.add_mul_div_left _ _ (by decide : 0 < 9), Nat.add_mul_mod_self_left] at hd2
    have hmod : (u0 ^ 2 % 27) / 9 % 3 = u0 ^ 2 / 9 % 3 := by
      rw [show (27 : ℕ) = 9 * 3 by decide, Nat.mod_mul_right_div_self, Nat.mod_mod]
    simpa [hmod] using hd2
  have hsq27 : u0 ^ 2 % 27 = (u0 % 27) ^ 2 % 27 := Nat.pow_mod u0 2 27
  have hmod3 : u0 % 27 % 3 = u0 % 3 := Nat.mod_mod_of_dvd u0 (by decide)
  have hchk : ∀ r ∈ List.range 27, r % 3 ≠ 0 →
      (r ^ 2 % 27) / 3 % 3 ≤ 1 → (r ^ 2 % 27) / 9 % 3 ≤ 1 →
      r = 1 ∨ r = 2 ∨ r = 8 ∨ r = 11 ∨ r = 16 ∨ r = 19 ∨ r = 25 ∨ r = 26 := by decide
  exact hchk (u0 % 27) (List.mem_range.mpr (Nat.mod_lt u0 (by decide)))
    (hmod3 ▸ hu0_3) (hsq27 ▸ h1) (hsq27 ▸ h2)

private lemma has2_sound {k x : ℕ}
    (hdig : ∀ i : ℕ, x / 3 ^ i % 3 ≤ 1) :
    (Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g z => Nat.beq (z % 3) 2 || g (z / 3)) k x) = false := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change (Nat.beq (x % 3) 2 ||
      Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
        (fun _ g z => Nat.beq (z % 3) 2 || g (z / 3)) k (x / 3)) = false
    have h0 : Nat.beq (x % 3) 2 = false := by
      have := hdig 0; simp at this
      rw [Bool.eq_false_iff]; intro h; rw [Nat.beq_eq] at h; omega
    have hdiv : ∀ i : ℕ, (x / 3) / 3 ^ i % 3 ≤ 1 := by
      intro i
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hdig (i + 1)
    rw [h0, Bool.false_or]
    exact ih hdiv

private lemma child_mod (x d : ℕ) (hd : 0 < d) :
    x % (3 * d) = x % d ∨ x % (3 * d) = x % d + d ∨ x % (3 * d) = x % d + 2 * d := by
  have hdiv : x = d * (x / d) + x % d := (Nat.div_add_mod x d).symm
  have hmod3 : x / d = 3 * (x / d / 3) + x / d % 3 := (Nat.div_add_mod (x / d) 3).symm
  have hcomb : x = (x % d + d * (x / d % 3)) + (3 * d) * (x / d / 3) := by
    nlinarith only [hdiv, hmod3]
  have hlt1 : x % d < d := Nat.mod_lt x hd
  have hlt2 : x / d % 3 < 3 := Nat.mod_lt _ (by decide)
  have hlt3 : x % d + d * (x / d % 3) < 3 * d := by nlinarith only [hlt1, hlt2]
  have h1 : x % (3 * d) = x % d + d * (x / d % 3) := by
    conv_lhs => rw [hcomb]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt3]
  rcases (show x / d % 3 = 0 ∨ x / d % 3 = 1 ∨ x / d % 3 = 2 by omega) with h | h | h
  · left; rw [h1, h]; ring
  · right; left; rw [h1, h]; ring
  · right; right; rw [h1, h]; ring

private lemma small_m_elim_sound {m v u0 y : ℕ} (hm3 : 3 ≤ m)
    (hu0_3 : u0 % 3 ≠ 0) (hu0_odd : u0 % 2 = 1)
    (hu0_sq_ge : 3 ^ m ≤ u0 ^ 2) (h4u0 : 4 * u0 < 3 ^ m)
    (hbound : 2 * (u0 ^ 2 + 2 * 3 ^ m * u0) < 3 ^ (2 * m))
    (hdig : ∀ i : ℕ, (u0 ^ 2 + 2 * 3 ^ m * u0) / 3 ^ i % 3 ≤ 1)
    (hfac : 2 * y ^ 2 + 1 = 3 ^ (2 * v) * (2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m)))
    (F : ℕ → Bool)
    (hF : F = fun m0 =>
      let P := 3 ^ m0
      let has2 : ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
          (fun _ g z => Nat.beq (z % 3) 2 || g (z / 3))
      let checkLeaf : ℕ → Bool := fun r =>
        Nat.beq (r % 2) 0 || Nat.blt (r * r) P || Nat.ble P (4 * r) ||
        (let val := r * r + 2 * P * r
         Nat.ble (P * P) (2 * val) || has2 (2 * m0) val ||
         (let M := 2 * (P + r) * (P + r) + 3 * P * P
          Nat.beq (M % 5) 0 || Nat.beq (M % 7) 0 || Nat.beq (M % 79) 0))
      let lift : ℕ → ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ r => checkLeaf r)
          (fun _ g d r =>
            let e := 3 * d
            let br := fun z => Nat.ble P (4 * z) || Nat.beq (z * z / d % 3) 2 || g e z
            br r && br (r + d) && br (r + 2 * d))
      lift (m0 - 1) 3 1 && lift (m0 - 1) 3 2)
    (hker : F m = true) :
    False := by
  subst hF
  let P := 3 ^ m
  let has2 : ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g z => Nat.beq (z % 3) 2 || g (z / 3))
  let checkLeaf : ℕ → Bool := fun r =>
    Nat.beq (r % 2) 0 || Nat.blt (r * r) P || Nat.ble P (4 * r) ||
    (let val := r * r + 2 * P * r
     Nat.ble (P * P) (2 * val) || has2 (2 * m) val ||
     (let M := 2 * (P + r) * (P + r) + 3 * P * P
      Nat.beq (M % 5) 0 || Nat.beq (M % 7) 0 || Nat.beq (M % 79) 0))
  let lift : ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ r => checkLeaf r)
      (fun _ g d r =>
        let e := 3 * d
        let br := fun z => Nat.ble P (4 * z) || Nat.beq (z * z / d % 3) 2 || g e z
        br r && br (r + d) && br (r + 2 * d))
  have hlift : ∀ steps j, j + steps = m → lift steps (3 ^ j) (u0 % 3 ^ j) = true →
      checkLeaf (u0 % 3 ^ m) = true := by
    intro steps
    induction steps with
    | zero =>
      intro j hj hw
      have : j = m := by omega
      subst this; exact hw
    | succ steps ih =>
      intro j hj hw
      let d := 3 ^ j
      let e := 3 * d
      let s := u0 % e
      change ((Nat.ble P (4 * (u0 % d)) || Nat.beq ((u0 % d) * (u0 % d) / d % 3) 2 || lift steps e (u0 % d)) &&
              (Nat.ble P (4 * (u0 % d + d)) || Nat.beq ((u0 % d + d) * (u0 % d + d) / d % 3) 2 || lift steps e (u0 % d + d)) &&
              (Nat.ble P (4 * (u0 % d + 2 * d)) || Nat.beq ((u0 % d + 2 * d) * (u0 % d + 2 * d) / d % 3) 2 || lift steps e (u0 % d + 2 * d))) = true at hw
      rw [Bool.and_eq_true, Bool.and_eq_true] at hw
      have hs : (Nat.ble P (4 * s) || Nat.beq (s * s / d % 3) 2 || lift steps e s) = true := by
        rcases child_mod u0 d (by dsimp [d]; positivity) with h | h | h
        · dsimp only [s, e]; rw [h]; exact hw.1.1
        · dsimp only [s, e]; rw [h]; exact hw.1.2
        · dsimp only [s, e]; rw [h]; exact hw.2
      rw [Bool.or_eq_true, Bool.or_eq_true] at hs
      have h4s_lt : 4 * s < P := by
        have hs_le : s ≤ u0 := Nat.mod_le u0 e
        dsimp only [P]; omega
      have hss_ne2 : s * s / d % 3 ≠ 2 := by
        have hmod_eq : s * s % e = u0 ^ 2 % e := by
          rw [sq]; exact (Nat.mod_modEq u0 e).mul (Nat.mod_modEq u0 e)
        have h1 : s * s / d % 3 = s * s % e / d := by
          dsimp only [e]; rw [mul_comm 3 d, Nat.mod_mul_right_div_self]
        have h2 : u0 ^ 2 % e / d = u0 ^ 2 / d % 3 := by
          dsimp only [e]; rw [mul_comm 3 d, Nat.mod_mul_right_div_self]
        rw [h1, hmod_eq, h2]
        have hj_lt : j < m := by omega
        have hdvd_e : 3 ^ (j + 1) ∣ 2 * 3 ^ m * u0 :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega)) 2) u0
        obtain ⟨q, hq⟩ := hdvd_e
        have hdj := hdig j
        rw [hq, show 3 ^ (j + 1) * q = 3 ^ j * (3 * q) by rw [pow_succ]; ring,
          Nat.add_mul_div_left _ _ (by positivity : 0 < 3 ^ j),
          Nat.add_mul_mod_self_left] at hdj
        dsimp only [d]; omega
      have hnext : lift steps e s = true := by
        rcases hs with (hble | hbeq) | hok
        · rw [Nat.ble_eq] at hble; omega
        · rw [Nat.beq_eq] at hbeq; exact False.elim (hss_ne2 hbeq)
        · exact hok
      have he_pow : e = 3 ^ (j + 1) := (pow_succ' 3 j).symm
      dsimp only [s] at hnext
      rw [he_pow] at hnext
      exact ih (j + 1) (by omega) hnext
  have hker' : (lift (m - 1) 3 1 && lift (m - 1) 3 2) = true := hker
  rw [Bool.and_eq_true] at hker'
  have hroot : lift (m - 1) (3 ^ 1) (u0 % 3 ^ 1) = true := by
    rw [pow_one]
    rcases (show u0 % 3 = 1 ∨ u0 % 3 = 2 by omega) with h | h
    · rw [h]; exact hker'.1
    · rw [h]; exact hker'.2
  have hleaf := hlift (m - 1) 1 (by omega) hroot
  have hu0_modP : u0 % P = u0 := Nat.mod_eq_of_lt (by dsimp [P]; omega)
  rw [show 3 ^ m = P from rfl, hu0_modP] at hleaf
  dsimp only [checkLeaf] at hleaf
  have hb1 : Nat.beq (u0 % 2) 0 = false := by
    rw [Bool.eq_false_iff]; intro h; rw [Nat.beq_eq] at h; omega
  have hb2 : Nat.blt (u0 * u0) P = false := by
    rw [Bool.eq_false_iff]; intro h; rw [Nat.blt_eq] at h; dsimp [P] at h; nlinarith only [hu0_sq_ge, h]
  have hb3 : Nat.ble P (4 * u0) = false := by
    rw [Bool.eq_false_iff]; intro h; rw [Nat.ble_eq] at h; dsimp [P] at h; omega
  have hb4 : Nat.ble (P * P) (2 * (u0 * u0 + 2 * P * u0)) = false := by
    rw [Bool.eq_false_iff]; intro h; rw [Nat.ble_eq] at h
    have hPP : P * P = 3 ^ (2 * m) := by dsimp [P]; rw [← pow_add, two_mul]
    rw [hPP, ← sq] at h; dsimp only [P] at h; omega
  have hb5 : has2 (2 * m) (u0 * u0 + 2 * P * u0) = false := by
    rw [← sq]; exact has2_sound hdig
  simp only [hb1, hb2, hb3, hb4, hb5, Bool.false_or] at hleaf
  let M := 2 * (P + u0) ^ 2 + 3 * 3 ^ (2 * m)
  have hM_eq : 2 * (P + u0) * (P + u0) + 3 * P * P = M := by
    dsimp only [M, P]
    have hPP : 3 ^ m * 3 ^ m = 3 ^ (2 * m) := by rw [← pow_add, two_mul]
    rw [sq, mul_assoc 3 (3 ^ m) (3 ^ m), hPP]; ring
  rw [hM_eq] at hleaf
  rw [Bool.or_eq_true, Bool.or_eq_true] at hleaf
  rcases hleaf with (h5 | h7) | h79
  · rw [Nat.beq_eq] at h5
    have hbad := prime_dvd_M_mod24 hm3 hu0_3 hu0_odd hfac (by decide : Nat.Prime 5)
      (Nat.dvd_of_mod_eq_zero h5)
    omega
  · rw [Nat.beq_eq] at h7
    have hbad := prime_dvd_M_mod24 hm3 hu0_3 hu0_odd hfac (by decide : Nat.Prime 7)
      (Nat.dvd_of_mod_eq_zero h7)
    omega
  · rw [Nat.beq_eq] at h79
    have hbad := prime_dvd_M_mod24 hm3 hu0_3 hu0_odd hfac (by decide : Nat.Prime 79)
      (Nat.dvd_of_mod_eq_zero h79)
    omega

private lemma small_m_kernel (F : ℕ → Bool)
    (hF : F = fun m =>
      let P := 3 ^ m
      let has2 : ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
          (fun _ g z => Nat.beq (z % 3) 2 || g (z / 3))
      let checkLeaf : ℕ → Bool := fun r =>
        Nat.beq (r % 2) 0 || Nat.blt (r * r) P || Nat.ble P (4 * r) ||
        (let val := r * r + 2 * P * r
         Nat.ble (P * P) (2 * val) || has2 (2 * m) val ||
         (let M := 2 * (P + r) * (P + r) + 3 * P * P
          Nat.beq (M % 5) 0 || Nat.beq (M % 7) 0 || Nat.beq (M % 79) 0))
      let lift : ℕ → ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ r => checkLeaf r)
          (fun _ g d r =>
            let e := 3 * d
            let br := fun z => Nat.ble P (4 * z) || Nat.beq (z * z / d % 3) 2 || g e z
            br r && br (r + d) && br (r + 2 * d))
      lift (m - 1) 3 1 && lift (m - 1) 3 2) :
    F 3 = true ∧ F 4 = true ∧ F 5 = true ∧ F 6 = true ∧ F 7 = true ∧ F 10 = true := by
  subst hF
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ### Target hypotheses and main reduction theorem -/

/-- Even-valuation zero-remainder branch (`v = 2 * j ≥ 8`, `m = n - v ≥ 8`, `m ≠ 10`):
locks `u0 % 4 = 3`, `u0 % 27 ∈ {1, 2, 8, 11, 16, 19, 25, 26}`, `y % 2 = 1`, `M % 16 = 3`,
`M % 24 = 11`, and the universal mod-24 prime obstruction `∀ p, p.Prime → p ∣ M → p % 24 ∈ {1, 11}`. -/
def H1 : Prop :=
  ∀ n j u0 y d e : ℕ,
    let v := 2 * j
    let T := 3 ^ n
    let m := n - v
    let u := 3 ^ v * u0
    let M := 2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m)
    16 ≤ n → 4 ≤ j → n ≤ 2 * v → 8 ≤ m → m ≠ 10 →
    u0 % 3 ≠ 0 → u0 % 4 = 3 →
    (u0 % 27 = 1 ∨ u0 % 27 = 2 ∨ u0 % 27 = 8 ∨ u0 % 27 = 11 ∨
     u0 % 27 = 16 ∨ u0 % 27 = 19 ∨ u0 % 27 = 25 ∨ u0 % 27 = 26) →
    3 ^ m ≤ u0 ^ 2 → 4 * u0 < 3 ^ m →
    2 * (u0 ^ 2 + 2 * 3 ^ m * u0) < 3 ^ (2 * m) →
    (∀ i : ℕ, (u0 ^ 2 + 2 * 3 ^ m * u0) / 3 ^ i % 3 ≤ 1) →
    2 * d * e + 1 = 3 * T ^ 2 → d % 2 = 1 → e % 2 = 1 →
    T < 2 * d → 1000 * d < 582 * T → 2581 * T < 1000 * e → e < 3 * T →
    d + e = 2 * y → e = d + 2 * (T + u) → y % 2 = 1 →
    4 ∣ e - d → 2 * 3 ^ v ∣ e - d →
    2 * y ^ 2 + 1 = 3 ^ (2 * v) * M →
    M % 16 = 3 → M % 24 = 11 →
    (∀ p : ℕ, p.Prime → p ∣ M → p % 24 = 1 ∨ p % 24 = 11) →
    False

/-- Odd-valuation zero-remainder branch (`v = 2 * j + 1 ≥ 9`, `m = n - v ≥ 8`, `m ≠ 10`):
locks `u0 % 4 = 1`, `u0 % 27 ∈ {1, 2, 8, 11, 16, 19, 25, 26}`, `y % 2 = 1`, `M % 16 = 11`,
`M % 24 = 11`, and the universal mod-24 prime obstruction `∀ p, p.Prime → p ∣ M → p % 24 ∈ {1, 11}`. -/
def H2 : Prop :=
  ∀ n j u0 y d e : ℕ,
    let v := 2 * j + 1
    let T := 3 ^ n
    let m := n - v
    let u := 3 ^ v * u0
    let M := 2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m)
    17 ≤ n → 4 ≤ j → n ≤ 2 * v → 8 ≤ m → m ≠ 10 →
    u0 % 3 ≠ 0 → u0 % 4 = 1 →
    (u0 % 27 = 1 ∨ u0 % 27 = 2 ∨ u0 % 27 = 8 ∨ u0 % 27 = 11 ∨
     u0 % 27 = 16 ∨ u0 % 27 = 19 ∨ u0 % 27 = 25 ∨ u0 % 27 = 26) →
    3 ^ m ≤ u0 ^ 2 → 4 * u0 < 3 ^ m →
    2 * (u0 ^ 2 + 2 * 3 ^ m * u0) < 3 ^ (2 * m) →
    (∀ i : ℕ, (u0 ^ 2 + 2 * 3 ^ m * u0) / 3 ^ i % 3 ≤ 1) →
    2 * d * e + 1 = 3 * T ^ 2 → d % 2 = 1 → e % 2 = 1 →
    T < 2 * d → 1000 * d < 582 * T → 2581 * T < 1000 * e → e < 3 * T →
    d + e = 2 * y → e = d + 2 * (T + u) → y % 2 = 1 →
    4 ∣ e - d → 2 * 3 ^ v ∣ e - d →
    2 * y ^ 2 + 1 = 3 ^ (2 * v) * M →
    M % 16 = 11 → M % 24 = 11 →
    (∀ p : ℕ, p.Prime → p ∣ M → p % 24 = 1 ∨ p % 24 = 11) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a402459_R3_H1_R1.H2 := by
  intro h1 h2 n v u0 y d e T m u hn16 _ hn2v hvn hu0_3 hu0_odd hu0_sq_ge h4u0 hbound hdig
    hfac hd_odd he_odd hd_lo hd_hi he_lo he_hi hde_sum hde_diff _ _ _ hxy_eq
  have hm3 : 3 ≤ m := by dsimp [m]; omega
  have hqfac : 2 * y ^ 2 + 1 = 3 ^ (2 * v) * (2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m)) :=
    quotient_factor hvn hxy_eq
  have hM24 : (2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m)) % 24 = 11 := M_mod24 hm3 hu0_3 hu0_odd
  have hprime : ∀ p : ℕ, p.Prime → p ∣ 2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m) →
      p % 24 = 1 ∨ p % 24 = 11 :=
    fun p hp hpM => prime_dvd_M_mod24 hm3 hu0_3 hu0_odd hqfac hp hpM
  have hu27 := u0_mod27_lock hm3 hu0_3 hdig
  obtain ⟨hy_odd, h2adic⟩ := two_adic_conservation hm3 hu0_3 hu0_odd hqfac
  have hm_ge8_ne10 : 8 ≤ m ∧ m ≠ 10 := by
    have hrun : ∀ F : ℕ → Bool,
        (F = fun m0 =>
          let P := 3 ^ m0
          let has2 : ℕ → ℕ → Bool :=
            Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
              (fun _ g z => Nat.beq (z % 3) 2 || g (z / 3))
          let checkLeaf : ℕ → Bool := fun r =>
            Nat.beq (r % 2) 0 || Nat.blt (r * r) P || Nat.ble P (4 * r) ||
            (let val := r * r + 2 * P * r
             Nat.ble (P * P) (2 * val) || has2 (2 * m0) val ||
             (let M := 2 * (P + r) * (P + r) + 3 * P * P
              Nat.beq (M % 5) 0 || Nat.beq (M % 7) 0 || Nat.beq (M % 79) 0))
          let lift : ℕ → ℕ → ℕ → Bool :=
            Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ r => checkLeaf r)
              (fun _ g d r =>
                let e := 3 * d
                let br := fun z => Nat.ble P (4 * z) || Nat.beq (z * z / d % 3) 2 || g e z
                br r && br (r + d) && br (r + 2 * d))
          lift (m0 - 1) 3 1 && lift (m0 - 1) 3 2) →
        8 ≤ m ∧ m ≠ 10 := by
      intro F hF
      have hk := small_m_kernel F hF
      constructor
      · by_contra hlt
        have hcases : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
        rcases hcases with hm_eq | hm_eq | hm_eq | hm_eq | hm_eq
        · exact small_m_elim_sound hm3 hu0_3 hu0_odd hu0_sq_ge h4u0 hbound hdig hqfac F hF (hm_eq.symm ▸ hk.1)
        · exact small_m_elim_sound hm3 hu0_3 hu0_odd hu0_sq_ge h4u0 hbound hdig hqfac F hF (hm_eq.symm ▸ hk.2.1)
        · exact small_m_elim_sound hm3 hu0_3 hu0_odd hu0_sq_ge h4u0 hbound hdig hqfac F hF (hm_eq.symm ▸ hk.2.2.1)
        · exact small_m_elim_sound hm3 hu0_3 hu0_odd hu0_sq_ge h4u0 hbound hdig hqfac F hF (hm_eq.symm ▸ hk.2.2.2.1)
        · exact small_m_elim_sound hm3 hu0_3 hu0_odd hu0_sq_ge h4u0 hbound hdig hqfac F hF (hm_eq.symm ▸ hk.2.2.2.2.1)
      · intro hm10
        exact small_m_elim_sound hm3 hu0_3 hu0_odd hu0_sq_ge h4u0 hbound hdig hqfac F hF (hm10.symm ▸ hk.2.2.2.2.2)
    exact hrun _ rfl
  have hdiff_eq : e - d = 2 * 3 ^ v * (3 ^ m + u0) := by
    have hT_eq : T = 3 ^ v * 3 ^ m := by
      dsimp only [T, m]; rw [← pow_add, show v + (n - v) = n by omega]
    have h1 : e - d = 2 * (T + u) := by omega
    rw [h1, hT_eq]; dsimp only [u]; ring
  have h4_diff : 4 ∣ e - d := by
    have h3m_odd : 3 ^ m % 2 = 1 := pow3_mod2 m
    obtain ⟨r, hr⟩ : 2 ∣ 3 ^ m + u0 := Nat.dvd_of_mod_eq_zero (by omega)
    exact ⟨3 ^ v * r, by rw [hdiff_eq, hr]; ring⟩
  have h3v_diff : 2 * 3 ^ v ∣ e - d := ⟨3 ^ m + u0, hdiff_eq⟩
  rcases h2adic with ⟨hv_ev, hu4, hM16⟩ | ⟨hv_od, hu4, hM16⟩
  · obtain ⟨j, hj⟩ : ∃ j, v = 2 * j := ⟨v / 2, by omega⟩
    subst hj
    exact h1 n j u0 y d e hn16 (by dsimp [m] at hm_ge8_ne10; omega) hn2v
      hm_ge8_ne10.1 hm_ge8_ne10.2 hu0_3 hu4 hu27 hu0_sq_ge h4u0 hbound hdig
      hfac hd_odd he_odd hd_lo hd_hi he_lo he_hi hde_sum hde_diff hy_odd
      h4_diff h3v_diff hqfac hM16 hM24 hprime
  · obtain ⟨j, hj⟩ : ∃ j, v = 2 * j + 1 := ⟨v / 2, by omega⟩
    subst hj
    exact h2 n j u0 y d e (by dsimp [m] at hm_ge8_ne10; omega)
      (by dsimp [m] at hm_ge8_ne10; omega) hn2v hm_ge8_ne10.1 hm_ge8_ne10.2
      hu0_3 hu4 hu27 hu0_sq_ge h4u0 hbound hdig
      hfac hd_odd he_odd hd_lo hd_hi he_lo he_hi hde_sum hde_diff hy_odd
      h4_diff h3v_diff hqfac hM16 hM24 hprime

end OMA.R_oeis_a402459_R3_H1_R1_H2_R1
