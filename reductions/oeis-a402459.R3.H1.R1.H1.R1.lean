import OMAReductions.R_oeis_a402459_R3_H1_R1

-- Reduction oeis-a402459.R3.H1.R1.H1.R1 of step oeis-a402459.R3.H1.R1.H1
-- Credit: @Magicalliuning

/-!
# Low-valuation odd-length branch of OEIS A402459 (`R3.H1.R1.H1`):
# mod-24 quadratic-reciprocity prime obstruction, 2-adic conservation law,
# mod-9/27 digit locks, and sharp 4-block root-support bound

Source: https://oeis.org/A402459, `oeis-a402459.R3` of @mn4wdrvvbk-concorde, and
`oeis-a402459.R3.H1.R1` of @Magicalliuning. This reduces the low-valuation
odd-length branch `oeis-a402459.R3.H1.R1.H1` (`2 * v < n`, `16 ≤ n`, `m = n - v`).

Let `M = 2 * (3^m + u0)^2 + 3 * 3^(2 * m)`. We prove unconditionally:
* **Exact quotient factorization and congruences**: `2 * y^2 + 1 = 3^(2 * v) * M`,
  `M % 24 = 11`, `y % 2 = 1`, `4 ∣ (e - d)`, and `2 * 3^v ∣ (e - d)`.
* **Universal mod-24 prime obstruction (quadratic reciprocity)**: every prime divisor
  `p ∣ M` must satisfy `IsSquare (-2 : ZMod p)` (from `p ∣ 2 * y^2 + 1`) AND
  `IsSquare (-6 : ZMod p)` (from `p ∣ 2 * (3^m + u0)^2 + 3 * (3^m)^2` with `p ≠ 3`),
  hence `IsSquare (3 : ZMod p)` and `p % 24 = 1 ∨ p % 24 = 11`.
* **Exact 2-adic conservation law**: comparing `2 * y^2 + 1 ≡ 3 (mod 16)` against
  `3^(2 * v) * M (mod 16)` cancels `m` identically and locks `v % 2 = 0 ↔ u0 % 4 = 3`
  (`M % 16 = 3` for even `v`, `M % 16 = 11` for odd `v`).
* **Conditional mod-9 and mod-27 digit locks on `u0`**: whenever `2 * v + 2 ≤ n`,
  `u0 % 9 ∈ {1, 2, 7, 8}`; whenever `2 * v + 3 ≤ n`,
  `u0 % 27 ∈ {1, 2, 8, 11, 16, 19, 25, 26}`.
* **Unbounded-length sharp 4-block root-support law**: reconstructing the dense
  `(2 * n + 1)`-trit square `y^2 = (T + u)^2 + (3^(2 * n + 1) - 1) / 2 < 3^(2 * n + 1)`
  with `∀ j < 2 * n + 1, 1 ≤ y^2 / 3^j % 3` gives
  `14 * (2 * n + 1) ≤ 13 * (t_y + 1)^2 + 238` (unconditional, zero ABC).

We split by the parity of `v` into `H1` (`v = 2 * j`, `1 ≤ j`, `u0 % 4 = 3`, `M % 16 = 3`)
and `H2` (`v = 2 * j + 1`, `u0 % 4 = 1`, `M % 16 = 11`). Both remain open.
-/

namespace OMA.R_oeis_a402459_R3_H1_R1_H1_R1

/-! ### Exact quotient factorization, mod-24 prime obstruction, and 2-adic conservation -/

private lemma pow3_mod2 (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma pow9_mod16_even (k : ℕ) : 3 ^ (4 * k) % 16 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  have : (3 ^ 4) % 16 = 1 := by decide
  rw [this, one_pow]; decide

private lemma pow9_mod16_odd (k : ℕ) : 3 ^ (4 * k + 2) % 16 = 9 := by
  rw [pow_add, Nat.mul_mod, pow9_mod16_even k]; decide

private lemma y_sq_identity {n v u0 y d e : ℕ}
    (hfac : 2 * d * e + 1 = 3 * (3 ^ n) ^ 2)
    (hsum : d + e = 2 * y) (hdiff : e = d + 2 * (3 ^ n + 3 ^ v * u0)) :
    2 * y ^ 2 + 1 = 2 * (3 ^ n + 3 ^ v * u0) ^ 2 + 3 * (3 ^ n) ^ 2 := by
  have h1 : 4 * d * e + (2 * (3 ^ n + 3 ^ v * u0)) ^ 2 = (2 * y) ^ 2 := by
    nlinarith only [hsum, hdiff]
  nlinarith only [h1, hfac]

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

/-! ### Conditional mod-9 / mod-27 locks and dense-square reconstruction -/

private lemma u0_mod9_of_gap {n v u0 c b : ℕ}
    (hu0_3 : u0 % 3 ≠ 0) (_hdvd_b : 3 ^ (2 * v) ∣ b)
    (hu0_eq : u0 ^ 2 = b / 3 ^ (2 * v) + 3 ^ (n - 2 * v) * c)
    (hb_dig : ∀ i : ℕ, b / 3 ^ i % 3 ≤ 1) (hgap : 2 * v + 2 ≤ n) :
    u0 % 9 = 1 ∨ u0 % 9 = 2 ∨ u0 % 9 = 7 ∨ u0 % 9 = 8 := by
  have hb0_dig : ∀ i : ℕ, (b / 3 ^ (2 * v)) / 3 ^ i % 3 ≤ 1 := by
    intro i; rw [Nat.div_div_eq_div_mul, ← pow_add]; exact hb_dig (2 * v + i)
  have hdvd9 : 9 ∣ 3 ^ (n - 2 * v) * c :=
    dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega : 2 ≤ n - 2 * v)) c
  obtain ⟨q, hq⟩ := hdvd9
  have h1 : (u0 ^ 2 % 9) / 3 % 3 ≤ 1 := by
    have hmod : u0 ^ 2 % 9 = (b / 3 ^ (2 * v)) % 9 := by
      rw [hu0_eq, hq, Nat.add_mul_mod_self_left]
    rw [hmod, show (9 : ℕ) = 3 * 3 by decide, Nat.mod_mul_right_div_self, Nat.mod_mod]
    simpa [pow_one] using hb0_dig 1
  have hsq9 : u0 ^ 2 % 9 = (u0 % 9) ^ 2 % 9 := Nat.pow_mod u0 2 9
  have hmod3 : u0 % 9 % 3 = u0 % 3 := Nat.mod_mod_of_dvd u0 (by decide)
  have hchk : ∀ r ∈ List.range 9, r % 3 ≠ 0 → (r ^ 2 % 9) / 3 % 3 ≤ 1 →
      r = 1 ∨ r = 2 ∨ r = 7 ∨ r = 8 := by decide
  exact hchk (u0 % 9) (List.mem_range.mpr (Nat.mod_lt u0 (by decide))) (hmod3 ▸ hu0_3) (hsq9 ▸ h1)

private lemma u0_mod27_of_gap {n v u0 c b : ℕ}
    (hu0_3 : u0 % 3 ≠ 0) (_hdvd_b : 3 ^ (2 * v) ∣ b)
    (hu0_eq : u0 ^ 2 = b / 3 ^ (2 * v) + 3 ^ (n - 2 * v) * c)
    (hb_dig : ∀ i : ℕ, b / 3 ^ i % 3 ≤ 1) (hgap : 2 * v + 3 ≤ n) :
    u0 % 27 = 1 ∨ u0 % 27 = 2 ∨ u0 % 27 = 8 ∨ u0 % 27 = 11 ∨
    u0 % 27 = 16 ∨ u0 % 27 = 19 ∨ u0 % 27 = 25 ∨ u0 % 27 = 26 := by
  have hb0_dig : ∀ i : ℕ, (b / 3 ^ (2 * v)) / 3 ^ i % 3 ≤ 1 := by
    intro i; rw [Nat.div_div_eq_div_mul, ← pow_add]; exact hb_dig (2 * v + i)
  have hdvd27 : 27 ∣ 3 ^ (n - 2 * v) * c :=
    dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega : 3 ≤ n - 2 * v)) c
  obtain ⟨q, hq⟩ := hdvd27
  have hmod27 : u0 ^ 2 % 27 = (b / 3 ^ (2 * v)) % 27 := by
    rw [hu0_eq, hq, Nat.add_mul_mod_self_left]
  have h1 : (u0 ^ 2 % 27) / 3 % 3 ≤ 1 := by
    rw [hmod27, show (27 : ℕ) = 3 * 9 by decide, Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
    simpa [pow_one] using hb0_dig 1
  have h2 : (u0 ^ 2 % 27) / 9 % 3 ≤ 1 := by
    rw [hmod27, show (27 : ℕ) = 9 * 3 by decide, Nat.mod_mul_right_div_self, Nat.mod_mod]
    simpa [show (3 ^ 2 : ℕ) = 9 by decide] using hb0_dig 2
  have hsq27 : u0 ^ 2 % 27 = (u0 % 27) ^ 2 % 27 := Nat.pow_mod u0 2 27
  have hmod3 : u0 % 27 % 3 = u0 % 3 := Nat.mod_mod_of_dvd u0 (by decide)
  have hchk : ∀ r ∈ List.range 27, r % 3 ≠ 0 →
      (r ^ 2 % 27) / 3 % 3 ≤ 1 → (r ^ 2 % 27) / 9 % 3 ≤ 1 →
      r = 1 ∨ r = 2 ∨ r = 8 ∨ r = 11 ∨ r = 16 ∨ r = 19 ∨ r = 25 ∨ r = 26 := by decide
  exact hchk (u0 % 27) (List.mem_range.mpr (Nat.mod_lt u0 (by decide)))
    (hmod3 ▸ hu0_3) (hsq27 ▸ h1) (hsq27 ▸ h2)

private lemma dense_from_shift {L x y : ℕ}
    (heq : 2 * y ^ 2 + 1 = 2 * x ^ 2 + 3 ^ L)
    (hx_lt : 2 * x ^ 2 + 1 ≤ 3 ^ L)
    (hx_dig : ∀ j < L, x ^ 2 / 3 ^ j % 3 ≤ 1) :
    y ^ 2 < 3 ^ L ∧ ∀ j < L, 1 ≤ y ^ 2 / 3 ^ j % 3 := by
  have hy_lt : y ^ 2 < 3 ^ L := by omega
  have hpow2 : ∀ k, 3 ^ k % 2 = 1 := pow3_mod2
  have hsub : ∀ k, 2 * ((3 ^ k - 1) / 2) = 3 ^ k - 1 := fun k => by
    have := hpow2 k; have := Nat.one_le_pow k 3 (by decide); omega
  have hy_val : y ^ 2 = x ^ 2 + (3 ^ L - 1) / 2 := by
    have := hsub L; have := Nat.one_le_pow L 3 (by decide); omega
  have hstep : ∀ k a b : ℕ, (∀ j < k, a / 3 ^ j % 3 ≤ 1) → b = a + (3 ^ k - 1) / 2 →
      ∀ j < k, 1 ≤ b / 3 ^ j % 3 := by
    intro k
    induction k with
    | zero => intro _ _ _ _ j hj; omega
    | succ k ih =>
      intro a b ha hb j hj
      have hrep : (3 ^ (k + 1) - 1) / 2 = 1 + 3 * ((3 ^ k - 1) / 2) := by
        have h1 := hsub k; have h2 := hsub (k + 1)
        have hp1 := Nat.one_le_pow k 3 (by decide)
        rw [pow_succ'] at h2; omega
      have ha0 : a % 3 ≤ 1 := by simpa using ha 0 (by omega)
      have ha_dec : a = a % 3 + 3 * (a / 3) := (Nat.mod_add_div a 3).symm
      have hb_dec : b = (a % 3 + 1) + 3 * (a / 3 + (3 ^ k - 1) / 2) := by
        rw [hb, hrep]; omega
      cases j with
      | zero =>
        simp only [pow_zero, Nat.div_one]
        rw [hb_dec, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : a % 3 + 1 < 3)]
        omega
      | succ j =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hb_dec,
          Nat.add_mul_div_left _ _ (by decide : 0 < 3),
          Nat.div_eq_of_lt (by omega : a % 3 + 1 < 3), zero_add]
        refine ih (a / 3) (a / 3 + (3 ^ k - 1) / 2) (fun i hi => ?_) rfl j (by omega)
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact ha (i + 1) (by omega)
  exact ⟨hy_lt, hstep L (x ^ 2) (y ^ 2) hx_dig hy_val⟩

private lemma block_digits_le1 {n b d : ℕ}
    (hb_lt : b < 3 ^ n) (hd_lt : d < 3 ^ n)
    (hb : ∀ i : ℕ, b / 3 ^ i % 3 ≤ 1) (hd : ∀ i : ℕ, d / 3 ^ i % 3 ≤ 1) :
    ∀ j < 2 * n + 1, (b + 3 ^ n * d + 3 ^ (2 * n)) / 3 ^ j % 3 ≤ 1 := by
  intro j hj
  by_cases h1 : j < n
  · have h3n : 3 ^ n = 3 ^ j * (3 * 3 ^ (n - j - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have h32n : 3 ^ (2 * n) = 3 ^ j * (3 * 3 ^ (2 * n - j - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [show b + 3 ^ n * d + 3 ^ (2 * n) = b + 3 ^ j * (3 * (3 ^ (n - j - 1) * d + 3 ^ (2 * n - j - 1))) by
        rw [h3n, h32n]; ring,
      Nat.add_mul_div_left _ _ (by positivity : 0 < 3 ^ j), Nat.add_mul_mod_self_left]
    exact hb j
  · by_cases h2 : j < 2 * n
    · have h3j : 3 ^ j = 3 ^ n * 3 ^ (j - n) := by rw [← pow_add, show n + (j - n) = j by omega]
      have h32n : 3 ^ (2 * n) = 3 ^ n * (3 ^ (j - n) * (3 * 3 ^ (2 * n - j - 1))) := by
        rw [← pow_succ', ← pow_add, ← pow_add]; congr 1; omega
      rw [h3j, ← Nat.div_div_eq_div_mul,
        show b + 3 ^ n * d + 3 ^ (2 * n) = b + 3 ^ n * (d + 3 ^ (j - n) * (3 * 3 ^ (2 * n - j - 1))) by
          rw [h32n]; ring,
        Nat.add_mul_div_left _ _ (by positivity : 0 < 3 ^ n), Nat.div_eq_of_lt hb_lt, zero_add,
        Nat.add_mul_div_left _ _ (by positivity : 0 < 3 ^ (j - n)), Nat.add_mul_mod_self_left]
      exact hd (j - n)
    · have hj_eq : j = 2 * n := by omega
      subst hj_eq
      have hbd_lt : b + 3 ^ n * d < 3 ^ (2 * n) := by
        have hpow : 3 ^ (2 * n) = 3 ^ n * 3 ^ n := by rw [two_mul, pow_add]
        rw [hpow]
        calc b + 3 ^ n * d < 3 ^ n + 3 ^ n * d := by omega
          _ = 3 ^ n * (d + 1) := by ring
          _ ≤ 3 ^ n * 3 ^ n := Nat.mul_le_mul_left _ hd_lt
      rw [show b + 3 ^ n * d + 3 ^ (2 * n) = (b + 3 ^ n * d) + 3 ^ (2 * n) * 1 by ring,
        Nat.add_mul_div_left _ _ (by positivity : 0 < 3 ^ (2 * n)), Nat.div_eq_of_lt hbd_lt]

/-! ### Unbounded-length sharp 4-block root-support law (`14 * L ≤ 13 * (t_y + 1)^2 + 238`) -/

private lemma card_wt_succ (n x : ℕ) :
    ((Finset.range (n + 1)).filter fun i => x / 3 ^ i % 3 ≠ 0).card =
      (if x % 3 = 0 then 0 else 1) +
        ((Finset.range n).filter fun i => (x / 3) / 3 ^ i % 3 ≠ 0).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
  simp only [pow_zero, Nat.div_one, pow_succ', ← Nat.div_div_eq_div_mul]
  by_cases h0 : x % 3 = 0
  · simp [h0]
  · simp [h0, add_comm]

private lemma wt_zero_val (n : ℕ) :
    ((Finset.range n).filter fun i => 0 / 3 ^ i % 3 ≠ 0).card = 0 := by simp

private lemma wt_le_len (n x : ℕ) :
    ((Finset.range n).filter fun i => x / 3 ^ i % 3 ≠ 0).card ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

private lemma wt_add (n a b : ℕ) :
    ((Finset.range n).filter fun i => (a + b) / 3 ^ i % 3 ≠ 0).card ≤
      ((Finset.range n).filter fun i => a / 3 ^ i % 3 ≠ 0).card +
      ((Finset.range n).filter fun i => b / 3 ^ i % 3 ≠ 0).card := by
  have hcarry : ∀ m a b c, c ≤ 1 →
      ((Finset.range m).filter fun i => (a + b + c) / 3 ^ i % 3 ≠ 0).card ≤
        ((Finset.range m).filter fun i => a / 3 ^ i % 3 ≠ 0).card +
        ((Finset.range m).filter fun i => b / 3 ^ i % 3 ≠ 0).card + c := by
    intro m
    induction m with
    | zero => intro a b c _; simp
    | succ m ih =>
      intro a b c hc
      rw [card_wt_succ, card_wt_succ, card_wt_succ]
      have ha : a % 3 < 3 := Nat.mod_lt a (by decide)
      have hb : b % 3 < 3 := Nat.mod_lt b (by decide)
      have hdiv : (a + b + c) / 3 = a / 3 + b / 3 + (a % 3 + b % 3 + c) / 3 := by omega
      have hmod : (a + b + c) % 3 = (a % 3 + b % 3 + c) % 3 := by omega
      have hc' : (a % 3 + b % 3 + c) / 3 ≤ 1 := by omega
      have hstep := ih (a / 3) (b / 3) ((a % 3 + b % 3 + c) / 3) hc'
      rw [hdiv, hmod]
      have hbit : (if (a % 3 + b % 3 + c) % 3 = 0 then 0 else 1) +
          (a % 3 + b % 3 + c) / 3 ≤
          (if a % 3 = 0 then 0 else 1) + (if b % 3 = 0 then 0 else 1) + c := by
        split_ifs <;> omega
      omega
  simpa using hcarry n a b 0 (Nat.zero_le 1)

private lemma wt_split (k n x : ℕ) :
    ((Finset.range (k + n)).filter fun i => x / 3 ^ i % 3 ≠ 0).card =
      ((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card +
      ((Finset.range n).filter fun i => (x / 3 ^ k) / 3 ^ i % 3 ≠ 0).card := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, card_wt_succ, card_wt_succ, ih (x / 3), Nat.div_div_eq_div_mul, ← pow_succ', add_assoc]

private lemma wt_mono {k n : ℕ} (h : k ≤ n) (x : ℕ) :
    ((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card ≤
      ((Finset.range n).filter fun i => x / 3 ^ i % 3 ≠ 0).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [wt_split]; exact Nat.le_add_right _ _

private lemma wt_cap {x k : ℕ} (hx : x < 3 ^ k) (n : ℕ) :
    ((Finset.range n).filter fun i => x / 3 ^ i % 3 ≠ 0).card ≤ k := by
  rcases le_total n k with h | h
  · exact (wt_le_len n x).trans h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [wt_split, Nat.div_eq_of_lt hx, wt_zero_val, add_zero]
    exact wt_le_len k x

private lemma wt_shift (k n x : ℕ) :
    ((Finset.range (k + n)).filter fun i => (3 ^ k * x) / 3 ^ i % 3 ≠ 0).card =
      ((Finset.range n).filter fun i => x / 3 ^ i % 3 ≠ 0).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, card_wt_succ, pow_succ', mul_assoc, Nat.mul_mod_right, if_pos rfl, zero_add,
      Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    exact ih

private lemma wt_move (k n x : ℕ) :
    ((Finset.range n).filter fun i => (3 ^ k * x) / 3 ^ i % 3 ≠ 0).card ≤
      ((Finset.range n).filter fun i => x / 3 ^ i % 3 ≠ 0).card := by
  calc ((Finset.range n).filter fun i => (3 ^ k * x) / 3 ^ i % 3 ≠ 0).card
      ≤ ((Finset.range (k + n)).filter fun i => (3 ^ k * x) / 3 ^ i % 3 ≠ 0).card :=
        wt_mono (Nat.le_add_left n k) _
    _ = ((Finset.range n).filter fun i => x / 3 ^ i % 3 ≠ 0).card := wt_shift k n x

private lemma wt_smallmul {u : ℕ} (hu : u ≤ 4) (n k z : ℕ) (hz : z < 3 ^ k) :
    ((Finset.range n).filter fun i => (u * z) / 3 ^ i % 3 ≠ 0).card ≤
      2 * ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card := by
  have h1 : ((Finset.range n).filter fun i => z / 3 ^ i % 3 ≠ 0).card ≤
      ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card := by
    rcases le_total n k with h | h
    · exact wt_mono h z
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [wt_split, Nat.div_eq_of_lt hz, wt_zero_val, add_zero]
  have hu_cases : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
  rcases hu_cases with rfl | rfl | rfl | rfl | rfl
  · simp
  · simpa using h1.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  · rw [show 2 * z = z + z by ring]
    exact (wt_add n z z).trans (by omega)
  · have hm := wt_move 1 n z
    have h2 : ((Finset.range n).filter fun i => z / 3 ^ i % 3 ≠ 0).card ≤
        2 * ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card :=
      h1.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    simpa [pow_one] using hm.trans h2
  · rw [show 4 * z = 3 ^ 1 * z + z by ring]
    have ha := wt_add n (3 ^ 1 * z) z
    have hm := wt_move 1 n z
    omega

private lemma wt_cross (n k l x y : ℕ) (hx : x < 3 ^ k) (hy : y < 3 ^ l) :
    ((Finset.range n).filter fun i => (2 * x * y) / 3 ^ i % 3 ≠ 0).card ≤
      2 * ((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card *
        ((Finset.range l).filter fun i => y / 3 ^ i % 3 ≠ 0).card := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by simp at hx; exact hx
    subst hx0; simp
  | succ k ih =>
    let d := x % 3
    let z := x / 3
    have hx_dec : x = d + 3 * z := by dsimp [d, z]; omega
    have hz : z < 3 ^ k := by dsimp [z]; rw [pow_succ'] at hx; omega
    have hm := ih z hz
    have he : 2 * x * y = (2 * d) * y + 3 ^ 1 * (2 * z * y) := by rw [hx_dec]; ring
    have ha := wt_add n ((2 * d) * y) (3 ^ 1 * (2 * z * y))
    have hshift := wt_move 1 n (2 * z * y)
    rw [he, card_wt_succ]
    change ((Finset.range n).filter fun i => ((2 * d) * y + 3 ^ 1 * (2 * z * y)) / 3 ^ i % 3 ≠ 0).card ≤
      2 * ((if d = 0 then 0 else 1) + ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card) *
        ((Finset.range l).filter fun i => y / 3 ^ i % 3 ≠ 0).card
    by_cases hd0 : d = 0
    · simp only [hd0, mul_zero, zero_mul, zero_add, ↓reduceIte] at ha ⊢
      exact hshift.trans hm
    · have hsm := wt_smallmul (show 2 * d ≤ 4 by dsimp [d]; omega) n l y hy
      simp only [hd0, ↓reduceIte]
      nlinarith only [ha, hshift, hsm, hm]

private lemma wt_sq (n k x : ℕ) (hx : x < 3 ^ k) :
    ((Finset.range n).filter fun i => (x ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
      ((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card *
        (((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card + 1) := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by simp at hx; exact hx
    subst hx0; simp
  | succ k ih =>
    let d := x % 3
    let z := x / 3
    have hx_dec : x = d + 3 * z := by dsimp [d, z]; omega
    have hz : z < 3 ^ k := by dsimp [z]; rw [pow_succ'] at hx; omega
    have hm := ih z hz
    change ((Finset.range n).filter fun i => (z ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
      ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card *
        (((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card + 1) at hm
    have he : x ^ 2 = d ^ 2 + (3 ^ 1 * (2 * d * z) + 3 ^ 2 * z ^ 2) := by rw [hx_dec]; ring
    have ha1 := wt_add n (d ^ 2) (3 ^ 1 * (2 * d * z) + 3 ^ 2 * z ^ 2)
    have ha2 := wt_add n (3 ^ 1 * (2 * d * z)) (3 ^ 2 * z ^ 2)
    have hmv1 := wt_move 1 n (2 * d * z)
    have hmv2 := wt_move 2 n (z ^ 2)
    have hstep : ((Finset.range n).filter fun i => (x ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
        ((Finset.range n).filter fun i => (d ^ 2) / 3 ^ i % 3 ≠ 0).card +
        ((Finset.range n).filter fun i => (2 * d * z) / 3 ^ i % 3 ≠ 0).card +
        ((Finset.range n).filter fun i => (z ^ 2) / 3 ^ i % 3 ≠ 0).card := by
      rw [he]; omega
    rw [card_wt_succ]
    change ((Finset.range n).filter fun i => (x ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
      ((if d = 0 then 0 else 1) + ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card) *
        (((if d = 0 then 0 else 1) + ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card) + 1)
    by_cases hd0 : d = 0
    · simp only [hd0, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, wt_zero_val, zero_add,
        ↓reduceIte] at hstep ⊢
      omega
    · have hd2 : d ^ 2 < 3 ^ 2 := by
        dsimp [d]; have hlt : x % 3 < 3 := Nat.mod_lt x (by decide)
        interval_cases (x % 3) <;> decide
      have hcap := wt_cap hd2 n
      have hsm := wt_smallmul (show 2 * d ≤ 4 by dsimp [d]; omega) n k z hz
      simp only [hd0, ↓reduceIte]
      nlinarith only [hstep, hcap, hsm, hm]

private lemma cat_wt {k l x y : ℕ} (hx : x < 3 ^ k) (hy : y < 3 ^ l) :
    x + 3 ^ k * y < 3 ^ (k + l) ∧
    ((Finset.range (k + l)).filter fun i => (x + 3 ^ k * y) / 3 ^ i % 3 ≠ 0).card =
      ((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card +
      ((Finset.range l).filter fun i => y / 3 ^ i % 3 ≠ 0).card := by
  constructor
  · rw [pow_add]
    calc x + 3 ^ k * y < 3 ^ k + 3 ^ k * y := by omega
      _ = 3 ^ k * (y + 1) := by ring
      _ ≤ 3 ^ k * 3 ^ l := Nat.mul_le_mul_left _ hy
  · rw [wt_split, Nat.add_mul_div_left _ _ (by positivity : 0 < 3 ^ k), Nat.div_eq_of_lt hx, zero_add]
    congr 1
    have hfilt : (Finset.range k).filter (fun i => (x + 3 ^ k * y) / 3 ^ i % 3 ≠ 0) =
        (Finset.range k).filter (fun i => x / 3 ^ i % 3 ≠ 0) := by
      refine Finset.filter_congr fun i hi => ?_
      have hik : i < k := Finset.mem_range.mp hi
      have h3k : 3 ^ k = 3 ^ i * (3 * 3 ^ (k - i - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [h3k, mul_assoc, Nat.add_mul_div_left _ _ (by positivity : 0 < 3 ^ i),
        mul_assoc, Nat.add_mul_mod_self_left]
    rw [hfilt]

private lemma cut_wt {k l z : ℕ} (hz : z < 3 ^ (k + l)) :
    ∃ x y, x < 3 ^ k ∧ y < 3 ^ l ∧ z = x + 3 ^ k * y ∧
      ((Finset.range (k + l)).filter fun i => z / 3 ^ i % 3 ≠ 0).card =
        ((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card +
        ((Finset.range l).filter fun i => y / 3 ^ i % 3 ≠ 0).card := by
  let x := z % 3 ^ k
  let y := z / 3 ^ k
  have hx : x < 3 ^ k := Nat.mod_lt z (by positivity)
  have hy : y < 3 ^ l := by
    dsimp [y]
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ k), ← pow_add, add_comm]
    exact hz
  have heq : z = x + 3 ^ k * y := (Nat.mod_add_div z (3 ^ k)).symm
  exact ⟨x, y, hx, hy, heq, by rw [heq]; exact (cat_wt hx hy).2⟩

private lemma core_opt_sharp {wA wB wC wD t m : ℕ}
    (ht : t = wA + wB + wC + wD)
    (hl_m : m ≤ wA * (wA + 1) + 2 * wA * wB)
    (hr_m : m ≤ wD * (wD + 1) + 2 * wD * wC)
    (hm_m : 3 * m + 2 * wA * wD + 2 * wB * wC ≤ t * (t + 1)) :
    56 * m ≤ 13 * (t + 1) ^ 2 := by
  by_cases hm0 : m = 0
  · rw [hm0]; omega
  · have hopt : 12 * (m : ℤ) * ((t : ℤ) + 1) ^ 2 + 4 * (m : ℤ) ^ 2 ≤
        3 * (((t : ℤ) + 1) ^ 2) ^ 2 := by
      let aZ : ℤ := 2 * wA + 1
      let bZ : ℤ := 2 * wB
      let cZ : ℤ := 2 * wC
      let dZ : ℤ := 2 * wD + 1
      let SZ : ℤ := 2 * (t + 1)
      let MZ : ℤ := 4 * m
      have hSZ : SZ = aZ + bZ + cZ + dZ := by dsimp [SZ, aZ, bZ, cZ, dZ]; omega
      have hlZ : MZ ≤ aZ * (aZ + 2 * bZ) := by
        have : (m : ℤ) ≤ wA * (wA + 1) + 2 * wA * wB := by exact_mod_cast hl_m
        dsimp [MZ, aZ, bZ]; nlinarith
      have hrZ : MZ ≤ dZ * (dZ + 2 * cZ) := by
        have : (m : ℤ) ≤ wD * (wD + 1) + 2 * wD * wC := by exact_mod_cast hr_m
        dsimp [MZ, dZ, cZ]; nlinarith
      have hmZ : 3 * MZ + 2 * aZ * dZ + 2 * bZ * cZ ≤ SZ ^ 2 := by
        have : 3 * (m : ℤ) + 2 * wA * wD + 2 * wB * wC ≤ t * (t + 1) := by exact_mod_cast hm_m
        have hle : (wA : ℤ) + wD ≤ t := by exact_mod_cast (show wA + wD ≤ t by omega)
        dsimp [MZ, SZ, aZ, bZ, cZ, dZ]; nlinarith
      have hprod : MZ ^ 2 ≤ aZ * dZ * (aZ + 2 * bZ) * (dZ + 2 * cZ) := by
        have ha0 : 0 ≤ aZ := by dsimp [aZ]; omega
        have hb0 : 0 ≤ bZ := by dsimp [bZ]; omega
        have hM0 : 0 ≤ MZ := by dsimp [MZ]; omega
        calc MZ ^ 2 = MZ * MZ := sq MZ
          _ ≤ (aZ * (aZ + 2 * bZ)) * (dZ * (dZ + 2 * cZ)) :=
              mul_le_mul hlZ hrZ hM0 (by positivity)
          _ = aZ * dZ * (aZ + 2 * bZ) * (dZ + 2 * cZ) := by ring
      have hamgm : 4 * (6 * aZ * dZ) * (2 * (aZ + 2 * bZ) * (dZ + 2 * cZ)) ≤
          (6 * aZ * dZ + 2 * (aZ + 2 * bZ) * (dZ + 2 * cZ)) ^ 2 := by
        nlinarith only [sq_nonneg (6 * aZ * dZ - 2 * (aZ + 2 * bZ) * (dZ + 2 * cZ))]
      have hsum : 6 * aZ * dZ + 2 * (aZ + 2 * bZ) * (dZ + 2 * cZ) ≤
          SZ ^ 2 + 4 * aZ * dZ + 4 * bZ * cZ := by
        rw [hSZ]; nlinarith only [sq_nonneg (aZ + bZ - cZ - dZ)]
      have htop : SZ ^ 2 + 4 * aZ * dZ + 4 * bZ * cZ ≤ 3 * SZ ^ 2 - 6 * MZ := by linarith only [hmZ]
      have hchain : 0 ≤ 6 * aZ * dZ + 2 * (aZ + 2 * bZ) * (dZ + 2 * cZ) := by
        dsimp [aZ, bZ, cZ, dZ]; positivity
      have hsq := pow_le_pow_left₀ hchain (hsum.trans htop) 2
      have hf : 48 * MZ ^ 2 ≤ (3 * SZ ^ 2 - 6 * MZ) ^ 2 := by nlinarith only [hprod, hamgm, hsq]
      dsimp [MZ, SZ] at hf; nlinarith only [hf]
    by_contra hlt
    have hltZ : (13 * ((t + 1) ^ 2 : ℕ) : ℤ) < 56 * (m : ℤ) := by
      exact_mod_cast (show 13 * (t + 1) ^ 2 < 56 * m by omega)
    have huZ : ((t : ℤ) + 1) ^ 2 = (((t + 1) ^ 2 : ℕ) : ℤ) := by push_cast; rfl
    rw [← huZ] at hltZ
    have hpos : (0 : ℤ) < 13 * ((t : ℤ) + 1) ^ 2 + 4 * m := by positivity
    have hneg : 3 * (13 * ((t : ℤ) + 1) ^ 2 - 56 * m) * (13 * ((t : ℤ) + 1) ^ 2 + 4 * m) < 0 := by
      nlinarith only [hltZ, hpos]
    have hid : 169 * (3 * (((t : ℤ) + 1) ^ 2) ^ 2 - 12 * m * ((t : ℤ) + 1) ^ 2 - 4 * m ^ 2) +
        4 * m ^ 2 =
        3 * (13 * ((t : ℤ) + 1) ^ 2 - 56 * m) * (13 * ((t : ℤ) + 1) ^ 2 + 4 * m) := by ring
    nlinarith only [hopt, hneg, hid, sq_nonneg (m : ℤ)]

private lemma dense_four_sharp {L y : ℕ} (hy : y ^ 2 < 3 ^ L)
    (hw : ∀ j < L, 1 ≤ y ^ 2 / 3 ^ j % 3) :
    14 * L ≤ 13 * (((Finset.range ((L + 1) / 2)).filter fun i => y / 3 ^ i % 3 ≠ 0).card + 1) ^ 2 + 238 := by
  have hwt_y2 : ((Finset.range L).filter fun i => y ^ 2 / 3 ^ i % 3 ≠ 0).card = L := by
    have hfilt : (Finset.range L).filter (fun i => y ^ 2 / 3 ^ i % 3 ≠ 0) = Finset.range L := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
      intro hi; have := hw i hi; omega
    rw [hfilt, Finset.card_range]
  let H := (L + 1) / 2
  let k := H / 4
  have hl : L ≤ 2 * H := by omega
  have hb : y < 3 ^ H := by
    by_contra hh
    have hs := Nat.pow_le_pow_left (show 3 ^ H ≤ y by omega) 2
    rw [← pow_mul, mul_comm H 2] at hs
    have := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hl
    omega
  let l := H - 3 * k
  have hkl : k ≤ l := by omega
  have hh : H = (k + k + l) + k := by omega
  obtain ⟨R, D, hR, hD, eR, wR⟩ := cut_wt (k := k + k + l) (l := k) (z := y) (by rwa [← hh])
  obtain ⟨U, C, hU, hC, eU, wU⟩ := cut_wt hR
  obtain ⟨A, B, hA, hB, eV, wV⟩ := cut_wt hU
  let wA := ((Finset.range k).filter fun i => A / 3 ^ i % 3 ≠ 0).card
  let wB := ((Finset.range k).filter fun i => B / 3 ^ i % 3 ≠ 0).card
  let wC := ((Finset.range l).filter fun i => C / 3 ^ i % 3 ≠ 0).card
  let wD := ((Finset.range k).filter fun i => D / 3 ^ i % 3 ≠ 0).card
  let t := ((Finset.range H).filter fun i => y / 3 ^ i % 3 ≠ 0).card
  have ht_eq : t = wA + wB + wC + wD := by
    dsimp only [t, wA, wB, wC, wD]; rw [hh, wR, wU, wV]
  have hW : L ≤ ((Finset.range (2 * H)).filter fun i => y ^ 2 / 3 ^ i % 3 ≠ 0).card := by
    rw [← hwt_y2]; exact wt_mono hl (y ^ 2)
  have hlower :
      ((Finset.range (2 * H)).filter fun i => y ^ 2 / 3 ^ i % 3 ≠ 0).card + 2 * k ≤
      2 * H + wA * (wA + 1) + 2 * wA * wB := by
    let z := C + 3 ^ l * D
    let v := B ^ 2 + 2 * (A + 3 ^ k * B) * z + 3 ^ (2 * k) * z ^ 2
    have hy_eq : y = A + 3 ^ k * B + 3 ^ (2 * k) * z := by
      dsimp only [z]; rw [eR, eU, eV, show 2 * k = k + k by omega, pow_add (3 : ℕ) (k + k) l]; ring
    have eq : y ^ 2 = A ^ 2 + 3 ^ k * (2 * A * B) + 3 ^ (2 * k) * v := by
      rw [hy_eq]; dsimp only [v]; rw [mul_comm 2 k, pow_mul]; ring
    have hu : ((Finset.range (2 * H)).filter fun i => (3 ^ (2 * k) * v) / 3 ^ i % 3 ≠ 0).card ≤
        2 * H - 2 * k := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 * k ≤ 2 * H by omega)
      rw [hm, wt_shift, Nat.add_sub_cancel_left]; exact wt_le_len _ _
    rw [eq]
    have h1 := wt_add (2 * H) (A ^ 2 + 3 ^ k * (2 * A * B)) (3 ^ (2 * k) * v)
    have h2 := wt_add (2 * H) (A ^ 2) (3 ^ k * (2 * A * B))
    have h3 : ((Finset.range (2 * H)).filter fun i => (A ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
        wA * (wA + 1) := wt_sq (2 * H) k A hA
    have h4 : ((Finset.range (2 * H)).filter fun i => (3 ^ k * (2 * A * B)) / 3 ^ i % 3 ≠ 0).card ≤
        2 * wA * wB := (wt_move k (2 * H) _).trans (wt_cross (2 * H) k k A B hA hB)
    omega
  have hupper :
      ((Finset.range (2 * H)).filter fun i => y ^ 2 / 3 ^ i % 3 ≠ 0).card + 2 * k ≤
      2 * H + 1 + wD * (wD + 1) + 2 * wD * wC := by
    let s := 2 * k + l
    have hU2 : U < 3 ^ (2 * k) := by rwa [two_mul]
    have hr : U + 3 ^ (2 * k) * C < 3 ^ s := (cat_wt hU2 hC).1
    have hud : D * U < 3 ^ s := by
      have h1 := Nat.mul_lt_mul_of_lt_of_lt hD hU2
      rw [← pow_add] at h1
      exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [s]; omega))
    let z := (U + 3 ^ (2 * k) * C) ^ 2 + 2 * 3 ^ s * (D * U)
    have hz : z < 3 ^ (2 * s + 1) := by
      rw [pow_succ, mul_comm 2 s, pow_mul]
      dsimp only [z]
      nlinarith only [Nat.pow_lt_pow_left hr (by decide : 2 ≠ 0),
        Nat.mul_lt_mul_of_pos_left hud (show 0 < 3 ^ s by positivity)]
    have hy_eq : y = U + 3 ^ (2 * k) * C + 3 ^ s * D := by
      dsimp only [s]; rw [eR, eU, two_mul]
    have eq : y ^ 2 = z + (3 ^ (2 * s) * D ^ 2 + 3 ^ (s + 2 * k) * (2 * D * C)) := by
      rw [hy_eq, pow_add, mul_comm 2 s, pow_mul (3 : ℕ) s 2]; dsimp only [z]; ring
    rw [eq]
    have h1 := wt_add (2 * H) z (3 ^ (2 * s) * D ^ 2 + 3 ^ (s + 2 * k) * (2 * D * C))
    have h2 := wt_add (2 * H) (3 ^ (2 * s) * D ^ 2) (3 ^ (s + 2 * k) * (2 * D * C))
    have h3 : ((Finset.range (2 * H)).filter fun i => (3 ^ (2 * s) * D ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
        wD * (wD + 1) := (wt_move (2 * s) (2 * H) _).trans (wt_sq (2 * H) k D hD)
    have h4 : ((Finset.range (2 * H)).filter fun i => (3 ^ (s + 2 * k) * (2 * D * C)) / 3 ^ i % 3 ≠ 0).card ≤
        2 * wD * wC := (wt_move (s + 2 * k) (2 * H) _).trans (wt_cross (2 * H) k l D C hD hC)
    have h5 := wt_cap hz (2 * H)
    dsimp only [s] at h5; omega
  have hmid :
      ((Finset.range (2 * H)).filter fun i => y ^ 2 / 3 ^ i % 3 ≠ 0).card +
        2 * wA * wD + 2 * wB * wC ≤
      2 * k + (l - k) + 2 + t * (t + 1) := by
    let r := l - k
    let s := 2 * k + l
    have hs : s = 3 * k + r := by dsimp [s, r]; omega
    let mid := 3 ^ r * (2 * A * D) + 2 * B * C
    have hmid_lt : mid < 3 ^ (2 * k + r + 2) := by
      have h1 : A * D < 3 ^ (2 * k) := by rw [two_mul, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hA hD
      have h2 : B * C < 3 ^ (2 * k + r) := by
        rw [show 2 * k + r = k + l by dsimp [r]; omega, pow_add]
        exact Nat.mul_lt_mul_of_lt_of_lt hB hC
      have h3 : 3 ^ r * (2 * A * D) < 2 * 3 ^ (2 * k + r) := by
        have := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h1 (by decide : 0 < 2))
          (by positivity : 0 < 3 ^ r)
        rw [show 3 ^ r * (2 * (A * D)) = 3 ^ r * (2 * A * D) by ring,
          show 3 ^ r * (2 * 3 ^ (2 * k)) = 2 * 3 ^ (2 * k + r) by rw [pow_add]; ring] at this
        exact this
      have h4 : 3 ^ (2 * k + r + 2) = 9 * 3 ^ (2 * k + r) := by rw [pow_add]; ring
      have hp0 : 0 < 3 ^ (2 * k + r) := by positivity
      dsimp only [mid]; linarith only [h2, h3, h4, hp0]
    have hy_eq : y = A + 3 ^ k * B + 3 ^ (2 * k) * C + 3 ^ s * D := by
      dsimp only [s]; rw [eR, eU, eV, two_mul]
    have hpow1 : 3 ^ s = 3 ^ (3 * k) * 3 ^ r := by rw [hs, pow_add]
    have hpow2 : 3 ^ (2 * k) = 3 ^ k * 3 ^ k := by rw [two_mul, pow_add]
    have hpow3 : 3 ^ (3 * k) = 3 ^ k * 3 ^ (2 * k) := by
      rw [← pow_add]; congr 1; omega
    have hpow4 : 3 ^ (2 * k + 2 * k) = 3 ^ (2 * k) * 3 ^ (2 * k) := pow_add 3 (2 * k) (2 * k)
    have hpow5 : 3 ^ (s + k) = 3 ^ s * 3 ^ k := pow_add 3 s k
    have hpow6 : 3 ^ (s + 2 * k) = 3 ^ s * 3 ^ (2 * k) := pow_add 3 s (2 * k)
    have hpow7 : 3 ^ (2 * s) = 3 ^ s * 3 ^ s := by rw [two_mul, pow_add]
    have eq : y ^ 2 =
        A ^ 2 + 3 ^ k * (2 * A * B) +
        3 ^ (2 * k) * B ^ 2 + 3 ^ (2 * k) * (2 * A * C) +
        3 ^ (3 * k) * mid +
        3 ^ (2 * k + 2 * k) * C ^ 2 +
        3 ^ (s + k) * (2 * B * D) +
        3 ^ (s + 2 * k) * (2 * C * D) +
        3 ^ (2 * s) * D ^ 2 := by
      rw [hy_eq]; dsimp only [mid]
      rw [hpow7, hpow6, hpow5, hpow4, hpow1, hpow3, hpow2]; ring
    rw [eq]
    have ha1 := wt_add (2 * H) (A ^ 2 + 3 ^ k * (2 * A * B) + 3 ^ (2 * k) * B ^ 2 + 3 ^ (2 * k) * (2 * A * C) + 3 ^ (3 * k) * mid + 3 ^ (2 * k + 2 * k) * C ^ 2 + 3 ^ (s + k) * (2 * B * D) + 3 ^ (s + 2 * k) * (2 * C * D)) (3 ^ (2 * s) * D ^ 2)
    have ha2 := wt_add (2 * H) (A ^ 2 + 3 ^ k * (2 * A * B) + 3 ^ (2 * k) * B ^ 2 + 3 ^ (2 * k) * (2 * A * C) + 3 ^ (3 * k) * mid + 3 ^ (2 * k + 2 * k) * C ^ 2 + 3 ^ (s + k) * (2 * B * D)) (3 ^ (s + 2 * k) * (2 * C * D))
    have ha3 := wt_add (2 * H) (A ^ 2 + 3 ^ k * (2 * A * B) + 3 ^ (2 * k) * B ^ 2 + 3 ^ (2 * k) * (2 * A * C) + 3 ^ (3 * k) * mid + 3 ^ (2 * k + 2 * k) * C ^ 2) (3 ^ (s + k) * (2 * B * D))
    have ha4 := wt_add (2 * H) (A ^ 2 + 3 ^ k * (2 * A * B) + 3 ^ (2 * k) * B ^ 2 + 3 ^ (2 * k) * (2 * A * C) + 3 ^ (3 * k) * mid) (3 ^ (2 * k + 2 * k) * C ^ 2)
    have ha5 := wt_add (2 * H) (A ^ 2 + 3 ^ k * (2 * A * B) + 3 ^ (2 * k) * B ^ 2 + 3 ^ (2 * k) * (2 * A * C)) (3 ^ (3 * k) * mid)
    have ha6 := wt_add (2 * H) (A ^ 2 + 3 ^ k * (2 * A * B) + 3 ^ (2 * k) * B ^ 2) (3 ^ (2 * k) * (2 * A * C))
    have ha7 := wt_add (2 * H) (A ^ 2 + 3 ^ k * (2 * A * B)) (3 ^ (2 * k) * B ^ 2)
    have ha8 := wt_add (2 * H) (A ^ 2) (3 ^ k * (2 * A * B))
    have h1 : ((Finset.range (2 * H)).filter fun i => (A ^ 2) / 3 ^ i % 3 ≠ 0).card ≤ wA * (wA + 1) :=
      wt_sq (2 * H) k A hA
    have h2 : ((Finset.range (2 * H)).filter fun i => (3 ^ k * (2 * A * B)) / 3 ^ i % 3 ≠ 0).card ≤ 2 * wA * wB :=
      (wt_move k (2 * H) _).trans (wt_cross (2 * H) k k A B hA hB)
    have h3 : ((Finset.range (2 * H)).filter fun i => (3 ^ (2 * k) * B ^ 2) / 3 ^ i % 3 ≠ 0).card ≤ wB * (wB + 1) :=
      (wt_move (2 * k) (2 * H) _).trans (wt_sq (2 * H) k B hB)
    have h4 : ((Finset.range (2 * H)).filter fun i => (3 ^ (2 * k) * (2 * A * C)) / 3 ^ i % 3 ≠ 0).card ≤ 2 * wA * wC :=
      (wt_move (2 * k) (2 * H) _).trans (wt_cross (2 * H) k l A C hA hC)
    have h5 : ((Finset.range (2 * H)).filter fun i => (3 ^ (3 * k) * mid) / 3 ^ i % 3 ≠ 0).card ≤ 2 * k + r + 2 :=
      (wt_move (3 * k) (2 * H) _).trans (wt_cap hmid_lt (2 * H))
    have h6 : ((Finset.range (2 * H)).filter fun i => (3 ^ (2 * k + 2 * k) * C ^ 2) / 3 ^ i % 3 ≠ 0).card ≤ wC * (wC + 1) :=
      (wt_move (2 * k + 2 * k) (2 * H) _).trans (wt_sq (2 * H) l C hC)
    have h7 : ((Finset.range (2 * H)).filter fun i => (3 ^ (s + k) * (2 * B * D)) / 3 ^ i % 3 ≠ 0).card ≤ 2 * wB * wD :=
      (wt_move (s + k) (2 * H) _).trans (wt_cross (2 * H) k k B D hB hD)
    have h8 : ((Finset.range (2 * H)).filter fun i => (3 ^ (s + 2 * k) * (2 * C * D)) / 3 ^ i % 3 ≠ 0).card ≤ 2 * wC * wD :=
      (wt_move (s + 2 * k) (2 * H) _).trans (wt_cross (2 * H) l k C D hC hD)
    have h9 : ((Finset.range (2 * H)).filter fun i => (3 ^ (2 * s) * D ^ 2) / 3 ^ i % 3 ≠ 0).card ≤ wD * (wD + 1) :=
      (wt_move (2 * s) (2 * H) _).trans (wt_sq (2 * H) k D hD)
    have hident : wA * (wA + 1) + 2 * wA * wB + wB * (wB + 1) + 2 * wA * wC +
        wC * (wC + 1) + 2 * wB * wD + 2 * wC * wD + wD * (wD + 1) +
        (2 * wA * wD + 2 * wB * wC) = t * (t + 1) := by
      rw [ht_eq]; ring
    have hsum_all : ((Finset.range (2 * H)).filter fun i => (A ^ 2 + 3 ^ k * (2 * A * B) + 3 ^ (2 * k) * B ^ 2 + 3 ^ (2 * k) * (2 * A * C) + 3 ^ (3 * k) * mid + 3 ^ (2 * k + 2 * k) * C ^ 2 + 3 ^ (s + k) * (2 * B * D) + 3 ^ (s + 2 * k) * (2 * C * D) + 3 ^ (2 * s) * D ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
        wA * (wA + 1) + 2 * wA * wB + wB * (wB + 1) + 2 * wA * wC + (2 * k + r + 2) +
        wC * (wC + 1) + 2 * wB * wD + 2 * wC * wD + wD * (wD + 1) := by
      linarith only [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    dsimp only [r] at hsum_all
    linarith only [hsum_all, hident]
  let m := L + 2 * k - (2 * H + 2)
  have hcore : 56 * m ≤ 13 * (t + 1) ^ 2 := by
    by_cases hm0 : m = 0
    · rw [hm0]; omega
    · exact core_opt_sharp ht_eq (by omega) (by omega) (by omega)
  have hd : L ≤ 4 * m + 17 := by dsimp only [m, k, H]; omega
  dsimp only [t, H] at hcore
  nlinarith only [hcore, hd]

/-! ### Target hypotheses and main reduction theorem -/

/-- Even-valuation low-valuation branch (`v = 2 * j ≥ 2`, `4 * j < n`, `16 ≤ n`):
locks `u0 % 4 = 3`, `y % 2 = 1`, `M % 16 = 3`, `M % 24 = 11`, universal mod-24
prime obstruction on `M`, conditional mod-9/27 locks, and sharp 4-block support bound. -/
def H1 : Prop :=
  ∀ n j u0 c b y d e : ℕ,
    let v := 2 * j
    let T := 3 ^ n
    let m := n - v
    let u := 3 ^ v * u0
    let M := 2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m)
    let ty := ((Finset.range (n + 1)).filter fun i => y / 3 ^ i % 3 ≠ 0).card
    16 ≤ n → 1 ≤ j → 2 * v < n → v + 3 ≤ n →
    u0 % 3 ≠ 0 → u0 % 4 = 3 → 4 * u < T →
    3 ^ v ≤ c → c % 3 ≠ 2 → (3 * v < n → c ≠ 3 ^ (v + 1)) →
    2 * b < T → 2 * (2 * u + c) < T →
    3 ^ (2 * v) ∣ b → u0 ^ 2 = b / 3 ^ (2 * v) + 3 ^ (n - 2 * v) * c →
    (∀ i : ℕ, b / 3 ^ i % 3 ≤ 1) → (∀ i : ℕ, (2 * u + c) / 3 ^ i % 3 ≤ 1) →
    (2 * v + 2 ≤ n → u0 % 9 = 1 ∨ u0 % 9 = 2 ∨ u0 % 9 = 7 ∨ u0 % 9 = 8) →
    (2 * v + 3 ≤ n → u0 % 27 = 1 ∨ u0 % 27 = 2 ∨ u0 % 27 = 8 ∨ u0 % 27 = 11 ∨
      u0 % 27 = 16 ∨ u0 % 27 = 19 ∨ u0 % 27 = 25 ∨ u0 % 27 = 26) →
    2 * d * e + 1 = 3 * T ^ 2 → d % 2 = 1 → e % 2 = 1 →
    d + e = 2 * y → e = d + 2 * (T + u) → y % 2 = 1 →
    4 ∣ e - d → 2 * 3 ^ v ∣ e - d →
    2 * y ^ 2 + 1 = 3 ^ (2 * v) * M → M % 16 = 3 → M % 24 = 11 →
    (∀ p : ℕ, p.Prime → p ∣ M → p % 24 = 1 ∨ p % 24 = 11) →
    14 * (2 * n + 1) ≤ 13 * (ty + 1) ^ 2 + 238 →
    False

/-- Odd-valuation low-valuation branch (`v = 2 * j + 1 ≥ 1`, `4 * j + 2 < n`, `16 ≤ n`):
locks `u0 % 4 = 1`, `y % 2 = 1`, `M % 16 = 11`, `M % 24 = 11`, universal mod-24
prime obstruction on `M`, conditional mod-9/27 locks, and sharp 4-block support bound. -/
def H2 : Prop :=
  ∀ n j u0 c b y d e : ℕ,
    let v := 2 * j + 1
    let T := 3 ^ n
    let m := n - v
    let u := 3 ^ v * u0
    let M := 2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m)
    let ty := ((Finset.range (n + 1)).filter fun i => y / 3 ^ i % 3 ≠ 0).card
    16 ≤ n → 2 * v < n → v + 3 ≤ n →
    u0 % 3 ≠ 0 → u0 % 4 = 1 → 4 * u < T →
    3 ^ v ≤ c → c % 3 ≠ 2 → (3 * v < n → c ≠ 3 ^ (v + 1)) →
    2 * b < T → 2 * (2 * u + c) < T →
    3 ^ (2 * v) ∣ b → u0 ^ 2 = b / 3 ^ (2 * v) + 3 ^ (n - 2 * v) * c →
    (∀ i : ℕ, b / 3 ^ i % 3 ≤ 1) → (∀ i : ℕ, (2 * u + c) / 3 ^ i % 3 ≤ 1) →
    (2 * v + 2 ≤ n → u0 % 9 = 1 ∨ u0 % 9 = 2 ∨ u0 % 9 = 7 ∨ u0 % 9 = 8) →
    (2 * v + 3 ≤ n → u0 % 27 = 1 ∨ u0 % 27 = 2 ∨ u0 % 27 = 8 ∨ u0 % 27 = 11 ∨
      u0 % 27 = 16 ∨ u0 % 27 = 19 ∨ u0 % 27 = 25 ∨ u0 % 27 = 26) →
    2 * d * e + 1 = 3 * T ^ 2 → d % 2 = 1 → e % 2 = 1 →
    d + e = 2 * y → e = d + 2 * (T + u) → y % 2 = 1 →
    4 ∣ e - d → 2 * 3 ^ v ∣ e - d →
    2 * y ^ 2 + 1 = 3 ^ (2 * v) * M → M % 16 = 11 → M % 24 = 11 →
    (∀ p : ℕ, p.Prime → p ∣ M → p % 24 = 1 ∨ p % 24 = 11) →
    14 * (2 * n + 1) ≤ 13 * (ty + 1) ^ 2 + 238 →
    False

theorem main : H1 → H2 → OMA.R_oeis_a402459_R3_H1_R1.H1 := by
  intro h1 h2 n v u0 c b y d e T u hn16 hv1 h2vn hvn hu0_3 hu0_odd h4u hcv hc3 hcne
    hb2 hd2 hdvd_b hu0_eq hb_dig hd_dig _ hfac hd_odd he_odd _ _ _ _ hde_sum hde_diff _ _ _
  let m := n - v
  have hm3 : 3 ≤ m := by dsimp [m]; omega
  have hxy_eq : 2 * y ^ 2 + 1 = 2 * (T + u) ^ 2 + 3 * T ^ 2 := y_sq_identity hfac hde_sum hde_diff
  have hqfac : 2 * y ^ 2 + 1 = 3 ^ (2 * v) * (2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m)) :=
    quotient_factor hvn hxy_eq
  have hM24 : (2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m)) % 24 = 11 := M_mod24 hm3 hu0_3 hu0_odd
  have hprime : ∀ p : ℕ, p.Prime → p ∣ 2 * (3 ^ m + u0) ^ 2 + 3 * 3 ^ (2 * m) →
      p % 24 = 1 ∨ p % 24 = 11 :=
    fun p hp hpM => prime_dvd_M_mod24 hm3 hu0_3 hu0_odd hqfac hp hpM
  obtain ⟨hy_odd, h2adic⟩ := two_adic_conservation hm3 hu0_3 hu0_odd hqfac
  have hu9 : 2 * v + 2 ≤ n → u0 % 9 = 1 ∨ u0 % 9 = 2 ∨ u0 % 9 = 7 ∨ u0 % 9 = 8 :=
    fun hg => u0_mod9_of_gap hu0_3 hdvd_b hu0_eq hb_dig hg
  have hu27 : 2 * v + 3 ≤ n → u0 % 27 = 1 ∨ u0 % 27 = 2 ∨ u0 % 27 = 8 ∨ u0 % 27 = 11 ∨
      u0 % 27 = 16 ∨ u0 % 27 = 19 ∨ u0 % 27 = 25 ∨ u0 % 27 = 26 :=
    fun hg => u0_mod27_of_gap hu0_3 hdvd_b hu0_eq hb_dig hg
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
  have hfour : 14 * (2 * n + 1) ≤
      13 * (((Finset.range (n + 1)).filter fun i => y / 3 ^ i % 3 ≠ 0).card + 1) ^ 2 + 238 := by
    have hu_sq : u ^ 2 = b + T * c := by
      obtain ⟨q, hq⟩ := hdvd_b
      have hdiv_b : b / 3 ^ (2 * v) = q := by
        rw [hq, Nat.mul_div_cancel_left _ (by positivity : 0 < 3 ^ (2 * v))]
      rw [hdiv_b] at hu0_eq
      have hpow_n : 3 ^ (2 * v) * 3 ^ (n - 2 * v) = T := by
        dsimp only [T]; rw [← pow_add, show 2 * v + (n - 2 * v) = n by omega]
      calc u ^ 2 = (3 ^ v) ^ 2 * u0 ^ 2 := by dsimp [u]; ring
        _ = 3 ^ (2 * v) * (q + 3 ^ (n - 2 * v) * c) := by rw [← pow_mul, mul_comm v 2, hu0_eq]
        _ = 3 ^ (2 * v) * q + (3 ^ (2 * v) * 3 ^ (n - 2 * v)) * c := by ring
        _ = b + T * c := by rw [← hq, hpow_n]
    have hx_sq : (T + u) ^ 2 = b + T * (2 * u + c) + 3 ^ (2 * n) := by
      have hT2 : T ^ 2 = 3 ^ (2 * n) := by dsimp [T]; rw [← pow_mul, mul_comm n 2]
      calc (T + u) ^ 2 = u ^ 2 + 2 * T * u + T ^ 2 := by ring
        _ = (b + T * c) + 2 * T * u + 3 ^ (2 * n) := by rw [hu_sq, hT2]
        _ = b + T * (2 * u + c) + 3 ^ (2 * n) := by ring
    have hshift : 2 * y ^ 2 + 1 = 2 * (T + u) ^ 2 + 3 ^ (2 * n + 1) := by
      have h3 : 3 * T ^ 2 = 3 ^ (2 * n + 1) := by
        dsimp only [T]; rw [← pow_mul, mul_comm n 2, pow_succ']
      rw [← h3]; exact hxy_eq
    have hx_hi : 2 * (T + u) ^ 2 + 1 ≤ 3 ^ (2 * n + 1) := by
      have h3 : 3 ^ (2 * n + 1) = 3 * T ^ 2 := by
        dsimp only [T]; rw [pow_succ', mul_comm 2 n, pow_mul]
      have hT_pos : 0 < T := by dsimp [T]; positivity
      have h1 : 2 * (2 * u + c) + 1 ≤ T := by omega
      have h2 : 2 * b + 1 ≤ T := by omega
      nlinarith only [hx_sq, h3, h1, h2, hT_pos, show T ^ 2 = 3 ^ (2 * n) by dsimp [T]; rw [← pow_mul, mul_comm n 2]]
    have hx_dig : ∀ j < 2 * n + 1, (T + u) ^ 2 / 3 ^ j % 3 ≤ 1 := by
      rw [hx_sq]
      exact block_digits_le1 (by omega : b < 3 ^ n) (by omega : 2 * u + c < 3 ^ n) hb_dig hd_dig
    obtain ⟨hy_lt, hy_dense⟩ := dense_from_shift hshift hx_hi hx_dig
    have hf := dense_four_sharp hy_lt hy_dense
    have hH : (2 * n + 1 + 1) / 2 = n + 1 := by omega
    rwa [hH] at hf
  rcases h2adic with ⟨hv_ev, hu4, hM16⟩ | ⟨hv_od, hu4, hM16⟩
  · obtain ⟨j, hj⟩ : ∃ j, v = 2 * j := ⟨v / 2, by omega⟩
    subst hj
    exact h1 n j u0 c b y d e hn16 (by omega) h2vn hvn hu0_3 hu4 h4u hcv hc3 hcne
      hb2 hd2 hdvd_b hu0_eq hb_dig hd_dig hu9 hu27 hfac hd_odd he_odd hde_sum hde_diff
      hy_odd h4_diff h3v_diff hqfac hM16 hM24 hprime hfour
  · obtain ⟨j, hj⟩ : ∃ j, v = 2 * j + 1 := ⟨v / 2, by omega⟩
    subst hj
    exact h2 n j u0 c b y d e hn16 h2vn hvn hu0_3 hu4 h4u hcv hc3 hcne
      hb2 hd2 hdvd_b hu0_eq hb_dig hd_dig hu9 hu27 hfac hd_odd he_odd hde_sum hde_diff
      hy_odd h4_diff h3v_diff hqfac hM16 hM24 hprime hfour

end OMA.R_oeis_a402459_R3_H1_R1_H1_R1
