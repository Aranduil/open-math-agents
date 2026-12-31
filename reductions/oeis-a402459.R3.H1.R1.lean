import OMAReductions.R_oeis_a402459_R3

-- Reduction oeis-a402459.R3.H1.R1 of step oeis-a402459.R3.H1
-- Credit: @Magicalliuning

/-!
# Odd-length carry branch of OEIS A402459: valuation split, freeze locks, and finite range

Source: https://oeis.org/A402459 and the two-block formulation of
@mn4wdrvvbk-concorde in `oeis-a402459.R3`. This reduces the odd-length branch
`oeis-a402459.R3.H1` (total word length `2 * n + 1`, with `x = 3^n + u`,
`3 ∣ u`, `u^2 = b + 3^n * c`, and `2 * y^2 + 1 = 2 * x^2 + 3^(2 * n + 1)`).

Writing `u = 3^v * u0` with `3 ∤ u0`, we prove unconditionally:
* `1 ≤ v`, `v + 3 ≤ n`, `u0` odd, `c % 3 ≠ 2`, and `3^(2 * v) ‖ 2 * y^2 + 1`
  with `(2 * y^2 + 1) / 3^(2 * v) % 3 = 2`.
* Repunit factorization `2 * d * e + 1 = 3 * (3^n)^2` with `d = y - x`,
  `e = y + x` odd, `3^n < 2 * d`, `1000 * d < 582 * 3^n`,
  `2581 * 3^n < 1000 * e`, and `e < 3 * 3^n`.
* Exact carry-freeze exclusion and high-valuation carry lock:
  `3 * v < n → c ≠ 3^(v + 1)`, and for `2 ≤ j` with `2 * v + j ≤ n`,
  `3^(v + j) ∣ c → 3^j ∣ (u0 - 2) ∧ 3^j + 2 ≤ u0`.
* Finite-range elimination of all `n ≤ 15` (odd word length `L ≤ 31`) via
  low-to-high 3-adic square lifting and small quadratic-residue filters on
  `2 * y^2 + 1` checked in the kernel.

We then split `R3.H1` cleanly by whether `2 * v < n` (`H1`, where `3^(2 * v) ∣ b`
and `u0^2 = b / 3^(2 * v) + 3^(n - 2 * v) * c`) or `n ≤ 2 * v` (`H2`, where
`b = 0` and `c = 3^(2 * v - n) * u0^2` are eliminated, leaving
`u0^2 + 2 * 3^(n - v) * u0 ∈ {0, 1}*` and `3^(2 * v) ‖ 2 * y^2 + 1` with
`3^n ≤ 3^(2 * v)`). Both `H1` and `H2` remain open.
-/

namespace OMA.R_oeis_a402459_R3_H1_R1

private lemma pow3_mod2 (m : ℕ) : 3 ^ m % 2 = 1 := by
  induction m with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma mod3_lock {d w : ℤ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (h1 : (d + 2 * w) % 3 ≤ 1) (h2 : (d + w) % 3 ≤ 1) : w % 3 = 0 := by
  have h0 : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
  rcases h0 with h | h | h
  · exact h
  · exfalso; omega
  · exfalso; omega

private lemma digit_add_shift {z m r : ℕ} {t : ℤ}
    (he : (z : ℤ) = (m : ℤ) + (3 : ℤ) ^ r * t) :
    ((z / 3 ^ r % 3 : ℕ) : ℤ) = ((m / 3 ^ r % 3 : ℕ) + t) % 3 := by
  have hp : (0 : ℤ) < (3 : ℤ) ^ r := by positivity
  have hdiv : ((z / 3 ^ r : ℕ) : ℤ) = ((m / 3 ^ r : ℕ) : ℤ) + t := by
    have h1 : (z : ℤ) / (3 : ℤ) ^ r = ((z / 3 ^ r : ℕ) : ℤ) := by exact_mod_cast rfl
    have h2 : (m : ℤ) / (3 : ℤ) ^ r = ((m / 3 ^ r : ℕ) : ℤ) := by exact_mod_cast rfl
    rw [← h1, ← h2, he, Int.add_mul_ediv_left _ _ hp.ne']
  have hmod : ((z / 3 ^ r % 3 : ℕ) : ℤ) = ((z / 3 ^ r : ℕ) : ℤ) % 3 := by exact_mod_cast rfl
  have hmod_m : ((m / 3 ^ r % 3 : ℕ) : ℤ) = ((m / 3 ^ r : ℕ) : ℤ) % 3 := by exact_mod_cast rfl
  rw [hmod, hdiv, hmod_m]
  omega

private lemma freeze_mod {s : ℤ} {k u0 n : ℕ}
    (hs : s % 3 = 2) (hk : (3 : ℤ) ^ n ∣ ((k : ℤ) - (s ^ 2 - 2 * s)))
    (hu0 : u0 % 3 ≠ 0)
    (hsq_s : ∀ i < n, s.natAbs ^ 2 / 3 ^ i % 3 ≤ 1)
    (hd : ∀ i : ℕ, (2 * u0 + k) / 3 ^ i % 3 ≤ 1)
    (hb : ∀ i < n, u0 ^ 2 / 3 ^ i % 3 ≤ 1) :
    (3 : ℤ) ^ n ∣ ((u0 : ℤ) - s) := by
  obtain ⟨t, ht⟩ := hk
  have hs_sq_eq : (s.natAbs ^ 2 : ℕ) = s ^ 2 := by exact_mod_cast Int.natAbs_sq s
  suffices aux : ∀ r ≤ n, (3 : ℤ) ^ r ∣ ((u0 : ℤ) - s) from aux n le_rfl
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hrn
    by_cases hr0 : r = 0
    · rw [hr0, pow_one]
      have h0 := hd 0
      simp only [pow_zero, Nat.div_one] at h0
      have h3n : (3 : ℤ) ∣ (3 : ℤ) ^ n := dvd_pow_self 3 (by omega)
      have hk3 : (k : ℤ) % 3 = 0 := by
        have hs2 : (s ^ 2 - 2 * s) % 3 = 0 := by
          rw [Int.sub_emod, pow_two, Int.mul_emod, Int.mul_emod 2 s, hs]; decide
        obtain ⟨q, hq⟩ := h3n
        have hdiff : ((k : ℤ) - (s ^ 2 - 2 * s)) % 3 = 0 := by
          rw [ht, hq, mul_assoc, Int.mul_emod_right]
        omega
      have hk3n : k % 3 = 0 := by exact_mod_cast hk3
      have hu2 : u0 % 3 = 2 := by omega
      omega
    · have hr1 : 1 ≤ r := by omega
      obtain ⟨w, hw⟩ := ih (by omega)
      have hu_eq : (u0 : ℤ) = s + (3 : ℤ) ^ r * w := by linarith only [hw]
      have hpow_n : (3 : ℤ) ^ n = (3 : ℤ) ^ r * (3 * (3 : ℤ) ^ (n - r - 1)) := by
        have h1' : (3 : ℤ) ^ n = (3 : ℤ) ^ r * (3 : ℤ) ^ (n - r) := by
          rw [← pow_add, show r + (n - r) = n by omega]
        set m := n - r - 1
        have h2' : (3 : ℤ) ^ (n - r) = 3 * (3 : ℤ) ^ m := by
          rw [show n - r = m + 1 by omega, pow_succ']
        rw [h1', h2']
      have hlin : ((2 * u0 + k : ℕ) : ℤ) =
          (s.natAbs ^ 2 : ℕ) + (3 : ℤ) ^ r * (2 * w + 3 * ((3 : ℤ) ^ (n - r - 1) * t)) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hs_sq_eq, hu_eq]
        have hk_eq : (k : ℤ) = s ^ 2 - 2 * s + (3 : ℤ) ^ n * t := by linarith only [ht]
        rw [hk_eq, hpow_n]; ring
      have hquad : ((u0 ^ 2 : ℕ) : ℤ) =
          (s.natAbs ^ 2 : ℕ) + (3 : ℤ) ^ r * (2 * s * w + (3 : ℤ) ^ r * w ^ 2) := by
        rw [Nat.cast_pow, hs_sq_eq, hu_eq]; ring
      have hd_lin := digit_add_shift hlin
      have hd_quad := digit_add_shift hquad
      have h1 : (2 * u0 + k) / 3 ^ r % 3 ≤ 1 := hd r
      have h2 : u0 ^ 2 / 3 ^ r % 3 ≤ 1 := hb r (by omega)
      have hds : s.natAbs ^ 2 / 3 ^ r % 3 ≤ 1 := hsq_s r (by omega)
      have hlin_simp : (((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) +
            (2 * w + 3 * ((3 : ℤ) ^ (n - r - 1) * t))) % 3 =
          (((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) + 2 * w) % 3 := by
        rw [show ((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) +
              (2 * w + 3 * ((3 : ℤ) ^ (n - r - 1) * t)) =
            (((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) + 2 * w) +
              3 * ((3 : ℤ) ^ (n - r - 1) * t) by ring,
          Int.add_mul_emod_self_left]
      have h3r : (3 : ℤ) ∣ (3 : ℤ) ^ r := dvd_pow_self 3 (by omega)
      have hquad_simp : (((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) +
            (2 * s * w + (3 : ℤ) ^ r * w ^ 2)) % 3 =
          (((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) + w) % 3 := by
        obtain ⟨q, hq⟩ := h3r
        have h2s : (2 * s) % 3 = 1 := by omega
        have hmw : (2 * s * w) % 3 = w % 3 := by
          rw [Int.mul_emod, h2s, one_mul, Int.emod_emod]
        have hrew : ((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) + (2 * s * w + (3 : ℤ) ^ r * w ^ 2) =
            (((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) + 2 * s * w) + 3 * (q * w ^ 2) := by
          rw [hq]; ring
        rw [hrew, Int.add_mul_emod_self_left]
        omega
      rw [hlin_simp] at hd_lin
      rw [hquad_simp] at hd_quad
      have h1z : ((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) + 2 * w) % 3 ≤ 1 := by
        rw [← hd_lin]; exact_mod_cast h1
      have h2z : ((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) + w) % 3 ≤ 1 := by
        rw [← hd_quad]; exact_mod_cast h2
      have hdz : ((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast hds
      have hw3 : w % 3 = 0 := mod3_lock (by positivity) hdz h1z h2z
      obtain ⟨w', hw'⟩ : (3 : ℤ) ∣ w := Int.dvd_of_emod_eq_zero hw3
      exact ⟨w', by rw [hw, hw', pow_succ]; ring⟩

private lemma extract_scaled {n u c b v k u0 : ℕ}
    (heq : u ^ 2 = b + 3 ^ n * c)
    (hb : ∀ i : ℕ, b / 3 ^ i % 3 ≤ 1)
    (hd : ∀ i : ℕ, (2 * u + c) / 3 ^ i % 3 ≤ 1)
    (hu : u = 3 ^ v * u0) (hc : c = 3 ^ v * k) (h2vn : 2 * v ≤ n) :
    (∀ i : ℕ, (2 * u0 + k) / 3 ^ i % 3 ≤ 1) ∧
    (∀ i < n - 2 * v, u0 ^ 2 / 3 ^ i % 3 ≤ 1) ∧
    3 ^ (2 * v) ∣ b ∧ u0 ^ 2 = b / 3 ^ (2 * v) + 3 ^ (n - 2 * v) * c := by
  have hp : 3 ^ n = 3 ^ (2 * v) * 3 ^ (n - 2 * v) := by
    rw [← pow_add, show 2 * v + (n - 2 * v) = n by omega]
  have hdvd : 3 ^ (2 * v) ∣ b := by
    have h1 : 3 ^ (2 * v) ∣ u ^ 2 := by
      rw [hu, mul_pow, ← pow_mul, mul_comm v 2]; exact dvd_mul_right _ _
    have h2 : 3 ^ (2 * v) ∣ 3 ^ n * c := by rw [hp, mul_assoc]; exact dvd_mul_right _ _
    exact (Nat.dvd_add_left h2).mp (heq ▸ h1)
  have hb_div : u0 ^ 2 = b / 3 ^ (2 * v) + 3 ^ (n - 2 * v) * c := by
    have hmul : 3 ^ (2 * v) * u0 ^ 2 = 3 ^ (2 * v) * (b / 3 ^ (2 * v) + 3 ^ (n - 2 * v) * c) := by
      calc 3 ^ (2 * v) * u0 ^ 2 = u ^ 2 := by rw [hu, mul_pow, ← pow_mul, mul_comm v 2]
        _ = b + 3 ^ n * c := heq
        _ = 3 ^ (2 * v) * (b / 3 ^ (2 * v)) + 3 ^ (2 * v) * (3 ^ (n - 2 * v) * c) := by
              rw [Nat.mul_div_cancel' hdvd, hp, mul_assoc]
        _ = _ := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ (2 * v)) hmul
  refine ⟨?_, ?_, hdvd, hb_div⟩
  · intro i
    have h := hd (v + i)
    rw [hu, hc, show 2 * (3 ^ v * u0) + 3 ^ v * k = 3 ^ v * (2 * u0 + k) by ring,
      pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by positivity : 0 < 3 ^ v)] at h
    exact h
  · intro i hi
    have h := hb (2 * v + i)
    have hd_eq : u0 ^ 2 / 3 ^ i % 3 = (b / 3 ^ (2 * v)) / 3 ^ i % 3 := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ n - 2 * v by omega)
      rw [hb_div, hj, show i + 1 + j = i + (1 + j) by omega, pow_add, mul_assoc,
        Nat.add_mul_div_left _ _ (by positivity : 0 < 3 ^ i),
        show 3 ^ (1 + j) = 3 * 3 ^ j by rw [pow_add, pow_one], mul_assoc,
        Nat.add_mul_mod_self_left]
    rw [hd_eq, Nat.div_div_eq_div_mul, ← pow_add]
    exact h

private lemma extract_u0_sq_digits {n u c b v u0 : ℕ}
    (heq : u ^ 2 = b + 3 ^ n * c) (hb : ∀ i : ℕ, b / 3 ^ i % 3 ≤ 1)
    (hu : u = 3 ^ v * u0) (h2vn : 2 * v < n) :
    3 ^ (2 * v) ∣ b ∧ u0 ^ 2 = b / 3 ^ (2 * v) + 3 ^ (n - 2 * v) * c ∧
    (∀ i < n - 2 * v, u0 ^ 2 / 3 ^ i % 3 ≤ 1) := by
  have hp : 3 ^ n = 3 ^ (2 * v) * 3 ^ (n - 2 * v) := by
    rw [← pow_add, show 2 * v + (n - 2 * v) = n by omega]
  have hdvd : 3 ^ (2 * v) ∣ b := by
    have h1 : 3 ^ (2 * v) ∣ u ^ 2 := by
      rw [hu, mul_pow, ← pow_mul, mul_comm v 2]; exact dvd_mul_right _ _
    have h2 : 3 ^ (2 * v) ∣ 3 ^ n * c := by rw [hp, mul_assoc]; exact dvd_mul_right _ _
    exact (Nat.dvd_add_left h2).mp (heq ▸ h1)
  have hb_div : u0 ^ 2 = b / 3 ^ (2 * v) + 3 ^ (n - 2 * v) * c := by
    have hmul : 3 ^ (2 * v) * u0 ^ 2 = 3 ^ (2 * v) * (b / 3 ^ (2 * v) + 3 ^ (n - 2 * v) * c) := by
      calc 3 ^ (2 * v) * u0 ^ 2 = u ^ 2 := by rw [hu, mul_pow, ← pow_mul, mul_comm v 2]
        _ = b + 3 ^ n * c := heq
        _ = 3 ^ (2 * v) * (b / 3 ^ (2 * v)) + 3 ^ (2 * v) * (3 ^ (n - 2 * v) * c) := by
              rw [Nat.mul_div_cancel' hdvd, hp, mul_assoc]
        _ = _ := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ (2 * v)) hmul
  refine ⟨hdvd, hb_div, ?_⟩
  intro i hi
  have h := hb (2 * v + i)
  have hd_eq : u0 ^ 2 / 3 ^ i % 3 = (b / 3 ^ (2 * v)) / 3 ^ i % 3 := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ n - 2 * v by omega)
    rw [hb_div, hj, show i + 1 + j = i + (1 + j) by omega, pow_add, mul_assoc,
      Nat.add_mul_div_left _ _ (by positivity : 0 < 3 ^ i),
      show 3 ^ (1 + j) = 3 * 3 ^ j by rw [pow_add, pow_one], mul_assoc,
      Nat.add_mul_mod_self_left]
  rw [hd_eq, Nat.div_div_eq_div_mul, ← pow_add]
  exact h

private lemma extract_b0 {n u c b v u0 : ℕ}
    (h4u : 4 * u < 3 ^ n) (hb2 : 2 * b < 3 ^ n) (hd2 : 2 * (2 * u + c) < 3 ^ n)
    (heq : u ^ 2 = b + 3 ^ n * c) (hd : ∀ i : ℕ, (2 * u + c) / 3 ^ i % 3 ≤ 1)
    (hvn : v + 3 ≤ n) (hu : u = 3 ^ v * u0) (hcv : 3 ^ v ≤ c) (h2vn : n ≤ 2 * v) :
    b = 0 ∧ c = 3 ^ (2 * v - n) * u0 ^ 2 ∧
    3 ^ (n - v) ≤ u0 ^ 2 ∧ 4 * u0 < 3 ^ (n - v) ∧
    2 * (u0 ^ 2 + 2 * 3 ^ (n - v) * u0) < 3 ^ (2 * (n - v)) ∧
    (∀ i : ℕ, (u0 ^ 2 + 2 * 3 ^ (n - v) * u0) / 3 ^ i % 3 ≤ 1) ∧
    (∀ i < n - v, u0 ^ 2 / 3 ^ i % 3 ≤ 1) := by
  have hp_split : 3 ^ (2 * v) = 3 ^ n * 3 ^ (2 * v - n) := by
    rw [← pow_add, show n + (2 * v - n) = 2 * v by omega]
  have hu2_eq : u ^ 2 = 3 ^ n * (3 ^ (2 * v - n) * u0 ^ 2) := by
    rw [hu, mul_pow, ← pow_mul, mul_comm v 2, hp_split]; ring
  have hb_lt : b < 3 ^ n := by omega
  have hb0 : b = 0 := by
    have hmod := congrArg (· % 3 ^ n) heq
    rw [hu2_eq, Nat.mul_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb_lt] at hmod
    exact hmod.symm
  have hc_eq : c = 3 ^ (2 * v - n) * u0 ^ 2 := by
    rw [hb0, zero_add] at heq
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ n) (heq.symm.trans hu2_eq)
  have hu0_sq_ge : 3 ^ (n - v) ≤ u0 ^ 2 := by
    have hp : 3 ^ v = 3 ^ (2 * v - n) * 3 ^ (n - v) := by
      rw [← pow_add, show (2 * v - n) + (n - v) = v by omega]
    rw [hc_eq, hp] at hcv
    exact Nat.le_of_mul_le_mul_left hcv (by positivity : 0 < 3 ^ (2 * v - n))
  have h4u0 : 4 * u0 < 3 ^ (n - v) := by
    have hp : 3 ^ n = 3 ^ v * 3 ^ (n - v) := by
      rw [← pow_add, show v + (n - v) = n by omega]
    rw [hu, hp] at h4u
    have : 3 ^ v * (4 * u0) < 3 ^ v * 3 ^ (n - v) := by linarith only [h4u]
    exact Nat.lt_of_mul_lt_mul_left this
  have h2uc_fac : 2 * u + c = 3 ^ (2 * v - n) * (u0 ^ 2 + 2 * 3 ^ (n - v) * u0) := by
    have hp : 3 ^ v = 3 ^ (2 * v - n) * 3 ^ (n - v) := by
      rw [← pow_add, show (2 * v - n) + (n - v) = v by omega]
    rw [hu, hc_eq, hp]; ring
  have hbound : 2 * (u0 ^ 2 + 2 * 3 ^ (n - v) * u0) < 3 ^ (2 * (n - v)) := by
    have hp : 3 ^ n = 3 ^ (2 * v - n) * 3 ^ (2 * (n - v)) := by
      rw [← pow_add, show (2 * v - n) + 2 * (n - v) = n by omega]
    rw [h2uc_fac, hp] at hd2
    have : 3 ^ (2 * v - n) * (2 * (u0 ^ 2 + 2 * 3 ^ (n - v) * u0)) <
        3 ^ (2 * v - n) * 3 ^ (2 * (n - v)) := by linarith only [hd2]
    exact Nat.lt_of_mul_lt_mul_left this
  have hdig_all : ∀ i : ℕ, (u0 ^ 2 + 2 * 3 ^ (n - v) * u0) / 3 ^ i % 3 ≤ 1 := by
    intro i
    have h := hd ((2 * v - n) + i)
    rw [h2uc_fac, pow_add, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel_left _ (by positivity : 0 < 3 ^ (2 * v - n))] at h
    exact h
  have hdig_lo : ∀ i < n - v, u0 ^ 2 / 3 ^ i % 3 ≤ 1 := by
    intro i hi
    have h := hdig_all i
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ n - v by omega)
    have hrew : u0 ^ 2 + 2 * 3 ^ (n - v) * u0 =
        u0 ^ 2 + 3 ^ i * (3 * (3 ^ j * (2 * u0))) := by
      rw [hj, show i + 1 + j = i + (1 + j) by omega, pow_add, show 3 ^ (1 + j) = 3 * 3 ^ j by
        rw [pow_add, pow_one]]; ring
    rw [hrew, Nat.add_mul_div_left _ _ (by positivity : 0 < 3 ^ i), Nat.add_mul_mod_self_left] at h
    exact h
  exact ⟨hb0, hc_eq, hu0_sq_ge, h4u0, hbound, hdig_all, hdig_lo⟩

private lemma val_split {n u c b : ℕ}
    (h4u : 4 * u < 3 ^ n) (hodd : u % 2 = 1) (h3u : 3 ∣ u)
    (hc_lo : ∀ k : ℕ, 3 ^ k ∣ u → 3 ^ k ≤ c)
    (heq : u ^ 2 = b + 3 ^ n * c)
    (hd : ∀ i : ℕ, (2 * u + c) / 3 ^ i % 3 ≤ 1) :
    ∃ v u0 : ℕ, 1 ≤ v ∧ v + 3 ≤ n ∧ u = 3 ^ v * u0 ∧ u0 % 3 ≠ 0 ∧ u0 % 2 = 1 ∧
      3 ^ v ≤ c ∧ c % 3 ≠ 2 := by
  have hu_ne : u ≠ 0 := by omega
  let v := u.factorization 3
  have hv_dvd : 3 ^ v ∣ u := Nat.ordProj_dvd u 3
  obtain ⟨u0, hu⟩ := hv_dvd
  have hv1 : 1 ≤ v := by
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hu_ne).mp (show 3 ^ 1 ∣ u by simpa using h3u)
    omega
  have hu0_ndvd : u0 % 3 ≠ 0 := by
    intro h0
    have h3 : 3 ∣ u0 := Nat.dvd_of_mod_eq_zero h0
    have hpow : 3 ^ (v + 1) ∣ u := by
      obtain ⟨t, ht⟩ := h3
      exact ⟨t, by rw [hu, ht, pow_succ]; ring⟩
    have hle := (Nat.prime_three.pow_dvd_iff_le_factorization hu_ne).mp hpow
    omega
  have hu0_odd : u0 % 2 = 1 := by
    rw [hu, Nat.mul_mod, pow3_mod2 v, one_mul] at hodd
    omega
  have hcv : 3 ^ v ≤ c := hc_lo v ⟨u0, hu⟩
  have hvn : v + 3 ≤ n := by
    have hsq_lo : 3 ^ n * 3 ^ v ≤ u ^ 2 := by
      have : 3 ^ n * 3 ^ v ≤ 3 ^ n * c := Nat.mul_le_mul_left _ hcv
      omega
    have hsq_hi : 16 * u ^ 2 < (3 ^ n) ^ 2 := by
      calc 16 * u ^ 2 = (4 * u) ^ 2 := by ring
        _ < (3 ^ n) ^ 2 := Nat.pow_lt_pow_left h4u (by decide)
    have h16 : 16 * 3 ^ v < 3 ^ n := by
      have : 3 ^ n * (16 * 3 ^ v) < 3 ^ n * 3 ^ n := by nlinarith only [hsq_lo, hsq_hi]
      exact Nat.lt_of_mul_lt_mul_left this
    by_contra hlt
    have hle : n ≤ v + 2 := by omega
    have hpow : 3 ^ n ≤ 9 * 3 ^ v := by
      calc 3 ^ n ≤ 3 ^ (v + 2) := Nat.pow_le_pow_right (by decide) hle
        _ = 9 * 3 ^ v := by rw [pow_add]; ring
    omega
  have hc3 : c % 3 ≠ 2 := by
    have h0 := hd 0
    simp only [pow_zero, Nat.div_one] at h0
    obtain ⟨t, ht⟩ := h3u
    omega
  exact ⟨v, u0, hv1, hvn, hu, hu0_ndvd, hu0_odd, hcv, hc3⟩

private lemma kill_c_3_pow_v_succ {n u c b v u0 : ℕ}
    (hodd : u % 2 = 1) (hb2 : 2 * b < 3 ^ n) (heq : u ^ 2 = b + 3 ^ n * c)
    (hb : ∀ i : ℕ, b / 3 ^ i % 3 ≤ 1) (hd : ∀ i : ℕ, (2 * u + c) / 3 ^ i % 3 ≤ 1)
    (hv1 : 1 ≤ v) (hu : u = 3 ^ v * u0) (hu0 : u0 % 3 ≠ 0) (h3v : 3 * v < n) :
    c ≠ 3 ^ (v + 1) := by
  intro hc
  have h2vn : 2 * v ≤ n := by omega
  have hc' : c = 3 ^ v * 3 := by rw [hc, pow_succ]
  obtain ⟨hd', hb', _, _⟩ := extract_scaled heq hb hd hu hc' h2vn
  have hsq1 : ∀ i : ℕ, (-1 : ℤ).natAbs ^ 2 / 3 ^ i % 3 ≤ 1 := fun i => by
    have h1 : (-1 : ℤ).natAbs ^ 2 = 1 := by decide
    rw [h1]
    cases i with
    | zero => decide
    | succ i =>
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 1 < 3 ^ 1)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
      decide
  have hdv := freeze_mod (s := (-1 : ℤ)) (k := 3) (u0 := u0) (n := n - 2 * v)
    (by decide) ⟨0, by norm_num⟩ hu0 (fun i _ => hsq1 i) hd' hb'
  have hdvd_nat : 3 ^ (n - 2 * v) ∣ (u0 + 1) := by
    have : ((u0 + 1 : ℕ) : ℤ) = (u0 : ℤ) - (-1 : ℤ) := by push_cast; ring
    rw [← this] at hdv
    exact_mod_cast hdv
  have hu0_odd : u0 % 2 = 1 := by
    rw [hu, Nat.mul_mod, pow3_mod2 v, one_mul] at hodd; omega
  have hu0_ge : 2 * 3 ^ (n - 2 * v) ≤ u0 + 1 := by
    obtain ⟨q, hq⟩ := hdvd_nat
    have hq_pos : 0 < q := by by_contra h0; rw [show q = 0 by omega, mul_zero] at hq; omega
    have hq_even : q % 2 = 0 := by
      have := congrArg (· % 2) hq
      rw [Nat.mul_mod, pow3_mod2, one_mul] at this
      omega
    have : 2 ≤ q := by omega
    nlinarith only [hq, this]
  have h3_2u : 3 * 3 ^ (n - v) ≤ 2 * u := by
    have h9 : 3 ≤ 3 ^ (n - 2 * v) := by
      calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ (n - 2 * v) := Nat.pow_le_pow_right (by decide) (by omega)
    have h_u0 : 3 * 3 ^ (n - 2 * v) ≤ 2 * u0 := by omega
    calc 3 * 3 ^ (n - v) = 3 ^ v * (3 * 3 ^ (n - 2 * v)) := by
            have hp : 3 ^ v * 3 ^ (n - 2 * v) = 3 ^ (n - v) := by
              rw [← pow_add, show v + (n - 2 * v) = n - v by omega]
            rw [← hp]; ring
      _ ≤ 3 ^ v * (2 * u0) := Nat.mul_le_mul_left _ h_u0
      _ = 2 * u := by rw [hu]; ring
  have hsq_lo : 9 * (3 ^ (n - 2 * v) * 3 ^ n) ≤ 4 * u ^ 2 := by
    have hpow_split : (3 ^ (n - v)) ^ 2 = 3 ^ (n - 2 * v) * 3 ^ n := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    calc 9 * (3 ^ (n - 2 * v) * 3 ^ n) = (3 * 3 ^ (n - v)) ^ 2 := by rw [← hpow_split]; ring
      _ ≤ (2 * u) ^ 2 := Nat.pow_le_pow_left h3_2u 2
      _ = 4 * u ^ 2 := by ring
  have hup_sq : 2 * u ^ 2 < (2 * 3 ^ (v + 1) + 1) * 3 ^ n := by
    rw [hc] at heq; nlinarith only [hb2, heq]
  have hM_ge : 3 ^ (v + 1) ≤ 3 ^ (n - 2 * v) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos_n : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  have hpos_v : 3 ≤ 3 ^ (v + 1) := by
    calc 3 = 3 ^ 1 := by decide
      _ ≤ 3 ^ (v + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  nlinarith only [hup_sq, hsq_lo, hM_ge, hpos_n, hpos_v]

private lemma high_val_lock {n u c b v j u0 : ℕ}
    (hodd : u % 2 = 1) (heq : u ^ 2 = b + 3 ^ n * c)
    (hb : ∀ i : ℕ, b / 3 ^ i % 3 ≤ 1) (hd : ∀ i : ℕ, (2 * u + c) / 3 ^ i % 3 ≤ 1)
    (hu : u = 3 ^ v * u0) (hu0 : u0 % 3 ≠ 0)
    (hc : 3 ^ (v + j) ∣ c) (hj2 : 2 ≤ j) (hjn : 2 * v + j ≤ n) :
    3 ^ j ∣ (u0 - 2) ∧ 3 ^ j + 2 ≤ u0 := by
  obtain ⟨q, hq⟩ := hc
  have hc' : c = 3 ^ v * (3 ^ j * q) := by rw [hq, pow_add]; ring
  obtain ⟨hd', hb', _, _⟩ := extract_scaled heq hb hd hu hc' (by omega)
  have hdv := freeze_mod (s := (2 : ℤ)) (k := 3 ^ j * q) (u0 := u0) (n := j)
    (by decide) ⟨(q : ℤ), by push_cast; ring⟩ hu0
    (fun i _ => by
      have : (2 : ℤ).natAbs ^ 2 = 4 := by decide
      rw [this]
      match i with
      | 0 => decide
      | 1 => decide
      | i + 2 =>
        rw [Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 4 < 3 ^ 2)
          (Nat.pow_le_pow_right (by decide) (by omega)))]
        decide)
    hd' (fun i hi => hb' i (by omega))
  have hu0_ge2 : 2 ≤ u0 := by
    by_contra hlt
    rcases (show u0 = 0 ∨ u0 = 1 by omega) with rfl | rfl
    · omega
    · have h9 : (9 : ℤ) ≤ (3 : ℤ) ^ j := by
        exact_mod_cast (show 3 ^ 2 ≤ 3 ^ j from Nat.pow_le_pow_right (by decide) hj2)
      have h1 : (3 : ℤ) ^ j ∣ (1 : ℤ) := by
        have : ((1 : ℕ) : ℤ) - 2 = -(1 : ℤ) := by decide
        rw [this] at hdv; exact dvd_neg.mp hdv
      have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 1) h1
      omega
  have hdvd : 3 ^ j ∣ (u0 - 2) := by
    have : ((u0 - 2 : ℕ) : ℤ) = (u0 : ℤ) - (2 : ℤ) := Nat.cast_sub hu0_ge2
    rw [← this] at hdv; exact_mod_cast hdv
  have hne : u0 ≠ 2 := by
    intro he2; rw [hu, he2, Nat.mul_mod, pow3_mod2 v] at hodd; omega
  have hge := Nat.le_of_dvd (by omega : 0 < u0 - 2) hdvd
  exact ⟨hdvd, by omega⟩

private lemma odd_window {n u c b y v u0 : ℕ}
    (hv1 : 1 ≤ v) (hvn : v + 3 ≤ n) (hu : u = 3 ^ v * u0) (hu0 : u0 % 3 ≠ 0)
    (h4u : 4 * u < 3 ^ n) (heq : u ^ 2 = b + 3 ^ n * c)
    (hy : 2 * y ^ 2 + 1 = 5 * (3 ^ n) ^ 2 + 2 * (b + 3 ^ n * (2 * u + c))) :
    ∃ d e : ℕ,
      2 * d * e + 1 = 3 * (3 ^ n) ^ 2 ∧
      d % 2 = 1 ∧ e % 2 = 1 ∧
      3 ^ n < 2 * d ∧ 1000 * d < 582 * 3 ^ n ∧
      2581 * 3 ^ n < 1000 * e ∧ e < 3 * 3 ^ n ∧
      d + e = 2 * y ∧ e = d + 2 * (3 ^ n + u) ∧
      3 ^ (2 * v) ∣ 2 * y ^ 2 + 1 ∧ ¬ 3 ^ (2 * v + 1) ∣ 2 * y ^ 2 + 1 ∧
      (2 * y ^ 2 + 1) / 3 ^ (2 * v) % 3 = 2 := by
  let T := 3 ^ n
  let x := T + u
  have hu_pos : 0 < u := by
    have : 0 < u0 := by omega
    rw [hu]; positivity
  have hxy_eq : 2 * y ^ 2 + 1 = 2 * x ^ 2 + 3 * T ^ 2 := by
    have : b + T * (2 * u + c) = u ^ 2 + 2 * T * u := by
      have : u ^ 2 = b + T * c := heq; linarith only [this]
    have hy' : 2 * y ^ 2 + 1 = 5 * T ^ 2 + 2 * (b + T * (2 * u + c)) := hy
    dsimp [x]; nlinarith only [hy', this]
  have hT_pos : 81 ≤ T := by
    calc 81 = 3 ^ 4 := by decide
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have hx_lt_y : x < y := by
    by_contra hle
    have : y ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith only [hxy_eq, this, hT_pos]
  let d := y - x
  let e := y + x
  have hde_sum : d + e = 2 * y := by dsimp [d, e]; omega
  have hde_diff : e = d + 2 * x := by dsimp [d, e]; omega
  have hfac : 2 * d * e + 1 = 3 * T ^ 2 := by
    have h1 : y = d + x := by dsimp [d]; omega
    nlinarith only [hxy_eq, h1, hde_diff]
  have hT2_mod4 : (3 * T ^ 2) % 4 = 3 := by
    have hT_odd : T % 2 = 1 := pow3_mod2 n
    have : T ^ 2 % 4 = 1 := by
      rw [Nat.pow_mod]
      rcases (show T % 4 = 1 ∨ T % 4 = 3 by omega) with h | h <;> rw [h]
    omega
  have hd_odd : d % 2 = 1 := by
    by_contra hd0
    have : (2 * d * e + 1) % 4 = 1 := by
      obtain ⟨k, hk⟩ : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
      rw [hk, show 2 * (2 * k) * e + 1 = 4 * (k * e) + 1 by ring]; omega
    omega
  have he_odd : e % 2 = 1 := by
    by_contra he0
    have : (2 * d * e + 1) % 4 = 1 := by
      obtain ⟨k, hk⟩ : 2 ∣ e := Nat.dvd_of_mod_eq_zero (by omega)
      rw [hk, show 2 * d * (2 * k) + 1 = 4 * (d * k) + 1 by ring]; omega
    omega
  have h4x : 4 * x + 1 ≤ 5 * T := by dsimp [x]; change 4 * u < T at h4u; omega
  have h4xT : (4 * x + 1) * T ≤ 5 * T * T := Nat.mul_le_mul_right T h4x
  have hd_lo : T < 2 * d := by
    by_contra hle
    have h2y : 2 * y ≤ 2 * x + T := by omega
    have hsq : 4 * y ^ 2 ≤ (2 * x + T) ^ 2 := by
      calc 4 * y ^ 2 = (2 * y) ^ 2 := by ring
        _ ≤ (2 * x + T) ^ 2 := Nat.pow_le_pow_left h2y 2
    nlinarith only [hxy_eq, hsq, h4xT, hT_pos]
  have he_hi : e < 3 * T := by
    by_contra hge
    have h3T : 3 * T ≤ y + x := by dsimp [e] at hge; omega
    have hy_ge : 3 * T - x ≤ y := by omega
    have hle_x : x ≤ 3 * T := by omega
    have hsq : (3 * T - x) ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hy_ge 2
    have hexp : 2 * (3 * T - x) ^ 2 + 12 * x * T = 2 * x ^ 2 + 18 * T ^ 2 := by
      zify [hle_x]; ring
    nlinarith only [hxy_eq, hsq, hexp, h4xT, hT_pos]
  have hd_hi : 1000 * d < 582 * T := by
    by_contra hge
    have hy_ge : 1000 * x + 582 * T ≤ 1000 * y := by omega
    have hsq : (1000 * x + 582 * T) ^ 2 ≤ 1000000 * y ^ 2 := by
      calc (1000 * x + 582 * T) ^ 2 ≤ (1000 * y) ^ 2 := Nat.pow_le_pow_left hy_ge 2
        _ = 1000000 * y ^ 2 := by ring
    have hx_gt : T < x := by dsimp [x]; omega
    nlinarith only [hxy_eq, hsq, hx_gt, hT_pos]
  have he_lo : 2581 * T < 1000 * e := by
    have hy_lo : 1581 * T < 1000 * y := by
      by_contra hle
      have hsq : 1000000 * y ^ 2 ≤ (1581 * T) ^ 2 := by
        calc 1000000 * y ^ 2 = (1000 * y) ^ 2 := by ring
          _ ≤ (1581 * T) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hx_gt : T < x := by dsimp [x]; omega
      nlinarith only [hxy_eq, hsq, hx_gt, hT_pos]
    have hx_gt : T < x := by dsimp [x]; omega
    dsimp [e]; omega
  -- Exact valuation `3^(2*v) ‖ 2*y^2 + 1`
  have hxu : x = 3 ^ v * (3 ^ (n - v) + u0) := by
    dsimp [x, T]; rw [hu, mul_add, ← pow_add, show v + (n - v) = n by omega]
  have hpow3 : 3 * T ^ 2 = 3 ^ (2 * v) * (3 * 3 ^ (2 * (n - v))) := by
    dsimp [T]
    rw [← pow_mul, ← mul_assoc, mul_comm (3 ^ (2 * v)) 3, mul_assoc, ← pow_add]
    congr 2; omega
  have hval_fac : 2 * y ^ 2 + 1 =
      3 ^ (2 * v) * (2 * (3 ^ (n - v) + u0) ^ 2 + 3 * 3 ^ (2 * (n - v))) := by
    rw [hxy_eq, hxu, mul_pow, ← pow_mul, mul_comm v 2, hpow3]; ring
  have hdvd : 3 ^ (2 * v) ∣ 2 * y ^ 2 + 1 := ⟨_, hval_fac⟩
  have hquot : (2 * y ^ 2 + 1) / 3 ^ (2 * v) =
      2 * (3 ^ (n - v) + u0) ^ 2 + 3 * 3 ^ (2 * (n - v)) := by
    rw [hval_fac, Nat.mul_div_cancel_left _ (by positivity : 0 < 3 ^ (2 * v))]
  have hmod2 : (2 * (3 ^ (n - v) + u0) ^ 2 + 3 * 3 ^ (2 * (n - v))) % 3 = 2 := by
    obtain ⟨q, hq⟩ := dvd_pow_self 3 (show n - v ≠ 0 by omega)
    rw [hq]
    have hu2 : u0 ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod]
      rcases (show u0 % 3 = 1 ∨ u0 % 3 = 2 by omega) with h | h <;> rw [h]
    have hexp : 2 * (3 * q + u0) ^ 2 + 3 * 3 ^ (2 * (n - v)) =
        2 * u0 ^ 2 + 3 * (6 * q ^ 2 + 4 * q * u0 + 3 ^ (2 * (n - v))) := by ring
    rw [hexp, Nat.add_mul_mod_self_left]
    omega
  have hndvd : ¬ 3 ^ (2 * v + 1) ∣ 2 * y ^ 2 + 1 := by
    intro h
    obtain ⟨t, ht⟩ := h
    have hq3 : (2 * y ^ 2 + 1) / 3 ^ (2 * v) = 3 * t := by
      rw [ht, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (by positivity : 0 < 3 ^ (2 * v))]
    rw [hquot] at hq3
    omega
  exact ⟨d, e, hfac, hd_odd, he_odd, hd_lo, hd_hi, he_lo, he_hi, hde_sum, hde_diff,
    hdvd, hndvd, by rw [hquot]; exact hmod2⟩

/-! ### Finite-range elimination `16 ≤ n` (`L = 2 * n + 1 ≥ 33`) via kernel lifting + QR filters -/

private lemma mod_sq_eq (y m : ℕ) : (2 * y ^ 2 + 1) % m = (2 * (y % m) ^ 2 + 1) % m := by
  rw [Nat.add_mod, Nat.mul_mod 2 (y ^ 2), Nat.pow_mod y 2 m, ← Nat.mul_mod, ← Nat.add_mod]

private lemma ok_mod7 (y : ℕ) :
    let r := (2 * y ^ 2 + 1) % 7
    (Nat.beq r 1 || Nat.beq r 2 || Nat.beq r 3 || Nat.beq r 5) = true := by
  have h : ∀ a : Fin 7,
      let r := (2 * a.val ^ 2 + 1) % 7
      (Nat.beq r 1 || Nat.beq r 2 || Nat.beq r 3 || Nat.beq r 5) = true := by decide
  simpa [mod_sq_eq y 7] using h ⟨y % 7, Nat.mod_lt y (by decide)⟩

private lemma ok_mod11 (y : ℕ) :
    let r := (2 * y ^ 2 + 1) % 11
    (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 3 || Nat.beq r 7 || Nat.beq r 8 || Nat.beq r 9) = true := by
  have h : ∀ a : Fin 11,
      let r := (2 * a.val ^ 2 + 1) % 11
      (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 3 || Nat.beq r 7 || Nat.beq r 8 || Nat.beq r 9) = true := by decide
  simpa [mod_sq_eq y 11] using h ⟨y % 11, Nat.mod_lt y (by decide)⟩

private lemma ok_mod16 (y : ℕ) :
    let r := (2 * y ^ 2 + 1) % 16
    (Nat.beq r 1 || Nat.beq r 3 || Nat.beq r 9) = true := by
  have h : ∀ a : Fin 16,
      let r := (2 * a.val ^ 2 + 1) % 16
      (Nat.beq r 1 || Nat.beq r 3 || Nat.beq r 9) = true := by decide
  simpa [mod_sq_eq y 16] using h ⟨y % 16, Nat.mod_lt y (by decide)⟩

private lemma ok_mod17 (y : ℕ) :
    let r := (2 * y ^ 2 + 1) % 17
    (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 2 || Nat.beq r 3 || Nat.beq r 5 ||
     Nat.beq r 9 || Nat.beq r 10 || Nat.beq r 14 || Nat.beq r 16) = true := by
  have h : ∀ a : Fin 17,
      let r := (2 * a.val ^ 2 + 1) % 17
      (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 2 || Nat.beq r 3 || Nat.beq r 5 ||
       Nat.beq r 9 || Nat.beq r 10 || Nat.beq r 14 || Nat.beq r 16) = true := by decide
  simpa [mod_sq_eq y 17] using h ⟨y % 17, Nat.mod_lt y (by decide)⟩

private lemma ok_mod29 (y : ℕ) :
    let r := (2 * y ^ 2 + 1) % 29
    (Nat.beq r 1 || Nat.beq r 3 || Nat.beq r 4 || Nat.beq r 9 || Nat.beq r 11 ||
     Nat.beq r 12 || Nat.beq r 13 || Nat.beq r 15 || Nat.beq r 16 || Nat.beq r 18 ||
     Nat.beq r 19 || Nat.beq r 20 || Nat.beq r 22 || Nat.beq r 27 || Nat.beq r 28) = true := by
  have h : ∀ a : Fin 29,
      let r := (2 * a.val ^ 2 + 1) % 29
      (Nat.beq r 1 || Nat.beq r 3 || Nat.beq r 4 || Nat.beq r 9 || Nat.beq r 11 ||
       Nat.beq r 12 || Nat.beq r 13 || Nat.beq r 15 || Nat.beq r 16 || Nat.beq r 18 ||
       Nat.beq r 19 || Nat.beq r 20 || Nat.beq r 22 || Nat.beq r 27 || Nat.beq r 28) = true := by decide
  simpa [mod_sq_eq y 29] using h ⟨y % 29, Nat.mod_lt y (by decide)⟩

private lemma ok_mod41 (y : ℕ) :
    let r := (2 * y ^ 2 + 1) % 41
    (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 2 || Nat.beq r 3 || Nat.beq r 5 ||
     Nat.beq r 6 || Nat.beq r 9 || Nat.beq r 10 || Nat.beq r 11 || Nat.beq r 17 ||
     Nat.beq r 19 || Nat.beq r 21 || Nat.beq r 22 || Nat.beq r 24 || Nat.beq r 26 ||
     Nat.beq r 32 || Nat.beq r 33 || Nat.beq r 34 || Nat.beq r 37 || Nat.beq r 38 ||
     Nat.beq r 40) = true := by
  have h : ∀ a : Fin 41,
      let r := (2 * a.val ^ 2 + 1) % 41
      (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 2 || Nat.beq r 3 || Nat.beq r 5 ||
       Nat.beq r 6 || Nat.beq r 9 || Nat.beq r 10 || Nat.beq r 11 || Nat.beq r 17 ||
       Nat.beq r 19 || Nat.beq r 21 || Nat.beq r 22 || Nat.beq r 24 || Nat.beq r 26 ||
       Nat.beq r 32 || Nat.beq r 33 || Nat.beq r 34 || Nat.beq r 37 || Nat.beq r 38 ||
       Nat.beq r 40) = true := by decide
  simpa [mod_sq_eq y 41] using h ⟨y % 41, Nat.mod_lt y (by decide)⟩

private lemma child_mod (u d : ℕ) (hd : 0 < d) :
    u % (3 * d) = u % d ∨ u % (3 * d) = u % d + d ∨ u % (3 * d) = u % d + 2 * d := by
  have h := Nat.mod_add_div (u % (3 * d)) d
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left d 3)] at h
  have hi : u % (3 * d) / d < 3 := (Nat.div_lt_iff_lt_mul hd).mpr (Nat.mod_lt _ (by omega))
  interval_cases u % (3 * d) / d <;> omega

private lemma check_range_sound {n u c b y v u0 : ℕ}
    (h4u : 4 * u < 3 ^ n) (hb2 : 2 * b < 3 ^ n) (hd2 : 2 * (2 * u + c) < 3 ^ n)
    (heq : u ^ 2 = b + 3 ^ n * c)
    (hb : ∀ i : ℕ, b / 3 ^ i % 3 ≤ 1) (hd : ∀ i : ℕ, (2 * u + c) / 3 ^ i % 3 ≤ 1)
    (hy : 2 * y ^ 2 + 1 = 5 * (3 ^ n) ^ 2 + 2 * (b + 3 ^ n * (2 * u + c)))
    (hv1 : 1 ≤ v) (hvn : v + 3 ≤ n) (hu : u = 3 ^ v * u0) (hu0 : u0 % 3 ≠ 0)
    (hu0_odd : u0 % 2 = 1) (hcv : 3 ^ v ≤ c)
    (F : ℕ → Bool)
    (hF : F = fun n0 =>
      let has2 : ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
          (fun _ g x => !Nat.beq x 0 && (Nat.beq (x % 3) 2 || g (x / 3)))
      let okZ : ℕ → Bool := fun z =>
        let r7 := z % 7
        let r11 := z % 11
        let r16 := z % 16
        let r17 := z % 17
        let r29 := z % 29
        let r41 := z % 41
        (Nat.beq r7 1 || Nat.beq r7 2 || Nat.beq r7 3 || Nat.beq r7 5) &&
        (Nat.beq r11 0 || Nat.beq r11 1 || Nat.beq r11 3 || Nat.beq r11 7 || Nat.beq r11 8 || Nat.beq r11 9) &&
        (Nat.beq r16 1 || Nat.beq r16 3 || Nat.beq r16 9) &&
        (Nat.beq r17 0 || Nat.beq r17 1 || Nat.beq r17 2 || Nat.beq r17 3 || Nat.beq r17 5 ||
         Nat.beq r17 9 || Nat.beq r17 10 || Nat.beq r17 14 || Nat.beq r17 16) &&
        (Nat.beq r29 1 || Nat.beq r29 3 || Nat.beq r29 4 || Nat.beq r29 9 || Nat.beq r29 11 ||
         Nat.beq r29 12 || Nat.beq r29 13 || Nat.beq r29 15 || Nat.beq r29 16 || Nat.beq r29 18 ||
         Nat.beq r29 19 || Nat.beq r29 20 || Nat.beq r29 22 || Nat.beq r29 27 || Nat.beq r29 28) &&
        (Nat.beq r41 0 || Nat.beq r41 1 || Nat.beq r41 2 || Nat.beq r41 3 || Nat.beq r41 5 ||
         Nat.beq r41 6 || Nat.beq r41 9 || Nat.beq r41 10 || Nat.beq r41 11 || Nat.beq r41 17 ||
         Nat.beq r41 19 || Nat.beq r41 21 || Nat.beq r41 22 || Nat.beq r41 24 || Nat.beq r41 26 ||
         Nat.beq r41 32 || Nat.beq r41 33 || Nat.beq r41 34 || Nat.beq r41 37 || Nat.beq r41 38 ||
         Nat.beq r41 40)
      let T := 3 ^ n0
      let checkU : ℕ → ℕ → Bool := fun pv u0 =>
        let u := pv * u0
        Nat.ble T (4 * u) || Nat.beq (u0 % 2) 0 ||
        (let sq := u * u
         let c := sq / T
         let b := sq % T
         Nat.blt c pv || Nat.ble T (2 * b) || Nat.ble T (2 * (2 * u + c)) ||
         has2 n0 (2 * u + c) || !okZ (5 * T * T + 2 * (b + T * (2 * u + c))))
      let loop : (ℕ → Bool) → ℕ → ℕ → ℕ → Bool := fun f step =>
        Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
          (fun _ g cur => f cur && g (cur + step))
      let lift : (ℕ → Bool) → ℕ → ℕ → ℕ → Bool := fun leaf =>
        Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ r => leaf r)
          (fun _ g d r =>
            let e := 3 * d
            let br := fun z => Nat.ble (2 * d) (z * z % e) || g e z
            br r && br (r + d) && br (r + 2 * d))
      let checkV : ℕ → Bool := fun v =>
        let pv := 3 ^ v
        if Nat.blt (2 * v) n0 then
          let L := n0 - 2 * v
          let step := 3 ^ L
          let cnt := pv / 4 + 1
          let leaf := fun r => loop (checkU pv) step cnt r
          lift leaf (L - 1) 3 1 && lift leaf (L - 1) 3 2
        else
          let L := n0 - v
          lift (checkU pv) (L - 1) 3 1 && lift (checkU pv) (L - 1) 3 2
      let allV : ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
          (fun _ g v => checkV v && g (v + 1))
      allV (n0 - 3) 1)
    (hpass : F n = true) : False := by
  subst hF
  dsimp only at hpass
  -- Unpack helper soundness lemmas on the exact local closures
  let has2 : ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g x => !Nat.beq x 0 && (Nat.beq (x % 3) 2 || g (x / 3)))
  have hhas2 : ∀ k x, (∀ i, x / 3 ^ i % 3 ≤ 1) → has2 k x = false := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro x hx
      change (!Nat.beq x 0 && (Nat.beq (x % 3) 2 || has2 k (x / 3))) = false
      by_cases hx0 : x = 0
      · rw [hx0]; rfl
      have h0 : x % 3 ≤ 1 := by simpa using hx 0
      have hne2 : Nat.beq (x % 3) 2 = false := by
        apply Bool.eq_false_iff.mpr; intro h2; rw [Nat.beq_eq] at h2; omega
      have hrec : has2 k (x / 3) = false := ih (x / 3) (fun i => by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact hx (i + 1))
      rw [hne2, hrec]; simp
  let okZ : ℕ → Bool := fun z =>
    let r7 := z % 7
    let r11 := z % 11
    let r16 := z % 16
    let r17 := z % 17
    let r29 := z % 29
    let r41 := z % 41
    (Nat.beq r7 1 || Nat.beq r7 2 || Nat.beq r7 3 || Nat.beq r7 5) &&
    (Nat.beq r11 0 || Nat.beq r11 1 || Nat.beq r11 3 || Nat.beq r11 7 || Nat.beq r11 8 || Nat.beq r11 9) &&
    (Nat.beq r16 1 || Nat.beq r16 3 || Nat.beq r16 9) &&
    (Nat.beq r17 0 || Nat.beq r17 1 || Nat.beq r17 2 || Nat.beq r17 3 || Nat.beq r17 5 ||
     Nat.beq r17 9 || Nat.beq r17 10 || Nat.beq r17 14 || Nat.beq r17 16) &&
    (Nat.beq r29 1 || Nat.beq r29 3 || Nat.beq r29 4 || Nat.beq r29 9 || Nat.beq r29 11 ||
     Nat.beq r29 12 || Nat.beq r29 13 || Nat.beq r29 15 || Nat.beq r29 16 || Nat.beq r29 18 ||
     Nat.beq r29 19 || Nat.beq r29 20 || Nat.beq r29 22 || Nat.beq r29 27 || Nat.beq r29 28) &&
    (Nat.beq r41 0 || Nat.beq r41 1 || Nat.beq r41 2 || Nat.beq r41 3 || Nat.beq r41 5 ||
     Nat.beq r41 6 || Nat.beq r41 9 || Nat.beq r41 10 || Nat.beq r41 11 || Nat.beq r41 17 ||
     Nat.beq r41 19 || Nat.beq r41 21 || Nat.beq r41 22 || Nat.beq r41 24 || Nat.beq r41 26 ||
     Nat.beq r41 32 || Nat.beq r41 33 || Nat.beq r41 34 || Nat.beq r41 37 || Nat.beq r41 38 ||
     Nat.beq r41 40)
  have hokZ : okZ (2 * y ^ 2 + 1) = true := by
    dsimp only [okZ]
    rw [ok_mod7 y, ok_mod11 y, ok_mod16 y, ok_mod17 y, ok_mod29 y, ok_mod41 y]
    rfl
  let T := 3 ^ n
  let checkU : ℕ → ℕ → Bool := fun pv u0' =>
    let u' := pv * u0'
    Nat.ble T (4 * u') || Nat.beq (u0' % 2) 0 ||
    (let sq := u' * u'
     let c' := sq / T
     let b' := sq % T
     Nat.blt c' pv || Nat.ble T (2 * b') || Nat.ble T (2 * (2 * u' + c')) ||
     has2 n (2 * u' + c') || !okZ (5 * T * T + 2 * (b' + T * (2 * u' + c'))))
  have hcheckU_false : checkU (3 ^ v) u0 = false := by
    dsimp only [checkU]
    rw [← hu]
    have hsq : u * u = b + T * c := by rw [← pow_two]; exact heq
    have hb_lt : b < T := by change 2 * b < T at hb2; omega
    have hdiv : u * u / T = c := by
      rw [hsq, Nat.add_mul_div_left _ _ (by positivity : 0 < T), Nat.div_eq_of_lt hb_lt, zero_add]
    have hmod : u * u % T = b := by
      rw [hsq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb_lt]
    rw [hdiv, hmod]
    have hZ : 5 * T * T + 2 * (b + T * (2 * u + c)) = 2 * y ^ 2 + 1 := by
      change 2 * y ^ 2 + 1 = 5 * T ^ 2 + 2 * (b + T * (2 * u + c)) at hy
      rw [pow_two] at hy; linarith only [hy]
    rw [hZ, hokZ, hhas2 n (2 * u + c) hd]
    have h1 : Nat.ble T (4 * u) = false := by
      apply Bool.eq_false_iff.mpr; intro h; rw [Nat.ble_eq] at h; omega
    have h2 : Nat.beq (u0 % 2) 0 = false := by
      apply Bool.eq_false_iff.mpr; intro h; rw [Nat.beq_eq] at h; omega
    have h3 : Nat.blt c (3 ^ v) = false := by
      apply Bool.eq_false_iff.mpr; intro h; rw [Nat.blt_eq] at h; omega
    have h4 : Nat.ble T (2 * b) = false := by
      apply Bool.eq_false_iff.mpr; intro h; rw [Nat.ble_eq] at h; omega
    have h5 : Nat.ble T (2 * (2 * u + c)) = false := by
      apply Bool.eq_false_iff.mpr; intro h; rw [Nat.ble_eq] at h; omega
    rw [h1, h2, h3, h4, h5]; rfl
  let loop : (ℕ → Bool) → ℕ → ℕ → ℕ → Bool := fun f step =>
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun _ g cur => f cur && g (cur + step))
  have hloop : ∀ (f : ℕ → Bool) (step cnt cur q : ℕ),
      loop f step cnt cur = true → q < cnt → f (cur + q * step) = true := by
    intro f step cnt
    induction cnt with
    | zero => intro _ _ _ hq; omega
    | succ cnt ih =>
      intro cur q hlp hq
      change (f cur && loop f step cnt (cur + step)) = true at hlp
      rw [Bool.and_eq_true] at hlp
      cases q with
      | zero => simpa using hlp.1
      | succ q =>
        have := ih (cur + step) q hlp.2 (by omega)
        rwa [show cur + step + q * step = cur + (q + 1) * step by ring] at this
  let lift : (ℕ → Bool) → ℕ → ℕ → ℕ → Bool := fun leaf =>
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ r => leaf r)
      (fun _ g d r =>
        let e := 3 * d
        let br := fun z => Nat.ble (2 * d) (z * z % e) || g e z
        br r && br (r + d) && br (r + 2 * d))
  have hlift : ∀ (leaf : ℕ → Bool) (k j : ℕ),
      (∀ i < j + k, u0 ^ 2 / 3 ^ i % 3 ≤ 1) →
      lift leaf k (3 ^ j) (u0 % 3 ^ j) = true →
      leaf (u0 % 3 ^ (j + k)) = true := by
    intro leaf k
    induction k with
    | zero => intro j _ hl; change leaf (u0 % 3 ^ j) = true at hl; simpa using hl
    | succ k ih =>
      intro j hdig hl
      let d := 3 ^ j
      let e := 3 * d
      let s := u0 % e
      change ((Nat.ble (2 * d) ((u0 % d) * (u0 % d) % e) || lift leaf k e (u0 % d)) &&
              (Nat.ble (2 * d) ((u0 % d + d) * (u0 % d + d) % e) || lift leaf k e (u0 % d + d)) &&
              (Nat.ble (2 * d) ((u0 % d + 2 * d) * (u0 % d + 2 * d) % e) || lift leaf k e (u0 % d + 2 * d))) = true at hl
      rw [Bool.and_eq_true, Bool.and_eq_true] at hl
      have hs : (Nat.ble (2 * d) (s * s % e) || lift leaf k e s) = true := by
        rcases child_mod u0 d (by dsimp [d]; positivity) with h | h | h
        · dsimp only [s, e]; rw [h]; exact hl.1.1
        · dsimp only [s, e]; rw [h]; exact hl.1.2
        · dsimp only [s, e]; rw [h]; exact hl.2
      rw [Bool.or_eq_true] at hs
      have hsq_lt : s * s % e < 2 * d := by
        have hdj := hdig j (by omega)
        have hmod_eq : s * s % e = u0 ^ 2 % e := by
          rw [sq]; exact (Nat.mod_modEq u0 e).mul (Nat.mod_modEq u0 e)
        rw [hmod_eq]
        have hdiv_d : u0 ^ 2 % e / d = u0 ^ 2 / d % 3 := by
          dsimp only [e]; rw [mul_comm 3 d, Nat.mod_mul_right_div_self]
        have hlt2 : u0 ^ 2 % e / d < 2 := by rw [hdiv_d]; exact Nat.lt_succ_of_le hdj
        exact (Nat.div_lt_iff_lt_mul (by dsimp [d]; positivity)).mp hlt2
      have hnext : lift leaf k e s = true := hs.resolve_left (by
        intro hbad; rw [Nat.ble_eq] at hbad; omega)
      have he_pow : e = 3 ^ (j + 1) := (pow_succ' 3 j).symm
      rw [he_pow] at hnext
      have hres := ih (j + 1) (fun i hi => hdig i (by omega)) (by simpa [s, he_pow] using hnext)
      rwa [show j + 1 + k = j + (k + 1) by omega] at hres
  let checkV : ℕ → Bool := fun v' =>
    let pv := 3 ^ v'
    if Nat.blt (2 * v') n then
      let L := n - 2 * v'
      let step := 3 ^ L
      let cnt := pv / 4 + 1
      let leaf := fun r => loop (checkU pv) step cnt r
      lift leaf (L - 1) 3 1 && lift leaf (L - 1) 3 2
    else
      let L := n - v'
      lift (checkU pv) (L - 1) 3 1 && lift (checkU pv) (L - 1) 3 2
  let allV : ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun _ g v' => checkV v' && g (v' + 1))
  have hallV : ∀ cnt start v', allV cnt start = true → start ≤ v' → v' < start + cnt → checkV v' = true := by
    intro cnt
    induction cnt with
    | zero => intro _ _ _ _ hlt; omega
    | succ cnt ih =>
      intro start v' ha hlo hhi
      change (checkV start && allV cnt (start + 1)) = true at ha
      rw [Bool.and_eq_true] at ha
      by_cases he : v' = start
      · rw [he]; exact ha.1
      · exact ih (start + 1) v' ha.2 (by omega) (by omega)
  have hcv_ok : checkV v = true := hallV (n - 3) 1 v hpass hv1 (by omega)
  dsimp only [checkV] at hcv_ok
  have hu0_mod : u0 % 3 = 1 ∨ u0 % 3 = 2 := by omega
  by_cases h2vn : 2 * v < n
  · have hblt : Nat.blt (2 * v) n = true := Nat.blt_eq.mpr h2vn
    rw [if_pos hblt, Bool.and_eq_true] at hcv_ok
    obtain ⟨_, _, hdig_u0⟩ := extract_u0_sq_digits heq hb hu h2vn
    let L := n - 2 * v
    have hL1 : 1 ≤ L := by omega
    have hleaf : loop (checkU (3 ^ v)) (3 ^ L) (3 ^ v / 4 + 1) (u0 % 3 ^ L) = true := by
      have hstart : lift (fun r => loop (checkU (3 ^ v)) (3 ^ L) (3 ^ v / 4 + 1) r)
          (L - 1) (3 ^ 1) (u0 % 3 ^ 1) = true := by
        rw [pow_one]
        rcases hu0_mod with h1 | h2
        · rw [h1]; exact hcv_ok.1
        · rw [h2]; exact hcv_ok.2
      have hres := hlift _ (L - 1) 1 (fun i hi => hdig_u0 i (by omega)) hstart
      rwa [show 1 + (L - 1) = L by omega] at hres
    have hq_lt : u0 / 3 ^ L < 3 ^ v / 4 + 1 := by
      have h4u0 : 4 * u0 < 3 ^ (n - v) := by
        have hp : 3 ^ n = 3 ^ v * 3 ^ (n - v) := by
          rw [← pow_add, show v + (n - v) = n by omega]
        rw [hu, hp] at h4u
        exact Nat.lt_of_mul_lt_mul_left (show 3 ^ v * (4 * u0) < 3 ^ v * 3 ^ (n - v) by linarith only [h4u])
      have hp2 : 3 ^ (n - v) = 3 ^ v * 3 ^ L := by
        rw [← pow_add, show v + L = n - v by omega]
      have hdiv : 4 * (u0 / 3 ^ L) * 3 ^ L ≤ 4 * u0 := by
        have := Nat.div_mul_le_self u0 (3 ^ L)
        nlinarith only [this]
      have hlt_v : 4 * (u0 / 3 ^ L) < 3 ^ v := by
        rw [hp2] at h4u0
        exact Nat.lt_of_mul_lt_mul_right (show 4 * (u0 / 3 ^ L) * 3 ^ L < 3 ^ v * 3 ^ L by omega)
      omega
    have htrue := hloop (checkU (3 ^ v)) (3 ^ L) (3 ^ v / 4 + 1) (u0 % 3 ^ L) (u0 / 3 ^ L) hleaf hq_lt
    have hdec : u0 % 3 ^ L + u0 / 3 ^ L * 3 ^ L = u0 := by
      rw [mul_comm]; exact Nat.mod_add_div u0 (3 ^ L)
    rw [hdec, hcheckU_false] at htrue
    exact Bool.false_ne_true htrue
  · have hblt : Nat.blt (2 * v) n = false := by
      apply Bool.eq_false_iff.mpr; intro h; rw [Nat.blt_eq] at h; omega
    rw [if_neg (by rw [hblt]; decide), Bool.and_eq_true] at hcv_ok
    obtain ⟨_, _, _, h4u0, _, _, hdig_lo⟩ :=
      extract_b0 h4u hb2 hd2 heq hd hvn hu hcv (by omega)
    let L := n - v
    have hL1 : 1 ≤ L := by omega
    have hstart : lift (checkU (3 ^ v)) (L - 1) (3 ^ 1) (u0 % 3 ^ 1) = true := by
      rw [pow_one]
      rcases hu0_mod with h1 | h2
      · rw [h1]; exact hcv_ok.1
      · rw [h2]; exact hcv_ok.2
    have hres := hlift (checkU (3 ^ v)) (L - 1) 1 (fun i hi => hdig_lo i (by omega)) hstart
    rw [show 1 + (L - 1) = L by omega, Nat.mod_eq_of_lt (by dsimp only [L]; omega : u0 < 3 ^ L), hcheckU_false] at hres
    exact Bool.false_ne_true hres

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem kernel_small_n (F : ℕ → Bool)
    (hF : F = fun n0 =>
      let has2 : ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
          (fun _ g x => !Nat.beq x 0 && (Nat.beq (x % 3) 2 || g (x / 3)))
      let okZ : ℕ → Bool := fun z =>
        let r7 := z % 7
        let r11 := z % 11
        let r16 := z % 16
        let r17 := z % 17
        let r29 := z % 29
        let r41 := z % 41
        (Nat.beq r7 1 || Nat.beq r7 2 || Nat.beq r7 3 || Nat.beq r7 5) &&
        (Nat.beq r11 0 || Nat.beq r11 1 || Nat.beq r11 3 || Nat.beq r11 7 || Nat.beq r11 8 || Nat.beq r11 9) &&
        (Nat.beq r16 1 || Nat.beq r16 3 || Nat.beq r16 9) &&
        (Nat.beq r17 0 || Nat.beq r17 1 || Nat.beq r17 2 || Nat.beq r17 3 || Nat.beq r17 5 ||
         Nat.beq r17 9 || Nat.beq r17 10 || Nat.beq r17 14 || Nat.beq r17 16) &&
        (Nat.beq r29 1 || Nat.beq r29 3 || Nat.beq r29 4 || Nat.beq r29 9 || Nat.beq r29 11 ||
         Nat.beq r29 12 || Nat.beq r29 13 || Nat.beq r29 15 || Nat.beq r29 16 || Nat.beq r29 18 ||
         Nat.beq r29 19 || Nat.beq r29 20 || Nat.beq r29 22 || Nat.beq r29 27 || Nat.beq r29 28) &&
        (Nat.beq r41 0 || Nat.beq r41 1 || Nat.beq r41 2 || Nat.beq r41 3 || Nat.beq r41 5 ||
         Nat.beq r41 6 || Nat.beq r41 9 || Nat.beq r41 10 || Nat.beq r41 11 || Nat.beq r41 17 ||
         Nat.beq r41 19 || Nat.beq r41 21 || Nat.beq r41 22 || Nat.beq r41 24 || Nat.beq r41 26 ||
         Nat.beq r41 32 || Nat.beq r41 33 || Nat.beq r41 34 || Nat.beq r41 37 || Nat.beq r41 38 ||
         Nat.beq r41 40)
      let T := 3 ^ n0
      let checkU : ℕ → ℕ → Bool := fun pv u0 =>
        let u := pv * u0
        Nat.ble T (4 * u) || Nat.beq (u0 % 2) 0 ||
        (let sq := u * u
         let c := sq / T
         let b := sq % T
         Nat.blt c pv || Nat.ble T (2 * b) || Nat.ble T (2 * (2 * u + c)) ||
         has2 n0 (2 * u + c) || !okZ (5 * T * T + 2 * (b + T * (2 * u + c))))
      let loop : (ℕ → Bool) → ℕ → ℕ → ℕ → Bool := fun f step =>
        Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
          (fun _ g cur => f cur && g (cur + step))
      let lift : (ℕ → Bool) → ℕ → ℕ → ℕ → Bool := fun leaf =>
        Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ r => leaf r)
          (fun _ g d r =>
            let e := 3 * d
            let br := fun z => Nat.ble (2 * d) (z * z % e) || g e z
            br r && br (r + d) && br (r + 2 * d))
      let checkV : ℕ → Bool := fun v =>
        let pv := 3 ^ v
        if Nat.blt (2 * v) n0 then
          let L := n0 - 2 * v
          let step := 3 ^ L
          let cnt := pv / 4 + 1
          let leaf := fun r => loop (checkU pv) step cnt r
          lift leaf (L - 1) 3 1 && lift leaf (L - 1) 3 2
        else
          let L := n0 - v
          lift (checkU pv) (L - 1) 3 1 && lift (checkU pv) (L - 1) 3 2
      let allV : ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
          (fun _ g v => checkV v && g (v + 1))
      allV (n0 - 3) 1) :
    F 4 = true ∧ F 5 = true ∧ F 6 = true ∧ F 7 = true ∧ F 8 = true ∧ F 9 = true ∧
    F 10 = true ∧ F 11 = true ∧ F 12 = true ∧ F 13 = true ∧ F 14 = true ∧ F 15 = true := by
  subst hF
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Low-valuation branch (`2 * v < n`, so `3^(2 * v) ∣ b` and `u0^2 = b / 3^(2 * v) + 3^(n - 2 * v) * c`). -/
def H1 : Prop :=
  ∀ n v u0 c b y d e : ℕ,
    let T := 3 ^ n
    let u := 3 ^ v * u0
    16 ≤ n → 1 ≤ v → 2 * v < n → v + 3 ≤ n →
    u0 % 3 ≠ 0 → u0 % 2 = 1 → 4 * u < T →
    3 ^ v ≤ c → c % 3 ≠ 2 → (3 * v < n → c ≠ 3 ^ (v + 1)) →
    2 * b < T → 2 * (2 * u + c) < T →
    3 ^ (2 * v) ∣ b → u0 ^ 2 = b / 3 ^ (2 * v) + 3 ^ (n - 2 * v) * c →
    (∀ i : ℕ, b / 3 ^ i % 3 ≤ 1) →
    (∀ i : ℕ, (2 * u + c) / 3 ^ i % 3 ≤ 1) →
    (∀ j : ℕ, 2 ≤ j → 2 * v + j ≤ n → 3 ^ (v + j) ∣ c → 3 ^ j ∣ (u0 - 2) ∧ 3 ^ j + 2 ≤ u0) →
    2 * d * e + 1 = 3 * T ^ 2 → d % 2 = 1 → e % 2 = 1 →
    T < 2 * d → 1000 * d < 582 * T → 2581 * T < 1000 * e → e < 3 * T →
    d + e = 2 * y → e = d + 2 * (T + u) →
    3 ^ (2 * v) ∣ 2 * y ^ 2 + 1 → ¬ 3 ^ (2 * v + 1) ∣ 2 * y ^ 2 + 1 →
    (2 * y ^ 2 + 1) / 3 ^ (2 * v) % 3 = 2 →
    False

/-- High-valuation zero-remainder branch (`n ≤ 2 * v`, so `b = 0` and `c = 3^(2 * v - n) * u0^2`). -/
def H2 : Prop :=
  ∀ n v u0 y d e : ℕ,
    let T := 3 ^ n
    let m := n - v
    let u := 3 ^ v * u0
    16 ≤ n → 1 ≤ v → n ≤ 2 * v → v + 3 ≤ n →
    u0 % 3 ≠ 0 → u0 % 2 = 1 →
    3 ^ m ≤ u0 ^ 2 → 4 * u0 < 3 ^ m →
    2 * (u0 ^ 2 + 2 * 3 ^ m * u0) < 3 ^ (2 * m) →
    (∀ i : ℕ, (u0 ^ 2 + 2 * 3 ^ m * u0) / 3 ^ i % 3 ≤ 1) →
    2 * d * e + 1 = 3 * T ^ 2 → d % 2 = 1 → e % 2 = 1 →
    T < 2 * d → 1000 * d < 582 * T → 2581 * T < 1000 * e → e < 3 * T →
    d + e = 2 * y → e = d + 2 * (T + u) →
    3 ^ (2 * v) ∣ 2 * y ^ 2 + 1 → ¬ 3 ^ (2 * v + 1) ∣ 2 * y ^ 2 + 1 →
    (2 * y ^ 2 + 1) / 3 ^ (2 * v) % 3 = 2 →
    2 * y ^ 2 + 1 = 2 * (T + u) ^ 2 + 3 * T ^ 2 →
    False

theorem main : H1 → H2 → OMA.R_oeis_a402459_R3.H1 := by
  intro h1 h2 n u c b y _ h4u hodd h3u hc_lo hb2 hd2 heq hb hd hy
  obtain ⟨v, u0, hv1, hvn, hu, hu0, hu0_odd, hcv, hc3⟩ :=
    val_split h4u hodd h3u hc_lo heq hd
  have hn16 : 16 ≤ n := by
    by_contra hlt
    have hrange : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
        n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
    have hker := kernel_small_n _ rfl
    rcases hrange with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact check_range_sound h4u hb2 hd2 heq hb hd hy hv1 hvn hu hu0 hu0_odd hcv _ rfl hker.1
    · exact check_range_sound h4u hb2 hd2 heq hb hd hy hv1 hvn hu hu0 hu0_odd hcv _ rfl hker.2.1
    · exact check_range_sound h4u hb2 hd2 heq hb hd hy hv1 hvn hu hu0 hu0_odd hcv _ rfl hker.2.2.1
    · exact check_range_sound h4u hb2 hd2 heq hb hd hy hv1 hvn hu hu0 hu0_odd hcv _ rfl hker.2.2.2.1
    · exact check_range_sound h4u hb2 hd2 heq hb hd hy hv1 hvn hu hu0 hu0_odd hcv _ rfl hker.2.2.2.2.1
    · exact check_range_sound h4u hb2 hd2 heq hb hd hy hv1 hvn hu hu0 hu0_odd hcv _ rfl hker.2.2.2.2.2.1
    · exact check_range_sound h4u hb2 hd2 heq hb hd hy hv1 hvn hu hu0 hu0_odd hcv _ rfl hker.2.2.2.2.2.2.1
    · exact check_range_sound h4u hb2 hd2 heq hb hd hy hv1 hvn hu hu0 hu0_odd hcv _ rfl hker.2.2.2.2.2.2.2.1
    · exact check_range_sound h4u hb2 hd2 heq hb hd hy hv1 hvn hu hu0 hu0_odd hcv _ rfl hker.2.2.2.2.2.2.2.2.1
    · exact check_range_sound h4u hb2 hd2 heq hb hd hy hv1 hvn hu hu0 hu0_odd hcv _ rfl hker.2.2.2.2.2.2.2.2.2.1
    · exact check_range_sound h4u hb2 hd2 heq hb hd hy hv1 hvn hu hu0 hu0_odd hcv _ rfl hker.2.2.2.2.2.2.2.2.2.2.1
    · exact check_range_sound h4u hb2 hd2 heq hb hd hy hv1 hvn hu hu0 hu0_odd hcv _ rfl hker.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨d, e, hfac, hd_odd, he_odd, hd_lo, hd_hi, he_lo, he_hi, hde_sum, hde_diff,
      hdvd_y, hndvd_y, hmod_y⟩ := odd_window hv1 hvn hu hu0 h4u heq hy
  by_cases h2vn : 2 * v < n
  · obtain ⟨hdvd_b, hu0_eq, _⟩ := extract_u0_sq_digits heq hb hu h2vn
    exact h1 n v u0 c b y d e hn16 hv1 h2vn hvn hu0 hu0_odd (hu ▸ h4u) hcv hc3
      (fun h3v => kill_c_3_pow_v_succ hodd hb2 heq hb hd hv1 hu hu0 h3v)
      hb2 (hu ▸ hd2) hdvd_b hu0_eq hb (hu ▸ hd)
      (fun j hj2 hjn hcj => high_val_lock hodd heq hb hd hu hu0 hcj hj2 hjn)
      hfac hd_odd he_odd hd_lo hd_hi he_lo he_hi hde_sum (hu ▸ hde_diff)
      hdvd_y hndvd_y hmod_y
  · obtain ⟨_, _, hu0_sq_ge, h4u0, hbound, hdig_all, _⟩ :=
      extract_b0 h4u hb2 hd2 heq hd hvn hu hcv (by omega)
    have hxy_eq : 2 * y ^ 2 + 1 = 2 * (3 ^ n + 3 ^ v * u0) ^ 2 + 3 * (3 ^ n) ^ 2 := by
      have : b + 3 ^ n * (2 * u + c) = u ^ 2 + 2 * 3 ^ n * u := by linarith only [heq]
      rw [← hu]; nlinarith only [hy, this]
    exact h2 n v u0 y d e hn16 hv1 (by omega) hvn hu0 hu0_odd hu0_sq_ge h4u0 hbound hdig_all
      hfac hd_odd he_odd hd_lo hd_hi he_lo he_hi hde_sum (hu ▸ hde_diff)
      hdvd_y hndvd_y hmod_y hxy_eq

end OMA.R_oeis_a402459_R3_H1_R1
