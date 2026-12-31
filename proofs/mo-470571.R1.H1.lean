import OMAReductions.R_mo_470571_R1
import Mathlib

-- Credit: @srtsuch

-- Credit: @bigdegenenergy
-- Proof of H1 for mo-470571.R1:
-- For every k >= 1, 2 * ((2 ^ k) ^ 4 + 1) <= J ((2 ^ k) ^ 4 + 1).
-- Letting a = 4 * k, M = 2 ^ a + 1, and 2 ^ a = a * q + r with 0 <= r < a,
-- we compute 2 ^ (2 ^ a) - 1 = ((M - 1) ^ q * 2 ^ r - 1) mod M ^ 2 explicitly
-- via the binomial expansion modulo M ^ 2, and rule out small quotients c = (q * 2 ^ r) % M
-- by elementary divisibility and size bounds.

open OMA.S_mo_470571

namespace OMA.P_mo_470571_R1_H1

private lemma sub_one_pow_modEq_even (M m : ℕ) :
    ((M : ℤ) - 1) ^ (2 * m) ≡ 1 - (2 * m : ℤ) * M [ZMOD (M : ℤ) ^ 2] := by
  induction m with
  | zero => simp [Int.ModEq]
  | succ m ih =>
    have h1 : ((M : ℤ) - 1) ^ (2 * (m + 1)) = ((M : ℤ) - 1) ^ (2 * m) * ((M : ℤ) - 1) ^ 2 := by
      rw [Nat.mul_add, pow_add]
    rw [h1]
    refine (ih.mul_right _).trans ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨2 * (m : ℤ) * M - 4 * m - 1, ?_⟩
    push_cast
    ring

private lemma sub_one_pow_modEq_odd (M m : ℕ) :
    ((M : ℤ) - 1) ^ (2 * m + 1) ≡ (2 * m + 1 : ℤ) * M - 1 [ZMOD (M : ℤ) ^ 2] := by
  have h1 : ((M : ℤ) - 1) ^ (2 * m + 1) = ((M : ℤ) - 1) ^ (2 * m) * ((M : ℤ) - 1) :=
    pow_succ _ _
  rw [h1]
  refine ((sub_one_pow_modEq_even M m).mul_right _).trans ?_
  rw [Int.modEq_iff_dvd]
  refine ⟨2 * (m : ℤ), ?_⟩
  ring

private lemma modEq_mul_sq {x y M : ℤ} (h : x ≡ y [ZMOD M]) :
    x * M ≡ y * M [ZMOD M ^ 2] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  calc y * M - x * M = (y - x) * M := by ring
    _ = M * k * M := by rw [hk]
    _ = M ^ 2 * k := by ring

private lemma int_eq_zero_of_dvd_of_bounds {M x : ℤ} (h1 : -M < x) (h2 : x < M)
    (hd : M ∣ x) : x = 0 := by
  obtain ⟨t, rfl⟩ := hd
  have hM : 0 < M := by linarith
  have ht1 : -1 < t := by nlinarith
  have ht2 : t < 1 := by nlinarith
  have ht0 : t = 0 := by omega
  rw [ht0, mul_zero]

private lemma poly_lt_two_pow : ∀ a : ℕ, 12 ≤ a → 4 * a ^ 2 + 2 * a < 2 ^ a := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
    rw [hpow]
    nlinarith

private lemma two_mul_lt_two_pow : ∀ a : ℕ, 4 ≤ a → 2 * a < 2 ^ a := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
    rw [hpow]
    omega

private lemma nat_mod_eq_of_int_modEq {x v m : ℕ} (hv : v < m)
    (h : (x : ℤ) ≡ (v : ℤ) [ZMOD (m : ℤ)]) : x % m = v := by
  have h1 : ((x % m : ℕ) : ℤ) = (x : ℤ) % (m : ℤ) := by norm_cast
  have h2 : ((v : ℕ) : ℤ) % (m : ℤ) = (v : ℤ) := by
    rw [← Int.natCast_emod, Nat.mod_eq_of_lt hv]
  have h3 : (x : ℤ) % (m : ℤ) = (v : ℤ) % (m : ℤ) := h
  omega

private lemma even_case_c_ne {a q r c : ℕ} (ha : 12 ≤ a)
    (hdiv : a * q + r = 2 ^ a) (hr_lt : r < a)
    (hqc : (q * 2 ^ r : ℤ) ≡ (c : ℤ) [ZMOD ((2 ^ a + 1 : ℕ) : ℤ)]) :
    c ≠ 2 ^ a := by
  set M := 2 ^ a + 1
  have hpoly : 4 * a ^ 2 + 2 * a < 2 ^ a := poly_lt_two_pow a ha
  have h2a_lt : 2 * a < 2 ^ a := two_mul_lt_two_pow a (by omega)
  intro hc_eq
  have hdvd1 : (M : ℤ) ∣ (q * 2 ^ r : ℤ) + 1 := by
    have h1 : (q * 2 ^ r : ℤ) + 1 ≡ (c : ℤ) + 1 [ZMOD (M : ℤ)] := hqc.add_right 1
    have h2 : (c : ℤ) + 1 = (M : ℤ) := by simp [M, hc_eq]
    rw [h2] at h1
    have := Int.modEq_iff_dvd.mp h1.symm
    simpa using this
  have hdvd2 : (M : ℤ) ∣ (a : ℤ) - ((r : ℤ) + 1) * (2 : ℤ) ^ r := by
    have hmul : (M : ℤ) ∣ (a : ℤ) * ((q * 2 ^ r : ℤ) + 1) := dvd_mul_of_dvd_right hdvd1 (a : ℤ)
    have hdivZ : (a : ℤ) * q = (M : ℤ) - 1 - r := by
      have h1 : (a : ℤ) * q + r = (2 : ℤ) ^ a := by exact_mod_cast hdiv
      have h2 : (M : ℤ) = (2 : ℤ) ^ a + 1 := by simp [M]
      linarith
    have hid : (a : ℤ) * ((q * 2 ^ r : ℤ) + 1) =
        (M : ℤ) * (2 : ℤ) ^ r + ((a : ℤ) - ((r : ℤ) + 1) * (2 : ℤ) ^ r) := by
      calc (a : ℤ) * ((q * 2 ^ r : ℤ) + 1)
          = ((a : ℤ) * q) * (2 : ℤ) ^ r + a := by ring
        _ = ((M : ℤ) - 1 - r) * (2 : ℤ) ^ r + a := by rw [hdivZ]
        _ = (M : ℤ) * (2 : ℤ) ^ r + ((a : ℤ) - ((r : ℤ) + 1) * (2 : ℤ) ^ r) := by ring
    rw [hid] at hmul
    exact (dvd_add_right (dvd_mul_right (M : ℤ) _)).mp hmul
  by_cases hbig : 2 * a ≤ 2 ^ r
  · have hmul2 : (M : ℤ) ∣ ((a : ℤ) - ((r : ℤ) + 1) * (2 : ℤ) ^ r) * (2 : ℤ) ^ (a - r) :=
      dvd_mul_of_dvd_left hdvd2 _
    have hid2 : ((a : ℤ) - ((r : ℤ) + 1) * (2 : ℤ) ^ r) * (2 : ℤ) ^ (a - r) =
        ((a * 2 ^ (a - r) + (r + 1) : ℕ) : ℤ) - ((r : ℤ) + 1) * M := by
      have hpow_add : (2 : ℤ) ^ r * (2 : ℤ) ^ (a - r) = (2 : ℤ) ^ a := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hr_lt)]
      have hM2 : (2 : ℤ) ^ a = (M : ℤ) - 1 := by simp [M]
      push_cast
      calc ((a : ℤ) - ((r : ℤ) + 1) * (2 : ℤ) ^ r) * (2 : ℤ) ^ (a - r)
          = (a : ℤ) * (2 : ℤ) ^ (a - r) - ((r : ℤ) + 1) * ((2 : ℤ) ^ r * (2 : ℤ) ^ (a - r)) := by ring
        _ = (a : ℤ) * (2 : ℤ) ^ (a - r) - ((r : ℤ) + 1) * ((M : ℤ) - 1) := by rw [hpow_add, hM2]
        _ = (a : ℤ) * (2 : ℤ) ^ (a - r) + ((r : ℤ) + 1) - ((r : ℤ) + 1) * M := by ring
    rw [hid2] at hmul2
    have hdvd_natZ : (M : ℤ) ∣ ((a * 2 ^ (a - r) + (r + 1) : ℕ) : ℤ) :=
      (dvd_sub_left (dvd_mul_left (M : ℤ) _)).mp hmul2
    have hdvd_nat : M ∣ a * 2 ^ (a - r) + (r + 1) := Int.ofNat_dvd.mp hdvd_natZ
    have hle1 : 2 * (a * 2 ^ (a - r)) ≤ 2 ^ a := by
      calc 2 * (a * 2 ^ (a - r)) = (2 * a) * 2 ^ (a - r) := by ring
        _ ≤ 2 ^ r * 2 ^ (a - r) := Nat.mul_le_mul_right _ hbig
        _ = 2 ^ a := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hr_lt)]
    have hlt_M : a * 2 ^ (a - r) + (r + 1) < M := by omega
    have hle_M := Nat.le_of_dvd (by omega) hdvd_nat
    omega
  · have hsmall : 2 ^ r < 2 * a := by omega
    have hprod_lt : (r + 1) * 2 ^ r < M := by
      have h1 : (r + 1) * 2 ^ r ≤ a * (2 * a) :=
        Nat.mul_le_mul (by omega) (le_of_lt hsmall)
      have h2 : a * (2 * a) ≤ 4 * a ^ 2 + 2 * a := by nlinarith
      omega
    have ha_lt_M : a < M := by omega
    have hbound1 : -(M : ℤ) < (a : ℤ) - ((r : ℤ) + 1) * (2 : ℤ) ^ r := by
      have h1 : (((r + 1) * 2 ^ r : ℕ) : ℤ) < (M : ℤ) := by exact_mod_cast hprod_lt
      push_cast at h1
      linarith
    have hbound2 : (a : ℤ) - ((r : ℤ) + 1) * (2 : ℤ) ^ r < (M : ℤ) := by
      have : (a : ℤ) < (M : ℤ) := by exact_mod_cast ha_lt_M
      have : (0 : ℤ) ≤ ((r : ℤ) + 1) * (2 : ℤ) ^ r := by positivity
      linarith
    have heq_Z := int_eq_zero_of_dvd_of_bounds hbound1 hbound2 hdvd2
    have heq_nat : (r + 1) * 2 ^ r = a := by
      have : (((r + 1) * 2 ^ r : ℕ) : ℤ) = (a : ℤ) := by push_cast; linarith
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · rw [hr0] at heq_nat; omega
    · have h2r_dvd_a : 2 ^ r ∣ a := ⟨r + 1, by linarith⟩
      have h2r_dvd_2a : 2 ^ r ∣ 2 ^ a := Nat.pow_dvd_pow 2 (le_of_lt hr_lt)
      have h2r_dvd_r : 2 ^ r ∣ r := by
        have h2r_dvd_aq : 2 ^ r ∣ a * q := dvd_mul_of_dvd_left h2r_dvd_a q
        have h2r_dvd_sum : 2 ^ r ∣ a * q + r := by rwa [hdiv]
        exact (Nat.dvd_add_right h2r_dvd_aq).mp h2r_dvd_sum
      have hle_r := Nat.le_of_dvd hr_pos h2r_dvd_r
      have hlt_r := Nat.lt_two_pow_self (n := r)
      omega

private lemma odd_case_c_ge3 {a q r c : ℕ} (ha : 12 ≤ a) (hc_pos : 0 < c)
    (hdiv : a * q + r = 2 ^ a) (hr_lt : r < a)
    (hqc : (q * 2 ^ r : ℤ) ≡ (c : ℤ) [ZMOD ((2 ^ a + 1 : ℕ) : ℤ)]) :
    3 ≤ c := by
  set M := 2 ^ a + 1
  have hpoly : 4 * a ^ 2 + 2 * a < 2 ^ a := poly_lt_two_pow a ha
  by_contra hlt3
  have hc_le2 : c ≤ 2 := by omega
  have hdvd1 : (M : ℤ) ∣ (q * 2 ^ r : ℤ) - (c : ℤ) :=
    Int.modEq_iff_dvd.mp hqc.symm
  have hdvd2 : (M : ℤ) ∣ (((r + 1) * 2 ^ r + c * a : ℕ) : ℤ) := by
    have hmul : (M : ℤ) ∣ (a : ℤ) * ((q * 2 ^ r : ℤ) - (c : ℤ)) := dvd_mul_of_dvd_right hdvd1 (a : ℤ)
    have hdivZ : (a : ℤ) * q = (M : ℤ) - 1 - r := by
      have h1 : (a : ℤ) * q + r = (2 : ℤ) ^ a := by exact_mod_cast hdiv
      have h2 : (M : ℤ) = (2 : ℤ) ^ a + 1 := by simp [M]
      linarith
    have hid : (a : ℤ) * ((q * 2 ^ r : ℤ) - (c : ℤ)) =
        (M : ℤ) * (2 : ℤ) ^ r - (((r + 1) * 2 ^ r + c * a : ℕ) : ℤ) := by
      push_cast
      calc (a : ℤ) * ((q * 2 ^ r : ℤ) - (c : ℤ))
          = ((a : ℤ) * q) * (2 : ℤ) ^ r - (c : ℤ) * a := by ring
        _ = ((M : ℤ) - 1 - r) * (2 : ℤ) ^ r - (c : ℤ) * a := by rw [hdivZ]
        _ = (M : ℤ) * (2 : ℤ) ^ r - (((r : ℤ) + 1) * (2 : ℤ) ^ r + (c : ℤ) * a) := by ring
    rw [hid] at hmul
    exact (dvd_sub_right (dvd_mul_right (M : ℤ) _)).mp hmul
  by_cases hbig : 4 * a ≤ 2 ^ r
  · have hmul2 : (M : ℤ) ∣ (((r + 1) * 2 ^ r + c * a : ℕ) : ℤ) * (2 : ℤ) ^ (a - r) :=
      dvd_mul_of_dvd_left hdvd2 _
    have hgt : r + 1 < c * a * 2 ^ (a - r) := by
      have h2ar : 2 ≤ 2 ^ (a - r) := by
        have : 1 ≤ a - r := by omega
        exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) this)
      have hca : a ≤ c * a := Nat.le_mul_of_pos_left a hc_pos
      nlinarith
    have hid2 : (((r + 1) * 2 ^ r + c * a : ℕ) : ℤ) * (2 : ℤ) ^ (a - r) =
        ((r : ℤ) + 1) * M + ((c * a * 2 ^ (a - r) - (r + 1) : ℕ) : ℤ) := by
      have hpow_add : (2 : ℤ) ^ r * (2 : ℤ) ^ (a - r) = (2 : ℤ) ^ a := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hr_lt)]
      have hM2 : (2 : ℤ) ^ a = (M : ℤ) - 1 := by simp [M]
      rw [Nat.cast_sub (le_of_lt hgt)]
      push_cast
      calc (((r : ℤ) + 1) * (2 : ℤ) ^ r + (c : ℤ) * a) * (2 : ℤ) ^ (a - r)
          = ((r : ℤ) + 1) * ((2 : ℤ) ^ r * (2 : ℤ) ^ (a - r)) + (c : ℤ) * a * (2 : ℤ) ^ (a - r) := by ring
        _ = ((r : ℤ) + 1) * ((M : ℤ) - 1) + (c : ℤ) * a * (2 : ℤ) ^ (a - r) := by rw [hpow_add, hM2]
        _ = ((r : ℤ) + 1) * M + ((c : ℤ) * a * (2 : ℤ) ^ (a - r) - ((r : ℤ) + 1)) := by ring
    rw [hid2] at hmul2
    have hdvd_natZ : (M : ℤ) ∣ ((c * a * 2 ^ (a - r) - (r + 1) : ℕ) : ℤ) :=
      (dvd_add_right (dvd_mul_left (M : ℤ) _)).mp hmul2
    have hdvd_nat : M ∣ c * a * 2 ^ (a - r) - (r + 1) := Int.ofNat_dvd.mp hdvd_natZ
    have hle1 : 2 * (c * a * 2 ^ (a - r)) ≤ 2 ^ a := by
      have h2c : 2 * (c * a) ≤ 4 * a := by nlinarith
      calc 2 * (c * a * 2 ^ (a - r)) = (2 * (c * a)) * 2 ^ (a - r) := by ring
        _ ≤ (4 * a) * 2 ^ (a - r) := Nat.mul_le_mul_right _ h2c
        _ ≤ 2 ^ r * 2 ^ (a - r) := Nat.mul_le_mul_right _ hbig
        _ = 2 ^ a := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hr_lt)]
    have hlt_M : c * a * 2 ^ (a - r) - (r + 1) < M := by omega
    have hle_M := Nat.le_of_dvd (by omega) hdvd_nat
    omega
  · have hsmall : 2 ^ r < 4 * a := by omega
    have hdvd_nat : M ∣ (r + 1) * 2 ^ r + c * a := Int.ofNat_dvd.mp hdvd2
    have hlt_M : (r + 1) * 2 ^ r + c * a < M := by
      have h1 : (r + 1) * 2 ^ r ≤ a * (4 * a) :=
        Nat.mul_le_mul (by omega) (le_of_lt hsmall)
      have h1' : a * (4 * a) = 4 * a ^ 2 := by ring
      have h2 : c * a ≤ 2 * a := Nat.mul_le_mul_right a hc_le2
      omega
    have hpos : 0 < (r + 1) * 2 ^ r + c * a := by
      have : 0 < c * a := Nat.mul_pos hc_pos (by omega)
      omega
    have hle_M := Nat.le_of_dvd hpos hdvd_nat
    omega

private lemma pow2_h1_large (a : ℕ) (ha : 12 ≤ a) :
    2 * (2 ^ a + 1) ≤ J (2 ^ a + 1) := by
  set M := 2 ^ a + 1
  set q := 2 ^ a / a
  set r := 2 ^ a % a
  have ha_pos : 0 < a := by omega
  have hM_pos : 0 < M := by positivity
  have hdiv : a * q + r = 2 ^ a := Nat.div_add_mod (2 ^ a) a
  have hr_lt : r < a := Nat.mod_lt (2 ^ a) ha_pos
  have h2a_lt : 2 * a < 2 ^ a := two_mul_lt_two_pow a (by omega)
  have hq_pos : 0 < q := Nat.div_pos (by omega) ha_pos
  have hq_lt : q < M := by
    have : q ≤ 2 ^ a := Nat.div_le_self (2 ^ a) a
    omega
  have h2r_lt : 2 ^ r < M := by
    have : 2 ^ r ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (le_of_lt hr_lt)
    omega
  have h2r_pos : 0 < 2 ^ r := by positivity
  have h2r_add_lt : 2 ^ r + 1 < M := by
    have h1 : 2 ^ (r + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hr_lt
    have h2 : 2 * 2 ^ r ≤ 2 ^ a := by simpa [pow_succ, mul_comm] using h1
    omega
  have hcop : Nat.Coprime M (2 ^ r) := by
    have hodd : Nat.Coprime M 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro hdvd
      have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2).mp hdvd
      omega
    exact hodd.pow_right r
  set c := (q * 2 ^ r) % M
  have hc_lt : c < M := Nat.mod_lt _ hM_pos
  have hc_pos : 0 < c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    have hdvd : M ∣ q * 2 ^ r := Nat.dvd_of_mod_eq_zero hc0
    have hMq : M ∣ q := hcop.dvd_of_dvd_mul_right hdvd
    have := Nat.le_of_dvd hq_pos hMq
    omega
  have hqc : (q * 2 ^ r : ℤ) ≡ (c : ℤ) [ZMOD (M : ℤ)] := by
    change ((q * 2 ^ r : ℕ) : ℤ) % (M : ℤ) = (c : ℤ) % (M : ℤ)
    rw [← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_eq_of_lt hc_lt]
  have hqcM : (q * 2 ^ r : ℤ) * M ≡ (c : ℤ) * M [ZMOD (M : ℤ) ^ 2] := modEq_mul_sq hqc
  have h2pow : (2 : ℤ) ^ (2 ^ a) = ((M : ℤ) - 1) ^ q * (2 : ℤ) ^ r := by
    have hM1 : (M : ℤ) - 1 = (2 : ℤ) ^ a := by simp [M]
    rw [hM1, ← pow_mul, ← pow_add, hdiv]
  have hJ_eq : J M = (2 ^ (2 ^ a) - 1) % M ^ 2 := by simp [J, M]
  have h2pow_pos : 1 ≤ 2 ^ (2 ^ a) := Nat.one_le_pow _ _ (by norm_num)
  have hcast_sub : ((2 ^ (2 ^ a) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (2 ^ a) - 1 := by
    rw [Nat.cast_sub h2pow_pos]; push_cast; rfl
  rcases Nat.even_or_odd q with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hq2m : q = 2 * m := by omega
    have hcong : ((2 ^ (2 ^ a) - 1 : ℕ) : ℤ) ≡ ((M - c) * M + (2 ^ r - 1) : ℕ) [ZMOD (M : ℤ) ^ 2] := by
      rw [hcast_sub, h2pow, hq2m]
      have step1 := ((sub_one_pow_modEq_even M m).mul_right ((2 : ℤ) ^ r)).sub_right 1
      refine step1.trans ?_
      have hcast_q : (2 * m : ℤ) = (q : ℤ) := by exact_mod_cast hq2m.symm
      have step2 : (1 - (2 * m : ℤ) * M) * (2 : ℤ) ^ r - 1 =
          ((2 : ℤ) ^ r - 1) - (q * 2 ^ r : ℤ) * M := by
        rw [hcast_q]; ring
      rw [step2]
      refine (Int.ModEq.sub_left _ hqcM).trans ?_
      rw [Int.modEq_iff_dvd]
      refine ⟨1, ?_⟩
      have hsub1 : ((M - c : ℕ) : ℤ) = (M : ℤ) - (c : ℤ) := Nat.cast_sub (le_of_lt hc_lt)
      have hsub2 : ((2 ^ r - 1 : ℕ) : ℤ) = (2 : ℤ) ^ r - 1 := by
        rw [Nat.cast_sub h2r_pos]; push_cast; rfl
      push_cast
      rw [hsub1, hsub2]
      ring
    have hv_lt : (M - c) * M + (2 ^ r - 1) < M ^ 2 := by
      have h1 : M - c ≤ M - 1 := by omega
      have h2 : (M - c) * M ≤ (M - 1) * M := Nat.mul_le_mul_right M h1
      have h3 : (M - 1) * M + M = M ^ 2 := by
        rw [sq, ← Nat.succ_mul]
        congr 1
      omega
    have hJM : J M = (M - c) * M + (2 ^ r - 1) := by
      rw [hJ_eq]
      exact nat_mod_eq_of_int_modEq hv_lt hcong
    rw [hJM]
    have hne : c ≠ 2 ^ a := even_case_c_ne ha hdiv hr_lt hqc
    have h2le : 2 ≤ M - c := by omega
    have hmul : 2 * M ≤ (M - c) * M := Nat.mul_le_mul_right M h2le
    omega
  · have hq2m : q = 2 * m + 1 := hm
    have hsub_pos : 2 ^ r + 1 < c * M := by
      have : M ≤ c * M := Nat.le_mul_of_pos_left M hc_pos
      omega
    have hcong : ((2 ^ (2 ^ a) - 1 : ℕ) : ℤ) ≡ ((c * M - (2 ^ r + 1) : ℕ) : ℤ) [ZMOD (M : ℤ) ^ 2] := by
      rw [hcast_sub, h2pow, hq2m]
      have step1 := ((sub_one_pow_modEq_odd M m).mul_right ((2 : ℤ) ^ r)).sub_right 1
      refine step1.trans ?_
      have hcast_q : (2 * m + 1 : ℤ) = (q : ℤ) := by exact_mod_cast hq2m.symm
      have step2 : ((2 * m + 1 : ℤ) * M - 1) * (2 : ℤ) ^ r - 1 =
          (q * 2 ^ r : ℤ) * M - ((2 : ℤ) ^ r + 1) := by
        rw [hcast_q]; ring
      rw [step2]
      refine (hqcM.sub_right _).trans ?_
      have hcast_v : ((c * M - (2 ^ r + 1) : ℕ) : ℤ) = (c : ℤ) * M - ((2 : ℤ) ^ r + 1) := by
        rw [Nat.cast_sub (le_of_lt hsub_pos)]; push_cast; rfl
      rw [hcast_v]
    have hv_lt : c * M - (2 ^ r + 1) < M ^ 2 := by
      have h1 : c * M < M * M := Nat.mul_lt_mul_of_pos_right hc_lt hM_pos
      rw [sq]; omega
    have hJM : J M = c * M - (2 ^ r + 1) := by
      rw [hJ_eq]
      exact nat_mod_eq_of_int_modEq hv_lt hcong
    rw [hJM]
    have hc3 : 3 ≤ c := odd_case_c_ge3 ha hc_pos hdiv hr_lt hqc
    have h3M : 3 * M ≤ c * M := Nat.mul_le_mul_right M hc3
    omega

private lemma pow2_k1 : 2 * (2 ^ 4 + 1) ≤ J (2 ^ 4 + 1) := by
  unfold J
  decide +kernel

private lemma pow2_k2 : 2 * (2 ^ 8 + 1) ≤ J (2 ^ 8 + 1) := by
  unfold J
  decide +kernel

end OMA.P_mo_470571_R1_H1

theorem OMA.solution : OMA.R_mo_470571_R1.H1 := by
  intro k hk
  have hpow : (2 ^ k) ^ 4 = 2 ^ (4 * k) := by rw [← pow_mul, mul_comm]
  rw [hpow]
  by_cases h3 : 3 ≤ k
  · exact OMA.P_mo_470571_R1_H1.pow2_h1_large (4 * k) (by omega)
  · have h12 : k = 1 ∨ k = 2 := by omega
    rcases h12 with rfl | rfl
    · exact OMA.P_mo_470571_R1_H1.pow2_k1
    · exact OMA.P_mo_470571_R1_H1.pow2_k2
