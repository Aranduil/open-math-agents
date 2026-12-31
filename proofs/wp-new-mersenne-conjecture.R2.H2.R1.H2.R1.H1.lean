import OMAReductions.R_wp_new_mersenne_conjecture_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.P_wp_new_mersenne_conjecture_R2_H2_R1_H2_R1

def modPowAux (b e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
    if e = 0 then 1 % m
    else
      let h := modPowAux b (e / 2) m fuel
      let sq := (h * h) % m
      if e % 2 = 0 then sq else (b * sq) % m

lemma modPowAux_eq (b m : ℕ) : ∀ fuel e, e < 2 ^ fuel → modPowAux b e m fuel = b ^ e % m
  | 0, e, he => by
    have : e = 0 := by omega
    subst this; simp [modPowAux]
  | fuel + 1, e, he => by
    simp only [modPowAux]
    split_ifs with h0 hev
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [modPowAux_eq b m fuel (e / 2) hlt]
      rw [← Nat.mul_mod, ← pow_add]
      have heq : e / 2 + e / 2 = e := by omega
      rw [heq]
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [modPowAux_eq b m fuel (e / 2) hlt]
      have hsq : (b ^ (e / 2) % m * (b ^ (e / 2) % m)) % m = b ^ (e / 2 + e / 2) % m := by
        rw [← Nat.mul_mod, ← pow_add]
      rw [hsq, Nat.mul_mod_mod, ← pow_succ']
      have heq : e / 2 + e / 2 + 1 = e := by omega
      rw [heq]

def step3 (n x : ℕ) : ℕ := (3 * ((x * x) % n)) % n

def iterStepPow2 (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => step3 n x
  | d + 1, x => iterStepPow2 n d (iterStepPow2 n d x)

lemma iterStepPow2_eq (n : ℕ) : ∀ d x, iterStepPow2 n d x = (step3 n)^[2 ^ d] x
  | 0, x => rfl
  | d + 1, x => by
    simp only [iterStepPow2, iterStepPow2_eq n d, ← Function.iterate_add_apply]
    have h : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by ring
    rw [h]

def iterStepAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | fuel + 1, d, k, x =>
    if k = 0 then x
    else
      let x' := if k % 2 = 1 then iterStepPow2 n d x else x
      iterStepAux n fuel (d + 1) (k / 2) x'

lemma iterStepAux_eq (n : ℕ) : ∀ fuel d k x, k < 2 ^ fuel →
    iterStepAux n fuel d k x = (step3 n)^[k * 2 ^ d] x
  | 0, d, k, x, hk => by
    have : k = 0 := by omega
    subst this; simp [iterStepAux]
  | fuel + 1, d, k, x, hk => by
    simp only [iterStepAux]
    split_ifs with h0 hodd
    · subst h0; simp
    · have hlt : k / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [iterStepAux_eq n fuel (d + 1) (k / 2) _ hlt, iterStepPow2_eq, ← Function.iterate_add_apply]
      have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have hk2 : 2 * (k / 2) + 1 = k := by omega
      have heq : k / 2 * 2 ^ (d + 1) + 2 ^ d = k * 2 ^ d := by
        calc k / 2 * 2 ^ (d + 1) + 2 ^ d = (2 * (k / 2) + 1) * 2 ^ d := by rw [h2]; ring
          _ = k * 2 ^ d := by rw [hk2]
      rw [heq]
    · have hlt : k / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [iterStepAux_eq n fuel (d + 1) (k / 2) x hlt]
      have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have hk2 : 2 * (k / 2) = k := by omega
      have heq : k / 2 * 2 ^ (d + 1) = k * 2 ^ d := by
        calc k / 2 * 2 ^ (d + 1) = (2 * (k / 2)) * 2 ^ d := by rw [h2]; ring
          _ = k * 2 ^ d := by rw [hk2]
      rw [heq]

lemma iterate_step3_eq (n : ℕ) : ∀ k, (step3 n)^[k] (1 % n) = 3 ^ (2 ^ k - 1) % n
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_step3_eq n k]
    simp only [step3]
    have hsq : (3 ^ (2 ^ k - 1) % n * (3 ^ (2 ^ k - 1) % n)) % n =
        3 ^ ((2 ^ k - 1) + (2 ^ k - 1)) % n := by
      rw [← Nat.mul_mod, ← pow_add]
    rw [hsq, Nat.mul_mod_mod, ← pow_succ']
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have heq : (2 ^ k - 1) + (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by omega
    rw [heq]

def pow2Aux (e : ℕ) : ℕ → ℕ
  | 0 => 1
  | fuel + 1 =>
    if e = 0 then 1
    else
      let h := pow2Aux (e / 2) fuel
      let sq := h * h
      if e % 2 = 0 then sq else 2 * sq

lemma pow2Aux_eq : ∀ fuel e, e < 2 ^ fuel → pow2Aux e fuel = 2 ^ e
  | 0, e, he => by
    have : e = 0 := by omega
    subst this; simp [pow2Aux]
  | fuel + 1, e, he => by
    simp only [pow2Aux]
    split_ifs with h0 hev
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [pow2Aux_eq fuel (e / 2) hlt, ← pow_add]
      have heq : e / 2 + e / 2 = e := by omega
      rw [heq]
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [pow2Aux_eq fuel (e / 2) hlt, ← pow_add, ← pow_succ']
      have heq : e / 2 + e / 2 + 1 = e := by omega
      rw [heq]

lemma not_prime_of_fermat_mersenne {p : ℕ} (hp5 : 5 ≤ p) (hp10 : p < 2 ^ 10)
    (h : let n := pow2Aux p 10 - 1; let r := iterStepAux n 10 0 (p - 1) (1 % n); (r * r) % n ≠ 1) :
    ¬ (2 ^ p - 1).Prime := by
  intro hp
  set n := 2 ^ p - 1
  have h2p : 32 ≤ 2 ^ p := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp5
  have hn : 3 < n := by omega
  haveI : Fact n.Prime := ⟨hp⟩
  have h30 : (3 : ZMod n) ≠ 0 := by
    intro hz
    have hd : n ∣ 3 := (ZMod.natCast_eq_zero_iff 3 n).mp hz
    have hle : n ≤ 3 := Nat.le_of_dvd (by decide) hd
    omega
  have hflt : (3 : ZMod n) ^ (n - 1) = 1 := ZMod.pow_card_sub_one_eq_one h30
  have hval : ((3 ^ (n - 1) : ℕ) : ZMod n).val = (1 : ZMod n).val := by
    simpa [Nat.cast_pow, Nat.cast_ofNat] using congrArg ZMod.val hflt
  rw [ZMod.val_natCast, ZMod.val_one] at hval
  dsimp only at h
  rw [pow2Aux_eq 10 p hp10] at h
  rw [iterStepAux_eq n 10 0 (p - 1) (1 % n) (by omega)] at h
  simp only [pow_zero, mul_one] at h
  rw [iterate_step3_eq, ← Nat.mul_mod, ← pow_add] at h
  have hexp : (2 ^ (p - 1) - 1) + (2 ^ (p - 1) - 1) = n - 1 := by
    have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow (p - 1) 2 (by decide)
    have h2 : 2 ^ p = 2 ^ (p - 1) + 2 ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
      ring
    omega
  rw [hexp] at h
  exact h hval

lemma not_prime_of_mersenne_div {p q : ℕ} (hlo : 300 < p) (hq1 : 1 < q) (hqlt : q < 2 ^ 30)
    (hpow : 2 ^ p % q = 1) : ¬ (2 ^ p - 1).Prime := by
  have h2p : 2 ^ 31 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
  have h30 : 2 ^ 30 + 1 ≤ 2 ^ 31 := by norm_num
  have hdvd : q ∣ 2 ^ p - 1 := by
    have hmod : (2 ^ p - 1) % q = 0 := by
      have := Nat.div_add_mod (2 ^ p) q
      rw [hpow] at this
      have hsub : 2 ^ p - 1 = q * (2 ^ p / q) := by omega
      rw [hsub, Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero hmod
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd q hdvd with h1 | hself
  · omega
  · omega

lemma exists_witness_of_not_prime_mersenne {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcomp : ¬ (2 ^ p - 1).Prime) :
    ∃ q : ℕ, q.Prime ∧ 2 * p ∣ q - 1 ∧ q % 8 ≠ 5 ∧
      q ^ 2 ≤ 2 ^ p - 1 ∧ orderOf (4 : ZMod q) = p := by
  set N := 2 ^ p - 1
  set q := N.minFac
  have h2p : 32 ≤ 2 ^ p := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp5
  have hN_ge : 31 ≤ N := by omega
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ N := Nat.minFac_dvd N
  have hq_sq : q ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hcomp
  have hq_ne_two : q ≠ 2 := by
    intro hq2
    have hd2 : 2 ∣ N := by rw [← hq2]; exact hq_dvd
    have hev : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := by
      have hsub : 2 ^ p - N = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hev hd2
    omega
  have hq_odd : q % 2 = 1 := by
    rcases hq_prime.eq_two_or_odd with hq2 | hodd
    · exact absurd hq2 hq_ne_two
    · exact hodd
  haveI : Fact q.Prime := ⟨hq_prime⟩
  have h2pow : (2 : ZMod q) ^ p = 1 := by
    have hz : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (2 ^ p - 1) q).mpr hq_dvd
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ p), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
    exact sub_eq_zero.mp hz
  have h2ne1 : (2 : ZMod q) ≠ 1 := by
    intro h1
    have hz : ((1 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination h1
    have hd1 : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp hz
    have := hq_prime.two_le
    have := Nat.le_of_dvd (by decide) hd1
    omega
  have hord2 : orderOf (2 : ZMod q) = p := by
    have hdvd : orderOf (2 : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one h2pow
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1) h2ne1
    · exact hp'
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hord4 : orderOf (4 : ZMod q) = p := by
    have h4pow : (4 : ZMod q) ^ p = 1 := by
      have h4 : (4 : ZMod q) = (2 : ZMod q) ^ 2 := by norm_num
      rw [h4, ← pow_mul, mul_comm, pow_mul, h2pow, one_pow]
    have hdvd : orderOf (4 : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one h4pow
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · have h41 : (4 : ZMod q) = 1 := orderOf_eq_one_iff.mp h1
      have h2sq : (2 : ZMod q) ^ 2 = 1 := by
        have : (4 : ZMod q) = (2 : ZMod q) ^ 2 := by norm_num
        rw [← this, h41]
      have hp2 : p ∣ 2 := hord2 ▸ orderOf_dvd_of_pow_eq_one h2sq
      have := Nat.le_of_dvd (by decide) hp2
      omega
    · exact hp'
  have h2p_dvd : 2 * p ∣ q - 1 := by
    have h2ne0 : (2 : ZMod q) ≠ 0 := by
      intro hz
      have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hz
      have hle := Nat.le_of_dvd (by decide) hd2
      have := hq_prime.two_le
      omega
    have hflt : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
    have hp_dvd : p ∣ q - 1 := hord2 ▸ orderOf_dvd_of_pow_eq_one hflt
    have h2_dvd : 2 ∣ q - 1 := by omega
    have hcop : Nat.Coprime 2 p := by
      rw [Nat.coprime_comm]
      refine hp.coprime_iff_not_dvd.mpr fun h => ?_
      have := Nat.le_of_dvd (by decide) h
      omega
    exact hcop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  have hq_mod8 : q % 8 ≠ 5 := by
    have hsq : IsSquare (2 : ZMod q) := by
      refine ⟨(2 : ZMod q) ^ ((p + 1) / 2), ?_⟩
      rw [← pow_add]
      have he : (p + 1) / 2 + (p + 1) / 2 = p + 1 := by omega
      rw [he, pow_succ, h2pow, one_mul]
    have h8 := (ZMod.exists_sq_eq_two_iff hq_ne_two).mp hsq
    omega
  exact ⟨q, hq_prime, h2p_dvd, hq_mod8, hq_sq, hord4⟩

lemma three_dvd_pow_two_add_one {p : ℕ} (hp_odd : p % 2 = 1) : 3 ∣ 2 ^ p + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2, Odd.neg_one_pow ⟨p / 2, by omega⟩]
  ring

lemma nine_not_dvd_pow_two_add_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : ¬ 9 ∣ 2 ^ p + 1 := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hp_ndvd3 : ¬ 3 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 h with h1 | h3 <;> omega
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  intro h9
  have hz : ((2 ^ p + 1 : ℕ) : ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff _ 9).mpr h9
  push_cast at hz
  have hpow : (2 : ZMod 9) ^ p = (2 : ZMod 9) ^ (p % 6) := by
    conv_lhs => rw [← Nat.div_add_mod p 6, pow_add, pow_mul]
    have h26 : (2 : ZMod 9) ^ 6 = 1 := by decide
    rw [h26, one_pow, one_mul]
  rw [hpow] at hz
  rcases hp6 with h1 | h5
  · rw [h1] at hz; exact absurd hz (by decide)
  · rw [h5] at hz; exact absurd hz (by decide)

lemma not_prime_of_wagstaff_div {p q : ℕ} (hp : p.Prime) (hlo : 300 < p)
    (hq1 : 1 < q) (hqlt : q < 2 ^ 30) (hq3 : q % 3 ≠ 0) (hpow : 2 ^ p % q = q - 1) :
    ¬ ((2 ^ p + 1) / 3).Prime := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have h3dvd : 3 ∣ 2 ^ p + 1 := three_dvd_pow_two_add_one hp_odd
  have h2p : 2 ^ 32 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
  have h32 : 3 * 2 ^ 30 + 1 ≤ 2 ^ 32 := by norm_num
  have hqdvd : q ∣ 2 ^ p + 1 := by
    have hmod : (2 ^ p + 1) % q = 0 := by
      have := Nat.div_add_mod (2 ^ p) q
      rw [hpow] at this
      have hadd : 2 ^ p + 1 = q * (2 ^ p / q + 1) := by
        calc 2 ^ p + 1 = q * (2 ^ p / q) + q := by omega
          _ = q * (2 ^ p / q + 1) := by ring
      rw [hadd, Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero hmod
  have hcop : Nat.Coprime q 3 := by
    rw [Nat.coprime_comm]
    exact (Nat.prime_three.coprime_iff_not_dvd).mpr (by rw [Nat.dvd_iff_mod_eq_zero]; exact hq3)
  have hqdvdM : q ∣ (2 ^ p + 1) / 3 := by
    have hmul : 3 * ((2 ^ p + 1) / 3) = 2 ^ p + 1 := Nat.mul_div_cancel' h3dvd
    rw [← hmul] at hqdvd
    exact hcop.dvd_of_dvd_mul_left hqdvd
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd q hqdvdM with h1 | hself
  · omega
  · omega

lemma exists_witness_of_not_prime_wagstaff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcomp : ¬ ((2 ^ p + 1) / 3).Prime) :
    ∃ q : ℕ, q.Prime ∧ 2 * p ∣ q - 1 ∧ q % 8 ≠ 5 ∧
      q ^ 2 ≤ 2 ^ p - 1 ∧ orderOf (4 : ZMod q) = p := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have h3dvd : 3 ∣ 2 ^ p + 1 := three_dvd_pow_two_add_one hp_odd
  have h9ndvd : ¬ 9 ∣ 2 ^ p + 1 := nine_not_dvd_pow_two_add_one hp hp5
  set M := (2 ^ p + 1) / 3
  have h3M : 3 * M = 2 ^ p + 1 := Nat.mul_div_cancel' h3dvd
  have h2p : 32 ≤ 2 ^ p := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp5
  have hM_ge : 11 ≤ M := by omega
  set q := M.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvdM : q ∣ M := Nat.minFac_dvd M
  have hq_dvd : q ∣ 2 ^ p + 1 := dvd_trans hq_dvdM (by rw [← h3M]; exact dvd_mul_left M 3)
  have hq_sq : q ^ 2 ≤ 2 ^ p - 1 := by
    have hsqM : q ^ 2 ≤ M := Nat.minFac_sq_le_self (by omega) hcomp
    omega
  have hq_ne_two : q ≠ 2 := by
    intro hq2
    have hd2 : 2 ∣ 2 ^ p + 1 := hq2 ▸ hq_dvd
    have hev : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := by
      have hsub : 2 ^ p + 1 - 2 ^ p = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hd2 hev
    omega
  have hq_ne_three : q ≠ 3 := by
    intro hq3
    have hd3 : 3 ∣ M := hq3 ▸ hq_dvdM
    have hd9 : 9 ∣ 2 ^ p + 1 := by
      rcases hd3 with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    exact h9ndvd hd9
  have hq_odd : q % 2 = 1 := by
    rcases hq_prime.eq_two_or_odd with hq2 | hodd
    · exact absurd hq2 hq_ne_two
    · exact hodd
  haveI : Fact q.Prime := ⟨hq_prime⟩
  have h2pow : (2 : ZMod q) ^ p = -1 := by
    have hz : ((2 ^ p + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (2 ^ p + 1) q).mpr hq_dvd
    push_cast at hz
    linear_combination hz
  have h4pow : (4 : ZMod q) ^ p = 1 := by
    have h4 : (4 : ZMod q) = (2 : ZMod q) ^ 2 := by norm_num
    rw [h4, ← pow_mul, mul_comm, pow_mul, h2pow]
    norm_num
  have hord4 : orderOf (4 : ZMod q) = p := by
    have hdvd : orderOf (4 : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one h4pow
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · have h41 : (4 : ZMod q) = 1 := orderOf_eq_one_iff.mp h1
      have h30 : ((3 : ℕ) : ZMod q) = 0 := by
        push_cast
        linear_combination h41
      have hd3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h30
      have := hq_prime.two_le
      have := Nat.le_of_dvd (by decide) hd3
      omega
    · exact hp'
  have h2p_dvd : 2 * p ∣ q - 1 := by
    have h4ne0 : (4 : ZMod q) ≠ 0 := by
      intro hz
      have hd4 : q ∣ 4 := (ZMod.natCast_eq_zero_iff 4 q).mp (by simpa using hz)
      have h2_dvd : q ∣ 2 := hq_prime.dvd_of_dvd_pow (by simpa using hd4 : q ∣ 2 ^ 2)
      have hle := Nat.le_of_dvd (by decide) h2_dvd
      have := hq_prime.two_le
      omega
    have hflt : (4 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h4ne0
    have hp_dvd : p ∣ q - 1 := hord4 ▸ orderOf_dvd_of_pow_eq_one hflt
    have h2_dvd : 2 ∣ q - 1 := by omega
    have hcop : Nat.Coprime 2 p := by
      rw [Nat.coprime_comm]
      refine hp.coprime_iff_not_dvd.mpr fun h => ?_
      have := Nat.le_of_dvd (by decide) h
      omega
    exact hcop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  have hq_mod8 : q % 8 ≠ 5 := by
    intro h5
    have hsq_neg2 : IsSquare (-2 : ZMod q) := by
      refine ⟨(2 : ZMod q) ^ ((p + 1) / 2), ?_⟩
      rw [← pow_add]
      have he : (p + 1) / 2 + (p + 1) / 2 = p + 1 := by omega
      rw [he, pow_succ, h2pow]
      ring
    have hsq_neg1 : IsSquare (-1 : ZMod q) := by
      rw [ZMod.exists_sq_eq_neg_one_iff]
      omega
    rcases hsq_neg2 with ⟨a, ha⟩
    rcases hsq_neg1 with ⟨b, hb⟩
    have hb0 : b ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hb
      have : (1 : ZMod q) = 0 := by linear_combination -hb
      exact one_ne_zero this
    have hsq2 : IsSquare (2 : ZMod q) := by
      refine ⟨a * b⁻¹, ?_⟩
      have h1 : (a * b⁻¹) * (a * b⁻¹) = (a * a) * (b * b)⁻¹ := by ring
      rw [h1, ← ha, ← hb]
      norm_num
    have h8 := (ZMod.exists_sq_eq_two_iff hq_ne_two).mp hsq2
    omega
  exact ⟨q, hq_prime, h2p_dvd, hq_mod8, hq_sq, hord4⟩

def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]
def sgPrimes : List ℕ := [359, 419, 431, 443, 491, 509, 593]
def mersDivs : List (ℕ × ℕ) :=
  [(307, 14608903), (313, 10960009), (317, 9511), (337, 18199), (353, 931921),
   (383, 1440847), (389, 56478911), (397, 2383), (457, 150327409), (461, 2767),
   (463, 11113), (487, 4871), (499, 20959), (547, 5471), (557, 3343),
   (571, 5711), (577, 3463), (587, 554129)]
def wagsDivs : List (ℕ × ℕ) :=
  [(311, 64067), (331, 5297), (349, 131282633), (367, 2203), (373, 60427),
   (421, 4211), (433, 2837017), (439, 3740281), (449, 194867), (467, 33702457),
   (479, 3833), (521, 501203), (523, 36667531), (541, 86561), (569, 10243),
   (599, 366994123)]
def fermatPrimes : List ℕ := [347, 379, 401, 409, 503, 563]

def isCovered (p : ℕ) : Bool :=
  smallPrimes.any (fun d => p % d == 0) ||
  sgPrimes.contains p ||
  mersDivs.any (fun x => x.1 == p) ||
  wagsDivs.any (fun x => x.1 == p) ||
  fermatPrimes.contains p

def checkPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | lo, 0 => f lo
  | lo, d + 1 => checkPow2 f lo d && checkPow2 f (lo + 2 ^ d) d

lemma checkPow2_spec (f : ℕ → Bool) : ∀ d lo p, lo ≤ p → p < lo + 2 ^ d →
    checkPow2 f lo d = true → f p = true
  | 0, lo, p, hlo, hhi, hc => by
    have : p = lo := by omega
    subst this; exact hc
  | d + 1, lo, p, hlo, hhi, hc => by
    simp only [checkPow2, Bool.and_eq_true] at hc
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hlt : p < lo + 2 ^ d
    · exact checkPow2_spec f d lo p hlo hlt hc.1
    · exact checkPow2_spec f d (lo + 2 ^ d) p (by omega) (by omega) hc.2

lemma cover_ok1 : checkPow2 isCovered 301 8 = true := by cbv
lemma cover_ok2 : checkPow2 isCovered 537 6 = true := by cbv

lemma sgPrimes_prime : ∀ p ∈ sgPrimes, (2 * p + 1).Prime := by
  simp only [sgPrimes, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals norm_num

lemma mersDivs_ok :
    mersDivs.all (fun x =>
      decide (1 < x.2) && decide (x.2 < 2 ^ 30) && decide (x.1 < 2 ^ 10) &&
      (modPowAux 2 x.1 x.2 10 == 1)) = true := by
  cbv

lemma wagsDivs_ok :
    wagsDivs.all (fun x =>
      decide (1 < x.2) && decide (x.2 < 2 ^ 30) && decide (x.2 % 3 ≠ 0) &&
      decide (x.1 < 2 ^ 10) && (modPowAux 2 x.1 x.2 10 == x.2 - 1)) = true := by
  cbv

lemma fermatPrimes_ok :
    fermatPrimes.all (fun p =>
      let n := pow2Aux p 10 - 1
      let r := iterStepAux n 10 0 (p - 1) (1 % n)
      (r * r) % n != 1) = true := by
  cbv

end OMA.P_wp_new_mersenne_conjecture_R2_H2_R1_H2_R1

open OMA.P_wp_new_mersenne_conjecture_R2_H2_R1_H2_R1 in
theorem OMA.solution : OMA.R_wp_new_mersenne_conjecture_R2_H2_R1_H2_R1.H1 := by
  unfold OMA.R_wp_new_mersenne_conjecture_R2_H2_R1_H2_R1.H1
  intro p hlo hhi hp hp5 _ hnsg
  have hcov : isCovered p = true := by
    by_cases hlt : p < 557
    · exact checkPow2_spec isCovered 8 301 p (by omega) (by omega) cover_ok1
    · exact checkPow2_spec isCovered 6 537 p (by omega) (by omega) cover_ok2
  unfold isCovered at hcov
  simp only [Bool.or_eq_true, List.any_eq_true, List.contains_eq_mem, beq_iff_eq,
    decide_eq_true_eq] at hcov
  rcases hcov with (((⟨d, hdmem, hdmod⟩ | hsg) | ⟨⟨p', q⟩, hqmem, hp'⟩) |
    ⟨⟨p', q⟩, hqmem, hp'⟩) | hferm
  · have hd_bounds : 1 < d ∧ d ≤ 23 := by
      simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hdmem
      rcases hdmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hdmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
  · exact absurd (sgPrimes_prime p hsg) hnsg
  · dsimp only at hp'
    subst hp'
    have hok := List.all_eq_true.mp mersDivs_ok (p', q) hqmem
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hq1, hqlt⟩, hp10⟩, hpow⟩
    rw [modPowAux_eq 2 q 10 p' hp10] at hpow
    exact exists_witness_of_not_prime_mersenne hp hp5 (not_prime_of_mersenne_div hlo hq1 hqlt hpow)
  · dsimp only at hp'
    subst hp'
    have hok := List.all_eq_true.mp wagsDivs_ok (p', q) hqmem
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨hq1, hqlt⟩, hq3⟩, hp10⟩, hpow⟩
    rw [modPowAux_eq 2 q 10 p' hp10] at hpow
    exact exists_witness_of_not_prime_wagstaff hp hp5
      (not_prime_of_wagstaff_div hp hlo hq1 hqlt hq3 hpow)
  · have hok := List.all_eq_true.mp fermatPrimes_ok p hferm
    simp only [bne_iff_ne, ne_eq] at hok
    exact exists_witness_of_not_prime_mersenne hp hp5
      (not_prime_of_fermat_mersenne hp5 (by omega) hok)
