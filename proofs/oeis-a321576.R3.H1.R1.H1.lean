import OMAReductions.R_oeis_a321576_R3_H1_R1
import Mathlib

namespace OMA.P_oeis_a321576_R3_H1_R1_H1

private def checkAll : ℕ → Bool
  | 0 => true
  | k + 1 => (2 ^ (k + 3) % ((k + 3) * (k + 3)) != 2) && checkAll k

private theorem checkAll_sound : ∀ n k : ℕ, checkAll n = true → k < n →
    2 ^ (k + 3) % ((k + 3) * (k + 3)) ≠ 2
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, h, hk => by
    simp only [checkAll, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · exact checkAll_sound n k h.2 hlt
    · exact h.1

private theorem ok298 : checkAll 298 = true := by decide +kernel

private theorem modEq_one_of_prime_dvd {m M : ℕ} (hm : 0 < m)
    (h : ∀ q : ℕ, q.Prime → q ∣ m → q ≡ 1 [MOD M]) : m ≡ 1 [MOD M] := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hgt
    · rfl
    · let q := m.minFac
      have hqp : q.Prime := Nat.minFac_prime (by omega)
      have hqd : q ∣ m := Nat.minFac_dvd m
      have hq1 : q ≡ 1 [MOD M] := h q hqp hqd
      have hdiv_pos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm hqd) hqp.pos
      have hdiv_lt : m / q < m := Nat.div_lt_self hm hqp.one_lt
      have hdiv1 : m / q ≡ 1 [MOD M] := ih (m / q) hdiv_lt hdiv_pos (fun r hr hrd =>
        h r hr (dvd_trans hrd (Nat.div_dvd_of_dvd hqd)))
      have hmul : q * (m / q) = m := Nat.mul_div_cancel' hqd
      rw [← hmul]
      simpa using hq1.mul hdiv1

private theorem prime_factor_mod_sq {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q.Prime) (hqd : q ∣ 2 ^ p - 1)
    {x : ZMod (2 ^ p - 1)} (hx : x ^ p = 2) : q ≡ 1 [MOD p ^ 2] := by
  have hpow : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
  have hodd : Odd (2 ^ p - 1) := by
    have hev : Even (2 ^ p) := (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))
    obtain ⟨t, ht⟩ := hev
    refine ⟨t - 1, ?_⟩
    omega
  have hq2 : q ≠ 2 := by
    intro heq
    subst heq
    have : ¬ Odd (2 ^ p - 1) := Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hqd)
    exact this hodd
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  let f : ZMod (2 ^ p - 1) →+* ZMod q := ZMod.castHom hqd (ZMod q)
  have hfx : (f x) ^ p = (2 : ZMod q) := by
    have := congrArg f hx
    simpa [map_pow, map_ofNat] using this
  have h2pow : (2 : ZMod q) ^ p = 1 := by
    have h0 : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
    have hadd : ((2 ^ p - 1 + 1 : ℕ) : ZMod q) = ((2 ^ p : ℕ) : ZMod q) := by
      congr 1; omega
    push_cast at hadd
    rw [h0, zero_add] at hadd
    exact hadd.symm
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hcast : ((2 : ℕ) : ZMod q) = 0 := by simpa using h0
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hcast
    have := Nat.le_of_dvd (by decide) hd
    omega
  have h2ne1 : (2 : ZMod q) ≠ 1 := by
    intro h1
    have hsub : (1 : ZMod q) = 0 := by
      have : (2 : ZMod q) - 1 = 0 := sub_eq_zero.mpr h1
      calc (1 : ZMod q) = 2 - 1 := by ring
        _ = 0 := this
    have hcast : ((1 : ℕ) : ZMod q) = 0 := by simpa using hsub
    have hd : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp hcast
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hord : orderOf (2 : ZMod q) = p := orderOf_eq_prime h2pow h2ne1
  have h2flt : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
  have hpdvd : p ∣ q - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one h2flt
  obtain ⟨k, hk⟩ := hpdvd
  have hfxne0 : f x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hfx
    exact h2ne0 hfx.symm
  have hfxflt : (f x) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hfxne0
  have h2k : (2 : ZMod q) ^ k = 1 := by
    rw [← hfx, ← pow_mul, ← hk, hfxflt]
  have hpk : p ∣ k := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one h2k
  have hp2dvd : p ^ 2 ∣ q - 1 := by
    obtain ⟨m, rfl⟩ := hpk
    refine ⟨m, ?_⟩
    rw [hk]
    ring
  obtain ⟨t, ht⟩ := hp2dvd
  change q % p ^ 2 = 1 % p ^ 2
  have hqeq : q = 1 + p ^ 2 * t := by omega
  rw [hqeq, Nat.add_mul_mod_self_left]

private theorem case_two : ∀ x : ZMod 3, x ^ 2 ≠ 2 := by decide

theorem solution : OMA.R_oeis_a321576_R3_H1_R1.H1 := by
  intro p hle hp x hx
  rcases eq_or_lt_of_le hp.two_le with rfl | hp3
  · exact case_two x hx
  · have hmpos : 0 < 2 ^ p - 1 := by
      have : 2 ^ 3 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp3
      omega
    have hMmod : 2 ^ p - 1 ≡ 1 [MOD p ^ 2] :=
      modEq_one_of_prime_dvd hmpos (fun q hq hqd => prime_factor_mod_sq hp hp3 hq hqd hx)
    have h2mod : 2 ^ p ≡ 2 [MOD p ^ 2] := by
      have h1 := hMmod.add_right 1
      have hsub : 2 ^ p - 1 + 1 = 2 ^ p := by omega
      rwa [hsub] at h1
    have hrem : 2 ^ p % (p * p) = 2 := by
      change 2 ^ p % p ^ 2 = 2 % p ^ 2 at h2mod
      have hp2gt : 2 < p ^ 2 := by nlinarith
      rw [sq] at h2mod hp2gt
      rw [h2mod, Nat.mod_eq_of_lt hp2gt]
    have hne : 2 ^ p % (p * p) ≠ 2 := by
      have := checkAll_sound 298 (p - 3) ok298 (by omega)
      have heq : p - 3 + 3 = p := by omega
      rwa [heq] at this
    exact hne hrem

end OMA.P_oeis_a321576_R3_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a321576_R3_H1_R1.H1 :=
  OMA.P_oeis_a321576_R3_H1_R1_H1.solution
