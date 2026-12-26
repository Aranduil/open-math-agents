import OMAReductions.R_mo_214595_R1_H2_R3

-- Step mo-214595.R1.H2.R3.H1: hypothesis H1 of reduction mo-214595.R1.H2.R3
-- Credit: @benfavre

theorem OMA.solution : OMA.R_mo_214595_R1_H2_R3.H1 := by
  intro t ⟨p, k, a, s, m, e, hp1, _, hp_lt, hk, hat, hs_dvd, _, _, hem, _, h10m, h2a, hes, h10ek⟩
  refine ⟨k, hk, ?_⟩
  rcases hs_dvd with ⟨q, hq⟩
  have ht_eq : t = a + s * q := by omega
  have h2t : 2 ^ (3 + 6 * t) ≡ e [MOD m] := by
    rw [ht_eq]
    clear ht_eq hq hat t
    induction q with
    | zero => simpa using h2a
    | succ q ih =>
      have hpow : 2 ^ (3 + 6 * (a + s * (q + 1))) =
          2 ^ (3 + 6 * (a + s * q)) * 2 ^ (6 * s) := by
        rw [← pow_add]
        congr 1
        ring
      rw [hpow]
      exact (ih.mul_right (2 ^ (6 * s))).trans hes
  have he_mod : 2 ^ (3 + 6 * t) % m = e := by
    change 2 ^ (3 + 6 * t) % m = e % m at h2t
    rwa [Nat.mod_eq_of_lt hem] at h2t
  have hdiv : 2 ^ (3 + 6 * t) = m * (2 ^ (3 + 6 * t) / m) + e := by
    rw [← he_mod, Nat.div_add_mod]
  have h10 : 10 ^ 2 ^ (3 + 6 * t) ≡ 10 ^ e [MOD p] := by
    rw [hdiv, pow_add, pow_mul]
    have h1 : (10 ^ m) ^ (2 ^ (3 + 6 * t) / m) ≡ 1 ^ (2 ^ (3 + 6 * t) / m) [MOD p] :=
      h10m.pow _
    rw [one_pow] at h1
    simpa using h1.mul_right (10 ^ e)
  have hdvd : p ∣ 10 ^ 2 ^ (3 + 6 * t) + k := by
    have hzero : 10 ^ 2 ^ (3 + 6 * t) + k ≡ 0 [MOD p] :=
      (h10.add_right k).trans h10ek
    exact Nat.dvd_of_mod_eq_zero hzero
  have hexp : 3 + min a 1 ≤ 3 + 6 * t := by omega
  have h2le : 2 ^ (3 + min a 1) ≤ 2 ^ (3 + 6 * t) := Nat.pow_le_pow_right (by omega) hexp
  have h10le : 10 ^ 2 ^ (3 + min a 1) ≤ 10 ^ 2 ^ (3 + 6 * t) := Nat.pow_le_pow_right (by omega) h2le
  have hp_lt_N : p < 10 ^ 2 ^ (3 + 6 * t) + k := by omega
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd p hdvd with hp_one | hp_eq
  · omega
  · omega
