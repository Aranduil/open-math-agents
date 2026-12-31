import OMAReductions.R_oeis_a281532_R1

/-!
# Sierpiński's 5/p Conjecture for Primes p ≢ 1 (mod 5)

We establish explicit three-term Egyptian fraction representations of `5 / p`
for every prime `p ≥ 5` with `p % 5 ≠ 1` by splitting on `p % 5 ∈ {0, 2, 3, 4}`:
- `p = 5`: `5/5 = 1/2 + 1/3 + 1/6`;
- `p = 10m - 3` (`p % 5 = 2`, odd): `5/p = 1/(2m) + 1/(mp) + 1/(2mp)`;
- `p = 5k - 2` (`p % 5 = 3`): `5/p = 1/k + 1/(kp) + 1/(kp)`;
- `p = 5k - 1` (`p % 5 = 4`): `5/p = 1/k + 1/(2kp) + 1/(2kp)`.
-/

theorem OMA.solution : OMA.R_oeis_a281532_R1.H1 := by
  intro p hp hp5 hmod
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hrem : p % 5 = 0 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
  rcases hrem with h0 | h2 | h3 | h4
  · have h5dvd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 5 h5dvd with h | h
    · omega
    · have hp_eq : p = 5 := h.symm
      subst hp_eq
      exact ⟨2, 3, 6, by omega, by omega, by omega, by norm_num⟩
  · have hodd : p % 2 = 1 := by
      by_contra hne
      have h2dvd : 2 ∣ p := by omega
      rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
    let m : ℕ := (p + 3) / 10
    have hm_pos : 0 < m := by omega
    have hm_eq : p + 3 = 10 * m := by omega
    have hm_q : (p : ℚ) + 3 = 10 * (m : ℚ) := by exact_mod_cast hm_eq
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    refine ⟨2 * m, m * p, 2 * m * p, by positivity, by positivity, by positivity, ?_⟩
    push_cast
    field_simp [hp0, hm0]
    linarith
  · let k : ℕ := (p + 2) / 5
    have hk_pos : 0 < k := by omega
    have hk_eq : p + 2 = 5 * k := by omega
    have hk_q : (p : ℚ) + 2 = 5 * (k : ℚ) := by exact_mod_cast hk_eq
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk_pos.ne'
    refine ⟨k, k * p, k * p, hk_pos, by positivity, by positivity, ?_⟩
    push_cast
    field_simp [hp0, hk0]
    linarith
  · let k : ℕ := (p + 1) / 5
    have hk_pos : 0 < k := by omega
    have hk_eq : p + 1 = 5 * k := by omega
    have hk_q : (p : ℚ) + 1 = 5 * (k : ℚ) := by exact_mod_cast hk_eq
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk_pos.ne'
    refine ⟨k, 2 * k * p, 2 * k * p, hk_pos, by positivity, by positivity, ?_⟩
    push_cast
    field_simp [hp0, hk0]
    linarith
