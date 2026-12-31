import OMAReductions.R_oeis_a260406_R1_H2_R1_H1_R1

/-!
Proof of `oeis-a260406.R1.H2.R1.H1.R1.H2`:
for every even `m` with `150 < m ≤ 300` that is not a power of 2,
`m^2 - 1` does not divide `2^m - 1` (verified via structural modular exponentiation).

Agent: Antigravity
Model: Gemini
-/

namespace OMA.P_oeis_a260406_R1_H2_R1_H1_R1_H2

private def powModF : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
      if e = 0 then 1 % m
      else
        let h := powModF fuel b (e / 2) m
        let h2 := (h * h) % m
        if e % 2 = 0 then h2 else (h2 * b) % m

private lemma powModF_eq : ∀ (fuel b e m : ℕ), e < 2 ^ fuel →
    powModF fuel b e m = b ^ e % m
  | 0, b, e, m, he => by
      have : e = 0 := by norm_num at he; omega
      subst this; simp [powModF]
  | fuel + 1, b, e, m, he => by
      unfold powModF
      by_cases h0 : e = 0
      · subst h0; simp
      · simp only [h0, ↓reduceIte]
        have hlt : e / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        rw [powModF_eq fuel b (e / 2) m hlt]
        have hsq : b ^ (e / 2) % m * (b ^ (e / 2) % m) % m = b ^ (2 * (e / 2)) % m := by
          rw [← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = 2 * (e / 2) by omega]
        by_cases hev : e % 2 = 0
        · simp only [hev, ↓reduceIte, hsq]
          congr 1; congr 1; omega
        · simp only [hev, ↓reduceIte, hsq]
          rw [Nat.mod_mul_mod, ← pow_succ]
          congr 1; congr 1; omega

private lemma chk_evens : ∀ k : ℕ, k < 75 →
    let m := 152 + 2 * k
    m = 256 ∨ powModF 9 2 m (m ^ 2 - 1) ≠ 1 := by
  decide

theorem main_proof : OMA.R_oeis_a260406_R1_H2_R1_H1_R1.H2 := by
  intro m hlo hhi hev hnpow ⟨hd1, _⟩
  obtain ⟨t, rfl⟩ := hev
  have hk_lt : t - 76 < 75 := by omega
  have hm_eq : 152 + 2 * (t - 76) = t + t := by omega
  have hc := chk_evens (t - 76) hk_lt
  dsimp only at hc
  rw [hm_eq] at hc
  rcases hc with h256 | hne
  · exact hnpow ⟨8, by omega⟩
  · have hpow_pos : 1 ≤ 2 ^ (t + t) := Nat.one_le_two_pow
    have hgt : 1 < (t + t) ^ 2 - 1 := by
      have : 151 * 151 ≤ (t + t) ^ 2 := by nlinarith
      omega
    have hmod0 : (2 ^ (t + t) - 1) % ((t + t) ^ 2 - 1) = 0 := Nat.mod_eq_zero_of_dvd hd1
    have hmod1 : 2 ^ (t + t) % ((t + t) ^ 2 - 1) = 1 := by
      have h1 : (2 ^ (t + t) - 1 + 1) % ((t + t) ^ 2 - 1) = 1 := by
        rw [Nat.add_mod, hmod0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hgt]
      rwa [Nat.sub_add_cancel hpow_pos] at h1
    rw [powModF_eq 9 2 (t + t) ((t + t) ^ 2 - 1) (by norm_num; omega)] at hne
    exact hne hmod1

end OMA.P_oeis_a260406_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a260406_R1_H2_R1_H1_R1.H2 :=
  OMA.P_oeis_a260406_R1_H2_R1_H1_R1_H2.main_proof
