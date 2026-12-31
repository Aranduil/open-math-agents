import OMAReductions.R_oeis_a321616_R1_H1_R1_H1_R1

private lemma modEq_14_pow_197 : 14 ^ 197 ≡ 1 [MOD 8669] := by
  have h2 : 14 ^ 2 ≡ 196 [MOD 8669] := by decide
  have h4 : 14 ^ 4 ≡ 3740 [MOD 8669] := by
    calc 14 ^ 4 = (14 ^ 2) ^ 2 := by ring
      _ ≡ 196 ^ 2 [MOD 8669] := h2.pow 2
      _ ≡ 3740 [MOD 8669] := by decide
  have h8 : 14 ^ 8 ≡ 4503 [MOD 8669] := by
    calc 14 ^ 8 = (14 ^ 4) ^ 2 := by ring
      _ ≡ 3740 ^ 2 [MOD 8669] := h4.pow 2
      _ ≡ 4503 [MOD 8669] := by decide
  have h16 : 14 ^ 16 ≡ 218 [MOD 8669] := by
    calc 14 ^ 16 = (14 ^ 8) ^ 2 := by ring
      _ ≡ 4503 ^ 2 [MOD 8669] := h8.pow 2
      _ ≡ 218 [MOD 8669] := by decide
  have h32 : 14 ^ 32 ≡ 4179 [MOD 8669] := by
    calc 14 ^ 32 = (14 ^ 16) ^ 2 := by ring
      _ ≡ 218 ^ 2 [MOD 8669] := h16.pow 2
      _ ≡ 4179 [MOD 8669] := by decide
  have h64 : 14 ^ 64 ≡ 4675 [MOD 8669] := by
    calc 14 ^ 64 = (14 ^ 32) ^ 2 := by ring
      _ ≡ 4179 ^ 2 [MOD 8669] := h32.pow 2
      _ ≡ 4675 [MOD 8669] := by decide
  have h128 : 14 ^ 128 ≡ 1076 [MOD 8669] := by
    calc 14 ^ 128 = (14 ^ 64) ^ 2 := by ring
      _ ≡ 4675 ^ 2 [MOD 8669] := h64.pow 2
      _ ≡ 1076 [MOD 8669] := by decide
  have h5 : 14 ^ 5 ≡ 346 [MOD 8669] := by
    calc 14 ^ 5 = 14 * 14 ^ 4 := by ring
      _ ≡ 14 * 3740 [MOD 8669] := (Nat.ModEq.refl 14).mul h4
      _ ≡ 346 [MOD 8669] := by decide
  have h69 : 14 ^ 69 ≡ 5116 [MOD 8669] := by
    calc 14 ^ 69 = 14 ^ 5 * 14 ^ 64 := by ring
      _ ≡ 346 * 4675 [MOD 8669] := h5.mul h64
      _ ≡ 5116 [MOD 8669] := by decide
  calc 14 ^ 197 = 14 ^ 69 * 14 ^ 128 := by ring
    _ ≡ 5116 * 1076 [MOD 8669] := h69.mul h128
    _ ≡ 1 [MOD 8669] := by decide

theorem OMA.solution : OMA.R_oeis_a321616_R1_H1_R1_H1_R1.H2 := by
  intro p a hlo hhi _ _ heven hnsq hpa
  have ha_lo : 13 ≤ a := by nlinarith
  have ha_hi : a ≤ 17 := by nlinarith
  rcases heven with ⟨k, hk⟩
  have ha_cases : a = 14 ∨ a = 16 := by omega
  rcases ha_cases with rfl | rfl
  · have hp : p = 197 := by omega
    subst hp
    have h13 : 13 ∣ 14 ^ 197 - 1 := by
      simpa using Nat.sub_dvd_pow_sub_pow 14 1 197
    have h8669 : 8669 ∣ 14 ^ 197 - 1 := by
      have hge : 1 ≤ 14 ^ 197 := Nat.one_le_pow 197 14 (by norm_num)
      exact (Nat.modEq_iff_dvd' hge).mp modEq_14_pow_197.symm
    have hdvd : 8669 ∣ (14 ^ 197 - 1) / 13 := by
      have hcop : Nat.Coprime 8669 13 := by decide
      have hmul : 8669 ∣ 13 * ((14 ^ 197 - 1) / 13) := by
        rwa [Nat.mul_div_cancel' h13]
      exact hcop.dvd_of_dvd_mul_left hmul
    have hlt : 8669 < (14 ^ 197 - 1) / 13 := by
      have hpow : 14 ^ 5 ≤ 14 ^ 197 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      have h5 : 13 * 8670 + 1 ≤ 14 ^ 5 := by norm_num
      have hle : 13 * 8670 ≤ 14 ^ 197 - 1 := by omega
      have hdiv : 8670 ≤ (14 ^ 197 - 1) / 13 :=
        (Nat.le_div_iff_mul_le (by norm_num : 0 < 13)).mpr (by linarith)
      omega
    exact Nat.not_prime_of_dvd_of_lt hdvd (by norm_num) hlt
  · exact absurd ⟨4, by norm_num⟩ hnsq
