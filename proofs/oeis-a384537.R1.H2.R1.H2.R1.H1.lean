import OMAReductions.R_oeis_a384537_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a384537_R1_H2_R1_H2_R1.H1 := by
  intro q a b c hq300 hqPrime h2q ha2 haq haEven hnot hDb hDc hbc hmaxb hlenB hlenC hcq hEqB hEqC hSize
  have hb3 : 3 ≤ b := by omega
  have hab : a < b := by omega
  have hb2le : b ^ 2 ≤ q := by
    by_contra hlt
    have hqlt : q < b ^ 2 := by omega
    have hle : (Nat.digits b q).length ≤ 2 := (Nat.digits_length_le_iff (by omega) q).mpr hqlt
    omega
  have hb17 : b ≤ 17 := by nlinarith
  have hqOdd : q % 2 = 1 := by
    rcases hqPrime.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have haMod2 : a % 2 = 0 := Nat.even_iff.mp haEven
  have h4lhs : (2 ^ a * q ^ 2) % 4 = 0 := by
    have h2a : 4 ∣ 2 ^ a := by
      have ha_eq : a = (a - 2) + 2 := by omega
      rw [ha_eq, pow_add]
      exact ⟨2 ^ (a - 2), by ring⟩
    obtain ⟨k, hk⟩ := h2a
    rw [hk, mul_assoc]
    omega
  have hbMod4 : b % 4 = 2 := by
    have h4rhs : (2 * b ^ 5 + a * b ^ 4 + q * b + 2) % 4 = 0 := by
      rw [← hEqB]; exact h4lhs
    have hb2mod : b % 2 = 0 := by
      obtain ⟨t, ht⟩ := haEven
      have h1 : (a * b ^ 4) % 2 = 0 := by
        rw [ht]
        have : (t + t) * b ^ 4 = 2 * (t * b ^ 4) := by ring
        rw [this]
        omega
      have h2 : (q * b) % 2 = 0 := by omega
      have h3 : (q * b) % 2 = (q % 2 * (b % 2)) % 2 := Nat.mul_mod q b 2
      rw [hqOdd] at h3
      omega
    obtain ⟨k, hk⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
    rw [hk] at h4rhs
    have hterm : (2 * (2 * k) ^ 5 + a * (2 * k) ^ 4) % 4 = 0 := by
      have : 2 * (2 * k) ^ 5 + a * (2 * k) ^ 4 = 4 * (16 * k ^ 5 + 4 * a * k ^ 4) := by ring
      rw [this]
      omega
    have hqb : (q * (2 * k) + 2) % 4 = 0 := by omega
    have hkodd : k % 2 = 1 := by
      have hq2 : q = 2 * (q / 2) + 1 := by omega
      rw [hq2] at hqb
      have : (2 * (q / 2) + 1) * (2 * k) + 2 = 4 * ((q / 2) * k) + 2 * k + 2 := by ring
      rw [this] at hqb
      omega
    omega
  have hbCases : b = 6 ∨ b = 10 ∨ b = 14 := by omega
  have haLt6 : a < 6 := by
    by_contra ha6
    have h2a64 : 64 ≤ 2 ^ a := by
      calc
        64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
    have hq2 : b ^ 4 ≤ q ^ 2 := by
      have h1 : (b ^ 2) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hb2le 2
      have h2 : b ^ 4 = (b ^ 2) ^ 2 := by ring
      omega
    have h6b : 6 ≤ b := by omega
    have hb14 : b ≤ 14 := by omega
    have hb4ge : 6 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left h6b 4
    have hlhs : 64 * b ^ 4 ≤ 2 ^ a * q ^ 2 := Nat.mul_le_mul h2a64 hq2
    have hterm1 : 2 * b ^ 5 ≤ 28 * b ^ 4 := by
      have : b ^ 5 = b * b ^ 4 := by ring
      rw [this]
      nlinarith
    have hterm2 : a * b ^ 4 ≤ 14 * b ^ 4 := Nat.mul_le_mul_right (b ^ 4) (by omega)
    have hterm3 : q * b ≤ 300 * 14 := Nat.mul_le_mul hq300 hb14
    omega
  have haCases : a = 2 ∨ a = 4 := by omega
  rcases hbCases with rfl | rfl | rfl <;> rcases haCases with rfl | rfl
  · norm_num at hEqB; rcases le_or_gt q 68 with h | h <;> nlinarith
  · norm_num at hEqB; rcases le_or_gt q 36 with h | h <;> nlinarith
  · norm_num at hEqB; rcases le_or_gt q 235 with h | h <;> nlinarith
  · norm_num at hEqB; rcases le_or_gt q 122 with h | h <;> nlinarith
  · norm_num at hEqB; rcases le_or_gt q 538 with h | h <;> nlinarith
  · norm_num at hEqB; rcases le_or_gt q 277 with h | h <;> nlinarith
