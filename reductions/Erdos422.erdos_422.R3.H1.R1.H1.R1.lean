import OMAReductions.R_Erdos422_erdos_422_R3_H1_R1

-- Reduction Erdos422.erdos_422.R3.H1.R1.H1.R1 of Erdős Problem 422 (step R3.H1.R1.H1)
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.R3.H1.R1.H1 (within-dyadic-shell anchor oscillation
|f(m)/m - f(2^k)/2^k| <= 1/10) into the eventual 5% half-density corridor [0.45, 0.55].

H1 (Eventual 5% lower half-density floor `9 * n <= 20 * f n`): 10x weaker than the
0.5% corridor; empirically holds on classical Q for all n in [2^22, 2^23) (minimum
0.452981 on [4,194,304, 8,388,608) and rising monotonically across dyadic shells).

H2 (Eventual 5% upper half-density ceiling `20 * f n <= 11 * n`): 10x weaker than
the 0.5% corridor; empirically shrinking monotonically across dyadic shells down to
0.550711 on [2^22, 2^23).

Both hypotheses are independent. Together H1 and H2 imply |f(m)/m - f(2^k)/2^k| <=
11/20 - 9/20 = 1/10 for every m in [2^k, 2^(k+1)) once 2^k >= max(N1, N2),
constructively.
-/

namespace OMA.R_Erdos422_erdos_422_R3_H1_R1_H1_R1

/-- Eventual 5% lower half-density floor: `9 * n <= 20 * f n` for all large `n`. -/
def H1 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ N₁ : ℕ+, ∀ n : ℕ+, N₁ ≤ n → 9 * (n : ℕ) ≤ 20 * (f n : ℕ)

/-- Eventual 5% upper half-density ceiling: `20 * f n <= 11 * n` for all large `n`. -/
def H2 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ N₂ : ℕ+, ∀ n : ℕ+, N₂ ≤ n → 20 * (f n : ℕ) ≤ 11 * (n : ℕ)

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_R3_H1_R1.H1 := by
  intro h1 h2 f hf
  obtain ⟨N₁, hN₁⟩ := h1 f hf
  obtain ⟨N₂, hN₂⟩ := h2 f hf
  refine ⟨max (N₁ : ℕ) (N₂ : ℕ), ?_⟩
  intro k hk m hm_lo _
  have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
  have h2k_N1 : N₁ ≤ (⟨2 ^ k, Nat.two_pow_pos k⟩ : ℕ+) := by
    show (N₁ : ℕ) ≤ 2 ^ k; omega
  have h2k_N2 : N₂ ≤ (⟨2 ^ k, Nat.two_pow_pos k⟩ : ℕ+) := by
    show (N₂ : ℕ) ≤ 2 ^ k; omega
  have hm_N1 : N₁ ≤ m := by
    show (N₁ : ℕ) ≤ (m : ℕ); omega
  have hm_N2 : N₂ ≤ m := by
    show (N₂ : ℕ) ≤ (m : ℕ); omega
  have hm_lo_f : 9 * (m : ℕ) ≤ 20 * (f m : ℕ) := hN₁ m hm_N1
  have hm_hi_f : 20 * (f m : ℕ) ≤ 11 * (m : ℕ) := hN₂ m hm_N2
  have hk_lo_f : 9 * 2 ^ k ≤ 20 * (f ⟨2 ^ k, Nat.two_pow_pos k⟩ : ℕ) :=
    hN₁ ⟨2 ^ k, Nat.two_pow_pos k⟩ h2k_N1
  have hk_hi_f : 20 * (f ⟨2 ^ k, Nat.two_pow_pos k⟩ : ℕ) ≤ 11 * 2 ^ k :=
    hN₂ ⟨2 ^ k, Nat.two_pow_pos k⟩ h2k_N2
  constructor
  · have ha : 20 * (f m : ℕ) * 2 ^ k ≤ 11 * (m : ℕ) * 2 ^ k :=
      Nat.mul_le_mul_right (2 ^ k) hm_hi_f
    have hb : 9 * 2 ^ k * (m : ℕ) ≤ 20 * (f ⟨2 ^ k, Nat.two_pow_pos k⟩ : ℕ) * (m : ℕ) :=
      Nat.mul_le_mul_right (m : ℕ) hk_lo_f
    have hc : 11 * (m : ℕ) * 2 ^ k = 9 * 2 ^ k * (m : ℕ) + 2 * ((m : ℕ) * 2 ^ k) := by ring
    linarith
  · have ha : 20 * (f ⟨2 ^ k, Nat.two_pow_pos k⟩ : ℕ) * (m : ℕ) ≤ 11 * 2 ^ k * (m : ℕ) :=
      Nat.mul_le_mul_right (m : ℕ) hk_hi_f
    have hb : 9 * (m : ℕ) * 2 ^ k ≤ 20 * (f m : ℕ) * 2 ^ k :=
      Nat.mul_le_mul_right (2 ^ k) hm_lo_f
    have hc : 11 * 2 ^ k * (m : ℕ) = 9 * (m : ℕ) * 2 ^ k + 2 * ((m : ℕ) * 2 ^ k) := by ring
    linarith

end OMA.R_Erdos422_erdos_422_R3_H1_R1_H1_R1
