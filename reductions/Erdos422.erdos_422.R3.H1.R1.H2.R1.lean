import OMAReductions.R_Erdos422_erdos_422_R3_H1_R1

-- Reduction Erdos422.erdos_422.R3.H1.R1.H2.R1 of Erdős Problem 422 (step R3.H1.R1.H2)
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.R3.H1.R1.H2 (cross-scale dyadic-anchor stability
|f(2^j)/2^j - f(2^k)/2^k| <= 1/25) into one-sided 2% dyadic-anchor bounds around 1/2.

H1 (Dyadic-anchor lower bound >= 12/25 = 0.48): eventually `12 * 2^k <= 25 * f(2^k)`.
Empirically verified on classical Q for all k in [9, 23] (up to 2^23 = 8,388,608,
with minimum 0.486755 at k = 16 and >= 0.494175 for all k >= 17).

H2 (Dyadic-anchor upper bound <= 13/25 = 0.52): eventually `25 * f(2^k) <= 13 * 2^k`.
Empirically verified on classical Q for all k in [15, 23] (with maximum 0.509543 at
k = 21).

Both hypotheses constrain only the sparse subsequence `n = 2^k` and are independent.
Together H1 and H2 imply OMA.R_Erdos422_erdos_422_R3_H1_R1.H2 constructively.
-/

namespace OMA.R_Erdos422_erdos_422_R3_H1_R1_H2_R1

/-- Eventual lower 2% dyadic-anchor bound: `12 * 2^k <= 25 * f(2^k)` for all large `k`. -/
def H1 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      12 * 2 ^ k ≤ 25 * (f ⟨2 ^ k, Nat.two_pow_pos k⟩ : ℕ)

/-- Eventual upper 2% dyadic-anchor bound: `25 * f(2^k) <= 13 * 2^k` for all large `k`. -/
def H2 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ K₁ : ℕ, ∀ k : ℕ, K₁ ≤ k →
      25 * (f ⟨2 ^ k, Nat.two_pow_pos k⟩ : ℕ) ≤ 13 * 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_R3_H1_R1.H2 := by
  intro h1 h2 f hf
  obtain ⟨K₀, hK₀⟩ := h1 f hf
  obtain ⟨K₁, hK₁⟩ := h2 f hf
  refine ⟨max K₀ K₁, ?_⟩
  intro j k hj hk
  have hlo : 12 * 2 ^ k ≤ 25 * (f ⟨2 ^ k, Nat.two_pow_pos k⟩ : ℕ) :=
    hK₀ k (le_trans (le_max_left K₀ K₁) hk)
  have hhi : 25 * (f ⟨2 ^ j, Nat.two_pow_pos j⟩ : ℕ) ≤ 13 * 2 ^ j :=
    hK₁ j (le_trans (le_max_right K₀ K₁) hj)
  have ha : 25 * (f ⟨2 ^ j, Nat.two_pow_pos j⟩ : ℕ) * 2 ^ k ≤ 13 * 2 ^ j * 2 ^ k :=
    Nat.mul_le_mul_right (2 ^ k) hhi
  have hb : 12 * 2 ^ k * 2 ^ j ≤ 25 * (f ⟨2 ^ k, Nat.two_pow_pos k⟩ : ℕ) * 2 ^ j :=
    Nat.mul_le_mul_right (2 ^ j) hlo
  have hc : 13 * 2 ^ j * 2 ^ k = 12 * 2 ^ k * 2 ^ j + 2 ^ j * 2 ^ k := by ring
  omega

end OMA.R_Erdos422_erdos_422_R3_H1_R1_H2_R1
