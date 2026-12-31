import OMAReductions.R_Erdos11_erdos_11_R1_H1_R1_H2_R2_H3_R1

-- Reduction Erdos11.erdos_11.R1.H1.R1.H2.R2.H3.R1.H2.R1 of step Erdos11.erdos_11.R1.H1.R1.H2.R2.H3.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos11_erdos_11_R1_H1_R1_H2_R2_H3_R1_H2_R1

open OMA.R_Erdos11_erdos_11_R1_H1_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (L : ℕ) (S : Finset ℕ) (a : ℕ → ℕ) (x : ℕ), L % 2 = 0 → L % 2 ≠ 0 → 201 < L →
  let K := 2 * ∏ p ∈ S, p^2
  let b := 2^L+1
  let r := fun p : ℕ => orderOf (2 : ZMod (p^2))
  2^L < K → x < K → Odd x → (x + (K - b%K))%K < 2^L →
  (∀ p ∈ S, p.Prime ∧ 23 < p ∧ a p < r p ∧ a p + r p < L ∧
    x ≡ 2^(a p + 1) [MOD p^2]) →
  10 * (∑ p ∈ S, (L-1-a p) / r p) + 41 ≤ 2*L

/-- Second half. -/
def H2 : Prop :=
  ∀ (L : ℕ) (S : Finset ℕ) (a : ℕ → ℕ) (x : ℕ), L % 2 ≠ 0 → L % 2 ≠ 0 → 201 < L →
  let K := 2 * ∏ p ∈ S, p^2
  let b := 2^L+1
  let r := fun p : ℕ => orderOf (2 : ZMod (p^2))
  2^L < K → x < K → Odd x → (x + (K - b%K))%K < 2^L →
  (∀ p ∈ S, p.Prime ∧ 23 < p ∧ a p < r p ∧ a p + r p < L ∧
    x ≡ 2^(a p + 1) [MOD p^2]) →
  10 * (∑ p ∈ S, (L-1-a p) / r p) + 41 ≤ 2*L

theorem main : H1 → H2 →
    OMA.R_Erdos11_erdos_11_R1_H1_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro L S a x
  by_cases hc : L % 2 = 0
  · exact @h1 L S a x hc
  · exact @h2 L S a x hc

end OMA.R_Erdos11_erdos_11_R1_H1_R1_H2_R2_H3_R1_H2_R1
