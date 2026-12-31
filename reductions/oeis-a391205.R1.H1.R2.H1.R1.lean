import OMAReductions.R_oeis_a391205_R1_H1_R2

namespace OMA.R_oeis_a391205_R1_H1_R2_H1_R1

/-- Bases ending in five which pass all six-digit tests. -/
def H1 : Prop := ∀ m : ℕ, 3 ≤ m → m % 10 = 5 →
  (∀ k ≤ 14, ∀ i ≤ 5, m ^ k / 10 ^ i % 10 ≠ 7) →
  ∃ k ≤ 14, 7 ∈ Nat.digits 10 (m ^ k)

/-- Bases ending in nine outside the families determined by their trailing nines. -/
def H2 : Prop := ∀ m : ℕ, 3 ≤ m → m % 10 = 9 →
  (∀ k ≤ 14, ∀ i ≤ 5, m ^ k / 10 ^ i % 10 ≠ 7) →
  (¬ ∃ d : ℕ, 0 < d ∧ m = 10 ^ d - 1) →
  (¬ ∃ d u : ℕ, 0 < d ∧ (u % 10 = 2 ∨ u % 10 = 4 ∨ u % 10 = 6 ∨ u % 10 = 8) ∧
    m = 10 ^ d * u - 1) →
  (¬ ∃ d u : ℕ, 3 ≤ d ∧ 79 * u ^ 2 ≤ 10 ^ d ∧ u % 10 ≠ 0 ∧ m = 10 ^ d * u - 1) →
  ∃ k ≤ 14, 7 ∈ Nat.digits 10 (m ^ k)

/-- The unit-digit cases, pure strings of nines, and trailing nines followed by
a quotient whose last digit is even and nonzero. -/
def H3 : Prop :=
  (∀ m : ℕ, m % 10 = 3 ∨ m % 10 = 7 → ∃ k ≤ 14, 7 ∈ Nat.digits 10 (m ^ k)) ∧
  (∀ d : ℕ, 0 < d → ∃ k ≤ 14, 7 ∈ Nat.digits 10 ((10 ^ d - 1) ^ k)) ∧
  (∀ d u : ℕ, 0 < d → (u % 10 = 2 ∨ u % 10 = 4 ∨ u % 10 = 6 ∨ u % 10 = 8) →
    ∃ k ≤ 14, 7 ∈ Nat.digits 10 ((10 ^ d * u - 1) ^ k))

/-- Long strings of trailing nines relative to the remaining quotient. -/
def H4 : Prop := ∀ d u : ℕ, 3 ≤ d → 79 * u ^ 2 ≤ 10 ^ d → u % 10 ≠ 0 →
  ∃ k ≤ 14, 7 ∈ Nat.digits 10 ((10 ^ d * u - 1) ^ k)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a391205_R1_H1_R2.H1 := by
  intro h₁ h₂ ⟨hl,hn,he⟩ h₄ m hm hten hodd htest hone
  have hcase : m % 10 = 3 ∨ m % 10 = 5 ∨ m % 10 = 7 ∨ m % 10 = 9 := by omega
  rcases hcase with h3 | h5 | h7 | h9
  · exact hl m (Or.inl h3)
  · exact h₁ m hm h5 htest
  · exact hl m (Or.inr h7)
  · by_cases hN : ∃ d : ℕ, 0 < d ∧ m = 10 ^ d - 1
    · obtain ⟨d,hd,rfl⟩ := hN
      exact hn d hd
    by_cases hE : ∃ d u : ℕ, 0 < d ∧ (u % 10 = 2 ∨ u % 10 = 4 ∨ u % 10 = 6 ∨ u % 10 = 8) ∧
        m = 10 ^ d * u - 1
    · obtain ⟨d,u,hd,hu,rfl⟩ := hE
      exact he d u hd hu
    by_cases hL : ∃ d u : ℕ, 3 ≤ d ∧ 79 * u ^ 2 ≤ 10 ^ d ∧ u % 10 ≠ 0 ∧ m = 10 ^ d * u - 1
    · obtain ⟨d,u,hd,hsize,hu,rfl⟩ := hL
      exact h₄ d u hd hsize hu
    · exact h₂ m hm h9 htest hN hE hL

end OMA.R_oeis_a391205_R1_H1_R2_H1_R1
