import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R2_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at k₀ = 450.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R2_H2_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052

def H1 : Prop :=
  ∀ k₀ j r : ℕ, 300 < k₀ → k₀ ≤ 450 → 2 ≤ k₀ → 2 ≤ j → r < j - 1 → 2 ^ (k₀ - 1) < 3 ^ j →
    (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
      (if (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤ 8 / 7
        then (2097152 : ℚ) / 1934415 else 8388608 / 5803245) *
        min (((3 : ℚ) / 2) ^ (j - 1 - r))
          (∏ t ∈ Finset.Icc 1 (j - 1 - r), ((3 : ℚ) ^ t / ((3 : ℚ) ^ t - 2))) →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S' : Finset ℕ,
      k₀ ≤ a → Odd a → a.factorization 3 = r →
      Squarefree (ordCompl[3] (2 ^ a + 1)) →
      1 ≤ S'.card → S'.card ≤ a + 1 - k₀ →
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧
        1 + 1 / (p : ℚ) < (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1)) →
      ∑ p ∈ S', (1 + p).factorization 3 = j - 1 - r →
      ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p →
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p →
      S'.card ≤ M

def H2 : Prop :=
  ∀ k₀ j r : ℕ, 450 < k₀ → k₀ ≤ 600 → 2 ≤ k₀ → 2 ≤ j → r < j - 1 → 2 ^ (k₀ - 1) < 3 ^ j →
    (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
      (if (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤ 8 / 7
        then (2097152 : ℚ) / 1934415 else 8388608 / 5803245) *
        min (((3 : ℚ) / 2) ^ (j - 1 - r))
          (∏ t ∈ Finset.Icc 1 (j - 1 - r), ((3 : ℚ) ^ t / ((3 : ℚ) ^ t - 2))) →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S' : Finset ℕ,
      k₀ ≤ a → Odd a → a.factorization 3 = r →
      Squarefree (ordCompl[3] (2 ^ a + 1)) →
      1 ≤ S'.card → S'.card ≤ a + 1 - k₀ →
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧
        1 + 1 / (p : ℚ) < (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1)) →
      ∑ p ∈ S', (1 + p).factorization 3 = j - 1 - r →
      ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p →
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p →
      S'.card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 k₀ j r hlo hhi
  by_cases h : k₀ ≤ 450
  · exact h1 k₀ j r hlo h
  · exact h2 k₀ j r (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R2_H2_R1_H2_R1_H1_R1
