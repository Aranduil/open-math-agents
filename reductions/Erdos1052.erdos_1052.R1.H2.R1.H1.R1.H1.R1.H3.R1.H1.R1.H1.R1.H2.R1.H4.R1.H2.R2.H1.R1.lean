import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R2

/-!
Split H1 at s = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R2_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ s : ℕ, s ≤ 300 → s ≤ 95 → s ∉ ({26, 29, 31, 32, 34, 36, 38, 39, 44, 45, 49, 51, 54, 56, 60, 61, 63, 64, 72, 79, 80, 91, 94, 95} : Finset ℕ) →
  ∃ A : ℕ, ∀ (a v : ℕ) (P : Finset ℕ), 12 ≤ s → s ∉ ({15, 19, 21} : Finset ℕ) →
    (∀ p ∈ P, p.Prime ∧ 3 < p) →
    (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p → a ≤ A

def H2 : Prop :=
  ∀ s : ℕ, 300 < s → s ≤ 95 → s ∉ ({26, 29, 31, 32, 34, 36, 38, 39, 44, 45, 49, 51, 54, 56, 60, 61, 63, 64, 72, 79, 80, 91, 94, 95} : Finset ℕ) →
  ∃ A : ℕ, ∀ (a v : ℕ) (P : Finset ℕ), 12 ≤ s → s ∉ ({15, 19, 21} : Finset ℕ) →
    (∀ p ∈ P, p.Prime ∧ 3 < p) →
    (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R2.H1 := by
  intro h1 h2 s
  by_cases h : s ≤ 300
  · exact h1 s h
  · exact h2 s (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R2_H1_R1
