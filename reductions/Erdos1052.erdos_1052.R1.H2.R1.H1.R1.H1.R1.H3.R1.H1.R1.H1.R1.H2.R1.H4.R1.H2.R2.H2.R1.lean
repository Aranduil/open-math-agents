import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R2

/-!
Split tail 96 ≤ s at s = 396.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R2_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ s : ℕ, 96 ≤ s → s ≤ 396 → ∃ A : ℕ, ∀ (a v : ℕ) (P : Finset ℕ), 12 ≤ s → s ∉ ({15, 19, 21} : Finset ℕ) →
    (∀ p ∈ P, p.Prime ∧ 3 < p) →
    (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p → a ≤ A

def H2 : Prop :=
  ∀ s : ℕ, 396 < s → ∃ A : ℕ, ∀ (a v : ℕ) (P : Finset ℕ), 12 ≤ s → s ∉ ({15, 19, 21} : Finset ℕ) →
    (∀ p ∈ P, p.Prime ∧ 3 < p) →
    (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R2.H2 := by
  intro h1 h2 s hlo
  by_cases hle : s ≤ 396
  · exact h1 s hlo hle
  · exact h2 s (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R2_H2_R1
