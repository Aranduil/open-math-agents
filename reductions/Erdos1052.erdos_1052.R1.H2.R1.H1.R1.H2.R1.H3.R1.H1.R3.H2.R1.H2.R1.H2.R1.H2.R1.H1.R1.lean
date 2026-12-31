import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at H = 450.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H2_R1

def H1 : Prop :=
  ∀ H : ℕ, 300 < H → H ≤ 450 → ∃ D : ℕ, ∀ a j h : ℕ, ∀ U : Finset ℕ,
    7 ≤ h → h ≤ H → (∀ p ∈ U, p.Prime ∧ p % 3 = 1) → a % 4 = 2 → ¬ 5 ∣ a →
    (2 ^ a + 1) * 2 ^ j * (∏ p ∈ U, (p + 1)) = 2 ^ (a + 1) * 5 ^ h * (∏ p ∈ U, p) →
    4 * 5 ^ h < 3 * 2 ^ j → 2 ^ j < 2 * 5 ^ h →
    1 + (∏ p ∈ U, (p + 1)).factorization 5 = h →
    a % 36 ≠ 18 → a % 348 ≠ 174 → a % 1516 ≠ 758 →
    ∃ depth : ℕ → ℕ, (∀ p ∈ U, depth p < D) ∧
      (∀ p ∈ U, ∀ q ∈ U, q ∣ p + 1 → depth q < depth p)

def H2 : Prop :=
  ∀ H : ℕ, 450 < H → H ≤ 600 → ∃ D : ℕ, ∀ a j h : ℕ, ∀ U : Finset ℕ,
    7 ≤ h → h ≤ H → (∀ p ∈ U, p.Prime ∧ p % 3 = 1) → a % 4 = 2 → ¬ 5 ∣ a →
    (2 ^ a + 1) * 2 ^ j * (∏ p ∈ U, (p + 1)) = 2 ^ (a + 1) * 5 ^ h * (∏ p ∈ U, p) →
    4 * 5 ^ h < 3 * 2 ^ j → 2 ^ j < 2 * 5 ^ h →
    1 + (∏ p ∈ U, (p + 1)).factorization 5 = h →
    a % 36 ≠ 18 → a % 348 ≠ 174 → a % 1516 ≠ 758 →
    ∃ depth : ℕ → ℕ, (∀ p ∈ U, depth p < D) ∧
      (∀ p ∈ U, ∀ q ∈ U, q ∣ p + 1 → depth q < depth p)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 H hlo hhi
  by_cases h : H ≤ 450
  · exact h1 H hlo h
  · exact h2 H (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
