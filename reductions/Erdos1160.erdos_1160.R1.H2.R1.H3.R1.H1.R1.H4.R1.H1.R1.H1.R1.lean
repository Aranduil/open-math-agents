import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1

open Erdos1160

def H1 : Prop :=
  ∀ a q m : ℕ, a ≤ 75 → 5 ≤ m → 1 ≤ a → a ≤ m - 4 → Odd q → 9 ≤ q →
    ¬ (a = 1 ∧ q.Prime) →
    ¬ (2 ≤ a ∧ q.Prime ∧ 2 ^ a < q) →
    ¬ (a = 1 ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ q = p ^ 2) →
    ¬ (a = 1 ∧ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ Odd p ∧ Odd r ∧ p < r ∧ q = p * r) →
    2 ^ (m - 1) < 2 ^ a * q → 2 ^ a * q < 2 ^ m →
    g (2 ^ a * q) ≤ g (2 ^ (m - 1))

def H2 : Prop :=
  ∀ a q m : ℕ, 75 < a → a ≤ 150 → 5 ≤ m → 1 ≤ a → a ≤ m - 4 → Odd q → 9 ≤ q →
    ¬ (a = 1 ∧ q.Prime) →
    ¬ (2 ≤ a ∧ q.Prime ∧ 2 ^ a < q) →
    ¬ (a = 1 ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ q = p ^ 2) →
    ¬ (a = 1 ∧ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ Odd p ∧ Odd r ∧ p < r ∧ q = p * r) →
    2 ^ (m - 1) < 2 ^ a * q → 2 ^ a * q < 2 ^ m →
    g (2 ^ a * q) ≤ g (2 ^ (m - 1))

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 a q m hhi
  by_cases h : a ≤ 75
  · exact h1 a q m h
  · exact h2 a q m (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
