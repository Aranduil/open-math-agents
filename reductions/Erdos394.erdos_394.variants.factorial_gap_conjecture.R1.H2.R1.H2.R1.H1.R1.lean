import OMAReductions.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1_H2_R1_H2_R1

/-!
Bisect H1 at N = 150.
-/

namespace OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1_H2_R1_H2_R1_H1_R1

open scoped Nat

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 150 → ∃ n ≥ N, ∀ j a q : ℕ, 1 ≤ j → j + 2 < n → a + 3 ≤ n ! →
    (j + 1)! * (a + 3 + j).choose (j + 1) = n ! * q →
    ¬ (a + 3 + j ∣ (a + 1) * (a + 2) * q) →
    ∃ b < a, n ! ∣ (j + 2)! * (b + (j + 2)).choose (j + 2)

def H2 : Prop :=
  ∀ N : ℕ, 150 < N → N ≤ 300 → ∃ n ≥ N, ∀ j a q : ℕ, 1 ≤ j → j + 2 < n → a + 3 ≤ n ! →
    (j + 1)! * (a + 3 + j).choose (j + 1) = n ! * q →
    ¬ (a + 3 + j ∣ (a + 1) * (a + 2) * q) →
    ∃ b < a, n ! ∣ (j + 2)! * (b + (j + 2)).choose (j + 2)

theorem main : H1 → H2 → OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 N hhi
  by_cases h : N ≤ 150
  · exact h1 N h
  · exact h2 N (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1_H2_R1_H2_R1_H1_R1
