import OMAReductions.R_Erdos396_erdos_396_R32_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R32_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → ∃ B n : ℕ, max k 6 < B ∧ 3 * B < n ∧ B.factorial ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → B < p → p ∣ n.descFactorial (k + 1) →
      ¬ p ^ 2 ∣ n.descFactorial (k + 1) ∧
      ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ n % (p ^ j) + n % (p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 300 → ∃ B n : ℕ, max k 6 < B ∧ 3 * B < n ∧ B.factorial ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → B < p → p ∣ n.descFactorial (k + 1) →
      ¬ p ^ 2 ∣ n.descFactorial (k + 1) ∧
      ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ n % (p ^ j) + n % (p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R32_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 300
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R32_H2_R1_H2_R1_H1_R1_H2_R1
