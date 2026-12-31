import OMAReductions.R_Erdos396_erdos_396_R34_H2_R1_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_Erdos396_erdos_396_R34_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → ∃ B n : ℕ, k ≤ B ∧ k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ B → p ^ ((k + 1)^2) ∣ n + 1) ∧
    ∀ p : ℕ, p.Prime → B < p → ∀ i ∈ Finset.range (k + 1), p ∣ n - i →
      (¬ p ^ 2 ∣ n - i) ∧ ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∃ B n : ℕ, k ≤ B ∧ k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ B → p ^ ((k + 1)^2) ∣ n + 1) ∧
    ∀ p : ℕ, p.Prime → B < p → ∀ i ∈ Finset.range (k + 1), p ∣ n - i →
      (¬ p ^ 2 ∣ n - i) ∧ ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R34_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R34_H2_R1_H2_R1_H1_R1
