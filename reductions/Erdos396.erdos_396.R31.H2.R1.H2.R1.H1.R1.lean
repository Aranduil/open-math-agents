import OMAReductions.R_Erdos396_erdos_396_R31_H2_R1_H2_R1

/-!
Bisect H1 band (0, 300] at m = 150.
-/

namespace OMA.R_Erdos396_erdos_396_R31_H2_R1_H2_R1_H1_R1

open Nat Finset

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 150 → ∃ n : ℕ, max m 4 < n ∧ m.factorial ^ (m + 1) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → m < p → p ≤ n →
      #{i ∈ Ico 1 (log p (n + n) + 1) | n % p ^ i < m} ≤
      #{i ∈ Ico 1 (log p (n + n) + 1) | p ^ i ≤ 2 * (n % p ^ i)}

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → ∃ n : ℕ, max m 4 < n ∧ m.factorial ^ (m + 1) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → m < p → p ≤ n →
      #{i ∈ Ico 1 (log p (n + n) + 1) | n % p ^ i < m} ≤
      #{i ∈ Ico 1 (log p (n + n) + 1) | p ^ i ≤ 2 * (n % p ^ i)}

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R31_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 150
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R31_H2_R1_H2_R1_H1_R1
