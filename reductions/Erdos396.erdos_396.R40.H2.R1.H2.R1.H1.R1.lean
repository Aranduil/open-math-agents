import OMAReductions.R_Erdos396_erdos_396_R40_H2_R1_H2_R1

/-!
Bisect H1 band (0, 300] at m = 150.
-/

namespace OMA.R_Erdos396_erdos_396_R40_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 150 → ∃ n : ℕ, m ≤ n ∧
    (∀ p : ℕ, p.Prime → p < 2 * m → p ^ (m * m) ∣ n + 1) ∧
    ∀ p i e : ℕ, p.Prime → 2 * m ≤ p → i < m → 0 < e → p ^ e ∣ n - i →
      ∃ s : Finset ℕ, e ≤ s.card ∧
        ∀ j ∈ s, 0 < j ∧ p ≤ 2 * ((n % p ^ j) / p ^ (j - 1))

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → ∃ n : ℕ, m ≤ n ∧
    (∀ p : ℕ, p.Prime → p < 2 * m → p ^ (m * m) ∣ n + 1) ∧
    ∀ p i e : ℕ, p.Prime → 2 * m ≤ p → i < m → 0 < e → p ^ e ∣ n - i →
      ∃ s : Finset ℕ, e ≤ s.card ∧
        ∀ j ∈ s, 0 < j ∧ p ≤ 2 * ((n % p ^ j) / p ^ (j - 1))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R40_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 150
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R40_H2_R1_H2_R1_H1_R1
