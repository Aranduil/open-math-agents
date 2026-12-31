import OMAReductions.R_Erdos396_erdos_396_R19_H2_R1_H2_R1

/-!
Bisect H1 band (0, 300] at m = 150.
-/

namespace OMA.R_Erdos396_erdos_396_R19_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 150 → ∃ n : ℕ, m ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ 2 * m → p ^ m ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → 2 * m < p → n % p < m →
      m ≤ n % (p ^ 2) ∧ ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((n - m) % (p ^ j)))

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → ∃ n : ℕ, m ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ 2 * m → p ^ m ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → 2 * m < p → n % p < m →
      m ≤ n % (p ^ 2) ∧ ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((n - m) % (p ^ j)))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R19_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 150
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R19_H2_R1_H2_R1_H1_R1
