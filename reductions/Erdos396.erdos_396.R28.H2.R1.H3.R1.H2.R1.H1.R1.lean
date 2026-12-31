import OMAReductions.R_Erdos396_erdos_396_R28_H2_R1_H3_R1_H2_R1

/-!
Bisect H1 band (300, 600] at m = 450.
-/

namespace OMA.R_Erdos396_erdos_396_R28_H2_R1_H3_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 450 → ∃ n : ℕ, 2 * m ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ m → p ^ m ∣ n + 1) ∧
    ∀ i p : ℕ, i < m → p.Prime → m < p → p ∣ n - i →
      (n - i).factorization p ≤
        #{j ∈ Ico 1 (Nat.log p (n + n) + 1) |
          p ^ j ≤ n % p ^ j + n % p ^ j}

def H2 : Prop :=
  ∀ m : ℕ, 450 < m → m ≤ 600 → ∃ n : ℕ, 2 * m ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ m → p ^ m ∣ n + 1) ∧
    ∀ i p : ℕ, i < m → p.Prime → m < p → p ∣ n - i →
      (n - i).factorization p ≤
        #{j ∈ Ico 1 (Nat.log p (n + n) + 1) |
          p ^ j ≤ n % p ^ j + n % p ^ j}

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R28_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 450
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R28_H2_R1_H3_R1_H2_R1_H1_R1
