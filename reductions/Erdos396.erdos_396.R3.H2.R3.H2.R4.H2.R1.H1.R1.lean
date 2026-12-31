import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R4_H2_R1

/-!
Bisect H1 band [4, 304] at k = 154.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R4_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 154 → Odd k → ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

def H2 : Prop :=
  ∀ k : ℕ, 154 < k → k ≤ 304 → Odd k → ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R4_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 154
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R4_H2_R1_H1_R1
