import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 band (305, 610] at k = 457.
-/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 305 < k → k ≤ 457 → ∃ C : ℕ, ∀ T : ℕ, ∃ N ≥ T, ∃ S : Finset ℕ,
    N < C * S.card ∧ ∀ n ∈ S, n < N ∧ k < n ∧
      (2 * k).factorial ^ (k + 1) ∣ n + 1 ∧
      ∀ p : ℕ, p.Prime → 2 * k < p → Nat.log 2 N < p →
        ∀ i ≤ k, p ∣ n - i →
        ∃ j ≥ 2, j ≤ Nat.log p (2 * n) ∧ p ^ j ≤ 2 * (n % p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 457 < k → k ≤ 610 → ∃ C : ℕ, ∀ T : ℕ, ∃ N ≥ T, ∃ S : Finset ℕ,
    N < C * S.card ∧ ∀ n ∈ S, n < N ∧ k < n ∧
      (2 * k).factorial ^ (k + 1) ∣ n + 1 ∧
      ∀ p : ℕ, p.Prime → 2 * k < p → Nat.log 2 N < p →
        ∀ i ≤ k, p ∣ n - i →
        ∃ j ≥ 2, j ≤ Nat.log p (2 * n) ∧ p ^ j ≤ 2 * (n % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 457
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R1_H1_R1_H2_R1_H1_R1
