import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R2_H2_R1_H2_R1

/-!
Bisect H1 band (306, 612] at k = 459.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R2_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 306 < k → k ≤ 459 → ∃ y : ℕ, k + 1 ≤ y ∧ ∀ B : ℕ, ∃ X ≥ B, ∃ s : Finset ℕ,
    s ⊆ range X ∧ 2 * (k + 1) * X < y * s.card ∧
    ∀ t ∈ s, let n := y.factorial ^ 2 * (t + 1) - 1
             ∀ p : ℕ, p.Prime → k < p → ∀ i ≤ k, n % p = i →
               ∃ j ∈ Icc 1 (Nat.log p (2 * n)), 2 * (n / p ^ j) < (2 * n) / p ^ j

def H2 : Prop :=
  ∀ k : ℕ, 459 < k → k ≤ 612 → ∃ y : ℕ, k + 1 ≤ y ∧ ∀ B : ℕ, ∃ X ≥ B, ∃ s : Finset ℕ,
    s ⊆ range X ∧ 2 * (k + 1) * X < y * s.card ∧
    ∀ t ∈ s, let n := y.factorial ^ 2 * (t + 1) - 1
             ∀ p : ℕ, p.Prime → k < p → ∀ i ≤ k, n % p = i →
               ∃ j ∈ Icc 1 (Nat.log p (2 * n)), 2 * (n / p ^ j) < (2 * n) / p ^ j

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 459
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R2_H2_R1_H2_R1_H1_R1
