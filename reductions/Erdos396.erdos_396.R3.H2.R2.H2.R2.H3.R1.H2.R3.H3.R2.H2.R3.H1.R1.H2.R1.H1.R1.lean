import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R3_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at k = 450.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R3_H1_R1_H2_R1_H1_R1

open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 450 → ∃ P u Q : ℕ, max 3 (2 * k + 1) < P ∧ 4 ≤ u ∧ 0 < Q ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ Q) ∧
    (∀ p : ℕ, p.Prime → p ≤ P → p ∣ Q) ∧
    (∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P) ∧
    ∃ ε : ℚ, 0 < ε ∧ ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
      (((k : ℚ) + 1) / (P : ℚ) +
        1000 * ((k : ℚ) + 1) * (2 / 3 : ℚ) ^ (u / 2) + ε) *
        ((X : ℚ) / (Q : ℚ)) <
      (((Finset.Ioc k X).filter (fun n =>
        Q ∣ n + 1 ∧
        ∀ p : ℕ, p.Prime → P < p → X < p ^ u → ∀ i ≤ k,
          p ∣ n - i → ¬ (p ^ 2 ∣ n - i) →
          ∃ j : ℕ, 1 ≤ j ∧ j ≤ u ∧ p ^ j ≤ 2 * (n % p ^ j))).card : ℚ)

def H2 : Prop :=
  ∀ k : ℕ, 450 < k → k ≤ 600 → ∃ P u Q : ℕ, max 3 (2 * k + 1) < P ∧ 4 ≤ u ∧ 0 < Q ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ Q) ∧
    (∀ p : ℕ, p.Prime → p ≤ P → p ∣ Q) ∧
    (∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P) ∧
    ∃ ε : ℚ, 0 < ε ∧ ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
      (((k : ℚ) + 1) / (P : ℚ) +
        1000 * ((k : ℚ) + 1) * (2 / 3 : ℚ) ^ (u / 2) + ε) *
        ((X : ℚ) / (Q : ℚ)) <
      (((Finset.Ioc k X).filter (fun n =>
        Q ∣ n + 1 ∧
        ∀ p : ℕ, p.Prime → P < p → X < p ^ u → ∀ i ≤ k,
          p ∣ n - i → ¬ (p ^ 2 ∣ n - i) →
          ∃ j : ℕ, 1 ≤ j ∧ j ≤ u ∧ p ^ j ≤ 2 * (n % p ^ j))).card : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 450
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R3_H1_R1_H2_R1_H1_R1
