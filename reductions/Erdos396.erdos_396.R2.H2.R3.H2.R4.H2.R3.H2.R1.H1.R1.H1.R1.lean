import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R3_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R3_H2_R1_H1_R1_H1_R1

open Nat Finset
open scoped Classical BigOperators

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 75 → ∃ d C : ℕ, 0 < C ∧ 32 * C * (k + 1) * 2 ^ d < 3 ^ d ∧ ∀ M : ℕ, k + 1 < M → ∀ A : ℕ,
    ∃ Q T : ℕ, A ≤ Q ∧ Q ^ (d + 1) ≤ T ∧
      ∃ G : Finset ℕ, G ⊆ range T ∧ T ≤ C * G.card ∧
        ∀ t ∈ G, ∀ p : ℕ, p.Prime → Q < p →
          p ∣ (M * (t + 1) - 1).descFactorial (k + 1) → p ∣ (M * (t + 1) - 1).centralBinom

def H2 : Prop :=
  ∀ k : ℕ, 75 < k → k ≤ 150 → ∃ d C : ℕ, 0 < C ∧ 32 * C * (k + 1) * 2 ^ d < 3 ^ d ∧ ∀ M : ℕ, k + 1 < M → ∀ A : ℕ,
    ∃ Q T : ℕ, A ≤ Q ∧ Q ^ (d + 1) ≤ T ∧
      ∃ G : Finset ℕ, G ⊆ range T ∧ T ≤ C * G.card ∧
        ∀ t ∈ G, ∀ p : ℕ, p.Prime → Q < p →
          p ∣ (M * (t + 1) - 1).descFactorial (k + 1) → p ∣ (M * (t + 1) - 1).centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 75
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R3_H2_R1_H1_R1_H1_R1
