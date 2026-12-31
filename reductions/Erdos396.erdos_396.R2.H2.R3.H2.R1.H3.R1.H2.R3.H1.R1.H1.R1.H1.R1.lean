import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3_H1_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3_H1_R1_H1_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k c : ℕ, k ≤ 75 → 1 ≤ c → ∃ B₁ : ℕ, 2 * k + 2 ≤ B₁ ∧
    ∀ B : ℕ, B₁ ≤ B → ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T →
        c * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) <
          ((range T).filter fun t => ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)).card

def H2 : Prop :=
  ∀ k c : ℕ, 75 < k → k ≤ 150 → 1 ≤ c → ∃ B₁ : ℕ, 2 * k + 2 ≤ B₁ ∧
    ∀ B : ℕ, B₁ ≤ B → ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T →
        c * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) <
          ((range T).filter fun t => ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3_H1_R1_H1_R1.H1 := by
  intro h1 h2 k c hhi
  by_cases h : k ≤ 75
  · exact h1 k c h
  · exact h2 k c (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3_H1_R1_H1_R1_H1_R1
