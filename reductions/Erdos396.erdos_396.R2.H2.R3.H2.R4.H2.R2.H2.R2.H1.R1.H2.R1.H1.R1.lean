import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H2_R2_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at k = 450.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H2_R2_H1_R1_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 450 → ∃ B₁ : ℕ, 2*k+2 ≤ B₁ ∧
    ∀ B : ℕ, B₁ ≤ B → ∀ M : ℕ, k+1 < M →
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ d T₁ : ℕ, 0 < d ∧ ∀ T : ℕ, T₁ ≤ T →
        T ≤ d * ((range T).filter fun t =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M*(t+1)-1-i → p^2 ≤ 2*(M*(t+1)-1)).card

def H2 : Prop :=
  ∀ k : ℕ, 450 < k → k ≤ 600 → ∃ B₁ : ℕ, 2*k+2 ≤ B₁ ∧
    ∀ B : ℕ, B₁ ≤ B → ∀ M : ℕ, k+1 < M →
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ d T₁ : ℕ, 0 < d ∧ ∀ T : ℕ, T₁ ≤ T →
        T ≤ d * ((range T).filter fun t =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M*(t+1)-1-i → p^2 ≤ 2*(M*(t+1)-1)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H2_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 450
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H2_R2_H1_R1_H2_R1_H1_R1
