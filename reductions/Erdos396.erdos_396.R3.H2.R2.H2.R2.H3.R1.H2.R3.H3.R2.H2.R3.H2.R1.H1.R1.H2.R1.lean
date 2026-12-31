import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R3_H2_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R3_H2_R1_H1_R1_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ k P Q : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → 0 < Q →
    (∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P) →
    ∀ δ : ℚ, 0 < δ → ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
      (((Finset.Ioc k X).filter (fun n =>
        Q ∣ n + 1 ∧
        ∃ p : ℕ, p.Prime ∧ P < p ∧ ∃ i : ℕ, i ≤ k ∧ p ^ 2 ∣ n - i)).card : ℚ) ≤
      (((k : ℚ) + 1) / (P : ℚ) + δ) * ((X : ℚ) / (Q : ℚ))

def H2 : Prop :=
  ∀ k P Q : ℕ, 300 < k → k ≤ 300 → 0 < Q →
    (∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P) →
    ∀ δ : ℚ, 0 < δ → ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
      (((Finset.Ioc k X).filter (fun n =>
        Q ∣ n + 1 ∧
        ∃ p : ℕ, p.Prime ∧ P < p ∧ ∃ i : ℕ, i ≤ k ∧ p ^ 2 ∣ n - i)).card : ℚ) ≤
      (((k : ℚ) + 1) / (P : ℚ) + δ) * ((X : ℚ) / (Q : ℚ))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2 k P Q hlo
  by_cases h : k ≤ 300
  · exact h1 k P Q hlo h
  · exact h2 k P Q (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R3_H2_R1_H1_R1_H2_R1
