import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R1_H2_R1_H1_R1

/-!
Refine H2 at p = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → p ≤ 300 → p.Prime → ∃ e : ℕ, ∀ n q b k : ℕ, Erdos1052.IsUnitaryPerfect n →
    q.Prime → q ≠ 2 → 0 < k → ¬ q ∣ b → padicValNat 2 n = q ^ k * b →
    q ∣ 2 ^ b + 1 → b.factorization p ≤ e

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 300 → p.Prime → ∃ e : ℕ, ∀ n q b k : ℕ, Erdos1052.IsUnitaryPerfect n →
    q.Prime → q ≠ 2 → 0 < k → ¬ q ∣ b → padicValNat 2 n = q ^ k * b →
    q ∣ 2 ^ b + 1 → b.factorization p ≤ e

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 300
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R1_H2_R1_H1_R1_H2_R1
