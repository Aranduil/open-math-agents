import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at K = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ K : ℕ, 150 < K → K ≤ 300 → K ≤ 300 → ∃ n : ℕ, K ≤ n ∧ (2 * K).factorial ^ 2 ∣ n + 1 ∧
    n.choose K ∣ n.centralBinom

def H2 : Prop :=
  ∀ K : ℕ, 300 < K → K ≤ 300 → ∃ n : ℕ, K ≤ n ∧ (2 * K).factorial ^ 2 ∣ n + 1 ∧
    n.choose K ∣ n.centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 K hlo
  by_cases h : K ≤ 300
  · exact h1 K hlo h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
