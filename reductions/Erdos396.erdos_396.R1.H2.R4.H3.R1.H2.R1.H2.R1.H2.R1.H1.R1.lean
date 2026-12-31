import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at K = 450.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ K : ℕ, 300 < K → K ≤ 450 → ∃ n : ℕ, K ≤ n ∧ (2 * K).factorial ^ 2 ∣ n + 1 ∧
    n.choose K ∣ n.centralBinom

def H2 : Prop :=
  ∀ K : ℕ, 450 < K → K ≤ 600 → ∃ n : ℕ, K ≤ n ∧ (2 * K).factorial ^ 2 ∣ n + 1 ∧
    n.choose K ∣ n.centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 K hlo hhi
  by_cases h : K ≤ 450
  · exact h1 K hlo h
  · exact h2 K (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
