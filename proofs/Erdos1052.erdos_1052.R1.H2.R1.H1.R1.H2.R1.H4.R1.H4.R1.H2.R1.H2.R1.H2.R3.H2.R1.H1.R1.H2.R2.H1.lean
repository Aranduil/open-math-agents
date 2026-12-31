import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R3.H2.R1.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R3.H2.R1.H1.R1.H2.R2
-- Credit: @huurou (submission wrapper only)
-- Source: reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R3.H2.R1.H1.R1.H2.R2.lean
-- Credit: @kumagi (extract_component, the complete proof of H1)
-- H1 := ∀ (z m e K D : ℕ) (P : Finset ℕ), 0 < D →     D * K * ∏ p ∈ P, (p + 1) = 2 ^ m * z ^ e * ∏ p ∈ P, p →     z.Prime → (∀ p ∈ P, p.Prime) →     ∃ (S T : Finset ℕ) (a b : ℕ), Disjoint S T ∧ S ∪ T = P ∧       D * ∏ p ∈ S, (p + 1) = 2 ^ a * z ^ b * ∏ p ∈ S, p ∧       2 ^ a * z ^ b * K * ∏ p ∈ T, (p + 1) = 2 ^ m * z ^ e * ∏ p ∈ T, p

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R2.H1 := by
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R2.extract_component

