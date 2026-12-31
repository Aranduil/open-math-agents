import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
open private CertTree checkBucket checkC0Child checkBucket_c0_14 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ qM Lm ny nhw : Nat, (qM = 1 ∧ Lm = 10 ∧ ny = 2) → (qM ≤ 4 ∧ 8 ≤ Lm ∧ (if qM = 0 then Lm ≤ 12 else 2 * Lm + 3 * qM ≤ 30) ∧ ny ≤ 6 ∧ nhw ≤ 3) → ∃ t : CertTree, checkBucket qM Lm ny nhw t = true

def H2 : Prop :=
  ∀ qM Lm ny nhw : Nat, (qM = 1 ∧ Lm = 10 ∧ ny ≠ 2 ∧ ny ≠ 3 ∧ ny ≠ 4 ∧ ¬(ny = 0 ∧ nhw = 2)) → (qM ≤ 4 ∧ 8 ≤ Lm ∧ (if qM = 0 then Lm ≤ 12 else 2 * Lm + 3 * qM ≤ 30) ∧ ny ≤ 6 ∧ nhw ≤ 3) → ∃ t : CertTree, checkBucket qM Lm ny nhw t = true

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 qM Lm ny nhw hslice hval
  rcases hslice with ⟨rfl, rfl, hne3, hne4, hne02⟩
  by_cases h2y : ny = 2
  · exact h1 1 10 ny nhw ⟨rfl, rfl, h2y⟩ hval
  · exact h2 1 10 ny nhw ⟨rfl, rfl, h2y, hne3, hne4, hne02⟩ hval

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
