import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
open private CertTree checkBucket checkC0Child checkBucket_c0_14 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1

def H1 : Prop :=
  ∃ t : CertTree, checkBucket 1 10 0 2 t = true

def H2 : Prop :=
  ∀ qM Lm ny nhw : Nat, (qM = 1 ∧ Lm = 10 ∧ ny = 4) → (qM ≤ 4 ∧ 8 ≤ Lm ∧ (if qM = 0 then Lm ≤ 12 else 2 * Lm + 3 * qM ≤ 30) ∧ ny ≤ 6 ∧ nhw ≤ 3) → ∃ t : CertTree, checkBucket qM Lm ny nhw t = true

def H3 : Prop :=
  ∀ qM Lm ny nhw : Nat, (qM = 1 ∧ Lm = 10 ∧ ny = 3) → (qM ≤ 4 ∧ 8 ≤ Lm ∧ (if qM = 0 then Lm ≤ 12 else 2 * Lm + 3 * qM ≤ 30) ∧ ny ≤ 6 ∧ nhw ≤ 3) → ∃ t : CertTree, checkBucket qM Lm ny nhw t = true

def H4 : Prop :=
  ∀ qM Lm ny nhw : Nat, (qM = 1 ∧ Lm = 10 ∧ ny ≠ 3 ∧ ny ≠ 4 ∧ ¬(ny = 0 ∧ nhw = 2)) → (qM ≤ 4 ∧ 8 ≤ Lm ∧ (if qM = 0 then Lm ≤ 12 else 2 * Lm + 3 * qM ≤ 30) ∧ ny ≤ 6 ∧ nhw ≤ 3) → ∃ t : CertTree, checkBucket qM Lm ny nhw t = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 qM Lm ny nhw hslice hval
  rcases hslice with ⟨rfl, rfl⟩
  by_cases h02 : ny = 0 ∧ nhw = 2
  · rcases h02 with ⟨rfl, rfl⟩; exact h1
  · by_cases h4y : ny = 4
    · exact h2 1 10 ny nhw ⟨rfl, rfl, h4y⟩ hval
    · by_cases h3y : ny = 3
      · exact h3 1 10 ny nhw ⟨rfl, rfl, h3y⟩ hval
      · exact h4 1 10 ny nhw ⟨rfl, rfl, h3y, h4y, h02⟩ hval

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
