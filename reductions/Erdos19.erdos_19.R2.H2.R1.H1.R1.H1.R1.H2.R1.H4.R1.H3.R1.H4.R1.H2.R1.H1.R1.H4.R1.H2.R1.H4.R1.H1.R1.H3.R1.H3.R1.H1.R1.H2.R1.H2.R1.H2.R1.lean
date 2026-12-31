import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
open private CertTree checkBucket checkC0Child checkBucket_c0_14 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ qM Lm ny nhw : Nat, (qM = 2 ∧ Lm = 10 ∧ ny ≤ 1) → (qM ≤ 4 ∧ 8 ≤ Lm ∧ (if qM = 0 then Lm ≤ 12 else 2 * Lm + 3 * qM ≤ 30) ∧ ny ≤ 6 ∧ nhw ≤ 3) → ∃ t : CertTree, checkBucket qM Lm ny nhw t = true

def H2 : Prop :=
  ∀ qM Lm ny nhw : Nat, (qM = 2 ∧ Lm = 10 ∧ 2 ≤ ny) → (qM ≤ 4 ∧ 8 ≤ Lm ∧ (if qM = 0 then Lm ≤ 12 else 2 * Lm + 3 * qM ≤ 30) ∧ ny ≤ 6 ∧ nhw ≤ 3) → ∃ t : CertTree, checkBucket qM Lm ny nhw t = true

def H3 : Prop :=
  ∀ qM Lm ny nhw : Nat, (qM = 2 ∧ Lm ≤ 9) → (qM ≤ 4 ∧ 8 ≤ Lm ∧ (if qM = 0 then Lm ≤ 12 else 2 * Lm + 3 * qM ≤ 30) ∧ ny ≤ 6 ∧ nhw ≤ 3) → ∃ t : CertTree, checkBucket qM Lm ny nhw t = true

def H4 : Prop :=
  ∀ qM Lm ny nhw : Nat, (qM = 2 ∧ 11 ≤ Lm) → (qM ≤ 4 ∧ 8 ≤ Lm ∧ (if qM = 0 then Lm ≤ 12 else 2 * Lm + 3 * qM ≤ 30) ∧ ny ≤ 6 ∧ nhw ≤ 3) → ∃ t : CertTree, checkBucket qM Lm ny nhw t = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 qM Lm ny nhw hslice hval
  by_cases hL10 : Lm = 10
  · by_cases hny1 : ny ≤ 1
    · exact h1 qM Lm ny nhw ⟨hslice, hL10, hny1⟩ hval
    · exact h2 qM Lm ny nhw ⟨hslice, hL10, by omega⟩ hval
  · by_cases hL9 : Lm ≤ 9
    · exact h3 qM Lm ny nhw ⟨hslice, hL9⟩ hval
    · exact h4 qM Lm ny nhw ⟨hslice, by omega⟩ hval

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
