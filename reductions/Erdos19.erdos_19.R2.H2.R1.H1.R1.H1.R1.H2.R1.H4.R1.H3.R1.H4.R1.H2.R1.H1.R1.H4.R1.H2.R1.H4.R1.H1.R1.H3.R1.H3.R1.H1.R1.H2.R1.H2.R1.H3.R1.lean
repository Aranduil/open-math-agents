import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
open private CertTree checkBucket checkC0Child checkBucket_c0_14 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ qM Lm ny nhw : Nat, (qM = 1 ∧ Lm = 9 ∧ ny ≤ 3) → (qM ≤ 4 ∧ 8 ≤ Lm ∧ (if qM = 0 then Lm ≤ 12 else 2 * Lm + 3 * qM ≤ 30) ∧ ny ≤ 6 ∧ nhw ≤ 3) → ∃ t : CertTree, checkBucket qM Lm ny nhw t = true

def H2 : Prop :=
  ∀ qM Lm ny nhw : Nat, (qM = 1 ∧ Lm = 9 ∧ 4 ≤ ny) → (qM ≤ 4 ∧ 8 ≤ Lm ∧ (if qM = 0 then Lm ≤ 12 else 2 * Lm + 3 * qM ≤ 30) ∧ ny ≤ 6 ∧ nhw ≤ 3) → ∃ t : CertTree, checkBucket qM Lm ny nhw t = true

def H3 : Prop :=
  ∀ qM Lm ny nhw : Nat, (qM = 1 ∧ Lm = 11 ∧ ny = 0) → (qM ≤ 4 ∧ 8 ≤ Lm ∧ (if qM = 0 then Lm ≤ 12 else 2 * Lm + 3 * qM ≤ 30) ∧ ny ≤ 6 ∧ nhw ≤ 3) → ∃ t : CertTree, checkBucket qM Lm ny nhw t = true

def H4 : Prop :=
  ∀ qM Lm ny nhw : Nat, (qM = 1 ∧ ((Lm = 11 ∧ 1 ≤ ny) ∨ 12 ≤ Lm)) → (qM ≤ 4 ∧ 8 ≤ Lm ∧ (if qM = 0 then Lm ≤ 12 else 2 * Lm + 3 * qM ≤ 30) ∧ ny ≤ 6 ∧ nhw ≤ 3) → ∃ t : CertTree, checkBucket qM Lm ny nhw t = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 qM Lm ny nhw hslice hval
  rcases hslice with ⟨hq1, hne8, hne10⟩
  have ⟨hqM, hLm1, hLm2, hny, hnhw⟩ := hval
  by_cases hL9 : Lm = 9
  · by_cases hny3 : ny ≤ 3
    · exact h1 qM Lm ny nhw ⟨hq1, hL9, hny3⟩ hval
    · exact h2 qM Lm ny nhw ⟨hq1, hL9, by omega⟩ hval
  · by_cases hL11 : Lm = 11
    · by_cases hny0 : ny = 0
      · exact h3 qM Lm ny nhw ⟨hq1, hL11, hny0⟩ hval
      · exact h4 qM Lm ny nhw ⟨hq1, Or.inl ⟨hL11, by omega⟩⟩ hval
    · exact h4 qM Lm ny nhw ⟨hq1, Or.inr (by omega)⟩ hval

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
