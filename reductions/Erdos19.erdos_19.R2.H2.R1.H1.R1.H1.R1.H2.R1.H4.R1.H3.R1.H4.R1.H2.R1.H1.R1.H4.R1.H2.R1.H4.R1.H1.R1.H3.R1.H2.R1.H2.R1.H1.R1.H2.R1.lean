import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
/-! Split Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2 (B1_3 ∧ B1_4) into 4 half-block leaves. -/
open private B1_3 B1_4 checkPairs from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
private def subP1 : List (Nat × Nat) := [(0, 8)]
private def subP2 : List (Nat × Nat) := [(1, 17), (5, 10), (9, 19)]
private def subP3 : List (Nat × Nat) := [(0, 16)]
private def subP4 : List (Nat × Nat) := [(4, 2), (5, 19), (12, 11)]

def H1 : Prop := checkPairs subP1 = false
def H2 : Prop := checkPairs subP2 = false
def H3 : Prop := checkPairs subP3 = false
def H4 : Prop := checkPairs subP4 = false

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_⟩
  · change checkPairs (subP1 ++ subP2) = false
    unfold H1 at h1; unfold H2 at h2; unfold checkPairs at h1 h2 ⊢
    rw [List.any_append, h1, h2]; rfl
  · change checkPairs (subP3 ++ subP4) = false
    unfold H3 at h3; unfold H4 at h4; unfold checkPairs at h3 h4 ⊢
    rw [List.any_append, h3, h4]; rfl
end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
