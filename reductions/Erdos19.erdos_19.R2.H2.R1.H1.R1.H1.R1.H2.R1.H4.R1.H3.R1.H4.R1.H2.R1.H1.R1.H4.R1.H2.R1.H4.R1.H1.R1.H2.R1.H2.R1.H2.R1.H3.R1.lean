import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
/-! Split Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3 into 4 balanced leaves. -/
open private checkTripleNy from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private qT3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
private def subT1 : List (Nat × Nat × Nat) := [(0,0,0), (0,1,1), (0,1,10), (0,4,2), (0,8,16), (0,8,19), (0,9,10)]
private def subT2 : List (Nat × Nat × Nat) := [(0,9,19), (0,12,11), (0,13,19), (2,1,1), (2,4,10)]
private def subT3 : List (Nat × Nat × Nat) := [(2,5,9), (2,8,10)]
private def subT4 : List (Nat × Nat × Nat) := [(2,8,17), (2,8,19), (2,9,19), (2,12,10), (2,12,11), (2,13,2), (2,13,17)]

def H1 : Prop := subT1.all (fun t => !checkTripleNy t.1 t.2.1 t.2.2) = true
def H2 : Prop := subT2.all (fun t => !checkTripleNy t.1 t.2.1 t.2.2) = true
def H3 : Prop := subT3.all (fun t => !checkTripleNy t.1 t.2.1 t.2.2) = true
def H4 : Prop := subT4.all (fun t => !checkTripleNy t.1 t.2.1 t.2.2) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  have h : qT3 = subT1 ++ subT2 ++ subT3 ++ subT4 := rfl
  change qT3.all (fun t => !checkTripleNy t.1 t.2.1 t.2.2) = true
  rw [h, List.all_append, List.all_append, List.all_append, h1, h2, h3, h4]; rfl
end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
