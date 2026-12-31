import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
/-! Split Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4 into 4 balanced finite-check leaves. -/
open private checkTripleE0 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.q4 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
private def subT1 : List (Nat × Nat × Nat) := [(2,13,2), (2,13,16), (6,5,3), (6,8,8)]
private def subT2 : List (Nat × Nat × Nat) := [(6,8,16), (6,9,10), (6,12,10), (6,13,19), (8,8,16)]
private def subT3 : List (Nat × Nat × Nat) := [(8,9,16), (8,12,10)]
private def subT4 : List (Nat × Nat × Nat) := [(8,12,18), (8,13,18), (8,20,19), (10,12,17), (10,13,18)]

def H1 : Prop := subT1.all (fun t => !checkTripleE0 t.1 t.2.1 t.2.2) = true
def H2 : Prop := subT2.all (fun t => !checkTripleE0 t.1 t.2.1 t.2.2) = true
def H3 : Prop := subT3.all (fun t => !checkTripleE0 t.1 t.2.1 t.2.2) = true
def H4 : Prop := subT4.all (fun t => !checkTripleE0 t.1 t.2.1 t.2.2) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4
  change (subT1 ++ subT2 ++ subT3 ++ subT4).all (fun t => !checkTripleE0 t.1 t.2.1 t.2.2) = true
  rw [List.all_append, List.all_append, List.all_append, h1, h2, h3, h4]
  rfl
end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
