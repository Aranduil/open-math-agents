import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
/-! Split Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4.R1.H2.R1.H1.R1.H2 into 4 balanced finite-check leaves. -/
open private cm01 cny2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.qL2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
open B13Decide
private def subL1 : List (Nat × Nat × Nat × Nat) := [(2,1,1,2), (2,1,2,2), (2,5,1,1), (2,16,2,2), (2,21,2,1), (4,8,0,0), (4,8,2,2), (4,9,0,2), (4,17,0,1), (4,20,1,2)]
private def subL2 : List (Nat × Nat × Nat × Nat) := [(2,20,0,2), (4,16,0,2), (4,20,2,1), (4,24,0,0), (4,24,1,0), (4,25,0,2)]
private def subL3 : List (Nat × Nat × Nat × Nat) := [(2,5,0,2), (2,21,2,0), (2,21,2,2), (4,8,0,1), (4,9,1,1), (4,16,0,0), (4,20,2,2), (4,24,0,2), (4,24,2,0)]
private def subL4 : List (Nat × Nat × Nat × Nat) := [(2,5,1,2), (2,16,0,1), (2,17,1,1), (4,4,0,2), (4,4,1,1), (4,9,0,1), (4,9,1,2), (4,17,0,0), (4,20,1,0), (4,21,1,1)]

def H1 : Prop := subL1.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true
def H2 : Prop := subL2.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true
def H3 : Prop := subL3.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true
def H4 : Prop := subL4.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  have hq : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.qL2 = subL1 ++ subL2 ++ subL3 ++ subL4 := rfl
  change OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.qL2.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true
  rw [hq]
  rw [List.all_append, List.all_append, List.all_append, h1, h2, h3, h4]
  rfl
end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
