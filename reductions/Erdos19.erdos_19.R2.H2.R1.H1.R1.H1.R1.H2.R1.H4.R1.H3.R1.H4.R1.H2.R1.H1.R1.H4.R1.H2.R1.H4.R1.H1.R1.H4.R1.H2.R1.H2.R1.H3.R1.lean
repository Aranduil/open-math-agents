import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
/-! Split Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4.R1.H2.R1.H2.R1.H3 into 4 balanced finite-check leaves. -/
open private cm01 cny2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.qL3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
open B13Decide
private def subL1 : List (Nat × Nat × Nat × Nat) := [(0,1,1,1), (0,5,0,2), (0,5,2,2), (0,20,1,2), (6,5,0,2), (6,5,1,0), (6,9,1,1), (6,20,0,1), (6,20,0,2), (6,20,1,1), (6,21,1,0), (6,25,1,1), (16,16,1,1), (16,21,1,2), (18,20,0,0), (20,25,2,0), (22,25,1,1)]
private def subL2 : List (Nat × Nat × Nat × Nat) := [(0,1,1,2), (0,16,0,1), (0,20,2,1), (6,20,0,0), (6,20,1,2), (6,21,0,1), (6,25,0,2), (6,25,1,2), (16,5,0,1), (16,16,1,2), (16,16,2,0), (16,21,0,2), (16,21,2,1), (18,17,0,2), (20,25,0,0), (22,25,1,2)]
private def subL3 : List (Nat × Nat × Nat × Nat) := [(0,1,2,1), (0,5,1,0), (0,16,1,0), (0,20,2,2), (6,9,1,2), (6,20,2,0), (6,20,2,1), (6,25,2,1), (16,16,2,1), (16,17,0,2), (16,20,0,2), (16,21,2,2), (18,17,2,0), (18,20,1,0), (20,24,0,0), (22,25,0,0), (22,25,2,0)]
private def subL4 : List (Nat × Nat × Nat × Nat) := [(0,1,2,2), (0,16,0,0), (0,16,1,1), (0,17,2,0), (0,21,0,1), (6,20,1,0), (6,21,0,0), (6,24,1,0), (6,25,2,2), (16,5,0,2), (16,16,2,2), (18,17,1,1), (18,21,1,0), (20,24,2,0), (22,25,2,1)]

def H1 : Prop := subL1.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true
def H2 : Prop := subL2.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true
def H3 : Prop := subL3.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true
def H4 : Prop := subL4.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  have hq : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.qL3 = subL1 ++ subL2 ++ subL3 ++ subL4 := rfl
  change OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.qL3.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true
  rw [hq]
  rw [List.all_append, List.all_append, List.all_append, h1, h2, h3, h4]
  rfl
end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
