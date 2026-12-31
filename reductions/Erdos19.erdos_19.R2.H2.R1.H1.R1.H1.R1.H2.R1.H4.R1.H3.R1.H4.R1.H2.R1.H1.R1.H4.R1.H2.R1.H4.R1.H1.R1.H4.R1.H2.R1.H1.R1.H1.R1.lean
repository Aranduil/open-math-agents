import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
/-! Split Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4.R1.H2.R1.H1.R1.H1 into 4 balanced finite-check leaves. -/
open private cm01 cny2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.qL1 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
open B13Decide
private def subL1 : List (Nat × Nat × Nat × Nat) := [(2,16,0,0), (2,21,1,0), (2,21,1,1), (4,8,1,1), (4,17,1,2), (4,21,2,0), (4,25,1,2)]
private def subL2 : List (Nat × Nat × Nat × Nat) := [(2,1,0,0), (2,21,0,1), (4,8,1,2), (4,17,1,0), (4,17,2,1), (4,21,0,1), (4,25,2,1)]
private def subL3 : List (Nat × Nat × Nat × Nat) := [(2,17,0,0), (4,8,0,2), (4,8,1,0), (4,17,2,2), (4,21,0,2), (4,25,2,2)]
private def subL4 : List (Nat × Nat × Nat × Nat) := [(2,4,2,2), (2,16,2,1), (2,21,1,2), (4,4,2,0), (4,8,2,1), (4,9,0,0), (4,16,1,0), (4,20,1,1)]

def H1 : Prop := (∀ m0, (m0=0 ∨ m0=2 ∨ m0=4 ∨ m0=6 ∨ m0=16 ∨ m0=18 ∨ m0=20 ∨ m0=22) → cny2 m0 = false) ∧ subL1.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true
def H2 : Prop := subL2.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true
def H3 : Prop := subL3.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true
def H4 : Prop := subL4.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  refine ⟨h1.1, ?_⟩
  have hq : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.qL1 = subL1 ++ subL2 ++ subL3 ++ subL4 := rfl
  change OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.qL1.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true
  rw [hq]
  rw [List.all_append, List.all_append, List.all_append, h1.2, h2, h3, h4]
  rfl
end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
