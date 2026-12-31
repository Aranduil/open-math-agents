import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
/-! Split Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2 (G3 and G4) into 4 balanced quarters. -/
open private G3 G4 triples3 triples4 checkTripleNy from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
private def qT1 : List (Nat × Nat × Nat) := [(0,0,8), (0,0,11), (0,1,8), (0,8,10), (0,8,11), (0,12,19), (2,1,8), (2,1,9), (2,1,11), (2,4,8), (2,4,9), (2,5,10), (2,5,11), (2,8,9), (2,9,2)]
private def qT2 : List (Nat × Nat × Nat) := [(2,9,3), (2,9,10), (2,9,17), (2,12,18), (2,13,3), (2,13,8), (2,13,19), (6,5,3), (6,8,11), (6,8,17), (6,9,18), (6,9,19), (6,12,19), (8,8,16), (8,9,16), (8,12,10), (8,12,19), (8,13,18), (8,17,18), (10,9,17), (10,13,17)]
private def qT3 : List (Nat × Nat × Nat) := [(0,0,0), (0,1,1), (0,1,10), (0,4,2), (0,8,16), (0,8,19), (0,9,10), (0,9,19), (0,12,11), (0,13,19), (2,1,1), (2,4,10), (2,5,9), (2,8,10), (2,8,17), (2,8,19), (2,9,19), (2,12,10), (2,12,11), (2,13,2), (2,13,17)]
private def qT4 : List (Nat × Nat × Nat) := [(6,8,8), (6,8,9), (6,8,18), (6,8,19), (6,9,10), (6,12,11), (6,13,19), (8,8,17), (8,8,19), (8,9,17), (8,12,17), (8,13,17), (8,13,19), (8,20,18), (10,12,9), (10,12,18)]

def H1 : Prop := qT1.all (fun t => !checkTripleNy t.1 t.2.1 t.2.2) = true
def H2 : Prop := qT2.all (fun t => !checkTripleNy t.1 t.2.1 t.2.2) = true
def H3 : Prop := qT3.all (fun t => !checkTripleNy t.1 t.2.1 t.2.2) = true
def H4 : Prop := qT4.all (fun t => !checkTripleNy t.1 t.2.1 t.2.2) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_⟩
  · have h : triples3 = qT1 ++ qT2 := rfl
    change triples3.all (fun t => !checkTripleNy t.1 t.2.1 t.2.2) = true
    rw [h, List.all_append, h1, h2]; rfl
  · have h : triples4 = qT3 ++ qT4 := rfl
    change triples4.all (fun t => !checkTripleNy t.1 t.2.1 t.2.2) = true
    rw [h, List.all_append, h3, h4]; rfl
end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
