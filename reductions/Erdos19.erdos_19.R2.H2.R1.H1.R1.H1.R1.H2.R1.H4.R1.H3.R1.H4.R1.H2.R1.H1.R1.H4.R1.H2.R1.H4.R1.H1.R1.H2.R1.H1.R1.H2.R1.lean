import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
/-! Split Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2 (G3 and G4) into 4 balanced quarters. -/
open private G3 G4 triples3 triples4 checkTripleE0 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
private def q1 : List (Nat × Nat × Nat) := [(0,0,3), (0,1,1), (0,1,9), (0,4,3), (0,4,11), (0,5,10), (0,8,10), (0,8,18), (0,9,18), (0,12,18), (2,1,3), (2,4,1), (2,4,10), (2,5,8), (2,8,2), (2,8,10)]
private def q2 : List (Nat × Nat × Nat) := [(2,8,18), (2,9,8), (2,9,18), (2,12,9), (2,12,17), (2,13,3), (2,13,17), (6,5,8), (6,8,9), (6,8,17), (6,9,17), (6,12,11), (8,8,8), (8,8,17), (8,9,17), (8,12,11), (8,12,19), (8,13,19), (10,9,17), (10,12,18), (10,13,19)]
private def q3 : List (Nat × Nat × Nat) := [(0,0,8), (0,1,2), (0,1,10), (0,4,8), (0,5,3), (0,5,11), (0,8,11), (0,8,19), (0,9,19), (0,12,19), (2,1,8), (2,4,3), (2,4,11), (2,5,9), (2,8,3), (2,8,11), (2,8,19), (2,9,10), (2,9,19), (2,12,10)]
private def q4 : List (Nat × Nat × Nat) := [(2,12,18), (2,13,8), (2,13,18), (6,5,9), (6,8,10), (6,8,18), (6,9,18), (6,12,18), (8,8,9), (8,8,19), (8,9,18), (8,12,16), (8,13,16), (8,17,18), (10,9,19), (10,12,19)]

def H1 : Prop := q1.all (fun t => !checkTripleE0 t.1 t.2.1 t.2.2) = true
def H2 : Prop := q2.all (fun t => !checkTripleE0 t.1 t.2.1 t.2.2) = true
def H3 : Prop := q3.all (fun t => !checkTripleE0 t.1 t.2.1 t.2.2) = true
def H4 : Prop := q4.all (fun t => !checkTripleE0 t.1 t.2.1 t.2.2) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_⟩
  · change (q1 ++ q2).all (fun t => !checkTripleE0 t.1 t.2.1 t.2.2) = true
    rw [List.all_append, h1, h2]; rfl
  · change (q3 ++ q4).all (fun t => !checkTripleE0 t.1 t.2.1 t.2.2) = true
    rw [List.all_append, h3, h4]; rfl
end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
