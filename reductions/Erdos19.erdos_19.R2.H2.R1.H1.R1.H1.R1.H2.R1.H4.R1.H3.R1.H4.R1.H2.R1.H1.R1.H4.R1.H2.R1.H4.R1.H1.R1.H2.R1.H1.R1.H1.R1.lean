import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
/-! Split Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1 (G1 and G2) into 4 balanced quarters. -/
open private G1 G2 triples1 triples2 checkTripleE0 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
private def q1 : List (Nat × Nat × Nat) := [(0,0,0), (0,0,9), (0,1,3), (0,1,11), (0,4,9), (0,5,8), (0,8,8), (0,8,16), (0,9,10), (0,12,10), (0,13,19), (2,1,9), (2,4,8), (2,5,2), (2,5,10), (2,8,8)]
private def q2 : List (Nat × Nat × Nat) := [(2,8,16), (2,9,2), (2,9,16), (2,12,3), (2,12,11), (2,12,19), (2,13,10), (2,13,19), (6,5,11), (6,8,11), (6,8,19), (6,9,19), (6,12,19), (8,8,11), (8,9,10), (8,9,19), (8,12,17), (8,13,17), (8,20,18), (10,12,9), (10,13,17)]
private def q3 : List (Nat × Nat × Nat) := [(0,0,1), (0,0,11), (0,1,8), (0,4,2), (0,4,10), (0,5,9), (0,8,9), (0,8,17), (0,9,17), (0,12,11), (2,1,1), (2,1,11), (2,4,9), (2,5,3), (2,5,11), (2,8,9), (2,8,17), (2,9,3), (2,9,17), (2,12,8), (2,12,16)]
private def q4 : List (Nat × Nat × Nat) := [(2,13,2), (2,13,16), (6,5,3), (6,8,8), (6,8,16), (6,9,10), (6,12,10), (6,13,19), (8,8,16), (8,9,16), (8,12,10), (8,12,18), (8,13,18), (8,20,19), (10,12,17), (10,13,18)]

def H1 : Prop := q1.all (fun t => !checkTripleE0 t.1 t.2.1 t.2.2) = true
def H2 : Prop := q2.all (fun t => !checkTripleE0 t.1 t.2.1 t.2.2) = true
def H3 : Prop := q3.all (fun t => !checkTripleE0 t.1 t.2.1 t.2.2) = true
def H4 : Prop := q4.all (fun t => !checkTripleE0 t.1 t.2.1 t.2.2) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_⟩
  · change (q1 ++ q2).all (fun t => !checkTripleE0 t.1 t.2.1 t.2.2) = true
    rw [List.all_append, h1, h2]; rfl
  · change (q3 ++ q4).all (fun t => !checkTripleE0 t.1 t.2.1 t.2.2) = true
    rw [List.all_append, h3, h4]; rfl
end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
