import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
/-! Split Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1 (G1 and G2) into 4 balanced quarters. -/
open private G1 G2 triples1 triples2 checkTripleNy from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
private def qT1 : List (Nat × Nat × Nat) := [(0,0,1), (0,0,3), (0,1,2), (0,1,3), (0,1,9), (0,1,11), (0,4,3), (0,5,3), (0,5,9), (0,5,10), (0,8,8), (0,8,9), (0,9,17), (0,12,18), (2,4,1), (2,4,3), (2,5,2), (2,8,11), (2,8,16), (2,8,18)]
private def qT2 : List (Nat × Nat × Nat) := [(2,9,8), (2,9,16), (2,9,18), (2,12,8), (2,13,16), (6,5,8), (6,5,9), (6,8,16), (6,9,17), (8,8,8), (8,8,9), (8,8,11), (8,9,10), (8,12,11), (10,12,19), (10,13,18), (10,13,19)]
private def qT3 : List (Nat × Nat × Nat) := [(0,0,9), (0,4,8), (0,4,9), (0,4,10), (0,4,11), (0,5,8), (0,5,11), (0,8,17), (0,8,18), (0,9,18), (0,12,10), (2,1,3), (2,4,11), (2,5,3), (2,5,8), (2,8,2), (2,8,3), (2,8,8), (2,12,3)]
private def qT4 : List (Nat × Nat × Nat) := [(2,12,9), (2,12,16), (2,12,17), (2,12,19), (2,13,10), (2,13,18), (6,5,11), (6,8,10), (6,12,10), (6,12,18), (8,9,18), (8,9,19), (8,12,16), (8,12,18), (8,13,16), (8,20,19), (10,9,19), (10,12,17)]

def H1 : Prop := qT1.all (fun t => !checkTripleNy t.1 t.2.1 t.2.2) = true
def H2 : Prop := qT2.all (fun t => !checkTripleNy t.1 t.2.1 t.2.2) = true
def H3 : Prop := qT3.all (fun t => !checkTripleNy t.1 t.2.1 t.2.2) = true
def H4 : Prop := qT4.all (fun t => !checkTripleNy t.1 t.2.1 t.2.2) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_⟩
  · have h : triples1 = qT1 ++ qT2 := rfl
    change triples1.all (fun t => !checkTripleNy t.1 t.2.1 t.2.2) = true
    rw [h, List.all_append, h1, h2]; rfl
  · have h : triples2 = qT3 ++ qT4 := rfl
    change triples2.all (fun t => !checkTripleNy t.1 t.2.1 t.2.2) = true
    rw [h, List.all_append, h3, h4]; rfl
end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
