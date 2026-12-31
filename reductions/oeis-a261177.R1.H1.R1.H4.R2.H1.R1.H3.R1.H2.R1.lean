import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1
/- Perpendicular placement of tile 80 in the nine-by-nine Delacorte problem. Above 298861 only three placements of 30, 40 and 48 survive, all with 36 in the opposite corner. First geometry misses 298864 outright; the other two have separate sharp localization of 20 and 24 at record level. Credit: @damred with OpenAI. -/
namespace OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H2_R1
def H1 : Prop :=
  let I := Fin (9*9)
  let S := Fin 9 × Fin 9
  let score (q : I ≃ S) := OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val + 1)
  ∀ q : I ≃ S, q 59 = (0,0) → q 71 = (0,8) → q 79 = (1,0) →
    298861 < score q →
    let w := q.trans finProdFinEquiv
    w 35 = 72 ∧
     ((w 29=71 ∧ w 39=79 ∧ w 47=80) ∨ (w 29=71 ∧ w 39=80 ∧ w 47=79) ∨ (w 29=79 ∧ w 39=71 ∧ w 47=80))

def H2 : Prop :=
  let I := Fin (9*9)
  let S := Fin 9 × Fin 9
  let score (q : I ≃ S) := OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val + 1)
  ∀ q : I ≃ S, q 59 = (0,0) → q 71 = (0,8) → q 79 = (1,0) →
    let w := q.trans finProdFinEquiv
    w 35=72 → w 29=71 → w 39=79 → w 47=80 → score q ≤ 298863

def H3 : Prop :=
  let I := Fin (9*9)
  let S := Fin 9 × Fin 9
  let score (q : I ≃ S) := OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val + 1)
  ∀ q : I ≃ S, q 59 = (0,0) → q 71 = (0,8) → q 79 = (1,0) →
    let w := q.trans finProdFinEquiv
    w 35=72 → w 29=71 → w 39=80 → w 47=79 → 298864 ≤ score q →
    w 19=62 ∧ w 23=18

def H4 : Prop :=
  let I := Fin (9*9)
  let S := Fin 9 × Fin 9
  let score (q : I ≃ S) := OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val + 1)
  ∀ q : I ≃ S, q 59 = (0,0) → q 71 = (0,8) → q 79 = (1,0) →
    let w := q.trans finProdFinEquiv
    w 35=72 → w 29=79 → w 39=71 → w 47=80 → 298864 ≤ score q →
    w 19=62 ∧ (w 23=18 ∨ w 23=54)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1.H2 := by
 intro model first second third q a b c high
 let w:=q.trans finProdFinEquiv
 obtain ⟨d,p⟩:=model q a b c (by omega)
 refine ⟨d,?_⟩
 change (w 29,w 39,w 47,w 19,w 23) ∈ ({(71,80,79,62,18),(79,71,80,62,18),(79,71,80,62,54)}:Finset (Fin 81 × Fin 81 × Fin 81 × Fin 81 × Fin 81))
 rcases p with ⟨t,f,v⟩|⟨t,f,v⟩|⟨t,f,v⟩
 · have cap:=first q a b c d t f v
   omega
 · obtain ⟨x,y⟩:=second q a b c d t f v high
   change w 29=71 at t;change w 39=80 at f;change w 47=79 at v
   change w 19=62 at x;change w 23=18 at y
   rw [t,f,v,x,y];decide
 · obtain ⟨x,y⟩:=third q a b c d t f v high
   change w 29=79 at t;change w 39=71 at f;change w 47=80 at v
   change w 19=62 at x;change w 23=18 ∨ w 23=54 at y
   rcases y with y|y <;> rw [t,f,v,x,y] <;> decide
end OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H2_R1
