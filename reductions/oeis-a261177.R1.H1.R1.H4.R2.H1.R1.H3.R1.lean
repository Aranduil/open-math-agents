import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1

/- Adjacent corners of the 9 by 9 Delacorte grid. All bounds below concern the original
   score, with no restriction on the other labels. The perpendicular case is separated
   into a necessary placement of six further tiles and a bound valid on all completions
   of each of those three placements. Credit: @damred with OpenAI. -/
namespace OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1
open Finset
def H1 : Prop :=
  let I := Fin (9*9)
  let S := Fin 9 × Fin 9
  let score (q : I ≃ S) := OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val + 1)
  ∀ q : I ≃ S, q 59 = (0,0) → q 71 = (0,8) → 
    (q 79 = (0,7) → score q ≤ 298845) ∧ (q 79 = (1,8) → score q ≤ 298856)

def H2 : Prop :=
  let I := Fin (9*9)
  let S := Fin 9 × Fin 9
  let score (q : I ≃ S) := OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val + 1)
  let rooms (q : I ≃ S) : Prop :=
    let w := q.trans finProdFinEquiv
    w 35 = 72 ∧ (w 29,w 39,w 47,w 19,w 23) ∈
      ({(71,80,79,62,18),(79,71,80,62,18),(79,71,80,62,54)} :
        Finset (Fin 81 × Fin 81 × Fin 81 × Fin 81 × Fin 81))
  ∀ q : I ≃ S, q 59 = (0,0) → q 71 = (0,8) → q 79 = (1,0) → 298864 ≤ score q → rooms q

def H3 : Prop :=
  let I := Fin (9*9)
  let S := Fin 9 × Fin 9
  let score (q : I ≃ S) := OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val + 1)
  let rooms (q : I ≃ S) : Prop :=
    let w := q.trans finProdFinEquiv
    w 35 = 72 ∧ (w 29,w 39,w 47,w 19,w 23) ∈
      ({(71,80,79,62,18),(79,71,80,62,18),(79,71,80,62,54)} :
        Finset (Fin 81 × Fin 81 × Fin 81 × Fin 81 × Fin 81))
  ∀ q : I ≃ S, q 59 = (0,0) → q 71 = (0,8) → q 79 = (1,0) → rooms q → score q ≤ 298863

def H4 : Prop :=
  let I := Fin (9*9)
  let S := Fin 9 × Fin 9
  let score (q : I ≃ S) := OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val + 1)
  ∀ q : I ≃ S, q 59 = (0,0) → q 71 = (0,8) → 
    q 79 ∈ ({(0,1),(8,0),(8,8)} : Finset S) → score q ≤ 298864

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1.H3 := by
  intro edge location bounded remaining q a b m
  have E := edge q a b
  have R := remaining q a b
  simp only [mem_insert, mem_singleton] at m R
  rcases m with h | h | h | h | h | h
  · exact R (Or.inl h)
  · exact (E.1 h).trans (by decide)
  · by_cases hi : 298864 ≤ OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val + 1)
    · exact (bounded q a b h (location q a b h hi)).trans (by decide)
    · exact (Nat.lt_of_not_ge hi).le
  · exact (E.2 h).trans (by decide)
  · exact R (Or.inr (Or.inl h))
  · exact R (Or.inr (Or.inr h))
end OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1
