import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
/- Credit: @damred with OpenAI. Four upper bounds on original boards, respectively 298776, 298763, 298856 and 298862, exclude the wrong edge or exceptional pair for any strict improvement. -/
namespace OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
open Finset
def H1 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 39∈({1,9,63,71,73,79,80}:Finset (Fin 81)) → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298776
def H2 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 47∈({63,73}:Finset (Fin 81)) → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298763
def H3 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=63 → w 47=1 → w 39∈({7,17}:Finset (Fin 81)) → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298856
def H4 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=7 → w 47=1 → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298862
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 :=by
 intro forty fortyEight west last q a b c flat x y high
 have u:flat 39∈({7,17}:Finset (Fin 81)):=by
  by_contra ng
  have rest:∀s:Fin 81,s∈({1,7,9,17,63,71,73,79,80}:Finset (Fin 81)) → s∉({7,17}:Finset (Fin 81)) → s∈({1,9,63,71,73,79,80}:Finset (Fin 81)):=by decide +kernel
  have lim:=forty q a b c (rest _ y ng)
  omega
 have v:flat 47∉({63,73}:Finset (Fin 81)):=by
  intro ng
  have lim:=fortyEight q a b c ng
  omega
 refine ⟨u,v,?_⟩
 intro one
 simp only [Finset.mem_insert,Finset.mem_singleton] at x
 rcases x with old|new
 · have lim:=west q a b c old one u
   omega
 · refine ⟨new,?_⟩
   simp only [Finset.mem_insert,Finset.mem_singleton] at u
   rcases u with left|right
   · have lim:=last q a b c new left one
     omega
   · exact right
end OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
