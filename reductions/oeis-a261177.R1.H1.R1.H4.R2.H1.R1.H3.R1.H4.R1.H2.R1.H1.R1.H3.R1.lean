import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
/- Credit: @damred with OpenAI. Original eight physical landmarks bound a 73! board family. The four physical positions of printed tile 12 have strict upper bounds. -/
namespace OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
open Finset
def H1 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=62 → w 29=80 → w 11∉({53,70,77}:Finset (Fin 81)) → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) ≤ 298852
def H2 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=62 → w 29=80 → w 11=70 → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) ≤ 298861
def H3 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=62 → w 29=80 → w 11=77 → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) ≤ 298857
def H4 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=62 → w 29=80 → w 11=53 → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) ≤ 298858
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 :=by
 intro no seventy seventySeven fiftyThree q A B C f a b c e t
 by_cases h53:f 11=53
 · exact (fiftyThree q A B C a b c e t h53).trans (by decide)
 by_cases h70:f 11=70
 · exact (seventy q A B C a b c e t h70).trans (by decide)
 by_cases h77:f 11=77
 · exact (seventySeven q A B C a b c e t h77).trans (by decide)
 have outside:f 11∉({53,70,77}:Finset (Fin 81)):=by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using And.intro h53 (And.intro h70 h77)
 exact (no q A B C a b c e t outside).trans (by decide)
end OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
