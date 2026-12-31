import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
/- Credit: @damred with OpenAI. An improving board forces printed 20 to chair 62 or 70. Three original-board bounds discard chair 70 and the two alternative chairs for printed 30. -/
namespace OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
open Finset
def H1 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → 298864<OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) → w 19∈({62,70}:Finset (Fin 81)) ∧ (w 19=62 → w 29∈({71,79,80}:Finset (Fin 81)))
def H2 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=70 → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298864
def H3 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=62 → w 29=71 → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298864
def H4 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=62 → w 29=79 → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298864
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 :=by
 intro loc s70 s71 s79 q a b c flat x y z h
 obtain ⟨hl,hr⟩:=loc q a b c x y z h
 simp only [Finset.mem_insert,Finset.mem_singleton] at hl
 rcases hl with u|u
 · specialize hr u
   simp only [Finset.mem_insert,Finset.mem_singleton] at hr
   rcases hr with v|v|v
   · exact False.elim ((not_le_of_gt h) (s71 q a b c x y z u v))
   · exact False.elim ((not_le_of_gt h) (s79 q a b c x y z u v))
   · exact ⟨u,v⟩
 · exact False.elim ((not_le_of_gt h) (s70 q a b c x y z u))
end OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
