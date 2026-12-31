import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1

/- Credit: @damred with OpenAI. Original 9 × 9 Delacorte far corner.
H1 restricts the 112 six-mark configurations to sixteen. H2 places tile 30
on the opposite rim, confines tile 20, and places all eleven gcd-neutral
labels in the central disk of squared radius five. H3 bounds occupied outer spokes and puts at least eight neutral owners on the central nine seats. H4 asks for the original
score bound on this remaining geometry, with every other tile unrestricted. -/
namespace OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1
open Finset
def H1 : Prop :=
 ∀ q:Fin 81 ≃ Fin 9 × Fin 9, q 59=(0,0) → q 71=(0,8) → q 79=(8,0) →
   q 35∈({(7,0),(8,1)}:Finset (Fin 9 × Fin 9)) →
   q 39∈({(0,1),(0,7),(1,0),(1,8),(7,0),(7,8),(8,1),(8,7),(8,8)} : Finset (Fin 9 × Fin 9)) → q 47∈({(0,1),(0,7),(1,0),(1,8),(7,0),(7,8),(8,1),(8,7),(8,8)} : Finset (Fin 9 × Fin 9)) →
   298864 < OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) → let w:=q.trans finProdFinEquiv
   w 39∈({7,17}:Finset (Fin 81)) ∧ w 47∈({9,71,79,80}:Finset (Fin 81))
def H2 : Prop :=
 ∀ q:Fin 81 ≃ Fin 9 × Fin 9, q 59=(0,0) → q 71=(0,8) → q 79=(8,0) →
   q 35∈({(7,0),(8,1)}:Finset (Fin 9 × Fin 9)) →
   let w:=q.trans finProdFinEquiv
   (w 39∈({7,17}:Finset (Fin 81)) ∧ w 47∈({9,71,79,80}:Finset (Fin 81))) →
   298864 < OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) →
   w 19∈({10,16,17,26,35,44,53,62,64,70,71,73,74,75,76,77,78,79}:Finset (Fin 81)) ∧
   w 29∈({17,26,35,44,53,62,71,73,74,75,76,77,78,79,80}:Finset (Fin 81)) ∧
   ∀i∈({0,40,42,46,52,58,60,66,70,72,78}:Finset (Fin 81)), w i∈({21,22,23,29,30,31,32,33,38,39,40,41,42,47,48,49,50,51,57,58,59}:Finset (Fin 81))
def H3 : Prop :=
 ∀ q:Fin 81 ≃ Fin 9 × Fin 9, q 59=(0,0) → q 71=(0,8) → q 79=(8,0) →
   q 35∈({(7,0),(8,1)}:Finset (Fin 9 × Fin 9)) →
   let w:=q.trans finProdFinEquiv
   (w 39∈({7,17}:Finset (Fin 81)) ∧ w 47∈({9,71,79,80}:Finset (Fin 81))) →
   (w 19∈({10,16,17,26,35,44,53,62,64,70,71,73,74,75,76,77,78,79}:Finset (Fin 81)) ∧
   w 29∈({17,26,35,44,53,62,71,73,74,75,76,77,78,79,80}:Finset (Fin 81)) ∧
   ∀i∈({0,40,42,46,52,58,60,66,70,72,78}:Finset (Fin 81)), w i∈({21,22,23,29,30,31,32,33,38,39,40,41,42,47,48,49,50,51,57,58,59}:Finset (Fin 81))) →
   298864 < OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) →
   (({0,40,42,46,52,58,60,66,70,72,78}:Finset (Fin 81)).filter (fun i=>w i∉({22,30,31,32,38,39,40,41,42,48,49,50,58}:Finset (Fin 81)))).card≤2 ∧
   8≤(({0,40,42,46,52,58,60,66,70,72,78}:Finset (Fin 81)).filter (fun i=>w i∈({30,31,32,39,40,41,48,49,50}:Finset (Fin 81)))).card
def H4 : Prop :=
 ∀ q:Fin 81 ≃ Fin 9 × Fin 9, q 59=(0,0) → q 71=(0,8) → q 79=(8,0) →
   q 35∈({(7,0),(8,1)}:Finset (Fin 9 × Fin 9)) →
   let w:=q.trans finProdFinEquiv
   (w 39∈({7,17}:Finset (Fin 81)) ∧ w 47∈({9,71,79,80}:Finset (Fin 81))) →
   (w 19∈({10,16,17,26,35,44,53,62,64,70,71,73,74,75,76,77,78,79}:Finset (Fin 81)) ∧
   w 29∈({17,26,35,44,53,62,71,73,74,75,76,77,78,79,80}:Finset (Fin 81)) ∧
   ∀i∈({0,40,42,46,52,58,60,66,70,72,78}:Finset (Fin 81)), w i∈({21,22,23,29,30,31,32,33,38,39,40,41,42,47,48,49,50,51,57,58,59}:Finset (Fin 81))) →
   ((({0,40,42,46,52,58,60,66,70,72,78}:Finset (Fin 81)).filter (fun i=>w i∉({22,30,31,32,38,39,40,41,42,48,49,50,58}:Finset (Fin 81)))).card≤2 ∧
   8≤(({0,40,42,46,52,58,60,66,70,72,78}:Finset (Fin 81)).filter (fun i=>w i∈({30,31,32,39,40,41,48,49,50}:Finset (Fin 81)))).card) →
   OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298864
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1.H2 :=by
 intro confine center inner sharp
 change ∀ q:Fin 81 ≃ Fin 9 × Fin 9, q 59=(0,0) → q 71=(0,8) → q 79=(8,0) →
  q 35∈({(7,0),(8,1)}:Finset (Fin 9 × Fin 9)) → q 39∈({(0,1),(0,7),(1,0),(1,8),(7,0),(7,8),(8,1),(8,7),(8,8)} : Finset (Fin 9 × Fin 9)) → q 47∈({(0,1),(0,7),(1,0),(1,8),(7,0),(7,8),(8,1),(8,7),(8,8)} : Finset (Fin 9 × Fin 9)) →
  OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298864
 intro q a b c x y z
 by_contra ng
 have hi:298864 < OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1):=by omega
 have geom:=confine q a b c x y z hi
 have middle:=center q a b c x geom hi
 have tighter:=inner q a b c x geom middle hi
 exact ng (sharp q a b c x geom middle tighter)
end OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1
