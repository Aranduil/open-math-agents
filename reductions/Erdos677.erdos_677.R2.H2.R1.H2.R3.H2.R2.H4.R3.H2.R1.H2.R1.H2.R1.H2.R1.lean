import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1
import Mathlib.Data.ZMod.Basic

-- Credit: @KoukiHama
/-!
Restrict the curve modulo p to the lines in the support of the two signs.
H1 isolates a seven by seven grid and 31 further rows of degrees one to four.
H2 to H4 ask for lifts only on those explicit rows. No assumption on a
nonzero derivative or on a lift is built into the modular classification.
At exceptional characteristics some rows may meet. No disjointness is needed.
The two square masks are the first entries of the two tuples in the parent.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1_H2_R1
open Finset

def H1 : Prop :=
  let F:=fun x:ℕ=>x*(x^2-1)*(x^2-4)*(x^2-9)
  ∀ n m:ℕ, n+7≤ m→m≤2*n→
  ∀ p:ℕ, p.Prime→7<p→F (m+4)≡4*F (n+4) [MOD p]→
  let X:=n+4
  let Y:=m+4
  let L:List ℕ:=[2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]
  (∃ i<48, p∣L.getD i 1)→
  let x : ZMod p := X
  let y : ZMod p := Y
  ((x*(x^2-1)*(x^2-4)*(x^2-9)=0∧y*(y^2-1)*(y^2-4)*(y^2-9)=0)∨(0,0)∈[(3*x-16,3*y-19),(3*x+16,3*y+19),(5*x+8,5*y-13),(5*x-8,5*y+13),(3*x^2-29*x+4,y-x-2),(3*x^2+29*x+4,y-x+2),(5*x^2+11*x+44,y+x-2),(5*x^2-11*x+44,y+x+2),(11*x^2-9,y+2*x),(x^2-2,y+2*x),(13*x^2-7,y-4*x),(3*x^2-1,y-4*x)]) ∨
  (0,0)∈[(33*x^3-46*x^2-17*x-6,y+2*x-1),(33*x^3+46*x^2-17*x+6,y+2*x+1),(73*x^3-x^2-289*x+25,2*y-x-1),(73*x^3+x^2-289*x-25,2*y-x+1),(31*x^3+50*x^2+x-30,y-2*x-1),(31*x^3-50*x^2+x+30,y-2*x+1),(5*x^3+9*x^2+118*x-96,y+x-3),(5*x^3-9*x^2+118*x+96,y+x+3),(x^3-13*x^2-10*x-48,y-x-3),(11*x^3-46*x^2+65*x-18,y+2*x-3)] ∨
  (0,0)∈[(11*x^3+46*x^2+65*x+18,y+2*x+3),(73*x^3-3*x^2-313*x-45,2*y-x-3),(73*x^3+3*x^2-313*x+45,2*y-x+3),(31*x^3+150*x^2+173*x+66,y-2*x-3),(39*x^3+240*x^2+491*x+330,y-4*x-9),(39*x^3-240*x^2+491*x-330,y-4*x+9),(73*x^4-724*x^2+576,2*y-x),(31*x^4+131*x^3+119*x^2-59*x-12,y-2*x-2),(31*x^4-131*x^3+119*x^2+59*x-12,y-2*x+2)]

def H2 : Prop :=
  ∀ X Y:ℕ,X+7≤Y→Y+4≤2*X→∀ p:ℕ,p.Prime→7<p→
  let L:List ℕ:=[2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]
  let x:ZMod p:=X
  let y:ZMod p:=Y
  ((x*(x^2-1)*(x^2-4)*(x^2-9)=0∧y*(y^2-1)*(y^2-4)*(y^2-9)=0)∨(0,0)∈[(3*x-16,3*y-19),(3*x+16,3*y+19),(5*x+8,5*y-13),(5*x-8,5*y+13),(3*x^2-29*x+4,y-x-2),(3*x^2+29*x+4,y-x+2),(5*x^2+11*x+44,y+x-2),(5*x^2-11*x+44,y+x+2),(11*x^2-9,y+2*x),(x^2-2,y+2*x),(13*x^2-7,y-4*x),(3*x^2-1,y-4*x)])→
  ¬p∣0x4da5864d9622542103c3cacc70e747c0900d3405063b2b958fc47b376e8c76287e06985771ee27a18d9a9083c3e1d63c3d4d854d848002b8d1c2b896e6d99cab935fd2934d9b14c6e043f51→
  ∃ (R:ℕ) (s C:ℤ) (I:ℕ→ℕ) (U:ℕ→ℤ),
    let Z:=s*(Y:ℤ)
    let T:=s^7*(4*((X*(X^2-1)*(X^2-4)*(X^2-9):ℕ):ℤ))
    0<R∧p∣R∧¬ (p:ℤ)∣s∧(p:ℤ)∣Z-C∧¬ (p:ℤ)∣(7*C^6-70*s^2*C^4+147*s^4*C^2-36*s^6)∧
    (R:ℤ)^4∣C*(C^2-s^2)*(C^2-4*s^2)*(C^2-9*s^2)-T∧
    (∀ i<48, I i<4∧¬ (p:ℤ)∣U i∧
      ∃ A b:ℤ, s*(L.getD i 1:ℤ)=(R:ℤ)^(I i)*A+(Z-C)*b∧A≡s*U i [ZMOD (p:ℤ)])∧
    ∀ t∈([0x968401540010e48025400000000000048008a108042008a04400010099ed000100d5da0000000001000414e1480082c9140008342d0002091744000c4372000c43700216a2c0084ab300c30f00000000008214184100062c20131c10130009a00008f4314b41532c52658d834981a0036080e595f42437c048779b28d6b9800,0x800188d9050400184e505000000000000008010e822002004b4110000011a600000045340000000000000040745c0008098540000000000000000000000000000000000203e106041782180f0cc00000000000090a80040aa2060501090900001801260b4630140149803230902288110ce3180430b541400e028e71324cfbc400]:List ℕ), ∃ z:ℤ, z.gcd p=1∧
    (∏ i∈range 48, ∏ j∈range (i+1), if t.testBit (i*(i+1)/2+j) then
      (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ))%p=
      z^2%p

def H3 : Prop :=
  ∀ X Y:ℕ,X+7≤Y→Y+4≤2*X→∀ p:ℕ,p.Prime→7<p→
  let L:List ℕ:=[2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]
  let x:ZMod p:=X
  let y:ZMod p:=Y
  ((0,0)∈[(33*x^3-46*x^2-17*x-6,y+2*x-1),(33*x^3+46*x^2-17*x+6,y+2*x+1),(73*x^3-x^2-289*x+25,2*y-x-1),(73*x^3+x^2-289*x-25,2*y-x+1),(31*x^3+50*x^2+x-30,y-2*x-1),(31*x^3-50*x^2+x+30,y-2*x+1),(5*x^3+9*x^2+118*x-96,y+x-3),(5*x^3-9*x^2+118*x+96,y+x+3),(x^3-13*x^2-10*x-48,y-x-3),(11*x^3-46*x^2+65*x-18,y+2*x-3)])→
  ¬p∣0x4da5864d9622542103c3cacc70e747c0900d3405063b2b958fc47b376e8c76287e06985771ee27a18d9a9083c3e1d63c3d4d854d848002b8d1c2b896e6d99cab935fd2934d9b14c6e043f51→
  ∃ (R:ℕ) (s C:ℤ) (I:ℕ→ℕ) (U:ℕ→ℤ),
    let Z:=s*(Y:ℤ)
    let T:=s^7*(4*((X*(X^2-1)*(X^2-4)*(X^2-9):ℕ):ℤ))
    0<R∧p∣R∧¬ (p:ℤ)∣s∧(p:ℤ)∣Z-C∧¬ (p:ℤ)∣(7*C^6-70*s^2*C^4+147*s^4*C^2-36*s^6)∧
    (R:ℤ)^4∣C*(C^2-s^2)*(C^2-4*s^2)*(C^2-9*s^2)-T∧
    (∀ i<48, I i<4∧¬ (p:ℤ)∣U i∧
      ∃ A b:ℤ, s*(L.getD i 1:ℤ)=(R:ℤ)^(I i)*A+(Z-C)*b∧A≡s*U i [ZMOD (p:ℤ)])∧
    ∀ t∈([0x968401540010e48025400000000000048008a108042008a04400010099ed000100d5da0000000001000414e1480082c9140008342d0002091744000c4372000c43700216a2c0084ab300c30f00000000008214184100062c20131c10130009a00008f4314b41532c52658d834981a0036080e595f42437c048779b28d6b9800,0x800188d9050400184e505000000000000008010e822002004b4110000011a600000045340000000000000040745c0008098540000000000000000000000000000000000203e106041782180f0cc00000000000090a80040aa2060501090900001801260b4630140149803230902288110ce3180430b541400e028e71324cfbc400]:List ℕ), ∃ z:ℤ, z.gcd p=1∧
    (∏ i∈range 48, ∏ j∈range (i+1), if t.testBit (i*(i+1)/2+j) then
      (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ))%p=
      z^2%p

def H4 : Prop :=
  ∀ X Y:ℕ,X+7≤Y→Y+4≤2*X→∀ p:ℕ,p.Prime→7<p→
  let L:List ℕ:=[2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]
  let x:ZMod p:=X
  let y:ZMod p:=Y
  ((0,0)∈[(11*x^3+46*x^2+65*x+18,y+2*x+3),(73*x^3-3*x^2-313*x-45,2*y-x-3),(73*x^3+3*x^2-313*x+45,2*y-x+3),(31*x^3+150*x^2+173*x+66,y-2*x-3),(39*x^3+240*x^2+491*x+330,y-4*x-9),(39*x^3-240*x^2+491*x-330,y-4*x+9),(73*x^4-724*x^2+576,2*y-x),(31*x^4+131*x^3+119*x^2-59*x-12,y-2*x-2),(31*x^4-131*x^3+119*x^2+59*x-12,y-2*x+2)])→
  ¬p∣0x4da5864d9622542103c3cacc70e747c0900d3405063b2b958fc47b376e8c76287e06985771ee27a18d9a9083c3e1d63c3d4d854d848002b8d1c2b896e6d99cab935fd2934d9b14c6e043f51→
  ∃ (R:ℕ) (s C:ℤ) (I:ℕ→ℕ) (U:ℕ→ℤ),
    let Z:=s*(Y:ℤ)
    let T:=s^7*(4*((X*(X^2-1)*(X^2-4)*(X^2-9):ℕ):ℤ))
    0<R∧p∣R∧¬ (p:ℤ)∣s∧(p:ℤ)∣Z-C∧¬ (p:ℤ)∣(7*C^6-70*s^2*C^4+147*s^4*C^2-36*s^6)∧
    (R:ℤ)^4∣C*(C^2-s^2)*(C^2-4*s^2)*(C^2-9*s^2)-T∧
    (∀ i<48, I i<4∧¬ (p:ℤ)∣U i∧
      ∃ A b:ℤ, s*(L.getD i 1:ℤ)=(R:ℤ)^(I i)*A+(Z-C)*b∧A≡s*U i [ZMOD (p:ℤ)])∧
    ∀ t∈([0x968401540010e48025400000000000048008a108042008a04400010099ed000100d5da0000000001000414e1480082c9140008342d0002091744000c4372000c43700216a2c0084ab300c30f00000000008214184100062c20131c10130009a00008f4314b41532c52658d834981a0036080e595f42437c048779b28d6b9800,0x800188d9050400184e505000000000000008010e822002004b4110000011a600000045340000000000000040745c0008098540000000000000000000000000000000000203e106041782180f0cc00000000000090a80040aa2060501090900001801260b4630140149803230902288110ce3180430b541400e028e71324cfbc400]:List ℕ), ∃ z:ℤ, z.gcd p=1∧
    (∏ i∈range 48, ∏ j∈range (i+1), if t.testBit (i*(i+1)/2+j) then
      (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ))%p=
      z^2%p
 
set_option maxRecDepth 13000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro cover low middle high
  unfold OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1.H2
  dsimp only
  intro n m gap bound p pr large eq hit good
  have a : n+4+7 ≤ m+4 := by omega
  have b : m+4+4 ≤ 2*(n+4) := by omega
  have u := Or.elim (cover n m gap bound p pr large eq hit)
    (fun h => low (n+4) (m+4) a b p pr large h good)
    (fun q => Or.elim q (fun h => middle (n+4) (m+4) a b p pr large h good)
      (fun h => high (n+4) (m+4) a b p pr large h good))
  obtain ⟨R,s,C,I,U,r,d,v,w,e,f,l,sq⟩ := u
  refine ⟨R,s,C,I,U,r,d,v,w,e,f,l,?_⟩
  intro t ht
  apply sq t.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht ⊢
  rcases ht with ht|ht
  · exact Or.inl (congrArg Prod.fst ht)
  · exact Or.inr (congrArg Prod.fst ht)

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1_H2_R1
