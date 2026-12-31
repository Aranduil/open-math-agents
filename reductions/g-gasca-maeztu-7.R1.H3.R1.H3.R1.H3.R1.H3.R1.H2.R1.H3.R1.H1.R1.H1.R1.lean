import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib


/-!
# Three families with at most seven seven-node lines

A seven-node carrier must occur in the covers of at least two core
points, or an exterior seven-node line must occur in the covers of
at least nine core points. A unique exterior seven needs ten. The first child proves this necessary
condition. The second retains the full configuration with this bound.

Original statement by @thatoneguy006.
-/

open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
 let P:=Finset (ℝ×ℝ)
 let U:=fun A:Finset P=>A.biUnion id
 ∀X:P,IsGC 7 X→
 let L:=fun l:P=>∃u:ℝ×ℝ×ℝ,
 (u.1≠0∨u.2.1≠0)∧l=X.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
 (∀l,L l→l.card≤7)→
 (∀D:Finset P,(∀l∈D,L l)→D.card≤4→(U D).card≤25)→
 let M:=fun R:Finset P=>X \ U R
 ∀G:Finset (Finset P),G.card=3→
 (∀R,R∈G ↔ (∀l∈R,L l)∧R.card=5∧(U R).card=30)→
 (∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→
 let C:=G.biUnion id
 let Z:=X \ G.biUnion M
 Z.card=18→
 (∀l,L l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card - 5)≤l.card)→
 let c:=fun x (S:Finset P)=>
 S.card=7∧(∀l∈S,L l)∧U S=X.erase x
 (∀x∈Z,∀S,c x S→∀R∈G,∀l∈S∩R,
 6≤l.card∧(l∩Z).card+l.card=10∧∀Q∈G,Q≠R→(l∩U Q).card=5)→
 (∀x∈Z,∀S,c x S→∀R∈G,(S∩R).card≤1)→
 let T:=X.powerset.filter L
 let n:=fun k:ℕ=>(T.filter fun l=>l.card=k).card
 2*n 3+7*n 4+13*n 5+20*n 6+28*n 7≤623→
 let E:=T.filter fun l=>l.card=7
 let e:=(E \ C).card
 (∀a∈E,∀b∈E,∀c∈E,b≠c→Disjoint a b→¬ Disjoint a c)→
 ¬(∃l∈E,(if l∈C then 2 else 9+(2-e))≤(Z.filter fun x=>∃S,c x S∧l∈S).card)→False

def H2 : Prop :=
 let P:=Finset (ℝ×ℝ)
 let U:=fun A:Finset P=>A.biUnion id
 ∀X:P,IsGC 7 X→
 let L:=fun l:P=>∃u:ℝ×ℝ×ℝ,
 (u.1≠0∨u.2.1≠0)∧l=X.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
 (∀l,L l→l.card≤7)→(∀D:Finset P,(∀l∈D,L l)→D.card≤4→(U D).card≤25)→
 let M:=fun R:Finset P=>X \ U R
 ∀G:Finset (Finset P),G.card=3→(∀R,R∈G ↔ (∀l∈R,L l)∧R.card=5∧(U R).card=30)→(∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→(∀R∈G,∀l∈R,5≤(l \ U (R.erase l)).card)→(∀R∈G,IsGC 2 (M R)∧∀l,L l→(l∩M R).card≤3)→
 let C:=G.biUnion id
 let Z:=X \ G.biUnion M
 Z.card=18→(∀l,L l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card - 5)≤l.card)→(∀R∈G,∀Q∈G,R≠Q→(∑x∈U Q,((R.filter fun l=>x∈l).card - 1))+
 (∑x∈U R,((Q.filter fun l=>x∈l).card - 1))+
 ((R ×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)→(∑R∈G,∑l∈R,l.card)≤93→(∀R∈G,(∑l∈R,l.card)≤32)→
 let c:=fun x (S:Finset P)=>
 S.card=7∧(∀l∈S,L l)∧U S=X.erase x
 (∀x∈Z,∀S,c x S→∀R∈G,∀l∈S∩R,
 6≤l.card∧(l∩Z).card+l.card=10∧∀Q∈G,Q≠R→(l∩U Q).card=5)→(∀x∈Z,∀S,c x S→∀R∈G,(S∩R).card≤1)→
 let T:=X.powerset.filter L
 let n:=fun k:ℕ=>(T.filter fun l=>l.card=k).card
 2*n 3+7*n 4+13*n 5+20*n 6+28*n 7≤623∧
 (∀B,C⊆B→B⊆T.filter (fun l=>5≤l.card)→
 let v:=fun x=>(B.filter fun l=>x∈l).card
 (∑x∈X,(3*(v x*v x)+11*v x-50))+50+3*B.card≤3*(B.card*B.card))→(∀i r:ℕ,i≤1→ r≤1→126+126*i≤18*r+∑l∈T,if l∈C then
 (if l.card=6 then 1 else if l.card=7 then 5 else 0)*(l.card+i-4-r)
 else (if l.card=4 then 3 else if l.card=5 then 4 else if l.card=6 then 7 else if l.card=7 then 11 else 0)*(l.card+i-4))→
 let E:=T.filter fun l=>l.card=7
 let e:=(E\C).card
 let d:=fun p=>(E.filter fun l=>p∈l).card
 (∀a∈E,∀b∈E,∀c∈E,b≠c→Disjoint a b→¬ Disjoint a c)→(∀R∈G,2*(R∩E).card+26≤∑l∈R,l.card)→(∀R∈G,(R∩E).card=3→
   ∃a∈R∩E,∃b∈R∩E,a≠b∧Disjoint a b)→(∀R∈G,let k:=(E \ R).card
   let p:=∑x∈M R,d x*(d x - 1)
   8*k+(if 7≤k then 2 else 0)≤p+30∧4*k≤p+12)→
 e≤3→E.card≤7→(∃l∈E,(if l∈C then 2 else 9+(2-e))≤(Z.filter fun x=>∃S,c x S∧l∈S).card)→(e=3→E.card≤6∧
   (E.card=6→∀R∈G,(R∩E).card=1))→False

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro small remn X gc L cap low M G three fam disj priv short Z zs core pair total per
    cover used one T n rich fees E e d split pay triple order ext size profile
  by_cases heavy : ∃ l ∈ E,
      (if l ∈ G.biUnion id then 2 else 9+(2-e)) ≤ (Z.filter fun x => ∃ S, cover x S ∧ l ∈ S).card
  · exact remn X gc cap low G three fam disj priv short zs core pair total per
      used one rich fees split pay triple order ext size heavy profile
  exact small X gc cap low G three fam disj zs core used one rich.1 split heavy

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
