import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
# The two remaining rows of a single pair

Only one of the three remaining carriers passes through the distinguished
point. Of the other two, one has five points. The last either has five
points or has seven and an exactly prescribed set of users.
-/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
let P:=Finset (ℝ×ℝ)
let U:=fun D:Finset P=>D.biUnion id
∀ X:P,IsGC 7 X→
let L:=fun l:P=>∃ u:ℝ×ℝ×ℝ,
(u.1≠0∨u.2.1≠0)∧l=X.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
(∀ l,L l→l.card≤7)→
(∀ a b c,L a→L b→L c→a.card=7→b.card=7→c.card=7→
Disjoint a b→Disjoint a c→¬ Disjoint b c)→
(∀ D:Finset P,(∀ l∈D,L l)→D.card≤4→(D.biUnion id).card≤25)→
let c:=fun x (S:Finset P)=>
S.card=7∧(∀ l∈S,L l)∧U S=X.erase x
let M:=fun R:Finset P=>X\U R
∀ G:Finset (Finset P),G.card=3→
(∀ R,R∈G↔(∀ l∈R,L l)∧R.card=5∧(U R).card=30)→
(∀ R∈G,∀ Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→
(∀ R∈G,∀ l∈R,5≤(l\(R.erase l).biUnion id).card)→
(∀ R∈G,IsGC 2 (M R)∧∀ l,L l→(l∩M R).card≤3)→
let Z:=X\G.biUnion M
Z.card=18→
(∀ l,L l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card - 5)≤l.card)→
(∀ R∈G,∀ Q∈G,R≠Q→
(∑ x∈U Q,((R.filter fun l=>x∈l).card - 1))+
(∑ x∈U R,((Q.filter fun l=>x∈l).card - 1))+
((R×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)→
(∑ R∈G,∑ l∈R,l.card)≤93→
(∀ R∈G,(∑ l∈R,l.card)≤32)→
(∀ x∈Z,∀ S,c x S→∀ R∈G,∀ l∈S∩R,
6≤l.card∧(l∩Z).card+l.card=10∧∀ Q∈G,Q≠R→(l∩U Q).card=5)→
∀ x∈Z,∀ S,c x S→∀ R∈G,(S∩R).card=2→
(U (S∩R)).card=14→
(∀ y∈U R,∀ T,c y T→S∩R⊆T→x=y)→
(∀ Q∈G,Q≠R→(S∩Q).card≤1)→
(let K:=S∩R
let D:=U K
(∀ v∈R,x∈v→v.card=6∧Disjoint v D∧∀ y∈U R,∀ T,c y T→v∉T)∧
(∀ v∈R\S,v.card=5+(if x∈v then 1 else 0)+(v∩D).card)∧
(∀ y∈U R,y∉D→x≠y→∀ T,c y T→
Disjoint T K∧(∀ m∈T,∀ k∈K,(k∩m).card=1)∧
∀ v∈T∩R,v.card=7∧(v∩D).card=2))→
(∀ Q∈G,∀ r∈Q,∀ l,L l→l∉Q→2≤l.card→
let A:=r\U (Q.erase r)
let B:=A.filter fun y=>∀ T,c y T→l∉T
let t:=(l∩M Q).card+B.card
4≤t∧
(t=4→∀ p∈l∩M Q,∀ a b,L a→L b→(M Q).erase p⊆a∪b→B⊆l∪a∪b))→
(let W:=U R \ (U (S∩R) ∪ {x})
∀ y∈W,∀ z∈W,y≠z→∀ T V,c y T→c z V→
let N:=X\(U (S∩R)∪{y,z})
∃ J,T∩V⊆J∧J.card≤5∧y∉U J∧z∉U J∧
(∀ l∈J,L l)∧∀ l,L l→(l∩(N\U J)).card+J.card≤5)→
(∀ v∈R\S,¬Disjoint v (U (S∩R))→∀ u∈R\S,u≠v→x∉u→
∀ y∈u\U (S∩R),∀ T,c y T→v∈T)→
∃ A∈R\S,∃ B∈R\S,A≠B∧x∉A∧x∉B∧B.card=5∧(A.card=5∨A.card=7∧∀ y∈X,∀ T,c y T→(A∈T↔y∈B∪M R))

def H2 : Prop :=
let P:=Finset (ℝ×ℝ)
let U:=fun D:Finset P=>D.biUnion id
∀ X:P,IsGC 7 X→
let L:=fun l:P=>∃ u:ℝ×ℝ×ℝ,
(u.1≠0∨u.2.1≠0)∧l=X.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
(∀ l,L l→l.card≤7)→
(∀ a b c,L a→L b→L c→a.card=7→b.card=7→c.card=7→
Disjoint a b→Disjoint a c→¬ Disjoint b c)→
(∀ D:Finset P,(∀ l∈D,L l)→D.card≤4→(D.biUnion id).card≤25)→
let c:=fun x (S:Finset P)=>
S.card=7∧(∀ l∈S,L l)∧U S=X.erase x
let M:=fun R:Finset P=>X\U R
∀ G:Finset (Finset P),G.card=3→
(∀ R,R∈G↔(∀ l∈R,L l)∧R.card=5∧(U R).card=30)→
(∀ R∈G,∀ Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→
(∀ R∈G,∀ l∈R,5≤(l\(R.erase l).biUnion id).card)→
(∀ R∈G,IsGC 2 (M R)∧∀ l,L l→(l∩M R).card≤3)→
let Z:=X\G.biUnion M
Z.card=18→
(∀ l,L l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card - 5)≤l.card)→
(∀ R∈G,∀ Q∈G,R≠Q→
(∑ x∈U Q,((R.filter fun l=>x∈l).card - 1))+
(∑ x∈U R,((Q.filter fun l=>x∈l).card - 1))+
((R×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)→
(∑ R∈G,∑ l∈R,l.card)≤93→
(∀ R∈G,(∑ l∈R,l.card)≤32)→
(∀ x∈Z,∀ S,c x S→∀ R∈G,∀ l∈S∩R,
6≤l.card∧(l∩Z).card+l.card=10∧∀ Q∈G,Q≠R→(l∩U Q).card=5)→
∀ x∈Z,∀ S,c x S→∀ R∈G,(S∩R).card=2→
(U (S∩R)).card=14→
(∀ y∈U R,∀ T,c y T→S∩R⊆T→x=y)→
(∀ Q∈G,Q≠R→(S∩Q).card≤1)→
(let K:=S∩R
let D:=U K
(∀ v∈R,x∈v→v.card=6∧Disjoint v D∧∀ y∈U R,∀ T,c y T→v∉T)∧
(∀ v∈R\S,v.card=5+(if x∈v then 1 else 0)+(v∩D).card)∧
(∀ y∈U R,y∉D→x≠y→∀ T,c y T→
Disjoint T K∧(∀ m∈T,∀ k∈K,(k∩m).card=1)∧
∀ v∈T∩R,v.card=7∧(v∩D).card=2))→
(∀ Q∈G,∀ r∈Q,∀ l,L l→l∉Q→2≤l.card→
let A:=r\U (Q.erase r)
let B:=A.filter fun y=>∀ T,c y T→l∉T
let t:=(l∩M Q).card+B.card
4≤t∧
(t=4→∀ p∈l∩M Q,∀ a b,L a→L b→(M Q).erase p⊆a∪b→B⊆l∪a∪b))→
(let W:=U R \ (U (S∩R) ∪ {x})
∀ y∈W,∀ z∈W,y≠z→∀ T V,c y T→c z V→
let N:=X\(U (S∩R)∪{y,z})
∃ J,T∩V⊆J∧J.card≤5∧y∉U J∧z∉U J∧
(∀ l∈J,L l)∧∀ l,L l→(l∩(N\U J)).card+J.card≤5)→
(∀ v∈R\S,¬Disjoint v (U (S∩R))→∀ u∈R\S,u≠v→x∉u→
∀ y∈u\U (S∩R),∀ T,c y T→v∈T)→
∀ A∈R\S,∀ B∈R\S,A≠B→x∉A→x∉B→B.card=5→A.card=5→False

def H3 : Prop :=
let P:=Finset (ℝ×ℝ)
let U:=fun D:Finset P=>D.biUnion id
∀ X:P,IsGC 7 X→
let L:=fun l:P=>∃ u:ℝ×ℝ×ℝ,
(u.1≠0∨u.2.1≠0)∧l=X.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
(∀ l,L l→l.card≤7)→
(∀ a b c,L a→L b→L c→a.card=7→b.card=7→c.card=7→
Disjoint a b→Disjoint a c→¬ Disjoint b c)→
(∀ D:Finset P,(∀ l∈D,L l)→D.card≤4→(D.biUnion id).card≤25)→
let c:=fun x (S:Finset P)=>
S.card=7∧(∀ l∈S,L l)∧U S=X.erase x
let M:=fun R:Finset P=>X\U R
∀ G:Finset (Finset P),G.card=3→
(∀ R,R∈G↔(∀ l∈R,L l)∧R.card=5∧(U R).card=30)→
(∀ R∈G,∀ Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→
(∀ R∈G,∀ l∈R,5≤(l\(R.erase l).biUnion id).card)→
(∀ R∈G,IsGC 2 (M R)∧∀ l,L l→(l∩M R).card≤3)→
let Z:=X\G.biUnion M
Z.card=18→
(∀ l,L l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card - 5)≤l.card)→
(∀ R∈G,∀ Q∈G,R≠Q→
(∑ x∈U Q,((R.filter fun l=>x∈l).card - 1))+
(∑ x∈U R,((Q.filter fun l=>x∈l).card - 1))+
((R×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)→
(∑ R∈G,∑ l∈R,l.card)≤93→
(∀ R∈G,(∑ l∈R,l.card)≤32)→
(∀ x∈Z,∀ S,c x S→∀ R∈G,∀ l∈S∩R,
6≤l.card∧(l∩Z).card+l.card=10∧∀ Q∈G,Q≠R→(l∩U Q).card=5)→
∀ x∈Z,∀ S,c x S→∀ R∈G,(S∩R).card=2→
(U (S∩R)).card=14→
(∀ y∈U R,∀ T,c y T→S∩R⊆T→x=y)→
(∀ Q∈G,Q≠R→(S∩Q).card≤1)→
(let K:=S∩R
let D:=U K
(∀ v∈R,x∈v→v.card=6∧Disjoint v D∧∀ y∈U R,∀ T,c y T→v∉T)∧
(∀ v∈R\S,v.card=5+(if x∈v then 1 else 0)+(v∩D).card)∧
(∀ y∈U R,y∉D→x≠y→∀ T,c y T→
Disjoint T K∧(∀ m∈T,∀ k∈K,(k∩m).card=1)∧
∀ v∈T∩R,v.card=7∧(v∩D).card=2))→
(∀ Q∈G,∀ r∈Q,∀ l,L l→l∉Q→2≤l.card→
let A:=r\U (Q.erase r)
let B:=A.filter fun y=>∀ T,c y T→l∉T
let t:=(l∩M Q).card+B.card
4≤t∧
(t=4→∀ p∈l∩M Q,∀ a b,L a→L b→(M Q).erase p⊆a∪b→B⊆l∪a∪b))→
(let W:=U R \ (U (S∩R) ∪ {x})
∀ y∈W,∀ z∈W,y≠z→∀ T V,c y T→c z V→
let N:=X\(U (S∩R)∪{y,z})
∃ J,T∩V⊆J∧J.card≤5∧y∉U J∧z∉U J∧
(∀ l∈J,L l)∧∀ l,L l→(l∩(N\U J)).card+J.card≤5)→
(∀ v∈R\S,¬Disjoint v (U (S∩R))→∀ u∈R\S,u≠v→x∉u→
∀ y∈u\U (S∩R),∀ T,c y T→v∈T)→
∀ A∈R\S,∀ B∈R\S,A≠B→x∉A→x∉B→B.card=5→(A.card=7∧∀ y∈X,∀ T,c y T→(A∈T↔y∈B∪M R))→False

theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro classify clean mixed X gc L cap flat low c M G g fam sep priv small Z zs lim pair total per used x xZ S cover R hr two full uniq others cond bound cert force
  obtain ⟨A,a,B,b,ab,xa,xb,b5,alt⟩ := classify X gc cap flat low G g fam sep priv small zs lim pair total per used x xZ S cover R hr two full uniq others cond bound cert force
  rcases alt with left | right
  · exact clean X gc cap flat low G g fam sep priv small zs lim pair total per used x xZ S cover R hr two full uniq others cond bound cert force A a B b ab xa xb b5 left
  exact mixed X gc cap flat low G g fam sep priv small zs lim pair total per used x xZ S cover R hr two full uniq others cond bound cert force A a B b ab xa xb b5 right

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
