import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Cover the edges incident to an independent set by choosing its vertices.
The incident edge sets are disjoint, so their sizes add. -/

open Finset
open Set (ncard)
open Fintype renaming card → cv
open SimpleGraph renaming neighborFinset → nbhd
open SimpleGraph renaming IsIndepSet → Ind, neighborSet → nbr, edgeFinset → ef, CliqueFree → TF, induce → on

open SimpleGraph renaming Colorable → Col, Coloring → Clr
open SimpleGraph.Walk renaming IsCycle → Cyc
open Sym2 renaming toFinset → ends

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V) (a : ℕ),
    (∀ I, G.IsIndepSet I → I.ncard ≤ a) →
    ∀ T : Finset V, G.IsIndepSet T →
      Nat.card V + (∑ x ∈ T, (G.neighborSet x).ncard) ≤ a + G.edgeSet.ncard + #T

def H2 : Prop :=
 ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](u v:V)(c:Clr G (Fin 4)),
 let k {α}:=@ncard α;let n:=cv V;let e:=k G.edgeSet
 let A:=G.Adj;let N:=nbr G;let B:=Ind G;let a:=(2*n-1)/5
 let C (f:Sym2 V) x:=∀z∈ends f,¬A x z
 let W x y:=N x∪N y;let d:=k∘N
 let E S:=k (on S G).edgeSet
 let R:=⊤\W u v;let D:=∑x,d x^2;let M:=d u+d v;let l:=(n-1)/2;let K t:=n≤2*t∧500*t<361*n∧t≤M
 TF G 3→12≤n→n^2<8*e→25*e<4*n^2→n*e≤2*D→11240*D+931*n^3<14163*n*e→
 (∀I,B I→5*k I<2*n)→¬Col G 3→
 (¬∃f:V→Fin 5,∀x y,A x y→f x+1=f y∨f y+1=f x)→
 (∀x y,¬A x y→let b:=W x y;2*k b<n∧2*(n-k b)^2<25*E (⊤\b))→
 10*n*e<6*D+n^3→3*n*D+8*e^2<2*n^2*e+6*(∑x,d x^3)→(∀x,4*E (⊤\N x)<(n-1-d x)*(n-2*d x))→
 (∀x,23*n<200*d x)→(∃x,1000*d x<313*n)→
 (∀x y,A x y→K (d x+d y))→A u v→1000*E R<43*n^2→
 (∃a b c,¬A a b∧¬A a c∧¬A b c∧n≤2*k (W a b∪N c))→
 (16≤n→∃a b c d,a≠c∧b≠d∧A a b∧A b c∧A c d∧A d a)→
 (∀S,let H:=on S G;∀T:Finset S,Ind H T→k S+(∑x∈T,k (nbr H x))≤a+E S+#T)→
 (∀x∈R,d x+k (N x∩R)<k R)→
 (∃a:R,∃q:(on R G).Walk a a,let L:=q.length;Cyc q∧Odd L∧5≤L∧L≤E R)→
 (∀x i,i<c x→∃y,A x y∧c y=i)→
 (∀i j S,i<j→
 (∀x∈S,∀y,A x y→(c x=i∧c y=j)∨(c x=j∧c y=i)→y∈S)→
 #{x∈S|c x=j}≤#{x∈S|c x=i})→
 (∀x,let P:=∑y∈nbhd G x,d y;
 let j:=n-d x;let a:=2*e+j*d x;let t:=l*j
 a≤t+2*P∧a+2*d x^2≤t+2*M*d x)→
 (∀S,let s:=#S;let q:=∑x∈S,d x
 let b z:=#{x∈S|A x z}
 2*s*q+l*(∑x∈S,b x)≤l*(s*(s-1))+q+(∑z,b z^2)+2*(∑x∈S,b x*d x))→
 (∀w:V×V→ℕ,(∀p,A p.1 p.2→w p=0)→
 let F (p:V×V):=n-k (W p.1 p.2)
 let J:=25*(∑f∈ef G,∑p with C f p.1∧C f p.2,w p)
 let q:=∑p,w p*F p;let s:=∑p,w p
 (∑p,w p*(25*(2*F p^2/25+1)))≤J∧s*J≥2*q^2+s^2∧∀t,2*(2*t+1)*q+s≤J+2*t*(t+1)*s)→
 (∀T U:Finset V,Disjoint T U→B T→B U→∃P⊆T,#T+#U≤a+#P∧∃f:↥P↪↥U,∀x,A x.1 (f x).1)→
 (∃S,let s:=#S;let F y:={x∈S|A y x};let b y:=#(F y);let q:=∑x∈S,b x
 let p x y:=let t:=d x+d y;let z:=b x+b y;b x<b y∧s≥z∧K t∧t+s≤n+z∧c x≠c y
 s=n/2∧n^2<25*q∧(∀y∉S,∀x∈F y,p x y)∧(∀x∈S,#{y∈Sᶜ|x∈F y}=d x-b x)∧
 (∀x∈S,s≥2*b x)∧∀y∉S,q+b y≤ s*b y∧∀x∈S,b x+(if A x y then 1 else 0)≤b y)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro cover finish V _ _ G _ u v c
  dsimp only
  intro hTF hn hlo hhi hD hm hAlpha hnot3 hnot5 hpair hquad hcub hcomp
    hmin hlow hedge huv hcap htri hcycle _ hrem hodd hs hb hbudget hover hw hmatch hhalf
  refine finish V G u v c hTF hn hlo hhi hD hm hAlpha hnot3 hnot5 hpair
    hquad hcub hcomp hmin hlow hedge huv hcap htri hcycle ?_ hrem hodd hs hb hbudget
    hover hw hmatch hhalf
  intro S
  dsimp only
  intro T hT
  apply cover S (G.induce S) ((2 * Fintype.card V - 1) / 5) _ T hT
  intro I hI
  have hImage : G.IsIndepSet (Subtype.val '' I) := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hne hadj
    exact hI hy hz (fun h => hne (congrArg Subtype.val h)) hadj
  have h := hAlpha _ hImage
  rw [Set.ncard_image_of_injective I Subtype.val_injective] at h
  omega

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
