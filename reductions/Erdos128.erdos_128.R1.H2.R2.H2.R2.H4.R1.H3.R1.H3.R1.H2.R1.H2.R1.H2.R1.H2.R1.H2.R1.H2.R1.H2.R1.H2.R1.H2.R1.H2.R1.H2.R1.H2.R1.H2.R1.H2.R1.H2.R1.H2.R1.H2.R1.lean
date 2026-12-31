import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Vertex weights bound crossing edges through the degree and swap conditions on their endpoints. -/

open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (m : ℕ) (f g : V → ℕ),
  let b x := #(S.filter (G.Adj x))
  let d x := (G.neighborSet x).ncard
  G.CliqueFree 3 →
  (∀ x ∈ S, ∀ y ∉ S, G.Adj x y → b x < b y ∧ Fintype.card V ≤ 2 * (d x + d y) ∧ d x + d y ≤ m) →
  (∀ x ∈ S, ∀ y ∉ S, b x < b y → b x + b y ≤ #S →
    Fintype.card V ≤ 2 * (d x + d y) → d x + d y ≤ m → f y ≤ g x) →
  (∑ y ∈ Sᶜ, f y * b y) ≤ ∑ x ∈ S, g x * (d x - b x)

def H2 : Prop :=
 ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](u v:V)(c:G.Coloring (Fin 4)),
 let n:=Fintype.card V
 let e:=G.edgeSet.ncard
 let A:=G.Adj
 let N:=G.neighborSet
 let C (f:Sym2 V) x:=f.toFinset⊆filter (fun z=>¬A x z) univ
 let W x y:=N x∪N y
 let d x:=(N x).ncard
 let E S:=(G.induce S).edgeSet.ncard
 let U:=Set.univ
 let R:=U\W u v
 let D:=∑ x,d x^2
 let m:=d u+d v
 let l:=(n-1)/2
 G.CliqueFree 3→12≤n→n^2<8*e→25*e<4*n^2→n*e≤2*D→11240*D+931*n^3<14163*n*e→
 (∀ I,G.IsIndepSet I→5*I.ncard<2*n)→¬G.Colorable 3→
 (¬∃ f:V→Fin 5,∀ x y,A x y→f x+1=f y∨f y+1=f x)→
 (∀ x y,¬A x y→let k:=W x y;2*k.ncard<n∧2*(n-k.ncard)^2<25*E (U\k))→
 10*n*e<6*D+n^3→3*n*D+8*e^2<2*n^2*e+6*(∑ x,d x^3)→(∀ x,4*E (U\N x)<(n-1-d x)*(n-2*d x))→
 (∀ x,23*n<200*d x)→(∃ x,1000*d x<313*n)→
 (∀ x y,A x y→let k:=d x+d y;n≤2*k∧500*k<361*n∧k ≤ m)→A u v→1000*E R<43*n^2→
 (∃ a b c,¬A a b∧¬A a c∧¬A b c∧n≤2*(W a b∪N c).ncard)→
 (16≤n→∃ a b c d,a≠c∧b≠d∧A a b∧A b c∧A c d∧A d a)→
 (∀ x∈R,d x+(N x∩R).ncard<R.ncard)→
 (∃ a:R,∃ q:(G.induce R).Walk a a,q.IsCycle∧Odd q.length∧5≤q.length∧q.length≤E R)→
 (∀ x i,i<c x→∃ y,A x y∧c y=i)→
 (∀ i j S,i<j→
 (∀ x∈S,∀ y,A x y→(c x=i∧c y=j)∨(c x=j∧c y=i)→y∈S)→
 #{x∈S | c x=j}≤#{x∈S | c x=i})→
 (∀ x,let P:=∑ y∈G.neighborFinset x,d y;
 let a:=2*e+(n-d x)*d x;let t:=l*(n-d x)
 a≤t+2*P∧a+2*d x^2≤t+2*m*d x)→
 (∀ S,let s:=#S;let q:=∑ x∈S,d x
 let b z:=#(S.filter fun x=>A x z)
 2*s*q+l*(∑ x∈S,b x)≤l*(s*(s-1))+q+(∑ z,b z^2)+2*(∑ x∈S,b x*d x))→
 (∀ w:V×V→ℕ,(∀ p,A p.1 p.2→w p=0)→
 let F (p:V×V):=n-(W p.1 p.2).ncard
 let J:=25*(∑ f∈G.edgeFinset,∑ p with C f p.1∧C f p.2,w p)
 let q:=∑ p, w p*F p;let s:=∑ p, w p
 (∑ p,w p*(25*(2*F p^2/25+1))) ≤J∧2*q^2+s^2 ≤ s*J∧∀ t,2*(2*t+1)*q+s≤J+2*t*(t+1)*s)→
 (∃ S,#S=n/2∧let b x:=#(S.filter (A x))
 let q:=∑ x∈S,b x
 n^2<25*q∧(∀ f g:V→ℕ,(∀ x∈S,∀ y∉S,b x<b y→b x+b y≤#S→n≤2*(d x+d y)→d x+d y≤ m→f y≤g x)→(∑ y∈Sᶜ,f y*b y)≤∑ x∈S,g x*(d x-b x))∧(∀ x∈S,2*b x≤#S)∧∀ y∉S,q+b y≤#S*b y∧∀ x∈S,b x+(if A x y then 1 else 0)≤b y)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro crossing finish V _ _ G _ u v c
  dsimp only
  intro hTF hn hlo hhi hD hm hAlpha hnot3 hnot5 hpair hquad hcub hcomp
    hmin hlow hedge huv hcap htri hcycle hrem hodd hs hb hbudget hover hw hhalf
  obtain ⟨S, hsize, hcost, _, hinside, houtside⟩ := hhalf
  have hfinish := finish V G u v c hTF hn hlo hhi hD hm hAlpha hnot3 hnot5 hpair
    hquad hcub hcomp hmin hlow hedge huv hcap htri hcycle hrem hodd hs hb hbudget
    hover hw
  refine hfinish ⟨S, hsize, hcost, ?_, hinside, houtside⟩
  intro f g hweight
  refine crossing V G S _ f g hTF ?_ hweight
  intro x hx y hy hxy
  have hswap := (houtside y hy).2 x hx
  rw [if_pos hxy] at hswap
  rcases hedge x y hxy with ⟨hlower, _, hupper⟩
  exact ⟨hswap, hlower, hupper⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
