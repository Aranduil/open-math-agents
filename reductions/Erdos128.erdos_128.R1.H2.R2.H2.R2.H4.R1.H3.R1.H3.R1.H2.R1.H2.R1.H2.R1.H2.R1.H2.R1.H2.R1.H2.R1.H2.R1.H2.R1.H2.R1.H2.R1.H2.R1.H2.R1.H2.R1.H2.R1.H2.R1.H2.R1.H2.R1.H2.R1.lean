import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Bound the excess crossing weight into an inside clique by its largest eligible weight. -/

open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) (P : V → V → Prop) [DecidableRel P] (f g : V → ℕ),
  let b x := #(S.filter (G.Adj x))
  let d x := (G.neighborSet x).ncard
  let w x y := if P x y then f y - g x else 0
  G.CliqueFree 3 → T ⊆ S → G.IsClique T →
  (∀ x ∈ S, ∀ y ∉ S, G.Adj x y → P x y) →
  (∑ y ∈ Sᶜ, f y * b y) ≤ (∑ x ∈ S, g x * (d x - b x)) +
    (∑ y ∈ Sᶜ, ((∑ x ∈ S \ T, w x y) + T.sup (w · y)))

def H2 : Prop :=
 ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](u v:V)(c:G.Coloring (Fin 4)),
 let k {α}:=@Set.ncard α;let n:=Fintype.card V;let e:=k G.edgeSet
 let A:=G.Adj;let N:=G.neighborSet
 let C (f:Sym2 V) x:=f.toFinset⊆filter (fun z=>¬A x z) univ
 let W x y:=N x∪N y;let d x:=k (N x)
 let E S:=k (G.induce S).edgeSet
 let R:=⊤\W u v
 let D:=∑x,d x^2;let M:=d u+d v;let l:=(n-1)/2
 let K t:=n≤2*t∧500*t<361*n∧t≤M
 G.CliqueFree 3→12≤n→n^2<8*e→25*e<4*n^2→n*e≤2*D→11240*D+931*n^3<14163*n*e→
 (∀I,G.IsIndepSet I→5*k I<2*n)→¬G.Colorable 3→
 (¬∃f:V→Fin 5,∀x y,A x y→f x+1=f y∨f y+1=f x)→
 (∀x y,¬A x y→let s:=W x y;2*k s<n∧2*(n-k s)^2<25*E (⊤\s))→
 10*n*e<6*D+n^3→3*n*D+8*e^2<2*n^2*e+6*(∑x,d x^3)→(∀x,4*E (⊤\N x)<(n-1-d x)*(n-2*d x))→
 (∀x,23*n<200*d x)→(∃x,1000*d x<313*n)→
 (∀x y,A x y→K (d x+d y))→A u v→1000*E R<43*n^2→
 (∃a b c,¬A a b∧¬A a c∧¬A b c∧n≤2*k (W a b∪N c))→
 (16≤n→∃a b c d,a≠c∧b≠d∧A a b∧A b c∧A c d∧A d a)→
 (∀x∈R,d x+k (N x∩R)<k R)→
 (∃a:R,∃q:(G.induce R).Walk a a,let L:=q.length;q.IsCycle∧Odd L∧5≤L∧L≤E R)→
 (∀x i,i<c x→∃y,A x y∧c y=i)→
 (∀i j S,i<j→
 (∀x∈S,∀y,A x y→(c x=i∧c y=j)∨(c x=j∧c y=i)→y∈S)→
 #{x∈S|c x=j}≤#{x∈S|c x=i})→
 (∀x,let P:=∑y∈G.neighborFinset x,d y;
 let a:=2*e+(n-d x)*d x;let t:=l*(n-d x)
 a≤t+2*P∧a+2*d x^2≤t+2*M*d x)→
 (∀S,let s:=#S;let q:=∑x∈S,d x
 let b z:=#{x∈S|A x z}
 2*s*q+l*(∑x∈S,b x)≤l*(s*(s-1))+q+(∑z,b z^2)+2*(∑x∈S,b x*d x))→
 (∀w:V×V→ℕ,(∀p,A p.1 p.2→w p=0)→
 let F (p:V×V):=n-k (W p.1 p.2)
 let J:=25*(∑f∈G.edgeFinset,∑ p with C f p.1∧C f p.2,w p)
 let q:=∑p,w p*F p;let s:=∑p,w p
 (∑p,w p*(25*(2*F p^2/25+1)))≤J∧2*q^2+s^2≤ s*J∧∀t,2*(2*t+1)*q+s≤J+2*t*(t+1)*s)→
 (∃S,#S=n/2∧let b x:=#{z∈S|A x z};let q:=∑x∈S,b x
 let p x y:=let t:=d x+d y;let z:=b x+b y;b x<b y∧z≤#S∧K t∧t+#S≤n+z∧c x≠c y
 n^2<25*q∧(∀T⊆S,G.IsClique T→∀f g:V→ℕ,let w x y:=ite (p x y) (f y-g x) 0
 (∑y∈Sᶜ,f y*b y)≤(∑x∈S,g x*(d x-b x))+
 (∑y∈Sᶜ,((∑x∈S\T,w x y)+T.sup (w · y))))∧(∀x∈S,2*b x≤#S)∧∀y∉S,q+b y≤#S*b y∧∀x∈S,b x+(if A x y then 1 else 0)≤b y)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro crossing finish V _ _ G _ u v c
  dsimp only
  intro hTF hn hlo hhi hD hm hAlpha hnot3 hnot5 hpair hquad hcub hcomp
    hmin hlow hedge huv hcap htri hcycle hrem hodd hs hb hbudget hover hw hhalf
  obtain ⟨S, hsize, hcost, _, hinside, houtside⟩ := hhalf
  have hfinish := finish V G u v c hTF hn hlo hhi hD hm hAlpha hnot3 hnot5 hpair
    hquad hcub hcomp hmin hlow hedge huv hcap htri hcycle hrem hodd hs hb hbudget
    hover hw
  refine hfinish ⟨S, hsize, hcost, ?_, hinside, houtside⟩
  intro T hTS hT f g
  let b (z : V) := #(S.filter (G.Adj z))
  let d (z : V) := (G.neighborSet z).ncard
  let p (x y : V) :=
    let t := d x + d y
    b x < b y ∧ b x + b y ≤ #S ∧ (Fintype.card V ≤ 2 * t ∧ 500 * t < 361 * Fintype.card V ∧ t ≤ d u + d v) ∧
      t + #S ≤ Fintype.card V + (b x + b y) ∧ c x ≠ c y
  let : DecidableRel p := fun x y => by dsimp [p]; infer_instance
  refine crossing V G S T p f g hTF hTS hT ?_
  intro x hx y hy hxy
  have hnbr (T : Finset V) : #(T.filter (G.Adj x)) + #(T.filter (G.Adj y)) ≤ #T := by
    have hdisj : Disjoint (T.filter (G.Adj x)) (T.filter (G.Adj y)) := by
      refine disjoint_left.mpr fun z hxz hyz => ?_
      have hxz' := (mem_filter.mp hxz).2
      have hyz' := (mem_filter.mp hyz).2
      exact (G.isIndepSet_neighborSet_of_triangleFree hTF z)
        hxz'.symm hyz'.symm hxy.ne hxy
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
  have hdeg (z : V) : d z = b z + #((Sᶜ).filter (G.Adj z)) := by
    simp only [d, b, ← G.coe_neighborFinset, Set.ncard_coe_finset, G.neighborFinset_eq_filter,
      card_filter]
    exact (sum_add_sum_compl S _).symm
  have hsum := hnbr Sᶜ
  rw [card_compl] at hsum
  have hsCard : #S ≤ Fintype.card V := card_le_univ S
  have hswap := (houtside y hy).2 x hx
  rw [if_pos hxy] at hswap
  have hbounds := hedge x y hxy
  refine ⟨hswap, hnbr S, hbounds, ?_, c.valid hxy⟩
  have hdx := hdeg x
  have hdy := hdeg y
  omega


end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
