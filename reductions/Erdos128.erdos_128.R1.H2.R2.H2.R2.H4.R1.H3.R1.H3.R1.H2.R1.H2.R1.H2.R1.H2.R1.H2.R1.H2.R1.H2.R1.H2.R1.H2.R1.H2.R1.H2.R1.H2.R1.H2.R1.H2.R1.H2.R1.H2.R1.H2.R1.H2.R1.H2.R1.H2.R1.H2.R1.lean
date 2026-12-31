import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Bound the pairs of independent sets across a half-set using crossing neighborhoods. -/

open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ I, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    ∀ (S T U : Finset V), T ⊆ S → U ⊆ Sᶜ → G.IsIndepSet T → G.IsIndepSet U →
      5 * (#T + #(U.filter fun y => Disjoint T (S.filter (G.Adj y)))) < 2 * Fintype.card V

def H2 : Prop :=
 ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](u v:V)(c:G.Coloring (Fin 4)),
 let k {α}:=@Set.ncard α;let n:=Fintype.card V;let e:=k G.edgeSet
 let A:=G.Adj;let N:=G.neighborSet
 let C (f:Sym2 V) x:=∀z∈f.toFinset,¬A x z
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
 (∃S,let s:=#S;let F y:={x∈S|A y x};let b y:=#(F y);let q:=∑x∈S,b x
 let p x y:=let t:=d x+d y;let z:=b x+b y;b x<b y∧z≤ s∧K t∧t+s≤n+z∧c x≠c y
 s=n/2∧n^2<25*q∧(∀y∉S,∀x∈F y,p x y)∧(∀x∈S,#{y∈Sᶜ|x∈F y}=d x-b x)∧
 (∀T⊆S,∀U⊆Sᶜ,G.IsIndepSet T→G.IsIndepSet U→5*(#T+#{y∈U|Disjoint T (F y)})<2*n)∧(∀x∈S,2*b x≤ s)∧∀y∉S,q+b y≤ s*b y∧∀x∈S,b x+(if A x y then 1 else 0)≤b y)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro cover finish V _ _ G _ u v c
  dsimp only
  intro hTF hn hlo hhi hD hm hAlpha hnot3 hnot5 hpair hquad hcub hcomp
    hmin hlow hedge huv hcap htri hcycle hrem hodd hs hb hbudget hover hw hhalf
  obtain ⟨S, hsize, hcost, _, hinside, houtside⟩ := hhalf
  have hdeg (z : V) : (G.neighborSet z).ncard =
      #(S.filter (G.Adj z)) + #((Sᶜ).filter (G.Adj z)) := by
    simp only [← G.coe_neighborFinset, Set.ncard_coe_finset, G.neighborFinset_eq_filter,
      card_filter]
    exact (sum_add_sum_compl S _).symm
  refine finish V G u v c hTF hn hlo hhi hD hm hAlpha hnot3 hnot5 hpair
    hquad hcub hcomp hmin hlow hedge huv hcap htri hcycle hrem hodd hs hb hbudget
    hover ?_ ⟨S, hsize, hcost, ?_, ?_, ?_, hinside, houtside⟩
  · simpa only [Finset.subset_iff, mem_filter, mem_univ, true_and] using hw
  · intro y hy x hx
    obtain ⟨hxS, hyx⟩ := mem_filter.mp hx
    have hxy := hyx.symm
    have hnbr (T : Finset V) : #(T.filter (G.Adj x)) + #(T.filter (G.Adj y)) ≤ #T := by
      have hdisj : Disjoint (T.filter (G.Adj x)) (T.filter (G.Adj y)) := by
        refine disjoint_left.mpr fun z hxz hyz => ?_
        exact (G.isIndepSet_neighborSet_of_triangleFree hTF z)
          (mem_filter.mp hxz).2.symm (mem_filter.mp hyz).2.symm hxy.ne hxy
      rw [← card_union_of_disjoint hdisj]
      exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
    have hsum := hnbr Sᶜ
    rw [card_compl] at hsum
    have hsCard : #S ≤ Fintype.card V := card_le_univ S
    have hswap := (houtside y hy).2 x hxS
    rw [if_pos hxy] at hswap
    refine ⟨hswap, hnbr S, hedge x y hxy, ?_, c.valid hxy⟩
    change (G.neighborSet x).ncard + (G.neighborSet y).ncard + #S ≤
      Fintype.card V + (#(S.filter (G.Adj x)) + #(S.filter (G.Adj y)))
    have hdx := hdeg x
    have hdy := hdeg y
    omega
  · intro x hx
    have hF : ((Sᶜ).filter fun y => x ∈ S.filter (G.Adj y)) =
        (Sᶜ).filter (G.Adj x) := by
      ext y
      simp only [mem_filter, hx, true_and]
      exact and_congr_right fun _ => ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
    change #((Sᶜ).filter fun y => x ∈ S.filter (G.Adj y)) =
      (G.neighborSet x).ncard - #(S.filter (G.Adj x))
    rw [hF, hdeg]
    omega

  · intro T hTS U hUS
    exact cover V G hAlpha S T U hTS hUS

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
