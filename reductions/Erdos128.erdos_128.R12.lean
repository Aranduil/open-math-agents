import FormalConjectures.ErdosProblems.«128»
import Mathlib
/-!
# Balanced dense pair-regular triples, with a robust sparse half
For three equal classes of size m, every cross channel exactly d-regular, triangle-free,
and 11d≥5m, a pair of A-neighbourhoods forces two corresponding AB components.
Use the components as crossed sides, and the two exclusive C groups opposite them.
The still-ambiguous C vertices can be split as evenly as possible in two complementary
assignments. The average internal-edge charge is at most 2m(m−2d); hence one
almost-balanced cut has that cost. Taking its cheaper shore and trimming, if needed,
gives an actual floor-half spanning at most m(m−2d)≤ n²/99.
Even after arbitrary added edges with 4950k≤49n² (and any missing edges),
the actual floor-half satisfies the Erdős 1/50 bound. No spectral cap, parity
assumption, or regularity assumption on the edited graph. No upstream dependency.
This is a sufficient family and an independent reduction, not a proof of unrestricted
Erdős #128 or a first-priority claim. Credit @damred; the induced-edge count follows
the standard formula as used in @ashnewmanjones's earlier reduction.
-/
namespace OMA.R_Erdos128_erdos_128_R12
open Finset SimpleGraph
/- The remaining three-colourable graphs. -/
def H1 : Prop :=
 ∀ (V:Type)[Fintype V](G:SimpleGraph V),G.CliqueFree 3 →
 ¬(∃ (H:SimpleGraph V)(f:V→Fin 3)(m d:ℕ),
  H.CliqueFree 3 ∧ 0< m ∧ 5*m≤11*d ∧ (∀u v,H.Adj u v→f u≠f v) ∧
  (∀i:Fin 3,({v|f v=i}:Set V).ncard=m) ∧
  (∀u:V,∀i:Fin 3,f u≠i→({v|f v=i∧H.Adj u v}:Set V).ncard=d) ∧
  4950*(G.edgeSet\H.edgeSet).ncard≤49*Fintype.card V^2) →
 (∃f:V→Fin 3,∀u v,G.Adj u v→f u≠f v) →
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤ Fintype.card V^2
/- The remaining graphs with no three-colouring. -/
def H2 : Prop :=
 ∀ (V:Type)[Fintype V](G:SimpleGraph V),G.CliqueFree 3 →
 ¬(∃ (H:SimpleGraph V)(f:V→Fin 3)(m d:ℕ),
  H.CliqueFree 3 ∧ 0< m ∧ 5*m≤11*d ∧ (∀u v,H.Adj u v→f u≠f v) ∧
  (∀i:Fin 3,({v|f v=i}:Set V).ncard=m) ∧
  (∀u:V,∀i:Fin 3,f u≠i→({v|f v=i∧H.Adj u v}:Set V).ncard=d) ∧
  4950*(G.edgeSet\H.edgeSet).ncard≤49*Fintype.card V^2) →
 ¬(∃f:V→Fin 3,∀u v,G.Adj u v→f u≠f v) →
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤ Fintype.card V^2
namespace BalancedThreePartition29
open Finset
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma sameDiff {X:Type*}[DecidableEq X](U V:Finset X)(h:U.card=V.card):(U\V).card=(V\U).card:=
 (Finset.card_sdiff_eq_card_sdiff_iff).mpr h
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma diffBound {X:Type*}[Fintype X][DecidableEq X](U V W:Finset X)(m d:ℕ)(hm:Fintype.card X=m)
 (_u:U.card=d)(v:V.card=d)(w:W.card=d)(uw:Disjoint U W)(vw:Disjoint V W):
 (U\V).card≤ m-2*d:=by
 have dis:Disjoint (U∪V) W:=Finset.disjoint_union_left.mpr ⟨uw,vw⟩
 have h:=Finset.card_le_univ ((U∪V)∪W)
 rw[Finset.card_union_of_disjoint dis,hm,w]at h
 have q:=Finset.card_sdiff_add_card U V
 omega
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma diffChain {X:Type*}[DecidableEq X](U V W:Finset X):
 (U\W).card≤(U\V).card+(V\W).card:=by
 have sub:U\W⊆(U\V)∪(V\W):=by intro u hu;by_cases h:u∈V <;> simp_all[Finset.mem_sdiff]
 exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma gap (m d:ℕ)(mp:0< m)(hd:5*m≤11*d)(dh:2*d≤ m):
 (m-2*d)*(m+3*(m-d))< d*(m-d):=by
 have d0:d≤ m:=by omega
 have d1:(2*d:ℕ)≤ m:=dh
 have h : ((m:ℝ)-2*d)*(m+3*(m-d)) < d*(m-d):=by
  have p:(0:ℝ)< m:=by exact_mod_cast mp
  have lo:5*(m:ℝ)≤11*d:=by exact_mod_cast hd
  have hi:2*(d:ℝ)≤ m:=by exact_mod_cast dh
  have q:0≤(11*(d:ℝ)-5*m)*(62*m-7*(11*d-5*m)):=mul_nonneg (by linarith) (by linarith)
  have z:0<(m:ℝ)^2:=sq_pos_of_pos p
  nlinarith only[q,z]
 have h':((↑((m-2*d)*(m+3*(m-d))):ℝ)) < (↑(d*(m-d)):ℝ):=by
  push_cast [Nat.cast_sub d1,Nat.cast_sub d0]
  exact h
 exact_mod_cast h'
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma missingCount (s:A→C→Prop)[DecidableRel s](m d:ℕ)(ca:Fintype.card A=m)
 (col:∀ c,(univ.filter (fun a:A=> s a c)).card=d)(U:Finset C):
 (∑a:A,(U\univ.filter (s a)).card)=U.card*(m-d):=by
 have eq (a:A):U\univ.filter (s a)=U.filter (fun c=>¬s a c):=by ext c;simp
 simp_rw[eq,Finset.card_filter]
 rw[Finset.sum_comm]
 have v(c:C):(∑a:A,if ¬s a c then (1:ℕ) else 0)=m-d:=by
  rw[←Finset.card_filter]
  have h:(univ.filter (fun a:A=>¬s a c))=univ\univ.filter (fun a:A=> s a c):=by ext a;simp
  rw[h,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,ca,col]
 simp_rw[v]
 simp
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma partition (r:A→B→Prop)(s:A→C→Prop)(t:B→C→Prop)[DecidableRel r][DecidableRel s][DecidableRel t]
 (m d:ℕ)(mp:0< m)(ca:Fintype.card A=m)(cb:Fintype.card B=m)(cc:Fintype.card C=m)
 (hd:5*m≤11*d)(ra:∀a,(univ.filter (r a)).card=d)(rb:∀b,(univ.filter (fun a=> r a b)).card=d)
 (sa:∀a,(univ.filter (s a)).card=d)(sc:∀c,(univ.filter (fun a=> s a c)).card=d)
 (tb:∀b,(univ.filter (t b)).card=d)(tri:∀a b c,r a b→s a c→¬t b c):
 2*d≤ m ∧ ∃ (A1:Finset A)(B1:Finset B)(C0 C1:Finset C),
 C0.card=d∧C1.card=d∧(∀a b,r a b→(a∈A1↔b∈B1))∧
 (∀a∈A1,((univ.filter (s a))\C0).card≤ m-2*d)∧
 (∀a∉A1,((univ.filter (s a))\C1).card≤ m-2*d)∧
 (∀b∈B1,((univ.filter (t b))∩C0).card≤ m-2*d)∧
 (∀b∉B1,((univ.filter (t b))∩C1).card≤ m-2*d):=by
 classical
 let AB(a:A):Finset B:=univ.filter (r a)
 let AC(a:A):Finset C:=univ.filter (s a)
 let BC(b:B):Finset C:=univ.filter (t b)
 have dp:0< d:=by omega
 have ap:Nonempty A:=Fintype.card_pos_iff.mp (by omega)
 let a0:A:=Classical.choice ap
 have ex(a:A):∃b:B,r a b:=by
  obtain ⟨b,h⟩:=Finset.card_pos.mp (show 0<(AB a).card from by rw[show (AB a).card=d from ra a];exact dp)
  exact ⟨b,(Finset.mem_filter.mp h).2⟩
 have exb(b:B):∃a:A,r a b:=by
  obtain ⟨a,h⟩:=Finset.card_pos.mp (show 0<(univ.filter (fun a:A=> r a b)).card from by rw[rb];exact dp)
  exact ⟨a,(Finset.mem_filter.mp h).2⟩
 have dis(a:A)(b:B)(h:r a b):Disjoint (AC a) (BC b):=by
  rw[Finset.disjoint_left]
  intro c hc hbc
  exact tri a b c h (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hbc).2
 have dh:2*d≤ m:=by
  obtain ⟨b,h⟩:=ex a0
  have q:=Finset.card_le_univ (AC a0∪BC b)
  rw[Finset.card_union_of_disjoint (dis a0 b h),sa,tb,cc]at q;omega
 refine ⟨dh,?_⟩
 let eps:=m-2*d
 have shared(a a':A)(b:B)(e:r a b)(e':r a' b): (AC a\AC a').card≤ eps:=
  diffBound _ _ _ m d cc (sa a) (sa a') (tb b) (dis a b e) (dis a' b e')
 let C0:=AC a0
 let A1:Finset A:=univ.filter (fun a=>(AB a∩AB a0).Nonempty)
 have hit(a:A):a∈A1↔∃b:B,r a b∧r a0 b:=by
  simp [A1,AB,Finset.Nonempty,Finset.mem_filter]
 have near(a:A)(h:a∈A1):(AC a\C0).card≤ eps:=by
  obtain ⟨b,ab,a0b⟩:=(hit a).mp h
  exact shared a a0 b ab a0b
 have size:d≤ A1.card:=by
  obtain ⟨b,h⟩:=ex a0
  have inc:(univ.filter (fun a:A=> r a b))⊆A1:=fun a ha=>(hit a).mpr ⟨b,(Finset.mem_filter.mp ha).2,h⟩
  have q:=Finset.card_le_card inc;rw[rb]at q;exact q
 have cnt:(∑a:A,(C0\AC a).card)=d*(m-d):=by
  rw[missingCount s m d ca sc,show C0.card=d from sa a0]
 have err0(a:A):(C0\AC a).card=(AC a\C0).card:=sameDiff _ _ (by rw[show C0.card=d from sa a0,show (AC a).card=d from sa a])
 have noall:∃a:A,a∉A1:=by
  by_contra! h
  have l:∑a:A,(C0\AC a).card≤∑_a:A,eps:=sum_le_sum (fun a _=> by rw[err0];exact near a (h a))
  rw[cnt,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ca]at l
  have big:=gap m d mp hd dh
  have le:m*eps≤ eps*(m+3*(m-d)):=by dsimp only[eps];nlinarith only[Nat.zero_le (m-d),Nat.zero_le (m-2*d)]
  exact (not_lt_of_ge l) (lt_of_le_of_lt le big)
 obtain ⟨a2,ha2⟩:=noall
 let C1:=AC a2
 have disB(a:A)(h:a∉A1):Disjoint (AB a) (AB a0):=by
  rw[Finset.disjoint_left]
  intro b ha hb;exact h ((hit a).mpr ⟨b,(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2⟩)
 have near2(a:A)(h:a∉A1):(AC a\C1).card≤ eps:=by
  have sh:(AB a∩AB a2).Nonempty:=by
   by_contra! he
   have u:AB a∩AB a2=∅:=he
   have h₁:Disjoint (AB a) (AB a2):=Finset.disjoint_iff_inter_eq_empty.mpr u
   have h₂:Disjoint (AB a∪AB a2) (AB a0):=Finset.disjoint_union_left.mpr ⟨disB a h,disB a2 ha2⟩
   have b:=Finset.card_le_univ ((AB a∪AB a2)∪AB a0)
   rw[Finset.card_union_of_disjoint h₂,Finset.card_union_of_disjoint h₁,ra,ra,ra,cb]at b
   omega
  obtain ⟨b,hb⟩:=sh
  exact shared a a2 b (Finset.mem_filter.mp (Finset.mem_inter.mp hb).1).2 (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).2
 have nomix(a a':A)(b:B)(a1:a∈A1)(a0':a'∉A1)(ab:r a b)(a'b:r a' b):False:=by
  have sub:C0∪C1⊆((univ\BC b)∪(C0\AC a))∪(C1\AC a'):=by
   intro c hc
   rcases Finset.mem_union.mp hc with h|h
   · by_cases j:c∈AC a
     · have no:c∉BC b:=fun q=> tri a b c ab (Finset.mem_filter.mp j).2 (Finset.mem_filter.mp q).2
       exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (by simp[no]))))
     · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (by simp[h,j]))))
   · by_cases j:c∈AC a'
     · have no:c∉BC b:=fun q=> tri a' b c a'b (Finset.mem_filter.mp j).2 (Finset.mem_filter.mp q).2
       exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (by simp[no]))))
     · exact Finset.mem_union.mpr (Or.inr (by simp[h,j]))
  have uq: (C0∪C1).card≤ m-d+eps+eps:=by
   have u:((univ:Finset C)\BC b).card=m-d:=by rw[Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,cc,tb]
   have q:=Finset.card_le_card sub
   have q1:=Finset.card_union_le ((univ\BC b)∪(C0\AC a)) (C1\AC a')
   have q2:=Finset.card_union_le (univ\BC b) (C0\AC a)
   have e0:(C0\AC a).card≤ eps:=(err0 a).trans_le (near a a1)
   have e1:(C1\AC a').card≤ eps:=(sameDiff _ _ (by rw[show C1.card=d from sa a2,show (AC a').card=d from sa a'])).trans_le (near2 a' a0')
   omega
  have cn:(C1\C0).card≤3*eps:=by
   have e:=Finset.card_sdiff_add_card C1 C0
   rw[Finset.union_comm]at e
   have z:C0.card=d:=sa a0
   omega
  have all(a:A):(C0\AC a).card≤ eps+(if a∉A1 then 3*eps else 0):=by
   rw[err0]
   by_cases h:a∈A1
   · simpa[h]using near a h
   · have z:=diffChain (AC a) C1 C0
     have r:=near2 a h
     simp only[h,not_false_eq_true,if_true]
     omega
  have sum:=sum_le_sum (fun a (_:a∈(univ:Finset A))=> all a)
  rw[cnt,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ca]at sum
  have ec:(∑a:A,if a∉A1 then 3*eps else 0)= (m-A1.card)*(3*eps):=by
   rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
   have e:(univ.filter (fun a:A=> a∉A1))=univ\A1:=by ext a;simp
   rw[e,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,ca]
   norm_num
  rw[ec]at sum
  have le:(m-A1.card)* (3*eps)≤(m-d)*(3*eps):=Nat.mul_le_mul_right _ (by omega)
  have big:=gap m d mp hd dh
  dsimp only[eps]at sum le
  nlinarith only[sum,le,big]
 let B1:Finset B:=univ.filter (fun b=>∃a∈A1,r a b)
 have hitB(b:B):b∈B1↔∃a∈A1,r a b:=by simp[B1]
 have rel(a:A)(b:B)(h:r a b):a∈A1↔b∈B1:=by
  constructor
  · intro j;exact (hitB b).mpr ⟨a,j,h⟩
  · intro j;obtain ⟨a',ha',ab⟩:=(hitB b).mp j
    by_contra k;exact nomix a' a b ha' k ab h
 have errB(a:A)(b:B)(e:r a b)(U:Finset C)(h:(U\AC a).card≤ eps):(BC b∩U).card≤ eps:=by
  have inc:BC b∩U⊆U\AC a:=by
   intro c hc
   obtain ⟨hb,hu⟩:=Finset.mem_inter.mp hc
   exact Finset.mem_sdiff.mpr ⟨hu,fun ha=> tri a b c e (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2⟩
  exact (Finset.card_le_card inc).trans h
 refine ⟨A1,B1,C0,C1,sa a0,sa a2,rel,near,near2,?_,?_⟩
 · intro b h;obtain ⟨a,ha,e⟩:=(hitB b).mp h
   exact errB a b e C0 ((err0 a).trans_le (near a ha))
 · intro b h;obtain ⟨a,e⟩:=exb b
   have ha:a∉A1:=fun j=> h ((rel a b e).mp j)
   exact errB a b e C1 ((sameDiff _ _ (by rw[show C1.card=d from sa a2,show (AC a).card=d from sa a])).trans_le (near2 a ha))
end BalancedThreePartition29
namespace BalancedThreeCut29
open Finset BalancedThreePartition29
variable {A B C:Type*}[Fintype A][Fintype B][Fintype C][DecidableEq A][DecidableEq B][DecidableEq C]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma cardParts {X:Type*}[Fintype X][DecidableEq X](p q:X→Prop)[DecidablePred p][DecidablePred q]:
 (univ.filter (fun x=> p x∧q x)).card+(univ.filter (fun x=> p x∧¬q x)).card=(univ.filter p).card:=by
 classical
 have eq:(univ.filter (fun x=> p x∧q x))∪(univ.filter (fun x=> p x∧¬q x))=univ.filter p:=by ext x;by_cases h:q x <;> simp[h]
 have dis:Disjoint (univ.filter (fun x=> p x∧q x)) (univ.filter (fun x=> p x∧¬q x)):=by
  rw[Finset.disjoint_left];intro x h h';exact (Finset.mem_filter.mp h').2.2 (Finset.mem_filter.mp h).2.2
 rw[←Finset.card_union_of_disjoint dis,eq]
end BalancedThreeCut29
namespace BalancedThreeGraph29
open Finset SimpleGraph
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma twoEdges {V:Type*}[DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V):
 2*(G.induce (S:Set V)).edgeSet.ncard=∑u∈S,(S.filter (G.Adj u)).card:=by
 classical
 have h:(G.induce (S:Set V)).edgeSet.ncard=(G.induce (S:Set V)).edgeFinset.card:=by rw[SimpleGraph.edgeFinset,Set.ncard_eq_toFinset_card']
 rw[h,←SimpleGraph.sum_degrees_eq_twice_card_edges,←Finset.sum_coe_sort S (fun u=>(S.filter (G.Adj u)).card)]
 apply Finset.sum_congr rfl;intro u _
 rw[SimpleGraph.degree,←Finset.card_map (Function.Embedding.subtype (·∈S))]
 congr 1;ext v
 simp only[Finset.mem_map,SimpleGraph.mem_neighborFinset,SimpleGraph.induce_adj,Function.Embedding.coe_subtype,Subtype.exists,Finset.mem_filter]
 constructor
 · rintro ⟨w,hw,hadj,rfl⟩;exact ⟨hw,hadj⟩
 · rintro ⟨hv,hadj⟩;exact ⟨v,hv,hadj,rfl⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma cutSum {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](side:V→Bool):
 let U:Finset V:=univ.filter (fun u=> side u=false)
 (∑u:V,∑v:V,if G.Adj u v∧side u=side v then (1:ℕ) else 0)=
 2*((G.induce (U:Set V)).edgeSet.ncard+(G.induce ((Uᶜ:Finset V):Set V)).edgeSet.ncard):=by
 classical
 intro U
 have inU (u:V):u∈U↔side u=false:=by simp[U]
 have inC (u:V):u∈Uᶜ↔side u=true:=by rw[Finset.mem_compl,inU];cases side u <;> simp
 have row (u:V)(h:u∈U):(∑v:V,if G.Adj u v∧side u=side v then (1:ℕ) else 0)=(U.filter (G.Adj u)).card:=by
  rw[←Finset.card_filter]
  congr 1;ext v
  have j:side u=false:=(inU u).mp h
  simp only[Finset.mem_filter,Finset.mem_univ,true_and,inU,j]
  constructor <;> rintro ⟨h,k⟩
  · exact ⟨k.symm,h⟩
  · exact ⟨k,h.symm⟩
 have row'(u:V)(h:u∈Uᶜ):(∑v:V,if G.Adj u v∧side u=side v then (1:ℕ) else 0)=(Uᶜ.filter (G.Adj u)).card:=by
  rw[←Finset.card_filter]
  congr 1;ext v
  have j:side u=true:=(inC u).mp h
  simp only[Finset.mem_filter,Finset.mem_univ,true_and,inC,j]
  constructor <;> rintro ⟨h,k⟩
  · exact ⟨k.symm,h⟩
  · exact ⟨k,h.symm⟩
 rw[←Finset.sum_add_sum_compl U]
 have a:=sum_congr rfl (fun u hu=> row u hu)
 have b:=sum_congr rfl (fun u hu=> row' u hu)
 rw[a,b,←twoEdges G U,←twoEdges G Uᶜ]
 ring
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma fiberSumNat {V:Type*}[Fintype V](f:V→Fin 3)(g:V→ℕ):
 (∑u:V,g u)=∑i:Fin 3,∑u:{v:V//f v=i},g u.val:=by
 classical
 calc
  _=∑q:(Σ i,{v:V//f v=i}),g q.2.val:=(Equiv.sum_comp (Equiv.sigmaFiberEquiv f) g).symm
  _=_:=Fintype.sum_sigma (fun q:(Σ i,{v:V//f v=i})=> g q.2.val)
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma degreeFiber {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](f:V→Fin 3)(u:V)(i:Fin 3):
 (univ.filter (fun v:{v:V//f v=i}=> G.Adj u v.val)).card=({v|f v=i∧G.Adj u v}:Set V).ncard:=by
 classical
 let e:{v:{v:V//f v=i}//G.Adj u v.val}≃{v:V//f v=i∧G.Adj u v}:=
  ⟨fun v=>⟨v.val.val,v.val.property,v.property⟩,fun v=>⟨⟨v.val,v.property.1⟩,v.property.2⟩,fun _=> rfl,fun _=> rfl⟩
 have h:=Fintype.card_congr e
 rw[Fintype.card_subtype]at h
 rw[h,←Nat.card_eq_fintype_card]
 exact Nat.card_coe_set_eq _
end BalancedThreeGraph29
namespace BalancedThreeEven29
open Finset BalancedThreePartition29 BalancedThreeCut29
variable {A B C:Type*}[Fintype A][Fintype B][Fintype C][DecidableEq A][DecidableEq B][DecidableEq C]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma balancedCut (r:A→B→Prop) (s:A→C→Prop)(t:B→C→Prop)[DecidableRel r][DecidableRel s][DecidableRel t]
 (m d:ℕ)(mp:0< m)(ca:Fintype.card A=m)(cb:Fintype.card B=m)(cc:Fintype.card C=m)
 (hd:5*m≤11*d)(ra:∀a,(univ.filter (r a)).card=d)(rb:∀b,(univ.filter (fun a=> r a b)).card=d)
 (sa:∀a,(univ.filter (s a)).card=d)(sc:∀c,(univ.filter (fun a=> s a c)).card=d)
 (tb:∀b,(univ.filter (t b)).card=d)(tc:∀c,(univ.filter (fun b=> t b c)).card=d)
 (tri:∀a b c,r a b→s a c→¬t b c):
 ∃ x:A→Bool,∃y:B→Bool,∃z:C→Bool,
 (∀a b,r a b→x a≠y b) ∧
 (univ.filter (fun a:A=> x a=false)).card+(univ.filter (fun b:B=> y b=false)).card=m ∧
 m/2≤(univ.filter (fun c:C=> z c=false)).card ∧
 (univ.filter (fun c:C=> z c=false)).card≤(m+1)/2 ∧
 (∑a:A,∑c:C,if s a c∧x a=z c then (1:ℕ) else 0)+
 (∑b:B,∑c:C,if t b c∧y b=z c then (1:ℕ) else 0)≤2*m*(m-2*d):=by
 classical
 obtain ⟨dh,A1,B1,C0,C1,h0,h1,rel,ea0,ea1,eb0,eb1⟩:=partition r s t m d mp ca cb cc hd ra rb sa sc tb tri
 let x (a:A):Bool:=decide (a∉A1)
 let y (b:B):Bool:=decide (b∈B1)
 let EA (c:C):ℕ:=(univ.filter (fun a:A=> s a c∧(if a∈A1 then c∉C0 else c∉C1))).card
 let EB (c:C):ℕ:=(univ.filter (fun b:B=> t b c∧(if b∈B1 then c∈C0 else c∈C1))).card
 let LC (c:C):ℕ:=(univ.filter (fun a:A=> s a c∧a∈A1)).card+(univ.filter (fun b:B=> t b c∧b∉B1)).card
 let RC (c:C):ℕ:=(univ.filter (fun a:A=> s a c∧a∉A1)).card+(univ.filter (fun b:B=> t b c∧b∈B1)).card
 have rab (a:A)(b:B)(h:r a b):x a≠y b:=by
  by_cases a1:a∈A1
  · have b1: b∈B1:=(rel a b h).mp a1
    simp[x,y,a1,b1]
  · have b1:b∉B1:=fun j=> a1 ((rel a b h).mpr j)
    simp[x,y,a1,b1]
 have raerr (a:A):(univ.filter (fun c:C=> s a c∧(if a∈A1 then c∉C0 else c∉C1))).card≤ m-2*d:=by
  by_cases h:a∈A1
  · have eq:univ.filter (fun c:C=> s a c∧(if a∈A1 then c∉C0 else c∉C1))=(univ.filter (s a))\C0:=by ext c;simp[h]
    rw[eq];exact ea0 a h
  · have eq:univ.filter (fun c:C=> s a c∧(if a∈A1 then c∉C0 else c∉C1))=(univ.filter (s a))\C1:=by ext c;simp[h]
    rw[eq];exact ea1 a h
 have rberr (b:B):(univ.filter (fun c:C=> t b c∧(if b∈B1 then c∈C0 else c∈C1))).card≤ m-2*d:=by
  by_cases h:b∈B1
  · have eq:univ.filter (fun c:C=> t b c∧(if b∈B1 then c∈C0 else c∈C1))=(univ.filter (t b))∩C0:=by ext c;simp[h]
    rw[eq];exact eb0 b h
  · have eq:univ.filter (fun c:C=> t b c∧(if b∈B1 then c∈C0 else c∈C1))=(univ.filter (t b))∩C1:=by ext c;simp[h]
    rw[eq];exact eb1 b h
 have sea:(∑c:C,EA c)≤ m*(m-2*d):=by
  dsimp only[EA]
  simp_rw[Finset.card_filter]
  rw[Finset.sum_comm]
  simp_rw[←Finset.card_filter]
  have q:=sum_le_sum (fun a (_:a∈(univ:Finset A))=> raerr a)
  rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ca]at q
  exact q
 have seb:(∑c:C,EB c)≤ m*(m-2*d):=by
  dsimp only[EB]
  simp_rw[Finset.card_filter]
  rw[Finset.sum_comm]
  simp_rw[←Finset.card_filter]
  have q:=sum_le_sum (fun b (_:b∈(univ:Finset B))=> rberr b)
  rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cb]at q
  exact q
 have lr (c:C):LC c+RC c=2*d:=by
  have p:=cardParts (fun a:A=> s a c) (fun a=> a∈A1)
  have q:=cardParts (fun b:B=> t b c) (fun b=> b∈B1)
  rw[sc]at p;rw[tc]at q
  dsimp only[LC,RC];omega
 -- All AB edges respect the two paired components, so their two sides have equal size.
 have acard : A1.card=B1.card:=by
  have q:(∑a∈A1,(univ.filter (r a)).card)=∑b∈B1,(univ.filter (fun a:A=> r a b)).card:=by
   have e (a:A)(ha:a∈A1):univ.filter (r a)=B1.filter (r a):=by
    ext b; constructor
    · intro h
      exact mem_filter.mpr ⟨(rel a b (mem_filter.mp h).2).mp ha,(mem_filter.mp h).2⟩
    · intro h;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
   have e' (b:B)(hb:b∈B1):univ.filter (fun a:A=> r a b)=A1.filter (fun a:A=> r a b):=by
    ext a;constructor
    · intro h;exact mem_filter.mpr ⟨(rel a b (mem_filter.mp h).2).mpr hb,(mem_filter.mp h).2⟩
    · intro h;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
   rw[sum_congr rfl (fun a ha=> congrArg Finset.card (e a ha)),sum_congr rfl (fun b hb=> congrArg Finset.card (e' b hb))]
   simp_rw[Finset.card_filter]
   exact Finset.sum_comm
  simp_rw[ra,rb]at q
  rw[Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]at q
  have pos:d>0:=by omega
  change A1.card*d=B1.card*d at q
  exact Nat.eq_of_mul_eq_mul_right pos q
 have absize:(univ.filter (fun a:A=> x a=false)).card+(univ.filter (fun b:B=> y b=false)).card=m:=by
  have p:univ.filter (fun a:A=> x a=false)=A1:=by ext a;simp[x]
  have q:univ.filter (fun b:B=> y b=false)=B1ᶜ:=by ext b;simp[y]
  rw[p,q,Finset.card_compl,cb,acard]
  have h:=card_le_univ B1;rw[cb]at h;omega
 let L:=C1\C0
 let R:=C0\C1
 let X:Finset C:=(L∪R)ᶜ
 have dis:Disjoint L R:=by
  rw[Finset.disjoint_left];intro c l r
  exact (mem_sdiff.mp l).2 (mem_sdiff.mp r).1
 have lrsize:L.card=R.card:=sameDiff _ _ (h1.trans h0.symm)
 have xsize:X.card=m-(L.card+R.card):=by
  dsimp only[X];rw[card_compl,cc,card_union_of_disjoint dis]
 have lrsz:L.card+R.card≤ m:=by
  have h:=card_le_univ (L∪R)
  rw[card_union_of_disjoint dis,cc]at h;exact h
 obtain ⟨K,kSub,kCard⟩:=Finset.exists_subset_card_eq (s:=X) (n:=X.card/2) (by omega)
 let U:=L∪K
 let U':=L∪(X\K)
 have ld:Disjoint L X:=by
  rw[Finset.disjoint_left];intro c l j
  exact (mem_compl.mp j) (mem_union.mpr (Or.inl l))
 have uk:U.card=L.card+K.card:=card_union_of_disjoint (ld.mono_right kSub)
 have uk':U'.card=L.card+(X.card-K.card):=by
  rw[show U'=L∪(X\K) from rfl,card_union_of_disjoint (ld.mono_right sdiff_subset),card_sdiff_of_subset kSub]
 have uLow:m/2≤ U.card:=by omega
 have uHigh:U.card≤(m+1)/2:=by omega
 have uLow':m/2≤ U'.card:=by omega
 have uHigh':U'.card≤(m+1)/2:=by omega
 let z (c:C):Bool:=decide (c∉U)
 let z' (c:C):Bool:=decide (c∉U')
 have zsize:(univ.filter (fun c:C=> z c=false)).card=U.card:=by
  congr 1;ext c;simp[z]
 have zsize':(univ.filter (fun c:C=> z' c=false)).card=U'.card:=by
  congr 1;ext c;simp[z']
 let price (z:C→Bool)(c:C):ℕ:=if z c then RC c else LC c
 let pay (z:C→Bool):ℕ:=(∑a:A,∑c:C,if s a c∧x a=z c then (1:ℕ) else 0)+(∑b:B,∑c:C,if t b c∧y b=z c then (1:ℕ) else 0)
 have cost (z:C→Bool)(c:C):(∑a:A,if s a c∧x a=z c then (1:ℕ) else 0)+(∑b:B,if t b c∧y b=z c then (1:ℕ) else 0)=price z c:=by
  rw[←Finset.card_filter,←Finset.card_filter]
  cases hc:z c with
  | false=> simp[x,y,LC,price,hc]
  | true=> simp[x,y,RC,price,hc]
 have pays (z:C→Bool):pay z=∑c:C,price z c:=by
  dsimp only[pay]
  have a:(∑a:A,∑c:C,if s a c∧x a=z c then (1:ℕ) else 0)=∑c:C,∑a:A,if s a c∧x a=z c then (1:ℕ) else 0:=Finset.sum_comm
  have b:(∑b:B,∑c:C,if t b c∧y b=z c then (1:ℕ) else 0)=∑c:C,∑b:B,if t b c∧y b=z c then (1:ℕ) else 0:=Finset.sum_comm
  rw[a,b]
  exact Finset.sum_add_distrib.symm.trans (sum_congr rfl (fun c _=> cost z c))
 have both (c:C):price z c+price z' c≤2*(EA c+EB c):=by
  by_cases h0:c∈C0 <;> by_cases h1:c∈C1
  · have hx:c∈X:=by simp[X,L,R,h0,h1]
    have eq:EB c=d:=by dsimp only[EB];simp[h0,h1,tc]
    have sum:=lr c
    by_cases h:c∈K
    · have hL:c∉L:=by simp[L,h0]
      simp[price,z,z',U,U',h,hL,hx]
      omega
    · have hL:c∉L:=by simp[L,h0]
      simp[price,z,z',U,U',h,hL,hx]
      omega
  · have hx:c∉X:=by simp[X,L,R,h0,h1]
    have hk:c∉K:=fun h=> hx (kSub h)
    have hL:c∉L:=by simp[L,h0,h1]
    have eq:EA c+EB c=RC c:=by dsimp only[EA,EB,RC];simp[h0,h1]
    simp[price,z,z',U,U',hL,hx,hk,eq]
    omega
  · have hL:c∈L:=by simp[L,h0,h1]
    have eq:EA c+EB c=LC c:=by dsimp only[EA,EB,LC];simp[h0,h1]
    simp[price,z,z',U,U',hL,eq]
    omega
  · have hx:c∈X:=by simp[X,L,R,h0,h1]
    have eq:EA c=d:=by dsimp only[EA];simp[h0,h1,sc]
    have sum:=lr c
    by_cases h:c∈K
    · have hL:c∉L:=by simp[L,h1]
      simp[price,z,z',U,U',h,hL,hx]
      omega
    · have hL:c∉L:=by simp[L,h1]
      simp[price,z,z',U,U',h,hL,hx]
      omega
 have total:pay z+pay z'≤4*m*(m-2*d):=by
  rw[pays,pays]
  calc
   _ = (∑c:C,(price z c+price z' c)) :=Finset.sum_add_distrib.symm
   _ ≤ (∑c:C,2*(EA c+EB c)) :=sum_le_sum (fun c _=> both c)
   _=2*((∑c:C,EA c)+(∑c:C,EB c)):=by rw[←Finset.mul_sum,Finset.sum_add_distrib]
   _≤2*(m*(m-2*d)+m*(m-2*d)):=Nat.mul_le_mul_left _ (Nat.add_le_add sea seb)
   _=_:=by ring
 by_cases h:pay z≤2*m*(m-2*d)
 · exact ⟨x,y,z,rab,absize,by rw[zsize];exact uLow,by rw[zsize];exact uHigh,h⟩
 · have q:pay z'≤2*m*(m-2*d):=by
    have e:4*m*(m-2*d)=2*(2*m*(m-2*d)):=by ring
    rw[e]at total;omega
   exact ⟨x,y,z',rab,absize,by rw[zsize'];exact uLow',by rw[zsize'];exact uHigh',q⟩
end BalancedThreeEven29
namespace BalancedThreeEvenGraph29
open Finset SimpleGraph BalancedThreeGraph29
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma balancedCut {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (tri:G.CliqueFree 3)(f:V→Fin 3)(m d:ℕ)(mp:0< m)(hd:5*m≤11*d)
 (proper:∀u v,G.Adj u v→f u≠f v)(sz:∀i:Fin 3,({v|f v=i}:Set V).ncard=m)
 (reg:∀u:V,∀i:Fin 3,f u≠i→({v|f v=i∧G.Adj u v}:Set V).ncard=d):
 ∃ side:V→Bool,
 let U:Finset V:=univ.filter (fun u=> side u=false)
 Fintype.card V/2≤ U.card ∧ Fintype.card V/2≤ Uᶜ.card ∧
 99*((G.induce (U:Set V)).edgeSet.ncard+(G.induce ((Uᶜ:Finset V):Set V)).edgeSet.ncard)≤2*Fintype.card V^2:=by
 classical
 let Fib (i:Fin 3):Type:={v:V//f v=i}
 let A:=Fib 0
 let B:=Fib 1
 let C:=Fib 2
 have cs (i:Fin 3):Fintype.card (Fib i)=m:=by
  have h:Fintype.card (Fib i)=({v|f v=i}:Set V).ncard:=by rw[←Nat.card_eq_fintype_card];exact Nat.card_coe_set_eq _
  exact h.trans (sz i)
 let r (a:A)(b:B):Prop:=G.Adj a.val b.val
 let s (a:A)(c:C):Prop:=G.Adj a.val c.val
 let t (b:B)(c:C):Prop:=G.Adj b.val c.val
 have row (i j:Fin 3)(ne:i≠j)(u:Fib i):(univ.filter (fun v:Fib j=> G.Adj u.val v.val)).card=d:=
  (degreeFiber G f u.val j).trans (reg u.val j (by rw[u.property];exact ne))
 have ra (a:A):(univ.filter (r a)).card=d:=row 0 1 (by decide) a
 have sa (a:A):(univ.filter (s a)).card=d:=row 0 2 (by decide) a
 have tb (b:B):(univ.filter (t b)).card=d:=row 1 2 (by decide) b
 have rb (b:B):(univ.filter (fun a:A=> r a b)).card=d:=by
  have e:(univ.filter (fun a:A=> r a b))=univ.filter (fun a:A=> G.Adj b.val a.val):=by ext a;simp only[r,Finset.mem_filter,Finset.mem_univ,true_and];exact G.adj_comm _ _
  rw[e];exact row 1 0 (by decide) b
 have sc (c:C):(univ.filter (fun a:A=> s a c)).card=d:=by
  have e:(univ.filter (fun a:A=> s a c))=univ.filter (fun a:A=> G.Adj c.val a.val):=by ext a;simp only[s,Finset.mem_filter,Finset.mem_univ,true_and];exact G.adj_comm _ _
  rw[e];exact row 2 0 (by decide) c
 have tc (c:C):(univ.filter (fun b:B=> t b c)).card=d:=by
  have e:(univ.filter (fun b:B=> t b c))=univ.filter (fun b:B=> G.Adj c.val b.val):=by ext b;simp only[t,Finset.mem_filter,Finset.mem_univ,true_and];exact G.adj_comm _ _
  rw[e];exact row 2 1 (by decide) c
 have tf (a:A)(b:B)(c:C)(ab:r a b)(ac:s a c):¬t b c:=fun bc=> tri {a.val,b.val,c.val} (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
 obtain ⟨x,y,z,ab0,bals,clow,chigh,pay⟩:=BalancedThreeEven29.balancedCut r s t m d mp (cs 0) (cs 1) (cs 2) hd ra rb sa sc tb tc tf
 let side (u:V):Bool:=if h:f u=0 then x ⟨u,h⟩ else if h':f u=1 then y ⟨u,h'⟩ else z ⟨u,by omega⟩
 have sx (a:A):side a.val=x a:=by simp[side,a.property]
 have sy (b:B):side b.val=y b:=by simp[side,b.property]
 have sz'(c:C):side c.val=z c:=by simp[side,c.property]
 let E (i j:Fin 3):ℕ:=∑u:Fib i,∑v:Fib j,if G.Adj u.val v.val∧side u.val=side v.val then 1 else 0
 have diag (i:Fin 3):E i i=0:=by
  apply sum_eq_zero;intro u _;apply sum_eq_zero;intro v _
  have ne:¬G.Adj u.val v.val:=fun h=> proper _ _ h (u.property.trans v.property.symm)
  simp[ne]
 have es (i j:Fin 3):E i j=E j i:=by
  dsimp only[E];rw[sum_comm];apply sum_congr rfl;intro v _;apply sum_congr rfl;intro u _
  by_cases hu:G.Adj u.val v.val
  · simp only[hu,hu.symm,true_and]
    congr 1;exact propext eq_comm
  · simp[hu,show ¬G.Adj v.val u.val from fun h=> hu h.symm]
 have ab:E 0 1=0:=by
  apply sum_eq_zero;intro a _;apply sum_eq_zero;intro b _
  rw[sx a,sy b]
  have no:¬(G.Adj a.val b.val∧x a=y b):=fun h=> ab0 a b h.1 h.2
  simp[no]
 have p:E 0 2+E 1 2≤2*m*(m-2*d):=by
  dsimp only[E];simp_rw[sx,sy,sz']
  exact pay
 have hsum:(∑u:V,∑v:V,if G.Adj u v∧side u=side v then (1:ℕ) else 0)=∑i:Fin 3,∑j:Fin 3,E i j:=by
  rw[fiberSumNat f];apply sum_congr rfl;intro i _
  simp_rw[fiberSumNat f (fun v=> if G.Adj _ v∧_ then (1:ℕ) else 0)]
  rw[sum_comm]
 have hsum':(∑u:V,∑v:V,if G.Adj u v∧side u=side v then (1:ℕ) else 0)=2*(E 0 2+E 1 2):=by
  rw[hsum];simp only[Fin.sum_univ_three,diag,ab,es 1 0,es 2 0,es 2 1,add_zero,zero_add];ring
 let U:Finset V:=univ.filter (fun u=> side u=false)
 have cut:=cutSum G side
 change (∑u:V,∑v:V,if G.Adj u v∧side u=side v then (1:ℕ) else 0)=2*((G.induce (U:Set V)).edgeSet.ncard+(G.induce ((Uᶜ:Finset V):Set V)).edgeSet.ncard)at cut
 rw[hsum']at cut
 have e:(G.induce (U:Set V)).edgeSet.ncard+(G.induce ((Uᶜ:Finset V):Set V)).edgeSet.ncard≤2*m*(m-2*d):=by omega
 have N:Fintype.card V=3*m:=by
  have q:=fiberSumNat f (fun _=>1)
  simp only[Fin.sum_univ_three,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]at q
  change Fintype.card V=Fintype.card (Fib 0)+Fintype.card (Fib 1)+Fintype.card (Fib 2)at q
  rw[cs,cs,cs]at q;omega
 have q:11*(m-2*d)≤ m:=by omega
 have usize:U.card=m+(univ.filter (fun c:C=> z c=false)).card:=by
  dsimp only[U]
  rw[Finset.card_filter,fiberSumNat f,Fin.sum_univ_three]
  change ((∑a:A,if side a.val=false then (1:ℕ) else 0)+(∑b:B,if side b.val=false then (1:ℕ) else 0))+(∑c:C,if side c.val=false then (1:ℕ) else 0)=_
  simp_rw[sx,sy,sz',←Finset.card_filter]
  rw[bals]
 have lo:Fintype.card V/2≤ U.card:=by omega
 have hi:Fintype.card V/2≤ Uᶜ.card:=by rw[Finset.card_compl];omega
 refine ⟨side,lo,hi,?_⟩
 change 99*((G.induce (U:Set V)).edgeSet.ncard+(G.induce ((Uᶜ:Finset V):Set V)).edgeSet.ncard)≤2*Fintype.card V^2
 rw[N]
 calc
  _≤99*(2*m*(m-2*d)):=Nat.mul_le_mul_left 99 e
  _=18*m*(11*(m-2*d)):=by ring
  _≤18*m*m:=Nat.mul_le_mul_left _ q
  _=_:=by ring
end BalancedThreeEvenGraph29
namespace LocalRootEdit29
open Finset SimpleGraph
variable {V:Type}[Fintype V][DecidableEq V]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem induceLE(G:SimpleGraph V)(S:Finset V):
 (G.induce (S:Set V)).edgeSet.ncard≤ G.edgeSet.ncard:=by
 classical
 let _ : Fintype (↑(S:Set V)):=Subtype.fintype (·∈(S:Set V))
 have h:=congrArg Finset.card (SimpleGraph.map_edgeFinset_induce (s:=(S:Set V)) (G:=G))
 rw[card_map]at h
 have le:((G.induce (S:Set V)).edgeFinset).card≤ G.edgeFinset.card:=h.le.trans (card_le_card inter_subset_left)
 simpa only[SimpleGraph.edgeFinset,Set.ncard_eq_toFinset_card'] using le

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem edgeDifference(G H:SimpleGraph V)(S:Finset V):
 (G.induce (S:Set V)).edgeSet.ncard≤(H.induce (S:Set V)).edgeSet.ncard+(G.edgeSet\H.edgeSet).ncard:=by
 classical
 let J:=G\H
 have le:G.induce (S:Set V)≤ H.induce (S:Set V)⊔J.induce (S:Set V):=by
  intro u v h
  change H.Adj u.val v.val∨J.Adj u.val v.val
  by_cases a:H.Adj u.val v.val
  · exact Or.inl a
  · exact Or.inr ⟨h,a⟩
 have sub:=SimpleGraph.edgeSet_mono le
 rw[edgeSet_sup]at sub
 have hb:=Set.ncard_le_ncard sub (Set.toFinite _)
 have h2:((H.induce (S:Set V)).edgeSet∪(J.induce (S:Set V)).edgeSet).ncard≤
   (H.induce (S:Set V)).edgeSet.ncard+(J.induce (S:Set V)).edgeSet.ncard:=Set.ncard_union_le _ _
 have z:=induceLE J S
 rw[show J.edgeSet=G.edgeSet\H.edgeSet from edgeSet_sdiff G H]at z
 omega

end LocalRootEdit29
namespace BalancedThreeDirect29
open Finset SimpleGraph BalancedThreeEvenGraph29 BalancedThreeGraph29
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma subEdges {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)(S T:Finset V)(sub:S⊆T):
 (G.induce (S:Set V)).edgeSet.ncard≤(G.induce (T:Set V)).edgeSet.ncard:=by
 classical
 have a:=twoEdges G S
 have b:=twoEdges G T
 have q:(∑u∈S,(S.filter (G.Adj u)).card)≤∑u∈S,(T.filter (G.Adj u)).card:=
  sum_le_sum (fun u _=> card_le_card (filter_subset_filter _ sub))
 have r:(∑u∈S,(T.filter (G.Adj u)).card)≤∑u∈T,(T.filter (G.Adj u)).card:=
  Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=> Nat.zero_le _)
 omega
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma sparse {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)(tri:G.CliqueFree 3)
 (f:V→Fin 3)(m d:ℕ)(mp:0< m)(hd:5*m≤ 11*d)
 (proper:∀u v,G.Adj u v→f u≠f v)(sz:∀i:Fin 3,({v|f v=i}:Set V).ncard=m)
 (reg:∀u:V,∀i:Fin 3,f u≠i→({v|f v=i∧G.Adj u v}:Set V).ncard=d):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 99*(G.induce (T:Set V)).edgeSet.ncard≤ Fintype.card V^2:=by
 classical
 obtain ⟨side,lo,hi,cost⟩:=balancedCut G tri f m d mp hd proper sz reg
 let U:Finset V:=univ.filter (fun u=> side u=false)
 change Fintype.card V/2≤ U.card at lo
 change Fintype.card V/2≤ Uᶜ.card at hi
 change 99*((G.induce (U:Set V)).edgeSet.ncard+(G.induce ((Uᶜ:Finset V):Set V)).edgeSet.ncard)≤2*Fintype.card V^2 at cost
 by_cases h:(G.induce (U:Set V)).edgeSet.ncard≤(G.induce ((Uᶜ:Finset V):Set V)).edgeSet.ncard
 · obtain ⟨T,sub,card⟩:=Finset.exists_subset_card_eq lo
   have q:=subEdges G T U sub
   exact ⟨T,card,by omega⟩
 · obtain ⟨T,sub,card⟩:=Finset.exists_subset_card_eq hi
   have q:=subEdges G T Uᶜ sub
   exact ⟨T,card,by omega⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma robust {V:Type}[Fintype V][DecidableEq V](G H:SimpleGraph V)(tri:H.CliqueFree 3)
 (f:V→Fin 3)(m d:ℕ)(mp:0< m)(hd:5*m≤ 11*d)
 (proper:∀u v,H.Adj u v→f u≠f v)(sz:∀i:Fin 3,({v|f v=i}:Set V).ncard=m)
 (reg:∀u:V,∀i:Fin 3,f u≠i→({v|f v=i∧H.Adj u v}:Set V).ncard=d)
 (err:4950*(G.edgeSet\H.edgeSet).ncard≤49*Fintype.card V^2):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤ Fintype.card V^2:=by
 classical
 obtain ⟨T,ht,cost⟩:=sparse H tri f m d mp hd proper sz reg
 have q:=LocalRootEdit29.edgeDifference G H T
 exact ⟨T,ht,by omega⟩
end BalancedThreeDirect29
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → type_of% @Erdos128.erdos_128 :=by
 intro colored other V _ G bad tri
 classical
 have finish (sol:∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤ Fintype.card V^2):False:=by
  obtain ⟨T,sz,pay⟩:=sol
  exact (not_lt_of_ge pay) (bad (T:Set V) (by rw[Set.ncard_coe_finset,sz];omega))
 by_cases h:(∃ (H:SimpleGraph V)(f:V→Fin 3)(m d:ℕ),
  H.CliqueFree 3 ∧ 0< m ∧ 5*m≤11*d ∧ (∀u v,H.Adj u v→f u≠f v) ∧
  (∀i:Fin 3,({v|f v=i}:Set V).ncard=m) ∧
  (∀u:V,∀i:Fin 3,f u≠i→({v|f v=i∧H.Adj u v}:Set V).ncard=d) ∧
  4950*(G.edgeSet\H.edgeSet).ncard≤49*Fintype.card V^2)
 · obtain ⟨H,f,m,d,tr,pos,hd,proper,sz,reg,err⟩:=h
   exact finish (BalancedThreeDirect29.robust G H tr f m d pos hd proper sz reg err)
 by_cases k:(∃f:V→Fin 3,∀u v,G.Adj u v→f u≠f v)
 · exact finish (colored V G tri h k)
 · exact finish (other V G tri h k)
end OMA.R_Erdos128_erdos_128_R12
