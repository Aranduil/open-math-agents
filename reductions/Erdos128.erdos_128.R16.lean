import FormalConjectures.ErdosProblems.«128»
import Mathlib
/-!
# Large independent sets must dominate more than a half.
If a triangle-free graph has an independent set I with 23|I|≥5n and
at most n/2 neighbours, take I and fill to a half from its antineighbourhood.
The new vertices induce at most (13n/46)^2/4<n²/50 edges by Mantel.
The two unresolved cases split at 5n/23. No claim to resolve the conjecture.
Edge-count identity and independent-union lemma inlined from merged R2,
credit @iskamag (Apache-2.0, copyright 2026 Guillaume Baud/contributors).
-/
namespace OMA.R_Erdos128_erdos_128_R16
open Finset SimpleGraph
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
  (∀ I : Set V, G.IsIndepSet I → 23*I.ncard < 5*Fintype.card V) →
  ∃ S : Set V, 2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
  (∃ I : Set V, G.IsIndepSet I ∧ 5*Fintype.card V≤23*I.ncard) →
  (∀ I : Set V, G.IsIndepSet I → 5*Fintype.card V≤23*I.ncard →
    Fintype.card V < 2*({v|∃u∈I,G.Adj u v}:Set V).ncard) →
  ∃ S : Set V, 2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2
namespace LargeAnti16
lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

/-- Directed edge count in a union of a disjoint independent set I and a set S. -/
lemma sum_adj_union_indep {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I S : Finset V}
    (hdisj : Disjoint I S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    ∑ u ∈ I ∪ S, #((I ∪ S).filter (G.Adj u)) =
      2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  rw [Finset.sum_union hdisj]
  have hfilter : ∀ u, #((I ∪ S).filter (G.Adj u)) = #(I.filter (G.Adj u)) + #(S.filter (G.Adj u)) := by
    intro u
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  simp_rw [hfilter, Finset.sum_add_distrib]
  have hII : ∑ u ∈ I, #(I.filter (G.Adj u)) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv
    exact hI u hu v hv
  have hIS : ∑ u ∈ I, #(S.filter (G.Adj u)) = ∑ w ∈ S, #(I.filter (G.Adj w)) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro u _
    simp [G.adj_comm]
  omega


lemma mantle {V : Type} [Fintype V] (G : SimpleGraph V) (tri : G.CliqueFree 3) :
  4*G.edgeSet.ncard≤(Fintype.card V)^2 := by
 classical
 have h:=SimpleGraph.CliqueFree.card_edgeFinset_le (r:=2) tri
 change G.edgeFinset.card≤((Fintype.card V)^2-(Fintype.card V%2)^2)*(2-1)/(2*2)+(Fintype.card V%2).choose 2 at h
 have hm:Fintype.card V%2<2:=Nat.mod_lt _ (by decide)
 have hz:(Fintype.card V%2).choose 2=0:=Nat.choose_eq_zero_of_lt hm
 rw[hz]at h
 simp only[Nat.reduceSub,Nat.reduceMul,mul_one,add_zero]at h
 rw[SimpleGraph.edgeFinset,←Set.ncard_eq_toFinset_card']at h
 omega

theorem neighbour {V : Type} [Fintype V] (G : SimpleGraph V) (tri : G.CliqueFree 3)
 (bad : ∀S:Set V,2*S.ncard+1≥Fintype.card V→50*(G.induce S).edgeSet.ncard>(Fintype.card V)^2)
 (I:Set V)(ind:G.IsIndepSet I)(large:5*Fintype.card V≤23*I.ncard):
 Fintype.card V<2*({v|∃u∈I,G.Adj u v}:Set V).ncard:=by
 classical
 let A:=I.toFinset
 let N:=({v|∃u∈I,G.Adj u v}:Set V).toFinset
 have ac:A.card=I.ncard:=by simp[A,Set.ncard_eq_toFinset_card']
 have nc:N.card=({v|∃u∈I,G.Adj u v}:Set V).ncard:=by simp[N,Set.ncard_eq_toFinset_card']
 have ae:(A:Set V)=I:=by simp[A]
 have ai:∀u∈A,∀v∈A,¬G.Adj u v:=by
  intro u hu v hv e
  have ui:u∈I:=by simpa[A] using hu
  have vi:v∈I:=by simpa[A] using hv
  exact ind ui vi (G.ne_of_adj e) e
 have zq:(G.induce (A:Set V)).edgeSet.ncard=0:=by
  have h:=two_mul_induce_edgeSet_ncard G A
  have z:(∑u∈A,(A.filter (G.Adj u)).card)=0:=by
   apply sum_eq_zero;intro u hu
   rw[card_eq_zero,filter_eq_empty_iff]
   intro v hv;exact ai u hu v hv
  omega
 have sm:2*A.card+1<Fintype.card V:=by
  by_contra! h
  have f:=bad (A:Set V) (by simpa using h)
  omega
 by_contra! b
 have na:2*N.card≤Fintype.card V:=by omega
 have dis:Disjoint A N:=by
  rw[Finset.disjoint_left];intro v va vn
  have dd:∃u∈I,G.Adj u v:=by simpa[N] using vn
  obtain ⟨u,ui,ed⟩:=dd
  exact ai u (by simpa[A]using ui) v va ed
 let R:=univ\(A∪N)
 have rc:R.card=Fintype.card V-(A.card+N.card):=by
  unfold R;rw[card_sdiff_of_subset (subset_univ _),card_union_of_disjoint dis,card_univ]
 let t:=Fintype.card V/2-A.card
 have tr:t≤R.card:=by dsimp only[t];omega
 obtain ⟨B,br,bc⟩:=exists_subset_card_eq tr
 have dab:Disjoint A B:=by
  rw[Finset.disjoint_left];intro v va vb
  have h:=mem_sdiff.mp (br vb)
  exact h.2 (mem_union_left N va)
 have ant:∀u∈A,∀v∈B,¬G.Adj u v:=by
  intro u ua v vb e
  have ui:u∈I:=by simpa[A]using ua
  have vn:v∈N:=by simpa[N]using (show ∃u∈I,G.Adj u v from ⟨u,ui,e⟩)
  exact (mem_sdiff.mp (br vb)).2 (mem_union_right A vn)
 have q:=sum_adj_union_indep G dab ai
 have zz:(∑v∈B,(A.filter (G.Adj v)).card)=0:=by
  apply sum_eq_zero;intro v vb
  rw[card_eq_zero,filter_eq_empty_iff]
  intro u ua e;exact ant u ua v vb e.symm
 have du:=two_mul_induce_edgeSet_ncard G (A∪B)
 have db:=two_mul_induce_edgeSet_ncard G B
 have eq:(G.induce ((A∪B:Finset V):Set V)).edgeSet.ncard=(G.induce (B:Set V)).edgeSet.ncard:=by omega
 have triB:(G.induce (B:Set V)).CliqueFree 3:=by
  intro S hs
  obtain ⟨a,b,c,ab,ac,bc,_⟩:=is3Clique_iff.mp hs
  exact tri {a.val,b.val,c.val} (is3Clique_iff.mpr ⟨a.val,b.val,c.val,ab,ac,bc,rfl⟩)
 have m:=mantle (G.induce (B:Set V)) triB
 change 4*(G.induce (B:Set V)).edgeSet.ncard≤(Fintype.card B)^2 at m
 rw[Fintype.card_coe B,bc]at m
 have sz:(A∪B).card=Fintype.card V/2:=by rw[card_union_of_disjoint dab,bc];dsimp only[t];omega
 have f:=bad ((A∪B:Finset V):Set V) (by rw[Set.ncard_coe_finset,sz];omega)
 rw[eq]at f
 have tm:46*t≤13*Fintype.card V:=by dsimp only[t];omega
 have tm2:2116*t^2≤169*(Fintype.card V)^2:=by
  have v:=Nat.mul_le_mul tm tm
  nlinarith only[v]
 have cheap:50*(G.induce (B:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
  nlinarith only[m,tm2]
 exact (not_lt_of_ge cheap) f
end LargeAnti16
theorem main : H1 → H2 → type_of% @Erdos128.erdos_128 :=by
 intro low high V _ G bad tri
 have prop:=LargeAnti16.neighbour G tri bad
 by_cases sm:∀I:Set V,G.IsIndepSet I → 23*I.ncard<5*Fintype.card V
 · obtain ⟨S,hs,hq⟩:=low V G tri sm
   exact (not_lt_of_ge hq) (bad S hs)
 · push Not at sm
   obtain ⟨S,hs,hq⟩:=high V G tri sm prop
   exact (not_lt_of_ge hq) (bad S hs)
end OMA.R_Erdos128_erdos_128_R16
