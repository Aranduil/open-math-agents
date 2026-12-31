import OMAReductions.R_arxiv_2204_04299_R1_H2_R1_H2_R2
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

-- Reduction arxiv-2204.04299.R1.H2.R1.H2.R2.H2.R1 of the adjacent-shift step
-- Credit: @planet-poler-egion

/-!
# Two degree thresholds for adjoining a perfect matching

The inputs at q factors give two residual degree lists h = d − q and b = n − d.
Both are positive, their pointwise sum is n − q, and each is realizable with q
pairwise disjoint perfect matchings in the complement. The two graphs can differ.

For either list c, let L_i consist of the vertices with c(x) ≤ i. Seek a
realization P as above satisfying, simultaneously for all i and j,

    |L_i| + |L_j| ≤ n + #{(x,y) ∈ L_i × L_j : xy is an edge of P}.

This tests only the degree layers. Edges in the intersection count in both
directions. No pre-existing perfect matching of P is needed. The equivalence
selection_iff is valid for every even order, every list, and every number of
competing factors. The realization and the competing matchings may change.

To prove sufficiency give each vertex one position and each edge two paired
pins, one at each end. A position can use a pin of no larger degree. The
inequalities imply Hall's condition in the graph on positions and pins,
including the edges between paired pins. Its directed cycle cover rounds to
a matching because the positions have nested neighborhoods and the graph
on the pins alone consists of pairs. Matching the pins to positions now
selects n/2 distinct edges, possibly with repeated endpoints. If a label v
is missing, replace its assigned endpoint by v with a balanced two-row
switch preserving all q matchings as colors. No other selected edge is lost.
Repeat until the selected edges form a perfect matching.

The resulting reduction separates the seven-factor case and the search for
a realization satisfying these counts on either list for q ≥ 7. A simple
test on each list discards cases where the counts are automatic. The
reduction alone does not settle either new hypothesis or the conjecture.

Problem due to Brualdi and independently Busch et al., as recorded in
Shook, arXiv:2204.04299, Conjecture 1. See also arXiv:2205.01645 and
Seacrest, arXiv:1508.00079. Registration by @lightsmite. The adjacent
shift and orbit lemmas are from PR #388235, building on @zxcipo753.
The switch_chain argument below is from @Cameron-Lyons in the R2
reduction, based on LTS note 2469005 by @bravehon8690.
The new mathematical arguments, formalization and preparation are by
Codex with GPT-6.3 Astra Persistent Standard for @planet-poler-egion.
-/

namespace OMA.R_arxiv_2204_04299_R1_H2_R1_H2_R2_H2_R1

/-!
# A prescribed endpoint switch

The switch_chain lemma below is the upstream theorem by @Cameron-Lyons,
arxiv-2204.04299.R2, using the two-row method from note 2469005 by @bravehon8690.
The pointed and balanced variants are developed here for swapping colored rows
while keeping a prescribed site and all degree and matching constraints.
New arguments and Lean formalization by Codex with GPT-6.3 Astra Persistent
Standard for @planet-poler-egion.
-/
namespace ShiftWalk
open Finset

/-- The set of vertices at which the two rows are switched. Every matching
has both its endpoints in the set or neither. The two red sets A and B
have exactly one and zero selected elements respectively. -/
theorem switch_chain {V I : Type*} [Fintype V] [DecidableEq V]
    (T A B : Finset V) (a b : I → V)
    (ha : A ⊆ T) (hsize : B.card < A.card)
    (ha' : ∀ i, a i ∉ A) (hb' : ∀ i, b i ∉ B)
    (hai : Function.Injective a) (hbi : Function.Injective b)
    (ht : ∀ i, b i ∈ T → a i ∈ T) :
    ∃ S ⊆ T, (S ∩ A).card = 1 ∧ Disjoint S B ∧ ∀ i, a i ∈ S ↔ b i ∈ S := by
  classical
  let P := fun (w : V) (S : Finset V) =>
    w ∈ T ∧ S ⊆ T ∧ w ∉ S ∧ ((insert w S) ∩ A).card = 1 ∧ Disjoint S B ∧
      ∀ i, a i ∈ insert w S ↔ b i ∈ S
  let R := univ.filter fun w => ∃ S, P w S
  have hr (w : V) : w ∈ R ↔ ∃ S, P w S := by simp [R]
  have hrA : A ⊆ R := by
    intro w hw
    refine (hr w).mpr ⟨∅, ha hw, empty_subset _, notMem_empty _, ?_, disjoint_empty_left _, ?_⟩
    · simp [hw]
    intro i
    have hn : a i ≠ w := fun he => ha' i (he.symm ▸ hw)
    simp [hn]
  have step (i : I) (hi : b i ∈ R) : a i ∈ R := by
    obtain ⟨S, hw, hs, hw', hc, hd, hm⟩ := (hr _).mp hi
    have hn : a i ∉ insert (b i) S := mt (hm i).mp hw'
    refine (hr _).mpr ⟨insert (b i) S, ht i hw, insert_subset hw hs, hn, ?_, ?_, ?_⟩
    · have he : insert (a i) (insert (b i) S) ∩ A = insert (b i) S ∩ A := by
        ext z
        by_cases hz : z = a i
        · subst z; simp [ha']
        simp [hz]
      rw [he, hc]
    · exact disjoint_insert_left.mpr ⟨hb' i, hd⟩
    intro j
    rw [mem_insert, hm j, mem_insert, hai.eq_iff, hbi.eq_iff]
  have terminal : ∃ w ∈ R \ B, ¬ ∃ i, b i = w := by
    by_contra h
    have hex : ∀ w ∈ R \ B, ∃ i, b i = w := by
      intro w hw
      by_contra hn
      exact h ⟨w,hw,hn⟩
    have hu := card_le_card hrA
    have hl := le_card_sdiff B R
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (R \ B).card by omega)
    have : Nonempty I := ⟨(hex w hw).choose⟩
    choose! f hf using hex
    have hle : (R \ B).card ≤ (R \ A).card := by
      apply card_le_card_of_injOn (fun w => a (f w))
      · intro w hw
        exact mem_sdiff.mpr ⟨step _ (by rw [hf w hw]; exact (mem_sdiff.mp hw).1), ha' _⟩
      intro w hw z hz he
      exact (hf _ hw).symm.trans ((congrArg b (hai he)).trans (hf _ hz))
    rw [card_sdiff_of_subset hrA] at hle
    omega
  obtain ⟨w, hw, hne⟩ := terminal
  obtain ⟨hwR, hwB⟩ := mem_sdiff.mp hw
  obtain ⟨S, ht', hs, _, hc, hd, hm⟩ := (hr _).mp hwR
  refine ⟨insert w S, insert_subset ht' hs, hc, disjoint_insert_left.mpr ⟨hwB, hd⟩, ?_⟩
  intro i
  rw [hm i, mem_insert]
  exact (or_iff_right (fun he => hne ⟨i,he⟩)).symm

/-- Start at a specified unpaired site of row a. Following alternating paired
sites gives a component with exactly this a-free endpoint from A and at most
one b-free endpoint from B. The middle sites avoid both prescribed sets. -/
theorem pointed {V I : Type*} [Fintype V] [DecidableEq V]
    (T A B : Finset V) (a b : I → V) {v : V} (hv : v ∈ A)
    (ha : A ⊆ T) (ha' : ∀ i, a i ∉ A) (hb' : ∀ i, b i ∉ B)
    (hai : Function.Injective a) (hbi : Function.Injective b)
    (ht : ∀ i, b i ∈ T → a i ∈ T) :
    ∃ D ⊆ T, D ∩ A = {v} ∧ (D ∩ B).card ≤ 1 ∧ ∀ i, a i ∈ D ↔ b i ∈ D := by
  classical
  let P := fun (S : Finset V) (w : V) =>
    w ∈ T ∧ S ⊆ T ∧ w ∉ S ∧ (insert w S) ∩ A = {v} ∧ Disjoint S B ∧
      ∀ i, a i ∈ insert w S ↔ b i ∈ S
  let R := T.powerset.filter fun S => ∃ w, P S w
  have start : ∅ ∈ R := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), v, ha hv, empty_subset _,
      notMem_empty _, ?_, disjoint_empty_left _, ?_⟩
    · simp [hv]
    intro i
    have h : a i ≠ v := fun e => ha' i (e.symm ▸ hv)
    simp [h]
  obtain ⟨S,mem,maxim⟩ := exists_max_image R Finset.card ⟨∅,start⟩
  obtain ⟨_,w,hw,hs,hn,hv',dis,bal⟩ := mem_filter.mp mem
  have terminal (i : I) : b i ≠ w := by
    intro he
    subst w
    have fresh : a i ∉ insert (b i) S := mt (bal i).mp hn
    have bigger : insert (b i) S ∈ R := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hw hs), a i, ht i hw,
        insert_subset hw hs, fresh, ?_, disjoint_insert_left.mpr ⟨hb' i,dis⟩, ?_⟩
      · rw [←hv']
        ext z
        by_cases hz : z = a i
        · subst z
          simp [ha']
        simp [hz]
      intro j
      rw [mem_insert, bal j, mem_insert, hai.eq_iff, hbi.eq_iff]
    have := maxim _ bigger
    rw [card_insert_of_notMem hn] at this
    omega
  refine ⟨insert w S,insert_subset hw hs,hv',?_,?_⟩
  · have sub : insert w S ∩ B ⊆ {w} := by
      intro x hx
      obtain ⟨h,hb⟩ := mem_inter.mp hx
      rcases mem_insert.mp h with e|m
      · exact mem_singleton.mpr e
      exact (Finset.disjoint_left.mp dis m hb).elim
    simpa using card_le_card sub
  intro i
  rw [bal i,mem_insert]
  exact (or_iff_right (terminal i)).symm

/-- Give the component through v an oppositely oriented partner if needed.
Every paired site moves with its mate and both red intersections have size one. -/
theorem balanced {V I : Type*} [Fintype V] [DecidableEq V]
    (T A B : Finset V) (a b : I → V) {v : V} (hv : v ∈ A)
    (ha : A ⊆ T) (hb : B ⊆ T) (sz : A.card ≤ B.card)
    (ha' : ∀ i, a i ∉ A) (hb' : ∀ i, b i ∉ B)
    (hai : Function.Injective a) (hbi : Function.Injective b)
    (ht : ∀ i, a i ∈ T ↔ b i ∈ T) :
    ∃ S ⊆ T, S ∩ A = {v} ∧ (S ∩ B).card = 1 ∧ ∀ i, a i ∈ S ↔ b i ∈ S := by
  classical
  obtain ⟨D,hD,dA,dB,eq⟩ := pointed T A B a b hv ha ha' hb' hai hbi (fun i => (ht i).mpr)
  by_cases n : D ∩ B = ∅
  · have big : (A \ D).card < B.card := by
      have := card_sdiff_add_card_inter A D
      rw [inter_comm A D,dA,card_singleton] at this
      omega
    have away : ∀ x ∈ B, x ∉ D := by
      intro x xb xd
      have v := mem_inter.mpr ⟨xd,xb⟩
      rw [n] at v
      exact notMem_empty _ v
    have sub : B ⊆ T \ D := fun x h => mem_sdiff.mpr ⟨hb h,away x h⟩
    obtain ⟨U,hu,ub,ua,ue⟩ := switch_chain (T \ D) B (A \ D) b a sub big hb'
      (fun i h => ha' i (mem_sdiff.mp h).1) hbi hai
      (fun i h => mem_sdiff.mpr ⟨(ht i).mp (mem_sdiff.mp h).1,
        mt (eq i).mpr (mem_sdiff.mp h).2⟩)
    refine ⟨D ∪ U,union_subset hD (hu.trans sdiff_subset),?_,?_,?_⟩
    · rw [union_inter_distrib_right,dA]
      have z : U ∩ A = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x h
        obtain ⟨xu,xa⟩ := mem_inter.mp h
        exact Finset.disjoint_left.mp ua xu (mem_sdiff.mpr ⟨xa,(mem_sdiff.mp (hu xu)).2⟩)
      rw [z,union_empty]
    · rw [union_inter_distrib_right,n,empty_union,ub]
    intro i
    simp only [mem_union,eq i,ue i]
  refine ⟨D,hD,dA,?_,eq⟩
  have := card_pos.mpr (nonempty_iff_ne_empty.mpr n)
  omega

end ShiftWalk

/-!
# Marking a specified edge while retaining q disjoint perfect matchings

The row-switch operation is imported from PR 388235. The proof of transfer_set
and preservation of the matching family in arxiv-2204.04299.R2 by
@Cameron-Lyons are adapted below. See also LTS note 2469005 by @bravehon8690.
The prescribed-site balanced variant and the application to a cover with
q competing factors are by Codex with GPT-6.3 Astra Persistent Standard.
-/
namespace ShiftWalk
open OMA.S_arxiv_2204_04299 Finset
open OMA.R_arxiv_2204_04299_R1_H2_R1_H2_R2
open scoped Classical
noncomputable section
variable {n k : ℕ} {d : Fin n → ℕ} {R : SimpleGraph (Fin n)} {u v w : Fin n}

theorem balanced_set
    {M : Fin k → SimpleGraph (Fin n)} (hp : ∀ i, IsOneFactorOf (M i) Rᶜ)
    (hd : Pairwise fun i j => Disjoint (M i) (M j))
    (hlt : (R.neighborSet u).ncard ≤ (R.neighborSet v).ncard)
    (mark : R.Adj u w) (ne : w ≠ v) :
    ∃ S : Finset (Fin n), u ∉ S ∧ v ∉ S ∧ w ∈ S ∧
      (R.neighborSet u ∩ (S : Set (Fin n))) = {w} ∧
      (R.neighborSet v ∩ (S : Set (Fin n))).ncard = 1 ∧
      ∀ i, ((M i).neighborSet u ∩ (S : Set (Fin n))).ncard =
        ((M i).neighborSet v ∩ (S : Set (Fin n))).ncard := by
  classical
  choose a ha hu using fun i z => (hp i).2 z
  have hinj (z : Fin n) : Function.Injective (fun i => a i z) := by
    intro i j he
    by_contra hn
    change a i z = a j z at he
    exact SimpleGraph.disjoint_left.mp (hd hn) _ _ (ha i z) (he.symm ▸ ha j z)
  have havoid (i : Fin k) (z : Fin n) : ¬ R.Adj z (a i z) :=
    ((R.compl_adj _ _).mp ((hp i).1 (ha i z))).2
  let A := (R.neighborFinset u).erase v
  let B := (R.neighborFinset v).erase u
  let T := (univ.erase u).erase v
  have ht (x : Fin n) : x ∈ T ↔ x ≠ v ∧ x ≠ u := by simp [T]
  have hat : A ⊆ T := by
    intro w hw
    obtain ⟨hwv, hw⟩ := mem_erase.mp hw
    exact (ht w).mpr ⟨hwv, (R.ne_of_adj ((R.mem_neighborFinset u w).mp hw)).symm⟩
  have hbt : B ⊆ T := by
    intro t ht'
    obtain ⟨htu,h⟩ := mem_erase.mp ht'
    exact (ht t).mpr ⟨(R.ne_of_adj ((R.mem_neighborFinset v t).mp h)).symm,htu⟩
  have hsize : A.card ≤ B.card := by
    rw [← R.coe_neighborFinset v, Set.ncard_coe_finset, ← R.coe_neighborFinset u,
      Set.ncard_coe_finset] at hlt
    by_cases h : R.Adj u v
    · have a₁ : v ∈ R.neighborFinset u := (R.mem_neighborFinset _ _).mpr h
      have b₁ : u ∈ R.neighborFinset v := (R.mem_neighborFinset _ _).mpr h.symm
      dsimp only [A,B]
      rw [card_erase_of_mem b₁, card_erase_of_mem a₁]
      have := card_pos.mpr ⟨u,b₁⟩
      omega
    have h' : ¬ R.Adj v u := fun e => h e.symm
    simpa [B, A, erase_eq_of_notMem (show v ∉ R.neighborFinset u by simpa using h),
      erase_eq_of_notMem (show u ∉ R.neighborFinset v by simpa using h')] using hlt
  have hta (i : Fin k) (h : a i v ∈ T) : a i u ∈ T := by
    refine (ht _).mpr ⟨?_, (ha i u).ne.symm⟩
    intro he
    have hu' : (M i).Adj v u := by simpa [he] using (ha i u).symm
    exact ((ht _).mp h).2 (hu i v u hu').symm
  have htb (i : Fin k) (h : a i u ∈ T) : a i v ∈ T := by
    refine (ht _).mpr ⟨(ha i v).ne.symm, ?_⟩
    intro he
    have hu' : (M i).Adj u v := by simpa [he] using (ha i v).symm
    exact ((ht _).mp h).1 (hu i u v hu').symm
  have hw : w ∈ A := mem_erase.mpr ⟨ne,(R.mem_neighborFinset u w).mpr mark⟩
  obtain ⟨S,hs,hA,hB,hm⟩ := balanced T A B (fun i => a i u) (fun i => a i v)
    hw hat hbt hsize (fun i => by simp [A,havoid]) (fun i => by simp [B,havoid])
    (hinj u) (hinj v) (fun i => ⟨htb i,hta i⟩)
  have hsu : u ∉ S := fun h => ((ht _).mp (hs h)).2 rfl
  have hsv : v ∉ S := fun h => ((ht _).mp (hs h)).1 rfl
  have hsw : w ∈ S := (mem_inter.mp (show w ∈ S ∩ A by rw [hA];simp)).1
  refine ⟨S,hsu,hsv,hsw,?_,?_,?_⟩
  · have he : R.neighborSet u ∩ (S : Set (Fin n)) = ↑(S ∩ A) := by
      ext t
      by_cases h : t ∈ S
      · simp [h,A,((ht _).mp (hs h)).1]
      simp [h]
    rw [he,hA,coe_singleton]
  · have he : R.neighborSet v ∩ (S : Set (Fin n)) = ↑(S ∩ B) := by
      ext t
      by_cases h : t ∈ S
      · simp [h,B,((ht _).mp (hs h)).2]
      simp [h]
    rw [he,Set.ncard_coe_finset,hB]
  intro i
  have aux (z : Fin n) : (M i).neighborSet z = {a i z} := by
    ext w
    exact ⟨hu i z w, fun he => by rw [Set.mem_singleton_iff.mp he]; exact ha i z⟩
  rw [aux u, aux v]
  by_cases haS : a i u ∈ S
  · have hbS := (hm i).mp haS
    simp [Set.singleton_inter_of_mem, haS, hbS]
  have hbS := mt (hm i).mpr haS
  simp [Set.singleton_inter_of_notMem, haS, hbS]

open SimpleGraph

/-- An exact statement about all four changed edges of the distinguished graph.
    The other k factors may be recolored along the chosen components. -/
theorem transport (r : IsRealization R d) (colors : HasDisjointOneFactors Rᶜ k)
    (le : d u ≤ d v) (mark : R.Adj u w) (ne : w ≠ v) (gap : ¬ R.Adj v w) :
    ∃ z, z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ R.Adj v z ∧ ¬ R.Adj u z ∧
      ∃ H : SimpleGraph (Fin n), IsRealization H d ∧ HasDisjointOneFactors Hᶜ k ∧
        H.edgeFinset = insert s(v,w) (insert s(u,z)
          ((R.edgeFinset.erase s(u,w)).erase s(v,z))) := by
  have uv : u ≠ v := fun e => gap (e ▸ mark)
  obtain ⟨M,hM,hD⟩ := colors
  obtain ⟨S,hu,hv,hw,ha,hb,hm⟩ := balanced_set hM hD
    (show (R.neighborSet u).ncard ≤ (R.neighborSet v).ncard by rw [r u,r v];exact le) mark ne
  obtain ⟨F,hf,hd,ho,hl,hr⟩ := LocalKundu.row_switch S hu hv
  obtain ⟨z,hz⟩ := Set.ncard_eq_one.mp hb
  have hzs : z ∈ R.neighborSet v ∩ (S : Set (Fin n)) := by rw [hz]; exact Set.mem_singleton _
  have mz : z ∈ S := hzs.2
  have zu : z ≠ u := fun e => hu (e ▸ mz)
  have zv : z ≠ v := fun e => hv (e ▸ mz)
  have zw : z ≠ w := fun e => gap (e ▸ (show R.Adj v z from hzs.1))
  have saw (t : Fin n) (ht : t ∈ S) : R.Adj u t ↔ t = w := by
    rw [← Set.mem_singleton_iff,← ha]
    exact ⟨fun e => ⟨e,ht⟩, fun e => e.1⟩
  have saz (t : Fin n) (ht : t ∈ S) : R.Adj v t ↔ t = z := by
    rw [← Set.mem_singleton_iff,← hz]
    exact ⟨fun e => ⟨e,ht⟩, fun e => e.1⟩
  refine ⟨z,zu,zv,zw,hzs.1,mt (saw z mz).mp zw,F R,?_,?_,?_⟩
  · intro z
    by_cases hzu : z = u
    · subst z
      have hz := hl R
      rw [ha,Set.ncard_singleton,hb,r u] at hz
      exact Nat.add_right_cancel hz
    by_cases hzv : z = v
    · subst z
      have hz := hr R
      rw [ha,Set.ncard_singleton,hb,r v] at hz
      exact Nat.add_right_cancel hz
    rw [ho _ z hzu hzv,r]
  · refine ⟨fun i => F (M i),?_,fun _ _ hij => hd _ _ (hD hij)⟩
    intro i
    refine ⟨?_, ?_⟩
    · have he : Disjoint (M i) R := SimpleGraph.disjoint_left.mpr
        (fun _ _ h => ((R.compl_adj _ _).mp ((hM i).1 h)).2)
      intro x y hxy
      exact ((F R).compl_adj x y).mpr ⟨hxy.ne, SimpleGraph.disjoint_left.mp (hd _ _ he) _ _ hxy⟩
    intro z
    have hq : ((F (M i)).neighborSet z).ncard = ((M i).neighborSet z).ncard := by
      by_cases hzu : z = u
      · subst z
        have h' := hl (M i)
        rw [hm] at h'
        exact Nat.add_right_cancel h'
      by_cases hzv : z = v
      · subst z
        have h' := hr (M i)
        rw [hm] at h'
        exact Nat.add_right_cancel h'
      exact ho _ _ hzu hzv
    obtain ⟨w,hw,hw'⟩ := (hM i).2 z
    have hw₀ : (M i).neighborSet z = {w} := by
      ext t
      exact ⟨hw' t, fun he => by rw [Set.mem_singleton_iff.mp he]; exact hw⟩
    rw [hw₀, Set.ncard_singleton, Set.ncard_eq_one] at hq
    obtain ⟨t,ht⟩ := hq
    simp only [← SimpleGraph.mem_neighborSet, ht, Set.mem_singleton_iff]
    exact ⟨t,rfl,fun _ h => h⟩
  have first (x y : Fin n) :
      (F R).Adj x y ↔
      (x = v ∧ y = w ∨ x = w ∧ y = v) ∨ (x = u ∧ y = z ∨ x = z ∧ y = u) ∨
      ¬ (x = v ∧ y = z ∨ x = z ∧ y = v) ∧
      ¬ (x = u ∧ y = w ∨ x = w ∧ y = u) ∧ R.Adj x y := by
    rw [hf]
    have uw := mark.ne
    by_cases xS : x ∈ S <;> by_cases yS : y ∈ S
    · have xu := ne_of_mem_of_not_mem xS hu
      have xv := ne_of_mem_of_not_mem xS hv
      have yu := ne_of_mem_of_not_mem yS hu
      have yv := ne_of_mem_of_not_mem yS hv
      simp [xS,yS,Equiv.swap_apply_of_ne_of_ne xu xv,
        Equiv.swap_apply_of_ne_of_ne yu yv,xu,xv,yu,yv]
    · have yw := ne_of_mem_of_not_mem hw yS |>.symm
      have yz := ne_of_mem_of_not_mem mz yS |>.symm
      simp only [if_pos xS, if_neg yS, adj_comm (G := R) x]
      by_cases e : y = u
      · subst y
        simp [saw x xS,saz x xS,uv,uw,zu.symm]
      by_cases f : y = v
      · subst y
        simp [saw x xS,saz x xS,uv.symm,ne.symm,zv.symm]
      simp [Equiv.swap_apply_of_ne_of_ne e f,e,f,yw,yz]
    · have xw := ne_of_mem_of_not_mem hw xS |>.symm
      have xz := ne_of_mem_of_not_mem mz xS |>.symm
      simp only [if_neg xS, if_pos yS]
      by_cases e : x = u
      · subst x
        simp [saw y yS,saz y yS,uv,uw,zu.symm]
      by_cases f : x = v
      · subst x
        simp [saw y yS,saz y yS,uv.symm,ne.symm,zv.symm]
      simp [Equiv.swap_apply_of_ne_of_ne e f,e,f,xw,xz]
    have yw := ne_of_mem_of_not_mem hw yS |>.symm
    have yz := ne_of_mem_of_not_mem mz yS |>.symm
    have xw := ne_of_mem_of_not_mem hw xS |>.symm
    have xz := ne_of_mem_of_not_mem mz xS |>.symm
    simp [xS,yS,xw,xz,yw,yz]
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [mem_edgeFinset, mem_edgeSet, mem_insert, mem_erase, ne_eq, Sym2.eq_iff, first]

end
end ShiftWalk

/-!
Cycle-cover rounding for a graph consisting of nested slots and paired pins.
The orbit extraction and matching union lemmas are from PR 388235.
No changes in the graph are needed during this rounding.
-/
namespace RankWindow
open OMA.S_arxiv_2204_04299 Finset SimpleGraph
open OMA.R_arxiv_2204_04299_R1_H2_R1_H2_R2.CoverStep
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem linear_round (G : SimpleGraph (Fin n)) (he : Even n)
    (f : Fin n → Fin n) (inj : Function.Injective f) (adj : ∀ x, G.Adj x (f x))
    (L : Fin n → Prop)
    (nested : ∀ x y, L x → L y →
      (∀ t, G.Adj x t → G.Adj y t) ∨ (∀ t, G.Adj y t → G.Adj x t))
    (mate : ∀ x y z, ¬L x → ¬L y → ¬L z → G.Adj x y → G.Adj x z → y = z) :
    ∃ g : Fin n → Fin n, Function.Involutive g ∧ ∀ x, G.Adj x (g x) := by
  let M : SimpleGraph (Fin n) → Finset (Fin n) → Prop := fun A S =>
    Even (#S) ∧ ∃ u : Fin n → Fin n, ∀ x ∈ S, u x ∈ S ∧ u (u x) = x ∧ A.Adj x (u x)
  have hm : ∀ A D, M A D ↔ Even (#D) ∧
      ∃ u : Fin n → Fin n, ∀ x ∈ D, u x ∈ D ∧ u (u x) = x ∧ A.Adj x (u x) :=
    fun _ _ => Iff.rfl
  let F : Finset (Finset (Fin n)) := univ.filter fun S =>
    (∀ x ∈ S, f x ∈ S) ∧ M G Sᶜ
  have hu : univ ∈ F := mem_filter.mpr
    ⟨mem_univ _,fun _ _ => mem_univ _,by simpa only [compl_univ] using m_zero hm G⟩
  obtain ⟨S,mem,minim⟩ := exists_min_image F Finset.card ⟨univ,hu⟩
  obtain ⟨_,sc,ma⟩ := mem_filter.mp mem
  by_cases em : S = ∅
  · rw [em,compl_empty] at ma
    obtain ⟨_,u,h⟩ := (hm _ _).mp ma
    exact ⟨u,fun x => (h x (mem_univ _)).2.1,fun x => (h x (mem_univ _)).2.2⟩
  have sn := nonempty_iff_ne_empty.mpr em
  have never (T : Finset (Fin n)) (ts : T ⊆ S) (ne : T.Nonempty)
      (tc : ∀ x ∈ T, f x ∈ T) (mt : M G T) : False := by
    have closed := closed_diff inj sc tc
    have dis : Disjoint Sᶜ T :=
      Finset.disjoint_left.mpr (fun _ x y => mem_compl.mp x (ts y))
    have eq : (S \ T)ᶜ = Sᶜ ∪ T := by
      ext x
      simp only [mem_compl,mem_sdiff,mem_union]
      tauto
    have mem' : S \ T ∈ F := mem_filter.mpr
      ⟨mem_univ _,closed,by rw [eq];exact m_union hm dis ma mt⟩
    have le := minim _ mem'
    rw [card_sdiff_of_subset ts] at le
    have := card_le_card ts
    have := card_pos.mpr ne
    omega
  have slot (T : Finset (Fin n)) (ts : T ⊆ S) (ne : T.Nonempty)
      (tc : ∀ x ∈ T, f x ∈ T) : ∃ x ∈ T, L x := by
    by_contra! bad
    obtain ⟨x,hx⟩ := ne
    have fx := tc x hx
    have ffx : f (f x) = x := mate _ _ _ (bad _ fx) (bad _ (tc _ fx)) (bad _ hx)
      (adj _) (adj x).symm
    apply never {x,f x} (insert_subset (ts hx) (singleton_subset_iff.mpr (ts fx)))
      (insert_nonempty _ _) _ (m_pair hm (adj x))
    intro y hy
    rcases mem_insert.mp hy with eq|q
    · subst y; simp
    rw [mem_singleton.mp q,ffx]
    exact mem_insert_self _ _
  obtain ⟨T,ts,tn,tc,tm⟩ := atom sn sc
  have a (x : Fin n) (hx : x ∈ T) : M G (T.erase x) :=
    (extract hm inj (fun z _ => adj z) tc tm hx).resolve_left (never T ts tn tc)
  have room : (S \ T).Nonempty := by
    obtain ⟨x,hx⟩ := tn
    have eu := ((hm _ _).mp ma).1
    have et := ((hm _ _).mp (a x hx)).1
    have ec : #(Sᶜ) + #S = n := by rw [card_compl_add_card,Fintype.card_fin]
    have et' := card_erase_add_one hx
    have t := card_le_card ts
    apply card_pos.mp
    rw [card_sdiff_of_subset ts]
    obtain ⟨i,hi⟩ := eu
    obtain ⟨j,hj⟩ := et
    obtain ⟨l,hl⟩ := he
    omega
  obtain ⟨U,us,un,uc,um⟩ := atom room (closed_diff inj sc tc)
  have us' := us.trans sdiff_subset
  have b (x : Fin n) (hx : x ∈ U) : M G (U.erase x) :=
    (extract hm inj (fun z _ => adj z) uc um hx).resolve_left (never U us' un uc)
  have dis : Disjoint T U := Finset.disjoint_left.mpr (fun _ h k => (mem_sdiff.mp (us k)).2 h)
  obtain ⟨x,hx,lx⟩ := slot T ts tn tc
  obtain ⟨y,hy,ly⟩ := slot U us' un uc
  have cross : ∃ i ∈ T, ∃ j ∈ U, G.Adj i j := by
    rcases nested _ _ lx ly with nx|ny
    · exact ⟨f x,tc _ hx,y,hy,(nx _ (adj x)).symm⟩
    exact ⟨x,hx,f y,uc _ hy,ny _ (adj y)⟩
  obtain ⟨i,ti,j,uj,e⟩ := cross
  have ij := Finset.disjoint_left.mp dis ti
  have ji := Finset.disjoint_left.mp dis.symm uj
  have m := m_union hm (Disjoint.mono (erase_subset i T) (erase_subset j U) dis) (a i ti) (b j uj)
  have mi : i ∉ (T.erase i ∪ U.erase j) := by simp [ij]
  have mj : j ∉ (T.erase i ∪ U.erase j) := by simp [ji]
  have m' := m_attach hm m e mi mj
  have eq : insert i (insert j (T.erase i ∪ U.erase j)) = T ∪ U := by
    ext z
    simp only [mem_insert,mem_union,mem_erase]
    grind
  rw [eq] at m'
  apply (never _ (union_subset ts us') (tn.mono subset_union_left) _ m').elim
  intro z hz
  exact mem_union.mpr ((mem_union.mp hz).imp (tc z) (uc z))

end
end RankWindow

namespace RankWindow
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {α : Type} [Fintype α]

/-- Count the unused left positions and the extra right neighbors of an
    arbitrary subset of positions and paired pins. -/
theorem pin_hall (G : SimpleGraph (Fin n ⊕ α)) (d : Fin n → ℕ) (p : α → ℕ)
    (f : α → α) (inv : Function.Involutive f)
    (slots : ∀ i a, p a ≤ d i → G.Adj (.inl i) (.inr a))
    (pairs : ∀ a, G.Adj (.inr a) (.inr (f a)))
    (cuts : ∀ i j : ℕ, #(univ.filter fun x => d x ≤ i) +
      #(univ.filter fun x => d x ≤ j) ≤ n + #(univ.filter fun a => p a ≤ i ∧ p (f a) ≤ j)) :
    ∃ g : Fin n ⊕ α → Fin n ⊕ α, Function.Injective g ∧ ∀ x, G.Adj x (g x) := by
  let N : Fin n ⊕ α → Finset (Fin n ⊕ α) := fun x => G.neighborFinset x
  have h (S : Finset (Fin n ⊕ α)) : #S ≤ #(S.biUnion N) := by
    let T := S.biUnion N
    have step {x y} (xs : x ∈ S) (e : G.Adj x y) : y ∈ T :=
      mem_biUnion.mpr ⟨x,xs,(G.mem_neighborFinset x y).mpr e⟩
    let A := S.toLeft
    let B := S.toRight
    let C := T.toLeftᶜ
    let U := B.image f
    have base : U ⊆ T.toRight := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact mem_toRight.mpr (step (mem_toRight.mp hb) (pairs b))
    have right : #U = #B := card_image_of_injective _ inv.injective
    have reuse : #U ≤ #T.toRight := card_le_card base
    have cs : #A + #B = #S := card_toLeft_add_card_toRight
    have ct : #T.toLeft + #T.toRight = #T := card_toLeft_add_card_toRight
    have cc : #C + #T.toLeft = n := by rw [show C = T.toLeftᶜ from rfl,card_compl_add_card,Fintype.card_fin]
    change #S ≤ #T
    by_cases za : A = ∅
    · have : #A = 0 := card_eq_zero.mpr za
      omega
    by_cases zc : C = ∅
    · have ba : #A ≤ n := by simpa only [Fintype.card_fin] using card_le_univ A
      have : #C = 0 := card_eq_zero.mpr zc
      omega
    obtain ⟨x,hx,ax⟩ := exists_max_image A d (nonempty_iff_ne_empty.mpr za)
    obtain ⟨y,hy,cy⟩ := exists_max_image C d (nonempty_iff_ne_empty.mpr zc)
    let K := univ.filter fun a => p a ≤ d x ∧ p (f a) ≤ d y
    have extra : K ⊆ T.toRight \ U := by
      intro a ha
      obtain ⟨_,left,right'⟩ := mem_filter.mp ha
      refine mem_sdiff.mpr ⟨mem_toRight.mpr (step (mem_toLeft.mp hx) (slots _ _ left)),?_⟩
      intro inU
      obtain ⟨b,hb,rfl⟩ := mem_image.mp inU
      rw [inv b] at right'
      exact mem_compl.mp hy (mem_toLeft.mpr (step (mem_toRight.mp hb) (slots _ _ right').symm))
    have cover := card_le_card extra
    rw [card_sdiff_of_subset base] at cover
    have bound : #A + #C ≤ n + #K := by
      refine le_trans (Nat.add_le_add (card_le_card ?_) (card_le_card ?_)) (cuts (d x) (d y))
      · exact fun z hz => mem_filter.mpr ⟨mem_univ _,ax z hz⟩
      exact fun z hz => mem_filter.mpr ⟨mem_univ _,cy z hz⟩
    omega
  obtain ⟨g,inj,adj⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp h
  exact ⟨g,inj,fun x => (G.mem_neighborFinset x _).mp (adj x)⟩

end
end RankWindow

namespace RankWindow
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {α : Type} [Fintype α]

theorem round_on_type (G : SimpleGraph α) (he : Even (Fintype.card α))
    (f : α → α) (inj : Function.Injective f) (adj : ∀ x, G.Adj x (f x))
    (L : α → Prop)
    (nested : ∀ x y, L x → L y →
      (∀ t, G.Adj x t → G.Adj y t) ∨ (∀ t, G.Adj y t → G.Adj x t))
    (mate : ∀ x y z, ¬L x → ¬L y → ¬L z → G.Adj x y → G.Adj x z → y = z) :
    ∃ g : α → α, Function.Involutive g ∧ ∀ x, G.Adj x (g x) := by
  let e := (Fintype.equivFin α).symm
  let f' := e.symm ∘ f ∘ e
  have i' : Function.Injective f' := e.symm.injective.comp (inj.comp e.injective)
  have a' (x) : (G.comap e).Adj x (f' x) := by
    change G.Adj (e x) (e (e.symm (f (e x))))
    rw [e.apply_symm_apply]
    exact adj _
  have nest (x y) (lx : L (e x)) (ly : L (e y)) :
      (∀ t, (G.comap e).Adj x t → (G.comap e).Adj y t) ∨
      (∀ t, (G.comap e).Adj y t → (G.comap e).Adj x t) :=
    (nested _ _ lx ly).imp (fun a t => a (e t)) (fun b t => b (e t))
  obtain ⟨u,inv,m⟩ := linear_round (G.comap e) he f' i' a' (fun x => L (e x)) nest
    (fun x y z nx ny nz a b => e.injective (mate _ _ _ nx ny nz a b))
  refine ⟨e ∘ u ∘ e.symm,?_,?_⟩
  · intro x
    simp only [Function.comp_apply,e.symm_apply_apply,inv (e.symm x),e.apply_symm_apply]
  intro x
  have q : G.Adj (e (e.symm x)) (e (u (e.symm x))) := m _
  rwa [e.apply_symm_apply] at q

/-- Match all positions to distinct pins. Partners on the pins induce a
    fixed-point-free involution on the positions. -/
theorem pin_matching (d : Fin n → ℕ) (p : α → ℕ)
    (f : α → α) (inv : Function.Involutive f) (no : ∀ i, f i ≠ i)
    (even : Even n) (even' : Even (Fintype.card α))
    (cuts : ∀ i j : ℕ, #(univ.filter fun x => d x ≤ i) +
      #(univ.filter fun x => d x ≤ j) ≤ n + #(univ.filter fun a => p a ≤ i ∧ p (f a) ≤ j)) :
    ∃ (u : Fin n → Fin n) (a : Fin n → α), Function.Involutive u ∧
      Function.Injective a ∧ (∀ x, p (a x) ≤ d x) ∧ ∀ x, a (u x) = f (a x) := by
  let E : (Fin n ⊕ α) → (Fin n ⊕ α) → Prop
    | .inl _, .inl _ => False
    | .inl x, .inr i => p i ≤ d x
    | .inr i, .inl x => p i ≤ d x
    | .inr i, .inr j => f i = j
  let G : SimpleGraph (Fin n ⊕ α) :=
    { Adj := E
      symm := ⟨by
        intro x y h
        cases x <;> cases y <;> try exact h
        rename_i i j
        change f i = j at h
        change f j = i
        rw [← h,inv i]⟩
      loopless := ⟨by
        intro x h
        cases x with
        | inl v => exact h
        | inr i => exact no i h⟩ }
  let L : Fin n ⊕ α → Prop := fun x => ∃ v, x = .inl v
  have nested (x y) (lx : L x) (ly : L y) :
      (∀ t, G.Adj x t → G.Adj y t) ∨ (∀ t, G.Adj y t → G.Adj x t) := by
    obtain ⟨u,rfl⟩ := lx
    obtain ⟨v,rfl⟩ := ly
    rcases le_total (d u) (d v) with h|h
    · left
      intro t a
      cases t with
      | inl _ => exact a
      | inr i => exact Nat.le_trans a h
    right
    intro t a
    cases t with
    | inl _ => exact a
    | inr i => exact Nat.le_trans a h
  have mate (x y z) (nx : ¬L x) (ny : ¬L y) (nz : ¬L z) (e : G.Adj x y) (b : G.Adj x z) :
      y = z := by
    cases x with
    | inl u => exact (nx ⟨u,rfl⟩).elim
    | inr i =>
      cases y with
      | inl v => exact (ny ⟨v,rfl⟩).elim
      | inr j =>
        cases z with
        | inl w => exact (nz ⟨w,rfl⟩).elim
        | inr k =>
          change f i = j at e
          change f i = k at b
          rw [←e,←b]
  have e : Even (Fintype.card (Fin n ⊕ α)) := by
    rw [Fintype.card_sum,Fintype.card_fin]
    exact even.add even'
  obtain ⟨g,ig,ag⟩ := pin_hall G d p f inv (fun _ _ h => h) (fun _ => rfl) cuts
  obtain ⟨m,mi,ma⟩ := round_on_type G e g ig ag L nested mate
  have tag (x : Fin n) : ∃ a : α, m (.inl x) = .inr a := by
    have a := ma (.inl x)
    cases h : m (.inl x) with
    | inl y => rw [h] at a; exact False.elim a
    | inr i => exact ⟨i,rfl⟩
  choose a ha using tag
  have inj : Function.Injective a := by
    intro x y eq
    exact Sum.inl.inj (mi.injective (show m (.inl x) = m (.inl y) by rw [ha,ha,eq]))
  have back (x : Fin n) : ∃ y, a y = f (a x) := by
    let i := f (a x)
    have adj := ma (.inr i)
    cases h : m (.inr i) with
    | inl y =>
      have q := congrArg m h
      rw [mi (.inr i),ha] at q
      exact ⟨y,Sum.inr.inj q.symm⟩
    | inr j =>
      rw [h] at adj
      have eq : j = a x := (show f i = j from adj).symm.trans (inv _)
      rw [eq,← ha] at h
      exact False.elim (by cases (mi.injective h))
  choose u hu using back
  refine ⟨u,a,?_,inj,?_,hu⟩
  · intro x
    apply inj
    rw [hu,hu,inv]
  intro x
  have e := ma (.inl x)
  rw [ha] at e
  exact e

end
end RankWindow

namespace RankWindow
open OMA.S_arxiv_2204_04299 Finset SimpleGraph ShiftWalk
open scoped Classical
noncomputable section
variable {n k : ℕ} {d : Fin n → ℕ} {P : SimpleGraph (Fin n)}
variable {f a : Fin n → Fin n}

theorem repair_one
    (r : IsRealization P d) (cols : HasDisjointOneFactors Pᶜ k)
    (inv : Function.Involutive f)
    (order : ∀ x, d (a x) ≤ d x)
    (adj : ∀ x, P.Adj (a x) (a (f x)))
    (uniq : ∀ x y, a x = a y → a (f x) = a (f y) → x = y)
    (v : Fin n) (miss : ∀ t, a t ≠ v) :
    ∃ H : SimpleGraph (Fin n), IsRealization H d ∧ HasDisjointOneFactors Hᶜ k ∧
      ∃ b : Fin n → Fin n, (∀ x, d (b x) ≤ d x) ∧ (∀ x, H.Adj (b x) (b (f x))) ∧
      (∀ x y, b x = b y → b (f x) = b (f y) → x = y) ∧
      b v = v ∧ ∀ x, a x = x → b x = x := by
  have step : ∃ H : SimpleGraph (Fin n), IsRealization H d ∧ HasDisjointOneFactors Hᶜ k ∧
      H.Adj v (a (f v)) ∧ ∀ x, x ≠ v → f x ≠ v → H.Adj (a x) (a (f x)) := by
    by_cases ready : P.Adj v (a (f v))
    · exact ⟨P,r,cols,ready,fun x _ _ => adj x⟩
    obtain ⟨w,_,_,_,_,_,H,rh,ch,eq⟩ := transport r cols (order v) (adj v) (miss _) ready
    refine ⟨H,rh,ch,?_,?_⟩
    · rw [← mem_edgeSet,←mem_edgeFinset,eq]
      exact mem_insert_self _ _
    intro x xv fxv
    have diff : s(a x,a (f x)) ≠ s(a v,a (f v)) := by
      intro e
      rcases Sym2.eq_iff.mp e with ⟨l,h⟩|⟨l,h⟩
      · exact xv (uniq _ _ l h)
      exact fxv (uniq _ _ h (by rw [inv];exact l))
    have diff' : s(a x,a (f x)) ≠ s(v,w) := by
      intro e
      rcases Sym2.eq_iff.mp e with ⟨l,_⟩|⟨_,h⟩
      · exact miss x l
      exact miss (f x) h
    rw [←mem_edgeSet,←mem_edgeFinset,eq]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨diff',
      mem_erase.mpr ⟨diff,by simpa using adj x⟩⟩))
  obtain ⟨H,rh,ch,ok,keep⟩ := step
  let b := fun t => if t = v then v else a t
  have inj (x y) (eq : b x = b y) : a x = a y := by
    by_cases h : x = v <;> by_cases g : y = v
    · rw [h,g]
    · exact (miss y (by simpa only [b,if_pos h,if_neg g] using eq.symm)).elim
    · exact (miss x (by simpa only [b,if_pos g,if_neg h] using eq)).elim
    simpa only [b,if_neg h,if_neg g] using eq
  have fv : f v ≠ v := fun e => (adj v).ne (congrArg a e.symm)
  refine ⟨H,rh,ch,b,?_,?_,fun x y h g => uniq x y (inj _ _ h) (inj _ _ g),by simp [b],?_⟩
  · intro x
    by_cases h : x = v
    · simp [b,h]
    simpa [b,h] using order x
  · intro x
    by_cases h : x = v
    · subst x;simpa [b,fv] using ok
    by_cases g : f x = v
    · have xfv : x = f v := (inv x).symm.trans (congrArg f g)
      rw [xfv,inv]
      simpa [b,fv] using ok.symm
    simpa [b,h,g] using keep x h g
  intro x hx
  simp [b,hx]
  grind

theorem repair
    (r : IsRealization P d) (cols : HasDisjointOneFactors Pᶜ k)
    (inv : Function.Involutive f)
    (order : ∀ x, d (a x) ≤ d x)
    (adj : ∀ x, P.Adj (a x) (a (f x)))
    (uniq : ∀ x y, a x = a y → a (f x) = a (f y) → x = y) :
    ∃ H : SimpleGraph (Fin n), IsRealization H d ∧ HasDisjointOneFactors Hᶜ k ∧
      ∃ g : Fin n → Fin n, Function.Involutive g ∧ ∀ x, H.Adj x (g x) := by
  let F : Finset (Fin n → Fin n) := univ.filter fun b =>
    (∀ x, d (b x) ≤ d x) ∧ (∀ x y, b x = b y → b (f x) = b (f y) → x = y) ∧
    ∃ H : SimpleGraph (Fin n), IsRealization H d ∧ HasDisjointOneFactors Hᶜ k ∧
      ∀ x, H.Adj (b x) (b (f x))
  have init : a ∈ F := mem_filter.mpr ⟨mem_univ _,order,uniq,P,r,cols,adj⟩
  let fixed (b : Fin n → Fin n) := univ.filter fun x => b x = x
  obtain ⟨b,hb,mx⟩ := exists_max_image F (fun b => #(fixed b)) ⟨a,init⟩
  obtain ⟨_,l,u,G,g,p,e⟩ := mem_filter.mp hb
  have onto : Function.Surjective b := by
    intro v
    by_contra! miss
    obtain ⟨H,rh,ch,c,o,q,i,cv,stay⟩ := repair_one g p inv l e u v miss
    have hc : c ∈ F := mem_filter.mpr ⟨mem_univ _,o,i,H,rh,ch,q⟩
    have sub : fixed b ⊂ fixed c := by
      refine ⟨fun x hx => mem_filter.mpr ⟨mem_univ _,stay x (mem_filter.mp hx).2⟩,?_⟩
      intro z
      exact miss v (mem_filter.mp (z (mem_filter.mpr ⟨mem_univ _,cv⟩))).2
    exact (not_lt_of_ge (mx c hc)) (card_lt_card sub)
  let t := Equiv.ofBijective b ⟨Finite.injective_iff_surjective.mpr onto,onto⟩
  refine ⟨G,g,p,t ∘ f ∘ t.symm,?_,?_⟩
  · intro x
    simp only [Function.comp_apply,t.symm_apply_apply,inv (t.symm x),t.apply_symm_apply]
  intro x
  have q : G.Adj (t (t.symm x)) (t (f (t.symm x))) := e _
  rwa [t.apply_symm_apply] at q

end
end RankWindow

namespace RankWindow
open OMA.S_arxiv_2204_04299 Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n k : ℕ} {d : Fin n → ℕ} {P : SimpleGraph (Fin n)}

theorem select (he : Even n)
    (r : IsRealization P d) (colors : HasDisjointOneFactors Pᶜ k)
    (cuts : ∀ i j : ℕ, #(univ.filter fun x => d x ≤ i) +
      #(univ.filter fun x => d x ≤ j) ≤
      n + #(univ.filter fun a : P.Dart => d a.fst ≤ i ∧ d a.snd ≤ j)) :
    ∃ H : SimpleGraph (Fin n), IsRealization H d ∧ HasDisjointOneFactors Hᶜ k ∧
      ∃ g : Fin n → Fin n, Function.Involutive g ∧ ∀ x, H.Adj x (g x) := by
  have ep : Even (Fintype.card P.Dart) := by
    rw [P.dart_card_eq_twice_card_edges]
    exact even_two_mul _
  obtain ⟨u,a,inv,inj,rank,swap⟩ := pin_matching d (fun a : P.Dart => d a.fst)
    Dart.symm Dart.symm_involutive Dart.symm_ne he ep cuts
  refine repair r colors inv (a := fun x => (a x).fst) rank ?_ ?_
  · intro x
    rw [swap]
    exact (a x).adj
  intro x y l h
  rw [swap,swap] at h
  exact inj (Dart.ext _ _ (Prod.ext l h))

theorem necessary {f : Fin n → Fin n}
    (inj : Function.Injective f) (e : ∀ x, P.Adj x (f x)) (d : Fin n → ℕ) :
    ∀ i j : ℕ, #(univ.filter fun x => d x ≤ i) +
      #(univ.filter fun x => d x ≤ j) ≤
      n + #(univ.filter fun a : P.Dart => d a.fst ≤ i ∧ d a.snd ≤ j) := by
  intro i j
  let L := univ.filter fun x => d x ≤ i
  let T := univ.filter fun x => d x ≤ j
  let K := univ.filter fun a : P.Dart => d a.fst ≤ i ∧ d a.snd ≤ j
  let A := L.filter fun x => f x ∈ T
  let b : Fin n → P.Dart := fun x => ⟨(x,f x),e x⟩
  have pay : #A ≤ #K := by
    apply card_le_card_of_injOn b
    · intro x hx
      obtain ⟨l,t⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp l).2,(mem_filter.mp t).2⟩
    exact fun _ _ _ _ h => congrArg (fun t : P.Dart => t.fst) h
  have rest : #(L \ A) ≤ #Tᶜ := by
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨h,a⟩ := mem_sdiff.mp hx
      exact mem_compl.mpr fun q => a (mem_filter.mpr ⟨h,q⟩)
    exact inj.injOn
  have diff := card_sdiff_add_card_eq_card (filter_subset (fun x => f x ∈ T) L)
  have cc : #Tᶜ + #T = n := by rw [card_compl_add_card,Fintype.card_fin]
  change #(L \ A) + #A = #L at diff
  change #L + #T ≤ n + #K
  omega

/-- Exact criterion for the existence of one more factor while retaining
    the labelled degrees and the number of colors. It is the realization
    that can change, in both occurrences of the existential quantifier. -/
theorem selection_iff (he : Even n) (d : Fin n → ℕ) (k : ℕ) :
    (∃ H : SimpleGraph (Fin n), IsRealization H d ∧ HasDisjointOneFactors Hᶜ k ∧
      ∃ g : Fin n → Fin n, Function.Involutive g ∧ ∀ x, H.Adj x (g x)) ↔
    (∃ P : SimpleGraph (Fin n), IsRealization P d ∧ HasDisjointOneFactors Pᶜ k ∧
      ∀ i j : ℕ, #(univ.filter fun x => d x ≤ i) +
        #(univ.filter fun x => d x ≤ j) ≤
        n + #(univ.filter fun a : P.Dart => d a.fst ≤ i ∧ d a.snd ≤ j)) := by
  constructor
  · rintro ⟨H,r,c,f,inv,e⟩
    exact ⟨H,r,c,necessary inv.injective e d⟩
  rintro ⟨P,r,c,h⟩
  exact select he r c h

end
end RankWindow

namespace RankWindow
open OMA.S_arxiv_2204_04299 Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {h : Fin n → ℕ} {P : SimpleGraph (Fin n)}

/-- A violation forces more than t vertices of degree at most t below a
    threshold with exactly t labels above it. This test uses only the list. -/
theorem bottleneck (pos : ∀ x, 0 < h x) (r : IsRealization P h)
    (i j : ℕ) (ij : i ≤ j)
    (bad : n + #(univ.filter fun a : P.Dart => h a.fst ≤ i ∧ h a.snd ≤ j) <
      #(univ.filter fun x => h x ≤ i) + #(univ.filter fun x => h x ≤ j)) :
    ∃ l : ℕ, let t := #(univ.filter fun x => l < h x)
             0 < t ∧ t < #(univ.filter fun x => h x ≤ l ∧ h x ≤ t) := by
  let U := univ.filter fun x => j < h x
  let A := univ.filter fun x => h x ≤ i
  let B := univ.filter fun x => h x ≤ j
  let E := univ.filter fun a : P.Dart => h a.fst ≤ i ∧ h a.snd ≤ j
  let Z := univ.filter fun x => h x ≤ j ∧ h x ≤ #U
  have bu : #U + #B = n := by
    have eq : U = Bᶜ := by ext x; simp [U,B]
    rw [eq,card_compl_add_card,Fintype.card_fin]
  have step (x) (hx : x ∈ A \ Z) : x ∈ E.image (fun a : P.Dart => a.fst) := by
    obtain ⟨xa,xz⟩ := mem_sdiff.mp hx
    have hi := (mem_filter.mp xa).2
    have big : #U < h x := by
      by_contra! small
      exact xz (mem_filter.mpr ⟨mem_univ _,hi.trans ij,small⟩)
    have has : ∃ y, P.Adj x y ∧ h y ≤ j := by
      by_contra! nh
      have sub : P.neighborSet x ⊆ (U : Set (Fin n)) :=
        fun y e => mem_filter.mpr ⟨mem_univ y,nh y e⟩
      have le := Set.ncard_le_ncard sub
      rw [r x,Set.ncard_coe_finset] at le
      exact (not_lt_of_ge le) big
    obtain ⟨y,xy,b⟩ := has
    exact mem_image.mpr ⟨⟨(x,y),xy⟩,mem_filter.mpr ⟨mem_univ _,hi,b⟩,rfl⟩
  have le : #(A \ Z) ≤ #E := (card_le_card step).trans card_image_le
  have lo := le_card_sdiff Z A
  change n + #E < #A + #B at bad
  have lt : #U < #Z := by omega
  have p : 0 < #U := by
    by_contra! zero
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #Z by omega)
    have := (mem_filter.mp hx).2.2
    have := pos x
    omega
  exact ⟨j,p,lt⟩

theorem no_bottleneck (pos : ∀ x, 0 < h x) (r : IsRealization P h)
    (no : ¬ ∃ l : ℕ, let t := #(univ.filter fun x => l < h x)
                     0 < t ∧ t < #(univ.filter fun x => h x ≤ l ∧ h x ≤ t)) :
    ∀ i j : ℕ, #(univ.filter fun x => h x ≤ i) +
      #(univ.filter fun x => h x ≤ j) ≤
      n + #(univ.filter fun a : P.Dart => h a.fst ≤ i ∧ h a.snd ≤ j) := by
  intro i j
  by_contra! bad
  rcases le_total i j with ij|ji
  · exact no (bottleneck pos r i j ij bad)
  have flip : #(univ.filter fun a : P.Dart => h a.fst ≤ j ∧ h a.snd ≤ i) ≤
      #(univ.filter fun a : P.Dart => h a.fst ≤ i ∧ h a.snd ≤ j) := by
    apply card_le_card_of_injOn Dart.symm
    · intro a e
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2.2,(mem_filter.mp e).2.1⟩
    exact Dart.symm_involutive.injective.injOn
  exact no (bottleneck pos r j i ji (by omega))

end
end RankWindow

namespace RankWindow
open OMA.S_arxiv_2204_04299 Finset SimpleGraph
open OMA.R_arxiv_2204_04299_R1_H2_R1_H2_R2
open scoped Classical
noncomputable section
variable {n k : ℕ} {d : Fin n → ℕ} {G H : SimpleGraph (Fin n)}

theorem union_deg {M : Fin k → SimpleGraph (Fin n)} (hm : ∀ i, IsOneFactorOf (M i) G)
    (hdis : Pairwise fun i j => Disjoint (M i) (M j)) (v : Fin n) :
    ((⨆ i, M i).neighborSet v).ncard = k := by
  choose t et using fun i => ((hm i).2 v).exists
  have inj : Function.Injective t := by
    intro a b h
    by_contra ne
    exact SimpleGraph.disjoint_left.mp (hdis ne) _ _ (et a) (h.symm ▸ et b)
  have eq : (⨆ i, M i).neighborSet v = ↑(univ.image t) := by
    ext y
    simp only [mem_neighborSet,iSup_adj,mem_coe,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,((hm i).2 v).unique (et i) hi⟩
    rintro ⟨i,rfl⟩
    exact ⟨i,et i⟩
  rw [eq,Set.ncard_coe_finset,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem subtract {M : Fin k → SimpleGraph (Fin n)} (rg : IsRealization G d)
    (hm : ∀ i, IsOneFactorOf (M i) G)
    (hd : Pairwise fun i j => Disjoint (M i) (M j)) :
    (∀ i, k ≤ d i) ∧ IsRealization (G \ ⨆ i, M i) (fun i => d i - k) ∧
      HasDisjointOneFactors (G \ ⨆ i, M i)ᶜ k := by
  let U := ⨆ i, M i
  have sub : U ≤ G := iSup_le fun i => (hm i).1
  have eq (x : Fin n) : ((G \ U).neighborSet x).ncard + k = d x := by
    rw [SimpleGraph.neighborSet_sdiff,←union_deg hm hd x,←rg x]
    exact Set.ncard_sdiff_add_ncard_of_subset (fun _ h => sub h)
  refine ⟨fun i => by have := eq i; omega, ?_, M, ?_, hd⟩
  · intro i
    change ((G \ U).neighborSet i).ncard = d i - k
    have := eq i
    omega
  intro i
  refine ⟨?_,(hm i).2⟩
  intro x y e
  refine ((G \ U).compl_adj x y).mpr ⟨e.ne,?_⟩
  exact fun h => ((G.sdiff_adj U x y).mp h).2 ((le_iSup M i : M i ≤ U) e)

theorem append_one {P : SimpleGraph (Fin n)} (hp : IsOneFactorOf P H)
    {M : Fin k → SimpleGraph (Fin n)} (hm : ∀ i, IsOneFactorOf (M i) Hᶜ)
    (hd : Pairwise fun i j => Disjoint (M i) (M j)) :
    HasDisjointOneFactors (H ⊔ ⨆ i, M i) (k+1) := by
  have dis (i : Fin k) : Disjoint P (M i) :=
    SimpleGraph.disjoint_left.mpr (fun a b h g => ((H.compl_adj a b).mp ((hm i).1 g)).2 (hp.1 h))
  let L : Fin (k+1) → SimpleGraph (Fin n) := Fin.cons P M
  refine ⟨L,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      change IsOneFactorOf P _
      exact ⟨hp.1.trans le_sup_left,hp.2⟩
    | succ i =>
      simp only [L,Fin.cons_succ]
      exact ⟨(le_iSup M i).trans le_sup_right,(hm i).2⟩
  intro i j ne
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (ne rfl).elim
    | succ j => simpa only [L,Fin.cons_zero,Fin.cons_succ] using dis j
  | succ i =>
    cases j using Fin.cases with
    | zero => simpa only [L,Fin.cons_zero,Fin.cons_succ] using (dis i).symm
    | succ j =>
      simp only [L,Fin.cons_succ]
      exact hd (fun e => ne (congrArg Fin.succ e))
theorem obtain_factor (he : Even n)
    (r : IsRealization G d) (colors : HasDisjointOneFactors Gᶜ k)
    (cuts : ∀ i j : ℕ, #(univ.filter fun x => d x ≤ i) +
      #(univ.filter fun x => d x ≤ j) ≤
      n + #(univ.filter fun a : G.Dart => d a.fst ≤ i ∧ d a.snd ≤ j)) :
    ∃ A : SimpleGraph (Fin n), IsRealization A d ∧ HasDisjointOneFactors Aᶜ k ∧
      ∃ P, IsOneFactorOf P A := by
  obtain ⟨A,ha,c,u,inv,adj⟩ := select he r colors cuts
  let P : SimpleGraph (Fin n) :=
    { Adj := fun x y => u x = y
      symm := ⟨by rintro x _ rfl; exact inv x⟩
      loopless := ⟨fun x => (adj x).ne.symm⟩ }
  refine ⟨A,ha,c,P,?_,?_⟩
  · rintro x _ (h : u x = _)
    subst_vars
    exact adj x
  exact fun x => ⟨u x,rfl,fun _ h => Eq.symm h⟩

theorem upper (low : ∀ x, k ≤ d x)
    (aug : ∃ H : SimpleGraph (Fin n), IsRealization H (fun x => d x - k) ∧
      HasDisjointOneFactors Hᶜ k ∧ ∃ P, IsOneFactorOf P H) :
    ∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G (k+1) := by
  obtain ⟨H,rh,⟨M,hm,hd⟩,P,hp⟩ := aug
  refine ⟨H ⊔ ⨆ i, M i, ?_, append_one hp hm hd⟩
  intro x
  have dis : Disjoint (H.neighborSet x) ((⨆ i, M i).neighborSet x) := by
    apply Set.disjoint_left.mpr
    intro y h e
    obtain ⟨i,g⟩ := iSup_adj.mp e
    exact ((H.compl_adj _ _).mp ((hm i).1 g)).2 h
  rw [SimpleGraph.neighborSet_sup,Set.ncard_union_eq dis,rh,union_deg hm hd]
  exact Nat.sub_add_cancel (low x)

theorem lower (pos : ∀ x, 1 ≤ d x)
    (aug : ∃ A : SimpleGraph (Fin n), IsRealization A (fun x => n - d x) ∧
      HasDisjointOneFactors Aᶜ k ∧ ∃ P, IsOneFactorOf P A)
    (bound : ∀ x, d x ≤ n) :
    ∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G (k+1) := by
  obtain ⟨A,ra,⟨M,hm,hd⟩,P,hp⟩ := aug
  refine ⟨P ⊔ Aᶜ,?_,?_⟩
  · intro x
    have size := CoverStep.complement_size A x
    rw [ra x] at size
    dsimp only at size
    have dis : Disjoint (P.neighborSet x) (Aᶜ.neighborSet x) := by
      apply Set.disjoint_left.mpr
      intro y h g
      exact ((A.compl_adj x y).mp g).2 (hp.1 h)
    have deg : (P.neighborSet x).ncard = 1 := by
      obtain ⟨y,hy,hy'⟩ := hp.2 x
      apply Set.ncard_eq_one.mpr
      refine ⟨y,?_⟩
      ext z
      exact ⟨hy' z,fun hz => by rw [Set.mem_singleton_iff.mp hz]; exact hy⟩
    rw [SimpleGraph.neighborSet_sup,Set.ncard_union_eq dis,deg]
    have := pos x
    have := bound x
    omega
  have sub : (⨆ i, M i) ≤ Aᶜ := iSup_le (fun i => (hm i).1)
  have avoid (i : Fin k) : IsOneFactorOf (M i) Pᶜ := by
    refine ⟨?_,(hm i).2⟩
    intro x y e
    exact (P.compl_adj x y).mpr ⟨e.ne,fun t => ((A.compl_adj x y).mp ((hm i).1 e)).2 (hp.1 t)⟩
  obtain ⟨L,hl,dl⟩ := append_one (P := P) (H := P) ⟨le_rfl,hp.2⟩ avoid hd
  exact ⟨L,fun i => ⟨(hl i).1.trans (sup_le_sup_left sub P),(hl i).2⟩,dl⟩

end
end RankWindow

open OMA.S_arxiv_2204_04299 Finset SimpleGraph
open OMA.R_arxiv_2204_04299_R1_H2_R1_H2_R2
open scoped Classical

/-- The seven-factor case for all even orders and all labelled graphic lists. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → ∀ d : Fin n → ℕ, IsGraphic d →
    ((∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G 7) ↔
      ((∀ i, 7 ≤ d i) ∧ IsGraphic fun i => d i - 7))

/-- Two complementary degree lists, each admitting q competing colors.
    For one of the lists, obtain all the two-threshold edge counts at once.
    A dart is an oriented edge. The realization may be chosen afresh. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → ∀ q : ℕ, 7 ≤ q → ∀ h b : Fin n → ℕ,
    (∀ x, 0 < h x ∧ 0 < b x ∧ h x + b x + q = n) →
    (∃ R : SimpleGraph (Fin n), IsRealization R h ∧ HasDisjointOneFactors Rᶜ q) →
    (∃ B : SimpleGraph (Fin n), IsRealization B b ∧ HasDisjointOneFactors Bᶜ q) →
    (∀ c : Fin n → ℕ, c = h ∨ c = b →
      ∃ l : ℕ, let t := #(univ.filter fun x => l < c x)
               0 < t ∧ t < #(univ.filter fun x => c x ≤ l ∧ c x ≤ t)) →
    ∃ c : Fin n → ℕ, (c = h ∨ c = b) ∧
      ∃ P : SimpleGraph (Fin n), IsRealization P c ∧ HasDisjointOneFactors Pᶜ q ∧
        ∀ i j : ℕ, #(univ.filter fun x => c x ≤ i) +
          #(univ.filter fun x => c x ≤ j) ≤
          n + #(univ.filter fun a : P.Dart => c a.fst ≤ i ∧ c a.snd ≤ j)

theorem main : H1 → H2 → OMA.R_arxiv_2204_04299_R1_H2_R1_H2_R2.H2 := by
  intro seven find n even q hq d _ hi lo
  obtain ⟨G,g,M,m,md⟩ := hi
  obtain ⟨Y,y,L,l,ld⟩ := lo
  obtain ⟨low,red,rc⟩ := RankWindow.subtract g m md
  obtain ⟨low',sub,_⟩ := RankWindow.subtract y l ld
  have pos (x) : q + 1 ≤ d x := by have := low' x;omega
  by_cases six : q = 6
  · subst q
    apply (seven n even d ⟨G,g⟩).mpr
    refine ⟨pos,⟨Y \ ⨆ i, L i,?_⟩⟩
    have eq : (fun x => d x - 1 - 6) = (fun x => d x - 7) := by funext x;omega
    rwa [← eq]
  let h := fun x => d x - q
  let b := fun x => n - d x
  have bound (x) : d x < n := by
    have z := CoverStep.complement_size G x
    rw [g] at z
    omega
  have bal (x) : 0 < h x ∧ 0 < b x ∧ h x + b x + q = n := by
    have := pos x
    have := bound x
    dsimp [h,b]
    omega
  have rh : ∃ R : SimpleGraph (Fin n), IsRealization R h ∧ HasDisjointOneFactors Rᶜ q :=
    ⟨_,red,rc⟩
  have rb : ∃ B : SimpleGraph (Fin n), IsRealization B b ∧ HasDisjointOneFactors Bᶜ q := by
    refine ⟨Yᶜ,?_,by rw [compl_compl];exact ⟨L,l,ld⟩⟩
    intro x
    have z := CoverStep.complement_size Y x
    rw [y] at z
    have := pos x
    dsimp only [b] at z ⊢
    omega
  have ready : ∃ c : Fin n → ℕ, (c = h ∨ c = b) ∧
      ∃ P : SimpleGraph (Fin n), IsRealization P c ∧ HasDisjointOneFactors Pᶜ q ∧
        ∀ i j : ℕ, #(univ.filter fun x => c x ≤ i) +
          #(univ.filter fun x => c x ≤ j) ≤
          n + #(univ.filter fun a : P.Dart => c a.fst ≤ i ∧ c a.snd ≤ j) := by
    by_cases both : ∀ c : Fin n → ℕ, c = h ∨ c = b →
      ∃ l : ℕ, let t := #(univ.filter fun x => l < c x)
               0 < t ∧ t < #(univ.filter fun x => c x ≤ l ∧ c x ≤ t)
    · exact find n even q (by omega) h b bal rh rb both
    obtain ⟨c,fail⟩ := not_forall.mp both
    obtain ⟨eq,fail⟩ := Classical.not_imp.mp fail
    have choose : (∀ x, 0 < c x) ∧
        ∃ R : SimpleGraph (Fin n), IsRealization R c ∧ HasDisjointOneFactors Rᶜ q := by
      rcases eq with rfl|rfl
      · exact ⟨fun x => (bal x).1,rh⟩
      exact ⟨fun x => (bal x).2.1,rb⟩
    obtain ⟨p,R,r,cols⟩ := choose
    refine ⟨c,eq,R,r,cols,RankWindow.no_bottleneck p r ?_⟩
    exact fail
  obtain ⟨c,eq,P,p,col,cuts⟩ := ready
  have aug := RankWindow.obtain_factor even p col cuts
  rcases eq with rfl|rfl
  · exact RankWindow.upper low aug
  exact RankWindow.lower (fun x => Nat.le_trans (Nat.succ_pos q) (pos x)) aug
    (fun x => (bound x).le)

end OMA.R_arxiv_2204_04299_R1_H2_R1_H2_R2_H2_R1
