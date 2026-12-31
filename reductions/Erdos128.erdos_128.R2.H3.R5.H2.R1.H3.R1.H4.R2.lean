import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1
import Mathlib
/-! Finite host spectral branch. For the eleven specified triangle-free hosts we use hereditary minimality, strict independent-set mass, the large-twin obstruction and the Hall surplus inequality. The four hypotheses are only nonnegative real load inequalities. This is a finite-dimensional reduction, not a proof of the remaining inequalities. -/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2
open Finset SimpleGraph
/- Minimum-order counterexample load inequalities for target group 1. -/
def H1 : Prop :=
 ∀k:Fin 1, let A := fun i j : Fin 16 => (((#[492965294296508373217442844192527373811458377953217361373274666945111713920] : Array ℕ))[k.val]?.getD 0).testBit (16*i.val+j.val);
 ∀a:Fin 16→ℕ, let w:Fin 16→ℝ:=fun i=>a i;
 (∀i,0≤ w i)→0<(∑i,w i)→
 (∀I:Finset (Fin 16),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)<2*(∑i,w i))→
 (∀i,5*w i<(∑j,w j))→
 (∀I:Finset (Fin 16),(∀i∈I,∀j∈I,A i j=false)→0<(∑i∈I,w i)→
  23*(∑i∈I,w i)+2*(∑i,w i)<25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),w j))→
 (∀I:Finset (Fin 16),3*(∑i,w i)^2<50*(∑i,∑j,if A i j=true∧(i∈I↔j∈I) then w i*w j else 0))→
 (∀C:Fin 16→ Fin 5,(∑i,w i)^2<1000*(∑i,∑j,if A i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then w i*w j else 0))→
 (∀e:Fin 5→ Fin 16,(∀i j,A (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→
   20*(∑i∈univ.image e,w i)<17*(∑i,w i))→
 ∃x:Fin 16→ℝ,(∀i,0≤ x i ∧ x i≤ w i)∧(∑i,x i)=(∑i,w i)/2∧
 25*(∑i,∑j,if A i j then x i*x j else 0)≤(∑i,w i)^2

/- Minimum-order counterexample load inequalities for target group 2. -/
def H2 : Prop :=
 ∀k:Fin 4, let A := fun i j : Fin 16 => (((#[24104484443830981994050301288622520188417432352930476091506988,13766181404300089093125581363369225626767482593026213474013474,495896305252124411960750784723577285240625317027126158827008,395465742523787125467609304374561151387253424145991769005568] : Array ℕ))[k.val]?.getD 0).testBit (16*i.val+j.val);
 ∀a:Fin 16→ℕ, let w:Fin 16→ℝ:=fun i=>a i;
 (∀i,0≤ w i)→0<(∑i,w i)→
 (∀I:Finset (Fin 16),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)<2*(∑i,w i))→
 (∀i,5*w i<(∑j,w j))→
 (∀I:Finset (Fin 16),(∀i∈I,∀j∈I,A i j=false)→0<(∑i∈I,w i)→
  23*(∑i∈I,w i)+2*(∑i,w i)<25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),w j))→
 (∀I:Finset (Fin 16),3*(∑i,w i)^2<50*(∑i,∑j,if A i j=true∧(i∈I↔j∈I) then w i*w j else 0))→
 (∀C:Fin 16→ Fin 5,(∑i,w i)^2<1000*(∑i,∑j,if A i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then w i*w j else 0))→
 (∀e:Fin 5→ Fin 16,(∀i j,A (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→
   20*(∑i∈univ.image e,w i)<17*(∑i,w i))→
 ∃x:Fin 16→ℝ,(∀i,0≤ x i ∧ x i≤ w i)∧(∑i,x i)=(∑i,w i)/2∧
 25*(∑i,∑j,if A i j then x i*x j else 0)≤(∑i,w i)^2

/- Minimum-order counterexample load inequalities for target group 3. -/
def H3 : Prop :=
 ∀k:Fin 2, let A := fun i j : Fin 16 => (((#[638054868756712336066844489696981581257816798500881659779379900736,25917996237770830745727268232735929587709079606112851241363061248] : Array ℕ))[k.val]?.getD 0).testBit (16*i.val+j.val);
 ∀a:Fin 16→ℕ, let w:Fin 16→ℝ:=fun i=>a i;
 (∀i,0≤ w i)→0<(∑i,w i)→
 (∀I:Finset (Fin 16),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)<2*(∑i,w i))→
 (∀i,5*w i<(∑j,w j))→
 (∀I:Finset (Fin 16),(∀i∈I,∀j∈I,A i j=false)→0<(∑i∈I,w i)→
  23*(∑i∈I,w i)+2*(∑i,w i)<25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),w j))→
 (∀I:Finset (Fin 16),3*(∑i,w i)^2<50*(∑i,∑j,if A i j=true∧(i∈I↔j∈I) then w i*w j else 0))→
 (∀C:Fin 16→ Fin 5,(∑i,w i)^2<1000*(∑i,∑j,if A i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then w i*w j else 0))→
 (∀e:Fin 5→ Fin 16,(∀i j,A (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→
   20*(∑i∈univ.image e,w i)<17*(∑i,w i))→
 ∃x:Fin 16→ℝ,(∀i,0≤ x i ∧ x i≤ w i)∧(∑i,x i)=(∑i,w i)/2∧
 25*(∑i,∑j,if A i j then x i*x j else 0)≤(∑i,w i)^2

/- Minimum-order counterexample load inequalities for target group 4. -/
def H4 : Prop :=
 ∀k:Fin 4, let A := fun i j : Fin 16 => (((#[1436748186441067893016239713513336827104321502477029120,2969278802855626770604514395060568079294436093861039872,2969448342442469867143160740544115360813115678977428992,2291629611410712814847153949808441924564025263737688751365265255858048] : Array ℕ))[k.val]?.getD 0).testBit (16*i.val+j.val);
 ∀a:Fin 16→ℕ, let w:Fin 16→ℝ:=fun i=>a i;
 (∀i,0≤ w i)→0<(∑i,w i)→
 (∀I:Finset (Fin 16),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)<2*(∑i,w i))→
 (∀i,5*w i<(∑j,w j))→
 (∀I:Finset (Fin 16),(∀i∈I,∀j∈I,A i j=false)→0<(∑i∈I,w i)→
  23*(∑i∈I,w i)+2*(∑i,w i)<25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),w j))→
 (∀I:Finset (Fin 16),3*(∑i,w i)^2<50*(∑i,∑j,if A i j=true∧(i∈I↔j∈I) then w i*w j else 0))→
 (∀C:Fin 16→ Fin 5,(∑i,w i)^2<1000*(∑i,∑j,if A i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then w i*w j else 0))→
 (∀e:Fin 5→ Fin 16,(∀i j,A (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→
   20*(∑i∈univ.image e,w i)<17*(∑i,w i))→
 ∃x:Fin 16→ℝ,(∀i,0≤ x i ∧ x i≤ w i)∧(∑i,x i)=(∑i,w i)/2∧
 25*(∑i,∑j,if A i j then x i*x j else 0)≤(∑i,w i)^2


/-! Source-preserving narrow-import replay of @faddat’s merged R4 graph counting, after @iskamag’s R2. -/
namespace ErdosExactR4Helpers26
open Finset SimpleGraph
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

lemma not_adj_of_cliqueFree_three {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    False := by
  classical
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ac : a ≠ c := G.ne_of_adj hac
  apply hTF {a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_bc]
    · simp [hne_ab, hne_ac]

lemma filter_adj_indep {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (A : Finset V) (v : V) :
    ∀ x ∈ A.filter (G.Adj v), ∀ y ∈ A.filter (G.Adj v), ¬ G.Adj x y := by
  intro x hx y hy hxy
  exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2

lemma card_powersetCard_mem {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {w : V} (hw : w ∈ R) (hr : 1 ≤ r) :
    #((R.powersetCard r).filter (w ∈ ·)) = (#R - 1).choose (r - 1) := by
  have hbij : #((R.powersetCard r).filter (w ∈ ·)) = #((R.erase w).powersetCard (r - 1)) := by
    refine Finset.card_bij (fun S _ => S.erase w) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.erase_subset_erase w hS.1.1, by rw [Finset.card_erase_of_mem hS.2, hS.1.2]⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hwT : w ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      refine ⟨insert w T, ?_, Finset.erase_insert hwT⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
      refine ⟨Finset.insert_subset hw (hT.1.trans (Finset.erase_subset _ _)), ?_⟩
      rw [Finset.card_insert_of_notMem hwT, hT.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hw]

lemma card_powersetCard_mem_pair {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {u v : V}
    (hu : u ∈ R) (hv : v ∈ R) (huv : u ≠ v) (hr : 2 ≤ r) :
    #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) = (#R - 2).choose (r - 2) := by
  have hv' : v ∈ R.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hbij : #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) =
      #(((R.erase u).erase v).powersetCard (r - 2)) := by
    refine Finset.card_bij (fun S _ => (S.erase u).erase v) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      have hvS : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS.2.2⟩
      refine ⟨Finset.erase_subset_erase v (Finset.erase_subset_erase u hS.1.1), ?_⟩
      rw [Finset.card_erase_of_mem hvS, Finset.card_erase_of_mem hS.2.1, hS.1.2]
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      have hv1 : v ∈ S₁.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₁.2.2⟩
      have hv2 : v ∈ S₂.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₂.2.2⟩
      have heq1 : S₁.erase u = S₂.erase u := by
        rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
      rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, heq1]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      have huT : u ∉ insert v T := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | h'
        · exact huv rfl
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h')).2).1 rfl
      refine ⟨insert u (insert v T), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, or_true, and_true]
        refine ⟨Finset.insert_subset hu (Finset.insert_subset hv
          (hT.1.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))), ?_⟩
        rw [Finset.card_insert_of_notMem huT, Finset.card_insert_of_notMem hvT, hT.2]
        omega
      · rw [Finset.erase_insert huT, Finset.erase_insert hvT]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu,
    show #R - 1 - 1 = #R - 2 by omega]
end ErdosExactR4Helpers26


/-! Source-preserving narrow-import replay of @faddat’s merged R4 graph counting, after @iskamag’s R2. -/
namespace ErdosExactR4Helpers26
open Finset SimpleGraph
lemma avg_indep_union_ge {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r T : ℕ}
    (hdisj : Disjoint I R)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hr1 : 1 ≤ r) (hrR : r ≤ #R) (hR2 : 2 ≤ #R)
    (hbound : ∀ S ∈ R.powersetCard r, T ≤ 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) :
    T * #R * (#R - 1) ≤
      2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by
  have hsum_le : (#R).choose r * T ≤
      ∑ S ∈ R.powersetCard r, 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard := by
    calc (#R).choose r * T
        = ∑ _S ∈ R.powersetCard r, T := by rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hbound
  have hsum_eq : ∑ S ∈ R.powersetCard r, 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard =
      2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      (if 2 ≤ r then (#R - 2).choose (r - 2) * (∑ u ∈ R, #(R.filter (G.Adj u))) else 0) := by
    have hstep : ∀ S ∈ R.powersetCard r,
        2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard =
        2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)) := by
      intro S hS
      rw [two_mul_induce_edgeSet_ncard]
      exact sum_adj_union_indep G (hdisj.mono_right (Finset.mem_powersetCard.mp hS).1) hI
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · have h1 : ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w)) =
          ∑ w ∈ R, #((R.powersetCard r).filter (w ∈ ·)) * #(I.filter (G.Adj w)) := by
        calc ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w))
            = ∑ S ∈ R.powersetCard r, ∑ w ∈ R, if w ∈ S then #(I.filter (G.Adj w)) else 0 := by
              apply Finset.sum_congr rfl
              intro S hS
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1]
          _ = ∑ w ∈ R, ∑ S ∈ R.powersetCard r, if w ∈ S then #(I.filter (G.Adj w)) else 0 := Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl
              intro w _
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [h1, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      rw [card_powersetCard_mem R hw hr1]
    · by_cases hr2 : 2 ≤ r
      · rw [if_pos hr2]
        have h2 : ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u)) =
            ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) := by
          calc ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u))
              = ∑ S ∈ R.powersetCard r, ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u),
                  if u ∈ S ∧ v ∈ S then 1 else 0 := by
                apply Finset.sum_congr rfl
                intro S hS
                have hSR := (Finset.mem_powersetCard.mp hS).1
                calc ∑ u ∈ S, #(S.filter (G.Adj u))
                    = ∑ u ∈ R, if u ∈ S then #(S.filter (G.Adj u)) else 0 := by
                      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSR]
                  _ = ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), if u ∈ S ∧ v ∈ S then 1 else 0 := by
                      apply Finset.sum_congr rfl
                      intro u _
                      by_cases hu : u ∈ S
                      · simp only [hu, true_and, if_true, ← Finset.card_filter]
                        congr 1
                        ext v
                        simp only [Finset.mem_filter]
                        exact ⟨fun ⟨hv, hadj⟩ => ⟨⟨hSR hv, hadj⟩, hv⟩, fun ⟨⟨_, hadj⟩, hv⟩ => ⟨hv, hadj⟩⟩
                      · simp [hu]
            _ = ∑ u ∈ R, ∑ S ∈ R.powersetCard r, ∑ v ∈ R.filter (G.Adj u),
                  if u ∈ S ∧ v ∈ S then 1 else 0 := Finset.sum_comm
            _ = ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), ∑ S ∈ R.powersetCard r,
                  if u ∈ S ∧ v ∈ S then 1 else 0 := by
                apply Finset.sum_congr rfl
                intro u _
                exact Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl
                intro u _
                apply Finset.sum_congr rfl
                intro v _
                rw [← Finset.card_filter]
        rw [h2, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        have hinner : ∑ v ∈ R.filter (G.Adj u), #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) =
            ∑ _v ∈ R.filter (G.Adj u), (#R - 2).choose (r - 2) := by
          apply Finset.sum_congr rfl
          intro v hv
          have hv' := Finset.mem_filter.mp hv
          exact card_powersetCard_mem_pair R hu hv'.1 (G.ne_of_adj hv'.2) hr2
        rw [hinner, Finset.sum_const, smul_eq_mul, mul_comm]
      · rw [if_neg hr2]
        have hr_eq : r = 1 := by omega
        apply Finset.sum_eq_zero
        intro S hS
        have hScard : #S = 1 := by rw [(Finset.mem_powersetCard.mp hS).2, hr_eq]
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hScard
        simp
  rw [hsum_eq] at hsum_le
  have hpos : 0 < (#R).choose r := Nat.choose_pos hrR
  have hc1 : (#R).choose r * r = #R * (#R - 1).choose (r - 1) := by
    have := Nat.add_one_mul_choose_eq (#R - 1) (r - 1)
    rw [show #R - 1 + 1 = #R by omega, show r - 1 + 1 = r by omega] at this
    linarith
  have hc2 : 2 ≤ r → (#R).choose r * r * (r - 1) = #R * (#R - 1) * (#R - 2).choose (r - 2) := by
    intro hr2
    have hstep1 : (#R - 1).choose (r - 1) * (r - 1) = (#R - 1) * (#R - 2).choose (r - 2) := by
      have := Nat.add_one_mul_choose_eq (#R - 2) (r - 2)
      rw [show #R - 2 + 1 = #R - 1 by omega, show r - 2 + 1 = r - 1 by omega] at this
      linarith
    calc (#R).choose r * r * (r - 1)
        = (#R * (#R - 1).choose (r - 1)) * (r - 1) := by rw [hc1]
      _ = #R * ((#R - 1).choose (r - 1) * (r - 1)) := by ring
      _ = #R * ((#R - 1) * (#R - 2).choose (r - 2)) := by rw [hstep1]
      _ = #R * (#R - 1) * (#R - 2).choose (r - 2) := by ring
  have hmul := Nat.mul_le_mul_left (#R * (#R - 1)) hsum_le
  by_cases hr2 : 2 ≤ r
  · rw [if_pos hr2] at hmul
    have hkey : (#R).choose r * (T * #R * (#R - 1)) ≤
        (#R).choose r * (2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose r * (T * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose r * T) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
              (#R - 2).choose (r - 2) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (r - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            (#R * (#R - 1) * (#R - 2).choose (r - 2)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by ring
        _ = 2 * ((#R).choose r * r) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            ((#R).choose r * r * (r - 1)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by rw [← hc1, ← hc2 hr2]
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hkey hpos
  · rw [if_neg hr2, add_zero] at hmul
    have hr_eq : r = 1 := by omega
    subst hr_eq
    have hkey : (#R).choose 1 * (T * #R * (#R - 1)) ≤
        (#R).choose 1 * (2 * 1 * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          1 * (1 - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose 1 * (T * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose 1 * T) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (1 - 1) * (∑ w ∈ R, #(I.filter (G.Adj w)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (1 - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by ring
        _ = 2 * ((#R).choose 1 * 1) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by rw [← hc1]
        _ = _ := by simp; ring
    exact Nat.le_of_mul_le_mul_left hkey hpos

lemma avg_indep_union_gt {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r T : ℕ}
    (hdisj : Disjoint I R)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hr1 : 1 ≤ r) (hrR : r ≤ #R) (hR2 : 2 ≤ #R)
    (hbound : ∀ S ∈ R.powersetCard r, T < 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) :
    T * #R * (#R - 1) <
      2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by
  have hge := avg_indep_union_ge G hdisj hI hr1 hrR hR2 (fun S hS => Nat.succ_le_of_lt (hbound S hS))
  have hpos : 0 < #R * (#R - 1) := Nat.mul_pos (by omega) (by omega)
  nlinarith
end ErdosExactR4Helpers26


/-! Source-preserving narrow-import replay of @faddat’s merged R4 graph counting, after @iskamag’s R2. -/
namespace ErdosExactR4Helpers26
open Finset SimpleGraph
theorem five_mul_indep_lt_two_mul_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (I₀ : Set V) (hI₀ : G.IsIndepSet I₀) :
    5 * I₀.ncard < 2 * Fintype.card V := by
  classical
  by_contra hge
  push Not at hge
  set n := Fintype.card V
  set k := n / 2
  have hk_cond : ∀ S : Finset V, #S = k → 50 * (G.induce (S : Set V)).edgeSet.ncard > n ^ 2 := by
    intro S hS
    apply hH (S : Set V)
    rw [Set.ncard_coe_finset, hS]
    omega
  let indepSets : Finset (Finset V) :=
    Finset.univ.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hI₀_mem : I₀.toFinset ∈ indepSets := by
    simp only [indepSets, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
    intro x hx y hy hadj
    exact hI₀ hx hy (G.ne_of_adj hadj) hadj
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image indepSets Finset.card ⟨I₀.toFinset, hI₀_mem⟩
  have hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := (Finset.mem_filter.mp hI_mem).2
  have hI_le : ∀ J : Finset V, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → #J ≤ #I := by
    intro J hJ
    exact hI_max J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)
  set α := #I
  have h5a : 2 * n ≤ 5 * α := by
    have hcard : I₀.ncard = #I₀.toFinset := Set.ncard_eq_toFinset_card' I₀
    have hle : #I₀.toFinset ≤ α := hI_max I₀.toFinset hI₀_mem
    omega
  have hα_lt_k : α < k := by
    by_contra hka
    push Not at hka
    obtain ⟨S, hSI, hScard⟩ := Finset.exists_subset_card_eq hka
    have hpos := hk_cond S hScard
    have hzero : 2 * (G.induce (S : Set V)).edgeSet.ncard = 0 := by
      rw [two_mul_induce_edgeSet_ncard]
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      exact hI u (hSI hu) v (hSI hv)
    omega
  set r := k - α
  have hr1 : 1 ≤ r := by omega
  have hα_pos : 0 < α := by omega
  have h_gt_ar : ∀ S : Finset V, #S = k → α * r < 2 * (G.induce (S : Set V)).edgeSet.ncard := by
    intro S hS
    have h50 := hk_cond S hS
    have h50ar : 50 * (α * r) ≤ 2 * n ^ 2 := by
      have h2r : 2 * r + 2 * α ≤ n := by omega
      have h1 : (0 : ℤ) ≤ (5 * (α : ℤ) - 2 * n) * (10 * α - n) :=
        mul_nonneg (by omega) (by omega)
      zify
      nlinarith
    omega
  let R₁ : Finset V := (Finset.univ \ I).filter (fun v => α < 2 * #(I.filter (G.Adj v)))
  let R₀ : Finset V := (Finset.univ \ I).filter (fun v => 2 * #(I.filter (G.Adj v)) ≤ α)
  have hR₁_indep : ∀ u ∈ R₁, ∀ v ∈ R₁, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have hdisj : Disjoint (I.filter (G.Adj u)) (I.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]
      intro x hxu hxv
      exact not_adj_of_cliqueFree_three hTF huv (Finset.mem_filter.mp hxv).2 (Finset.mem_filter.mp hxu).2
    have hunion : #(I.filter (G.Adj u)) + #(I.filter (G.Adj v)) ≤ #I := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    omega
  set m₁ := #R₁
  set m₀ := #R₀
  have hm₁_le : m₁ ≤ α := hI_le R₁ hR₁_indep
  have hdisj_IR₀ : Disjoint I R₀ := by
    rw [Finset.disjoint_left]
    intro x hx hx0
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx0).1).2 hx
  have hdisj_IR₁ : Disjoint I R₁ := by
    rw [Finset.disjoint_left]
    intro x hx hx1
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 hx
  have hdisj_R₁R₀ : Disjoint R₁ R₀ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx0
    have h1 := (Finset.mem_filter.mp hx1).2
    have h0 := (Finset.mem_filter.mp hx0).2
    omega
  have hpart : α + m₁ + m₀ = n := by
    have hR : m₁ + m₀ = #(Finset.univ \ I) := by
      rw [← Finset.card_union_of_disjoint hdisj_R₁R₀]
      congr 1
      ext x
      simp only [R₁, R₀, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases h : α < 2 * #(I.filter (G.Adj x))
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hsdiff : #(Finset.univ \ I) + α = n := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I), Finset.card_univ]
    omega
  set r₁ := k - m₁
  have hr_le_r₁ : r ≤ r₁ := by omega
  have hr_sum : r + r₁ ≤ m₀ := by omega
  let indepR₀ : Finset (Finset V) :=
    R₀.powerset.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hEmpty_R₀ : (∅ : Finset V) ∈ indepR₀ := by simp [indepR₀]
  obtain ⟨J, hJ_mem, hJ_max⟩ := Finset.exists_max_image indepR₀ Finset.card ⟨∅, hEmpty_R₀⟩
  have hJ_sub : J ⊆ R₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ_mem).1
  have hJ_indep : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := (Finset.mem_filter.mp hJ_mem).2
  set β := #J
  by_cases hβ : r ≤ β
  · obtain ⟨S, hSJ, hScard⟩ := Finset.exists_subset_card_eq hβ
    have hSR₀ : S ⊆ R₀ := hSJ.trans hJ_sub
    have hS_indep : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := fun x hx y hy => hJ_indep x (hSJ hx) y (hSJ hy)
    have hcard_IS : #(I ∪ S) = k := by
      rw [Finset.card_union_of_disjoint (hdisj_IR₀.mono_right hSR₀), hScard]
      omega
    have hgt := h_gt_ar (I ∪ S) hcard_IS
    rw [two_mul_induce_edgeSet_ncard, sum_adj_union_indep G (hdisj_IR₀.mono_right hSR₀) hI] at hgt
    have hSS : ∑ u ∈ S, #(S.filter (G.Adj u)) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      exact hS_indep u hu v hv
    have hIS : 2 * ∑ w ∈ S, #(I.filter (G.Adj w)) ≤ r * α := by
      calc 2 * ∑ w ∈ S, #(I.filter (G.Adj w))
          = ∑ w ∈ S, 2 * #(I.filter (G.Adj w)) := Finset.mul_sum _ _ _
        _ ≤ ∑ _w ∈ S, α := Finset.sum_le_sum (fun w hw => (Finset.mem_filter.mp (hSR₀ hw)).2)
        _ = r * α := by rw [Finset.sum_const, hScard, smul_eq_mul]
    nlinarith
  · push Not at hβ
    have hβ_pos : 1 ≤ β := by
      have hm₀_pos : 0 < #R₀ := by omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hm₀_pos
      have hw_mem : ({w} : Finset V) ∈ indepR₀ := by
        simp only [indepR₀, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
          Finset.mem_singleton]
        refine ⟨hw, ?_⟩
        rintro _ rfl _ rfl
        exact G.loopless.irrefl _
      have := hJ_max {w} hw_mem
      simpa using this
    have hr2 : 2 ≤ r := by omega
    have hm₀2 : 2 ≤ m₀ := by omega
    set e₁ := ∑ w ∈ R₀, #(I.filter (G.Adj w))
    set e₂ := ∑ w ∈ R₀, #(R₁.filter (G.Adj w))
    set d₀ := ∑ u ∈ R₀, #(R₀.filter (G.Adj u))
    have hF1 : e₁ + e₂ + d₀ ≤ m₀ * α := by
      have hsum : e₁ + e₂ + d₀ =
          ∑ w ∈ R₀, (#(I.filter (G.Adj w)) + #(R₁.filter (G.Adj w)) + #(R₀.filter (G.Adj w))) := by
        simp only [e₁, e₂, d₀, Finset.sum_add_distrib]
      rw [hsum]
      calc ∑ w ∈ R₀, (#(I.filter (G.Adj w)) + #(R₁.filter (G.Adj w)) + #(R₀.filter (G.Adj w)))
          ≤ ∑ _w ∈ R₀, α := by
            apply Finset.sum_le_sum
            intro w _
            have hd1 : Disjoint (I.filter (G.Adj w)) (R₁.filter (G.Adj w)) :=
              hdisj_IR₁.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hd2 : Disjoint (I.filter (G.Adj w) ∪ R₁.filter (G.Adj w)) (R₀.filter (G.Adj w)) :=
              (Finset.disjoint_union_left.mpr ⟨hdisj_IR₀, hdisj_R₁R₀⟩).mono
                (Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _))
                (Finset.filter_subset _ _)
            rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
            have hsub : I.filter (G.Adj w) ∪ R₁.filter (G.Adj w) ∪ R₀.filter (G.Adj w) ⊆
                Finset.univ.filter (G.Adj w) := by
              intro x hx
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              rcases hx with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> exact h
            exact (Finset.card_le_card hsub).trans (hI_le _ (filter_adj_indep hTF Finset.univ w))
        _ = m₀ * α := by rw [Finset.sum_const, smul_eq_mul]
    have hF2 : e₁ ≤ α * (r - 1) := by
      have hswap : e₁ = ∑ x ∈ I, #(R₀.filter (G.Adj x)) := by
        simp only [e₁, Finset.card_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro w _
        simp [G.adj_comm]
      rw [hswap]
      calc ∑ x ∈ I, #(R₀.filter (G.Adj x))
          ≤ ∑ _x ∈ I, (r - 1) := by
            apply Finset.sum_le_sum
            intro x _
            have hmem : R₀.filter (G.Adj x) ∈ indepR₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
                filter_adj_indep hTF R₀ x⟩
            have hle := hJ_max _ hmem
            omega
        _ = α * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hF3_raw : α * r * m₀ * (m₀ - 1) < 2 * r * (m₀ - 1) * e₁ + r * (r - 1) * d₀ := by
      refine avg_indep_union_gt G hdisj_IR₀ hI hr1 (by omega) hm₀2 ?_
      intro S hS
      apply h_gt_ar (I ∪ S)
      rw [Finset.card_union_of_disjoint (hdisj_IR₀.mono_right (Finset.mem_powersetCard.mp hS).1),
        (Finset.mem_powersetCard.mp hS).2]
      omega
    have hF3 : α * m₀ * (m₀ - 1) < 2 * (m₀ - 1) * e₁ + (r - 1) * d₀ := by
      have hrpos : 0 < r := by omega
      nlinarith
    have hF4 : α * r * m₀ * (m₀ - 1) < 2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ := by
      refine avg_indep_union_gt G hdisj_R₁R₀ hR₁_indep (by omega) (by omega) hm₀2 ?_
      intro S hS
      apply h_gt_ar (R₁ ∪ S)
      rw [Finset.card_union_of_disjoint (hdisj_R₁R₀.mono_right (Finset.mem_powersetCard.mp hS).1),
        (Finset.mem_powersetCard.mp hS).2]
      omega
    have hA : (0 : ℤ) < (α : ℤ) := Nat.cast_pos.mpr hα_pos
    have hR : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
    have hRR1 : (r : ℤ) ≤ (r₁ : ℤ) := Nat.cast_le.mpr hr_le_r₁
    have hsumR : (r : ℤ) + (r₁ : ℤ) ≤ (m₀ : ℤ) := by exact_mod_cast hr_sum
    have hD0 : (0 : ℤ) ≤ (d₀ : ℤ) := Nat.cast_nonneg d₀
    have h1z : (e₁ : ℤ) + (e₂ : ℤ) + (d₀ : ℤ) ≤ (m₀ : ℤ) * (α : ℤ) := by exact_mod_cast hF1
    have h2z : (e₁ : ℤ) ≤ (α : ℤ) * ((r : ℤ) - 1) := by
      have : (e₁ : ℤ) ≤ ((α * (r - 1) : ℕ) : ℤ) := Nat.cast_le.mpr hF2
      rw [Nat.cast_mul, Nat.cast_sub (by omega)] at this
      simpa using this
    have h3z : (α : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
        2 * ((m₀ : ℤ) - 1) * (e₁ : ℤ) + ((r : ℤ) - 1) * (d₀ : ℤ) := by
      have : ((α * m₀ * (m₀ - 1) : ℕ) : ℤ) < ((2 * (m₀ - 1) * e₁ + (r - 1) * d₀ : ℕ) : ℤ) :=
        Nat.cast_lt.mpr hF3
      push_cast [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_sub (show 1 ≤ r by omega)] at this
      simpa using this
    have h4z : (α : ℤ) * (r : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
        2 * (r₁ : ℤ) * ((m₀ : ℤ) - 1) * (e₂ : ℤ) + (r₁ : ℤ) * ((r₁ : ℤ) - 1) * (d₀ : ℤ) := by
      have : ((α * r * m₀ * (m₀ - 1) : ℕ) : ℤ) <
          ((2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ : ℕ) : ℤ) :=
        Nat.cast_lt.mpr hF4
      push_cast [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_sub (show 1 ≤ r₁ by omega)] at this
      simpa using this
    set A : ℤ := (α : ℤ)
    set M : ℤ := (m₀ : ℤ)
    set R : ℤ := (r : ℤ)
    set R1 : ℤ := (r₁ : ℤ)
    set E1 : ℤ := (e₁ : ℤ)
    set E2 : ℤ := (e₂ : ℤ)
    set D0 : ℤ := (d₀ : ℤ)
    have hM1 : 0 < M - 1 := by linarith
    have hMpos : 0 < M := by linarith
    have hR1pos : 0 < R1 := by linarith
    have hR1m : 0 < R - 1 := by linarith
    have hw1 : 0 < R1 * (M + R - 1) := mul_pos hR1pos (by linarith)
    have hc1 := mul_lt_mul_of_pos_left h3z hw1
    have hc2 := mul_lt_mul_of_pos_left h4z hR1m
    have hadd : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) <
        R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
        (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) := add_lt_add hc1 hc2
    have hnn1 : 0 ≤ 2 * (M - 1) * R1 * (R - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hR1m.le
    have hnn2 : 0 ≤ 2 * (M - 1) * R1 * M :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hMpos.le
    have hnn3 : 0 ≤ (R - 1) * R1 * D0 :=
      mul_nonneg (mul_nonneg hR1m.le hR1pos.le) hD0
    have hterm1 : 2 * (M - 1) * R1 * (R - 1) * (E1 + E2 + D0) ≤
        2 * (M - 1) * R1 * (R - 1) * (M * A) := mul_le_mul_of_nonneg_left h1z hnn1
    have hterm2 : 2 * (M - 1) * R1 * M * E1 ≤ 2 * (M - 1) * R1 * M * (A * (R - 1)) :=
      mul_le_mul_of_nonneg_left h2z hnn2
    have hterm3 : (R - 1) * R1 * D0 * (R + R1 - M) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnn3 (by linarith)
    have hrhs : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
        (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) ≤
        4 * A * M * (M - 1) * R1 * (R - 1) := by
      have hid : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
          (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) =
          2 * (M - 1) * R1 * (R - 1) * (E1 + E2 + D0) +
          2 * (M - 1) * R1 * M * E1 +
          (R - 1) * R1 * D0 * (R + R1 - M) := by ring
      have hsum4 : 2 * (M - 1) * R1 * (R - 1) * (M * A) +
          2 * (M - 1) * R1 * M * (A * (R - 1)) = 4 * A * M * (M - 1) * R1 * (R - 1) := by ring
      linarith
    have hcore : 0 < R1 * (M - 3 * R + 3) + R * (R - 1) := by
      have hdecomp : R1 * (M - 3 * R + 3) + R * (R - 1) =
          (R1 - R) ^ 2 + R1 * (M - R - R1) + 2 * R + 3 * (R1 - R) := by ring
      have hnonneg1 : 0 ≤ (R1 - R) ^ 2 := sq_nonneg _
      have hnonneg2 : 0 ≤ R1 * (M - R - R1) := mul_nonneg hR1pos.le (by linarith)
      linarith
    have hlhs : 4 * A * M * (M - 1) * R1 * (R - 1) <
        R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) := by
      have hid2 : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) -
          4 * A * M * (M - 1) * R1 * (R - 1) =
          (A * M * (M - 1)) * (R1 * (M - 3 * R + 3) + R * (R - 1)) := by ring
      have hpos_f : 0 < A * M * (M - 1) := mul_pos (mul_pos hA hMpos) hM1
      have := mul_pos hpos_f hcore
      linarith
    linarith
end ErdosExactR4Helpers26


/-! Source-preserving narrow-import replay of @faddat’s merged R4 graph counting, after @iskamag’s R2. -/
namespace ErdosExactR4Helpers26
open Finset SimpleGraph
lemma lift_half {V : Type} [Fintype V] (G : SimpleGraph V) (R : Finset V)
    (h : ∃ T : Set (R : Set V), 2 * T.ncard + 1 ≥ Fintype.card (R : Set V) ∧
      50 * ((G.induce (R : Set V)).induce T).edgeSet.ncard ≤ Fintype.card (R : Set V) ^ 2) :
    ∃ S : Finset V, S ⊆ R ∧ 2 * S.card + 1 ≥ R.card ∧
      50 * (G.induce (S : Set V)).edgeSet.ncard ≤ R.card ^ 2 := by
  classical
  obtain ⟨T, hsize, hedges⟩ := h
  let U : Set V := Subtype.val '' T
  let e : (G.induce (R : Set V)).induce T ≃g G.induce U :=
    { toEquiv := Equiv.Set.image Subtype.val T Subtype.val_injective
      map_rel_iff' := Iff.rfl }
  have hcount : ((G.induce (R : Set V)).induce T).edgeSet.ncard =
      (G.induce U).edgeSet.ncard := by
    simpa only [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset] using e.card_edgeFinset_eq
  have hR : Fintype.card (R : Set V) = R.card := Fintype.card_coe R
  have hU : U.ncard = T.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
  refine ⟨U.toFinset, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨x, _, rfl⟩ := (Set.mem_toFinset.mp hv : v ∈ U)
    exact x.property
  · rwa [← Set.ncard_eq_toFinset_card', hU, ← hR]
  · rwa [Set.coe_toFinset, ← hcount, ← hR]

lemma blocking_set {V : Type} [Fintype V] [DecidableEq V] (I N : Finset V)
    (hNI : Disjoint N I) (hsmall : 2 * I.card ≤ Fintype.card V) :
    ∃ D : Finset V, Disjoint I D ∧ D.card = I.card ∧ (N \ D).card = N.card - I.card := by
  have hsub : N ⊆ Iᶜ := fun x hx => mem_compl.mpr (disjoint_left.mp hNI hx)
  by_cases h : I.card ≤ N.card
  · obtain ⟨D, hd, hc⟩ := Finset.exists_subset_card_eq h
    exact ⟨D, hNI.symm.mono_right hd, hc, by rw [card_sdiff_of_subset hd, hc]⟩
  · obtain ⟨D, hn, hd, hc⟩ := Finset.exists_subsuperset_card_eq hsub (by omega)
      (by rw [card_compl]; omega : I.card ≤ Iᶜ.card)
    have hdis : Disjoint I D := disjoint_left.mpr fun x hx hd' => (mem_compl.mp (hd hd')) hx
    exact ⟨D, hdis, hc, by rw [sdiff_eq_empty_iff_subset.mpr hn, card_empty]; omega⟩

lemma residual_edges {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hbad : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hsmaller : ∀ R : Finset V, R.card < Fintype.card V →
      ∃ S : Finset V, S ⊆ R ∧ 2 * S.card + 1 ≥ R.card ∧
        50 * (G.induce (S : Set V)).edgeSet.ncard ≤ R.card ^ 2)
    (I D : Finset V) (hne : I.Nonempty) (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hdis : Disjoint I D) (heq : D.card = I.card) :
    2 * I.card * (Fintype.card V - I.card) <
      25 * ∑ w ∈ (I ∪ D)ᶜ, (I.filter (G.Adj w)).card := by
  let R := (I ∪ D)ᶜ
  have hrn : R.card + 2 * I.card = Fintype.card V := by
    have h := Finset.card_add_card_compl (I ∪ D)
    rw [card_union_of_disjoint hdis, heq] at h
    change (I ∪ D)ᶜ.card + 2 * I.card = _
    omega
  have hpos := Finset.card_pos.mpr hne
  obtain ⟨S, hs, hsc, hse⟩ := hsmaller R (by omega)
  have hIS : Disjoint I S := disjoint_left.mpr fun x hx hxS =>
    (mem_compl.mp (hs hxS)) (mem_union_left D hx)
  have hc : 2 * (I ∪ S).card + 1 ≥ Fintype.card V := by
    rw [card_union_of_disjoint hIS]; omega
  have hb := hbad ((I ∪ S : Finset V) : Set V) (by rwa [Set.ncard_coe_finset])
  have hcount := two_mul_induce_edgeSet_ncard G (I ∪ S)
  rw [sum_adj_union_indep G hIS hi, ← two_mul_induce_edgeSet_ncard G S] at hcount
  have hsum : (∑ w ∈ S, (I.filter (G.Adj w)).card) ≤ ∑ w ∈ R, (I.filter (G.Adj w)).card :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  change 2 * I.card * (Fintype.card V - I.card) < 25 * ∑ w ∈ R, (I.filter (G.Adj w)).card
  rw [← hrn, show R.card + 2 * I.card - I.card = R.card + I.card by omega]
  rw [← hrn] at hb
  nlinarith only [hb, hcount, hse, hsum]

lemma expansion {V : Type} [Fintype V] (G : SimpleGraph V)
    (hbad : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hsmaller : ∀ R : Finset V, R.card < Fintype.card V →
      ∃ S : Finset V, S ⊆ R ∧ 2 * S.card + 1 ≥ R.card ∧
        50 * (G.induce (S : Set V)).edgeSet.ncard ≤ R.card ^ 2)
    (I : Finset V) (hne : I.Nonempty) (hI : G.IsIndepSet (I : Set V)) :
    23 * I.card + 2 * Fintype.card V <
      25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard := by
  classical
  let N := ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).toFinset
  have hi : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
    intro x hx y hy ha
    exact hI hx hy ha.ne ha
  have hNI : Disjoint N I := by
    refine disjoint_left.mpr ?_
    intro x hx hxI
    obtain ⟨y, hy, ha⟩ := Set.mem_toFinset.mp hx
    exact hi y hy x hxI ha
  have hsmall : 2 * I.card ≤ Fintype.card V := by
    by_contra! h
    have he : 2 * (G.induce (I : Set V)).edgeSet.ncard = 0 := by
      rw [two_mul_induce_edgeSet_ncard]
      apply Finset.sum_eq_zero
      intro w hw
      rw [card_eq_zero, filter_eq_empty_iff]
      exact hi w hw
    have hb := hbad (I : Set V) (by rw [Set.ncard_coe_finset]; omega)
    omega
  obtain ⟨D, hdis, heq, hdiff⟩ := blocking_set I N hNI hsmall
  have hlow := residual_edges G hbad hsmaller I D hne hi hdis heq
  let R := (I ∪ D)ᶜ
  have hfilter : ∀ w ∈ R, w ∉ N \ D → (I.filter (G.Adj w)).card = 0 := by
    intro w hw hnot
    rw [card_eq_zero, filter_eq_empty_iff]
    intro y hy hadj
    have hwD : w ∉ D := fun h => (mem_compl.mp hw) (mem_union_right I h)
    exact hnot (mem_sdiff.mpr ⟨Set.mem_toFinset.mpr ⟨y, hy, hadj.symm⟩, hwD⟩)
  have hsum : (∑ w ∈ R, (I.filter (G.Adj w)).card) ≤ (N \ D).card * I.card := by
    calc
      _ = ∑ w ∈ R.filter (· ∈ N \ D), (I.filter (G.Adj w)).card := by
        symm
        apply Finset.sum_subset (filter_subset _ _)
        intro w hw hnot
        exact hfilter w hw (fun h => hnot (mem_filter.mpr ⟨hw, h⟩))
      _ ≤ ∑ _w ∈ R.filter (· ∈ N \ D), I.card :=
        Finset.sum_le_sum (fun _ _ => card_filter_le _ _)
      _ ≤ (N \ D).card * I.card := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card (fun _ hw => (mem_filter.mp hw).2))
  have hmul : (2 * (Fintype.card V - I.card)) * I.card < (25 * (N \ D).card) * I.card := by
    change 2 * I.card * (Fintype.card V - I.card) < 25 * ∑ w ∈ R, (I.filter (G.Adj w)).card at hlow
    calc
      _ = 2 * I.card * (Fintype.card V - I.card) := by ring
      _ < _ := hlow
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 25 hsum
  have hlt := Nat.lt_of_mul_lt_mul_right hmul
  rw [hdiff] at hlt
  change 23 * I.card + 2 * Fintype.card V < 25 * _
  rw [Set.ncard_eq_toFinset_card']
  change 23 * I.card + 2 * Fintype.card V < 25 * N.card
  omega
end ErdosExactR4Helpers26



/-!
# Large independent sets must expand in low-minimum-degree sparse-half counterexamples

Any independent set of at least one fifth of the vertices, with open neighborhood at most
two fifths, forces a sparse half. This estimate uses all sizes and arbitrary degrees.
It is sharp on balanced pentagon blow-ups. Thus the low-minimum-degree core splits
between independence ratio below one fifth and expansion of every large independent
set. Neither remaining case, nor the unrestricted conjecture, is claimed.

The fractional-to-integral rounding lemma is adapted from the previously merged finite
reduction Erdos128.erdos_128.R1.H2.R2.H2.R2. The large-independence input is the
merged reduction R2 by @iskamag (Razborov's large-independence case).
-/

-- Reused finite rational rounding argument from the merged Left to Solve reduction:
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos128.erdos_128.R1.H2.R2.H2.R2.lean
-- The rounding proof is existing project work, not new mathematics in this submission.

namespace Sparse128.Rounding
open Finset SimpleGraph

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

private lemma induce_empty_edgeSet_ncard {V : Type} (G : SimpleGraph V) :
    (G.induce (∅ : Set V)).edgeSet.ncard = 0 := by
  have : (G.induce (∅ : Set V)).edgeSet = ∅ := by
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    induction e using Sym2.ind with
    | _ u v => exact u.2.elim
  rw [this, Set.ncard_empty]

lemma ncard_neighborSet_eq_card_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = #((Finset.univ : Finset V).filter (G.Adj v)) := by
  have : G.neighborSet v = (((Finset.univ : Finset V).filter (G.Adj v)) : Set V) := by
    ext u; simp [SimpleGraph.mem_neighborSet]
  rw [this, Set.ncard_coe_finset]

lemma two_mul_edgeSet_ncard {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeSet.ncard = ∑ v : V, (G.neighborSet v).ncard := by
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges]
  apply Finset.sum_congr rfl
  intro v _
  rw [ncard_neighborSet_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]

private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) {a b : V} (hab : a ≠ b) (t : ℚ) :
    let xt : V → ℚ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℚ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℚ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℚ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℚ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℚ) = (k : ℚ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℚ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℚ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℚ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℚ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℚ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℚ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℚ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℚ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) < (1 : ℚ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℚ := min (x a) (1 - x b)
      let d2 : ℚ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℚ → (V → ℚ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℚ, ∑ v : V, step t v = (k : ℚ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℚ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℚ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℚ → ℚ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℚ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℚ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

/- Exact finite-`n` zero-loss rational fractional sparse-half rounding theorem. -/
theorem fractional_sparse_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (hsum : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ v : V, x v)
    (hedge : 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤
      (Fintype.card V : ℚ) ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by simp; omega, ?_⟩
    rw [induce_empty_edgeSet_ncard]; simp
  · have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℚ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℚ := (k : ℚ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℚ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℚ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨(S : Set V), by rw [Set.ncard_coe_finset, hSk]; omega, ?_⟩
    have h2 := two_mul_induce_edgeSet_ncard G S
    have h25q : 25 * ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤ (n : ℚ) ^ 2 := by
      linarith [hSQ, hy_edge, hedge]
    have h25n : 25 * (∑ u ∈ S, #(S.filter (G.Adj u))) ≤ n ^ 2 := by exact_mod_cast h25q
    omega

/- Convenience form of `fractional_sparse_half` with mass `∑ x v ≥ n / 2`. -/
theorem fractional_sparse_half_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (hsum : (Fintype.card V : ℚ) / 2 ≤ ∑ v : V, x v)
    (hedge : 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤
      (Fintype.card V : ℚ) ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  apply fractional_sparse_half G x hbox _ hedge
  have h2k : 2 * (Fintype.card V / 2) ≤ Fintype.card V := Nat.mul_div_le _ 2
  have h2kq : (2 : ℚ) * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) := by
    exact_mod_cast h2k
  linarith

end Sparse128.Rounding

namespace SparseExpansion
open Finset
variable {V : Type}

lemma constant_energy (E : V → V → ℚ) (B : Finset V) (r : ℚ) :
    (∑ u₀ ∈ B, ∑ v₀ ∈ B, E u₀ v₀ * (fun _ => r) u₀ * (fun _ => r) v₀) = r^2 * (∑ k₀ ∈ B, ∑ k₁ ∈ B, E k₀ k₁) := by
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  ring

lemma delete_energy (E : V → V → ℚ) (B : Finset V)
    (hs : ∀ i j, E i j = E j i) (ht : ∀ i j k, E i j * E i k * E j k = 0)
    (s : ℚ) (x : V) :
    (∑ u₀ ∈ B, ∑ v₀ ∈ B, E u₀ v₀ * (fun y => 1-s*E x y) u₀ * (fun y => 1-s*E x y) v₀) =
      (∑ k₀ ∈ B, ∑ k₁ ∈ B, E k₀ k₁) - 2*s*(∑ y ∈ B, E x y*(∑ k₃ ∈ B, E y k₃)) := by
  let row : V → V → ℚ := fun i j => E x i * E i j
  have hr : ∑ i ∈ B, ∑ j ∈ B, row i j = ∑ i ∈ B, E x i * (∑ k₃ ∈ B, E i k₃) := by
    simp [row, mul_sum]
  have hc : ∑ i ∈ B, ∑ j ∈ B, row j i = ∑ i ∈ B, E x i * (∑ k₃ ∈ B, E i k₃) := by
    rw [sum_comm]
    exact hr
  have he : ∀ i j, E i j * (1-s*E x i) * (1-s*E x j) =
      E i j - s * row i j - s * row j i := by
    intro i j
    have h := ht x i j
    unfold row
    rw [← hs i j]
    linear_combination s^2*h
  simp_rw [he, sum_sub_distrib, ← mul_sum]
  rw [hr,hc]
  change (∑ k₀ ∈ B, ∑ k₁ ∈ B, E k₀ k₁) - s * _ - s * _ = _
  ring

lemma sum_deletions (E : V → V → ℚ) (B : Finset V)
    (hs : ∀ i j, E i j = E j i) (ht : ∀ i j k, E i j * E i k * E j k = 0)
    (s : ℚ) :
    (∑ x ∈ B, (∑ u₀ ∈ B, ∑ v₀ ∈ B, E u₀ v₀ * (fun y => 1-s*E x y) u₀ * (fun y => 1-s*E x y) v₀)) =
      (B.card:ℚ)*(∑ k₀ ∈ B, ∑ k₁ ∈ B, E k₀ k₁) - 2*s*(∑ y ∈ B, (∑ k₃ ∈ B, E y k₃) ^ 2) := by
  simp_rw [delete_energy E B hs ht, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  congr 2
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul]
  have he : (∑ j ∈ B, E j i) = (∑ k₃ ∈ B, E i k₃) := by
    exact sum_congr rfl (fun j _ => hs _ _)
  rw [he]
  ring

lemma choose_lower {B : Finset V} (Bne : B.Nonempty) (f : V → ℚ) (q : ℚ)
    (h : (∑ i ∈ B, f i) ≤ (B.card:ℚ)*q) : ∃ i ∈ B, f i ≤ q := by
  by_contra! hno
  have hlt : (∑ _i ∈ B, q) < ∑ i ∈ B, f i :=
    sum_lt_sum_of_nonempty Bne hno
  simp only [sum_const,nsmul_eq_mul] at hlt
  linarith

lemma uniform_bound {b D t n : ℚ} (hb : 0 < b) (hD : 0 ≤ D)
    (ht : 0 ≤ t) (_hn : 0 ≤ n) (hDb : 5*D ≤ 2*b) (htn : 10*t ≤ 3*n)
    {T : ℚ} (hT : T ≤ b*D) :
    25 * ((t/b)^2*T) ≤ n^2 := by
  have hdiv : D/b ≤ 2/5 := (div_le_iff₀ hb).2 (by linarith)
  have ht2 : t^2 ≤ (3*n/10)^2 := by
    exact pow_le_pow_left₀ ht (by linarith) 2
  calc 25 * ((t/b)^2*T) ≤ 25*(t/b)^2*(b*D) := by
         rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hT (by positivity)
       _ = 25*t^2*(D/b) := by field_simp
       _ ≤ 25*(3*n/10)^2*(2/5) := by gcongr
       _ ≤ n^2 := by nlinarith [sq_nonneg n]

lemma mean_bound {b D p n t S T : ℚ} (hb : 0 < b) (hD : 0 < D) (hp : 0 < p)
    (_hn : 0 < n) (_ht : 0 ≤ t) (hcs : S^2 ≤ b*T)
    (htn : 10*t ≤ 3*n) (hbn : b = p+t) (hpn : n ≤ 10*p) (hpu : p ≤ D)
    (hDu : 5*D ≤ n) :
    25*(b*S-2*(p/D)*T) ≤ b*n^2 := by
  let s := p/D
  have hs : 0 < s := div_pos hp hD
  have hSD : s*D = p := div_mul_cancel₀ _ (ne_of_gt hD)
  have hbound : 5*b^2 ≤ 8*p*n := by
    have hu : b^2 ≤ (p+3*n/10)^2 :=
      pow_le_pow_left₀ (le_of_lt hb) (by linarith) 2
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p-n/10 by linarith)
      (show p-9*n/10 ≤ 0 by linarith)]
  have he : 25*b^2 ≤ 8*s*n^2 := by
    apply (mul_le_mul_iff_right₀ hD).mp
    calc D*(25*b^2) = 5*D*(5*b^2) := by ring
         _ ≤ n*(8*p*n) := by gcongr
         _ = D*(8*s*n^2) := by rw [← hSD]; ring
  have hsc : 8*s*b*(b*S-2*s*T) ≤ b^4 := by
    nlinarith only [sq_nonneg (4*s*S-b^2),
      mul_nonneg (sq_nonneg (4*s)) (sub_nonneg.mpr hcs)]
  change 25*(b*S-2*s*T) ≤ b*n^2
  apply (mul_le_mul_iff_left₀ (show 0 < 8*s*b by positivity)).mp
  calc 25*(b*S-2*s*T)*(8*s*b) = 25*(8*s*b*(b*S-2*s*T)) := by ring
       _ ≤ 25*b^4 := by linarith only [hsc]
       _ = (25*b^2)*b^2 := by ring
       _ ≤ (8*s*n^2)*b^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
       _ = b*n^2*(8*s*b) := by ring

/- If an independent block of cardinality h avoids the entire exterior B, then the
small degree forced in B gives a useful fractional choice, by averaging or deletion. -/
theorem exterior_profile (E : V → V → ℚ) (B : Finset V)
    (hs : ∀ i j, E i j = E j i) (htf : ∀ i j k, E i j * E i k * E j k = 0)
    (he : ∀ i j, 0 ≤ E i j ∧ E i j ≤ 1) (h a n : ℚ)
    (hn : 0 < n) (hi : n ≤ 5*h) (hu : 5*h < 2*n) (ha : 5*a ≤ 2*n)
    (hpart : h+a+B.card=n) (hdeg : ∀ x ∈ B, (∑ k₃ ∈ B, E x k₃) ≤ 2*n/5-h) :
    ∃ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) ∧ n/2 ≤ h+∑ x ∈ B, f x ∧
      25*(∑ u₀ ∈ B, ∑ v₀ ∈ B, E u₀ v₀ * f u₀ * f v₀) ≤ n^2 := by
  let b : ℚ := B.card
  let t := n/2-h
  let p := n/2-a
  let D := 2*n/5-h
  have ht : 0 < t := by dsimp [t]; linarith
  have hp : 0 < p := by dsimp [p]; linarith
  have hD : 0 < D := by dsimp [D]; linarith
  have hbn : b = p+t := by dsimp [b,p,t]; linarith
  have hb : 0 < b := by linarith
  have htn : 10*t ≤ 3*n := by dsimp [t]; linarith
  have hpn : n ≤ 10*p := by dsimp [p]; linarith
  have hDu : 5*D ≤ n := by dsimp [D]; linarith
  have htD : t = D+n/10 := by dsimp [D,t]; ring
  have hde : ∀ x ∈ B, (∑ k₃ ∈ B, E x k₃) ≤ D := hdeg
  by_cases hcase : D ≤ p
  · have hT : (∑ k₀ ∈ B, ∑ k₁ ∈ B, E k₀ k₁) ≤ b*D := by
      calc _ ≤ ∑ _x ∈ B,D := sum_le_sum hde
           _ = _ := by simp [b]
    refine ⟨fun _ => t/b, fun _ => ⟨le_of_lt (div_pos ht hb),
      (div_le_one hb).2 (by linarith)⟩, ?_, ?_⟩
    · simp only [sum_const,nsmul_eq_mul]
      change _ ≤ h+b*(t/b)
      rw [mul_comm b (t/b),div_mul_cancel₀ _ (ne_of_gt hb)]
      dsimp [t]; linarith
    · rw [constant_energy]
      exact uniform_bound hb hD.le ht.le hn.le (by linarith) htn hT
  · let s := p/D
    have hs0 : 0 < s := div_pos hp hD
    have hs1 : s ≤ 1 := (div_le_one hD).2 (by linarith)
    have hsd : s*D = p := div_mul_cancel₀ _ (ne_of_gt hD)
    have hcs : ((∑ k₀ ∈ B, ∑ k₁ ∈ B, E k₀ k₁))^2 ≤ b * ∑ y ∈ B, ((∑ k₃ ∈ B, E y k₃))^2 :=
      sq_sum_le_card_mul_sum_sq (s:=B) (f:=(fun k₂ => ∑ k₃ ∈ B, E k₂ k₃))
    have hsum : (∑ x ∈ B, 25*(∑ u₀ ∈ B, ∑ v₀ ∈ B, E u₀ v₀ * (fun y => 1-s*E x y) u₀ * (fun y => 1-s*E x y) v₀)) ≤ b*n^2 := by
      rw [← mul_sum, sum_deletions E B hs htf]
      exact mean_bound hb hD hp hn ht.le hcs htn hbn hpn (le_of_not_ge hcase) hDu
    have hB : B.Nonempty := by
      apply Finset.card_pos.mp
      exact_mod_cast (show (0:ℚ) < (B.card:ℚ) from hb)
    obtain ⟨x,hx,hxE⟩ := choose_lower hB _ (n^2) hsum
    refine ⟨fun y => 1-s*E x y, ?_, ?_, hxE⟩
    · intro v
      have hh := he x v
      constructor
      · exact sub_nonneg.mpr (mul_le_one₀ hs1 hh.1 hh.2)
      · linarith only [mul_nonneg hs0.le hh.1]
    · simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum]
      change _ ≤ h+(b-s*(∑ k₃ ∈ B, E x k₃))
      have := mul_le_mul_of_nonneg_left (hde x hx) hs0.le
      rw [hsd] at this
      dsimp [t] at hbn
      linarith
end SparseExpansion

namespace SparseExpansion
open Finset SimpleGraph

/- Every independent block weighing at least one fifth which only sees at most two fifths
of the vertices forces an actual sparse half. The large-independence case is separate. -/
theorem sparse_of_small_neighborhood {V : Type} [Fintype V] (G : SimpleGraph V)
    (htri : ∀ x y z, G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (hα : ∀ J : Set V, G.IsIndepSet J → 5*J.ncard < 2*Fintype.card V)
    (I : Finset V) (hind : G.IsIndepSet (I : Set V)) (hi : Fintype.card V ≤ 5*I.card)
    (ha : 5*({v | ∃ u ∈ I, G.Adj u v} : Set V).ncard ≤ 2*Fintype.card V) :
    ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧
        50*(G.induce S).edgeSet.ncard ≤ Fintype.card V^2 := by
  classical
  let A : Finset V := univ.filter (fun v => ∃ u ∈ I, G.Adj u v)
  have memA {v : V} : v ∈ A ↔ ∃ u ∈ I, G.Adj u v := by simp [A]
  have hAcard : A.card = ({v | ∃ u ∈ I, G.Adj u v} : Set V).ncard := by
    have hh : (A : Set V) = {v | ∃ u ∈ I, G.Adj u v} := Set.ext fun _ => memA
    rw [← hh,Set.ncard_coe_finset]
  rw [← hAcard] at ha
  let B : Finset V := univ \ (I ∪ A)
  let n := Fintype.card V
  have hII : ∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v := fun u hu v hv hadj =>
    hind hu hv (G.ne_of_adj hadj) hadj
  have hiu : 5*I.card < 2*n := by
    simpa [n] using hα (I : Set V) hind
  have hIA : Disjoint I A := by
    rw [Finset.disjoint_left]
    intro x hx hxa
    obtain ⟨u,hu,huv⟩ := memA.mp hxa
    exact hII u hu x hx huv
  have notI {x : V} (hx : x ∈ B) : x ∉ I := by
    exact fun h => (mem_sdiff.mp hx).2 (mem_union_left A h)
  have notA {x : V} (hx : x ∈ B) : x ∉ A := by
    exact fun h => (mem_sdiff.mp hx).2 (mem_union_right I h)
  have hIB : ∀ u ∈ I, ∀ v ∈ B, ¬G.Adj u v :=
    fun u hu v hv hadj => notA hv (memA.mpr ⟨u,hu,hadj⟩)
  have hpart : I.card+A.card+B.card = n := by
    have hh := card_sdiff_add_card_eq_card (subset_univ (I∪A))
    rw [card_union_of_disjoint hIA] at hh
    simpa [B,n,add_comm,add_left_comm,add_assoc] using hh
  let E : V → V → ℚ := fun u v => if G.Adj u v then 1 else 0
  have hsym : ∀ i j, E i j = E j i := fun i j => by simp only [E,G.adj_comm i j]
  have htf : ∀ i j k, E i j * E i k * E j k = 0 := by
    intro i j k
    by_cases h1 : G.Adj i j <;> by_cases h2 : G.Adj i k
    · simp [E,h1,h2,htri i j k h1 h2]
    all_goals simp [E,h1,h2]
  have hbox : ∀ i j, 0 ≤ E i j ∧ E i j ≤ 1 := by
    intro i j; by_cases h : G.Adj i j <;> simp [E,h]
  have hdeg : ∀ x ∈ B, (∑ k₃ ∈ B, E x k₃) ≤ 2*(n:ℚ)/5-(I.card:ℚ) := by
    intro x _
    let C := B.filter (G.Adj x)
    have hC (z : V) (hz : z ∈ C) : z ∈ B ∧ G.Adj x z := mem_filter.mp hz
    have hIC : Disjoint I C := by
      exact Finset.disjoint_left.mpr fun z hz hc => notI (hC z hc).1 hz
    have hJ : G.IsIndepSet ((I ∪ C : Finset V) : Set V) := by
      intro u hu v hv _ huv
      rcases mem_union.mp hu with hui|huc <;> rcases mem_union.mp hv with hvi|hvc
      · exact hII u hui v hvi huv
      · exact hIB u hui v (hC v hvc).1 huv
      · exact hIB v hvi u (hC u huc).1 huv.symm
      · exact htri x u v (hC u huc).2 (hC v hvc).2 huv
    have hbound := hα ((I ∪ C : Finset V) : Set V) hJ
    rw [Set.ncard_coe_finset,card_union_of_disjoint hIC] at hbound
    have hq : (5:ℚ)*((I.card:ℚ)+(C.card:ℚ)) < 2*(n:ℚ) := by exact_mod_cast hbound
    have hd : (∑ k₃ ∈ B, E x k₃) = (C.card:ℚ) := by
      simp only [E]
      rw [← sum_filter]
      simp [C]
    rw [hd]; linarith
  obtain ⟨f,hf,hm,hcost⟩ := exterior_profile E B hsym htf hbox (I.card:ℚ) (A.card:ℚ)
    (n:ℚ) (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast hi)
    (by exact_mod_cast hiu) (by exact_mod_cast ha) (by exact_mod_cast hpart) hdeg
  let g : V → ℚ := fun x => (if x ∈ I then 1 else 0)+(if x ∈ B then f x else 0)
  apply Sparse128.Rounding.fractional_sparse_half_half G g
  · intro x
    by_cases hb : x ∈ B
    · simpa [g,hb,notI hb] using hf x
    · by_cases hi' : x ∈ I <;> simp [g,hb,hi']
  · have heq : ∑ x, g x = (I.card:ℚ)+∑ x ∈ B, f x := by
      simp only [g,sum_add_distrib,Fintype.sum_ite_mem,sum_const,nsmul_eq_mul,mul_one]
    rw [heq]; exact hm
  · have heq : ∀ u v, (if G.Adj u v then g u*g v else 0) =
        if u ∈ B then (if v ∈ B then E u v*f u*f v else 0) else 0 := by
      intro u v
      by_cases huv : G.Adj u v
      · by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
        · simp [g,E,huv,hu,hv,notI hu,notI hv]
        · have hv' : v ∉ I := fun h => hIB v h u hu huv.symm
          simp [g,huv,hu,hv,hv']
        · have hu' : u ∉ I := fun h => hIB u h v hv huv
          simp [g,huv,hu,hv,hu']
        · by_cases hu' : u ∈ I
          · have hv' : v ∉ I := fun h => hII u hu' v h huv
            simp [g,huv,hu,hv,hv']
          · simp [g,huv,hu,hv,hu']
      · simp [E,huv]
    simp only [heq,sum_ite_irrel,Finset.sum_const_zero,Fintype.sum_ite_mem]
    exact hcost

/- A sharp independent-block criterion for arbitrary finite triangle-free graphs. -/
theorem sparse_of_large_block {V : Type} [Fintype V] (G : SimpleGraph V)
    (htf : G.CliqueFree 3) (I : Set V) (hi : G.IsIndepSet I)
    (hbig : Fintype.card V ≤ 5*I.ncard)
    (hsmall : 5*({v | ∃ u ∈ I, G.Adj u v} : Set V).ncard ≤ 2*Fintype.card V) :
    ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧
        50*(G.induce S).edgeSet.ncard ≤ Fintype.card V^2 := by
  classical
  by_contra hno
  have bad : ∀ S : Set V, 2*S.ncard+1 ≥ Fintype.card V →
      50*(G.induce S).edgeSet.ncard > Fintype.card V^2 := fun S hs =>
    lt_of_not_ge (fun he => hno ⟨S,hs,he⟩)
  have hc : I.ncard = I.toFinset.card := Set.ncard_eq_toFinset_card' I
  have hsmall' : 5*({v | ∃ u ∈ I.toFinset, G.Adj u v} : Set V).ncard ≤
      2*Fintype.card V := by simpa only [Set.mem_toFinset] using hsmall
  apply hno
  exact sparse_of_small_neighborhood G
    (fun x y z hxy hxz hyz =>
      ErdosExactR4Helpers26.not_adj_of_cliqueFree_three htf hxy hyz hxz)
    (ErdosExactR4Helpers26.five_mul_indep_lt_two_mul_card G htf bad)
    I.toFinset (by simpa only [Set.coe_toFinset] using hi)
    (hc ▸ hbig) hsmall'

/- In particular, a twin class of size at least n/5 suffices without a neighborhood-size
assumption: the common open neighborhood of a nonempty twin class is independent. -/
theorem sparse_of_large_twins {V : Type} [Fintype V] (G : SimpleGraph V) (htf : G.CliqueFree 3)
    (I : Set V) (hi : G.IsIndepSet I) (hbig : Fintype.card V ≤ 5*I.ncard)
    (u : V) (htwin : ∀ v ∈ I, G.neighborSet v = G.neighborSet u) :
    ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧
        50*(G.induce S).edgeSet.ncard ≤ Fintype.card V^2 := by
  classical
  by_contra hno
  have bad : ∀ S : Set V, 2*S.ncard+1 ≥ Fintype.card V →
      50*(G.induce S).edgeSet.ncard > Fintype.card V^2 := fun S hs =>
    lt_of_not_ge (fun he => hno ⟨S,hs,he⟩)
  have hh : G.IsIndepSet (G.neighborSet u) := by
    intro x hx y hy _ hxy
    exact ErdosExactR4Helpers26.not_adj_of_cliqueFree_three htf hx hxy hy
  have hα := ErdosExactR4Helpers26.five_mul_indep_lt_two_mul_card G htf bad _ hh
  have sub : {v | ∃ w ∈ I, G.Adj w v} ⊆ G.neighborSet u := by
    rintro v ⟨w,hw,hadj⟩
    rw [← htwin w hw]
    exact hadj
  have hle := Set.ncard_le_ncard sub
  exact hno (sparse_of_large_block G htf I hi hbig (by omega))

end SparseExpansion


/-! Unordered edge accounting. The induced degree-sum identity below is from the merged
@iskamag R2 formalization; compare also @ashnewmanjones's R1 identity. -/
namespace ErdosCycleFrame
open Finset SimpleGraph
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


end ErdosCycleFrame


/-! Real specialization of the two-coordinate pipage rounding in @bigdegenenergy #260573 and the general-cost variant in merged @damred #344721. The unordered edge count uses @iskamag. This is infrastructure for transporting irrational certified capacities to actual integer halves. -/
namespace ErdosRealRounding
open Finset SimpleGraph
theorem quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) {a b : V} (hab : a ≠ b) (t : ℝ) :
    let xt : V → ℝ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℝ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℝ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

end ErdosRealRounding


/-! Real specialization of the two-coordinate pipage rounding in @bigdegenenergy #260573 and the general-cost variant in merged @damred #344721. The unordered edge count uses @iskamag. This is infrastructure for transporting irrational certified capacities to actual integer halves. -/
namespace ErdosRealRounding
open Finset SimpleGraph
theorem fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℝ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℝ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℝ) = (k : ℝ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℝ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℝ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℝ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℝ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℝ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℝ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℝ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) < (1 : ℝ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℝ := min (x a) (1 - x b)
      let d2 : ℝ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℝ → (V → ℝ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℝ, ∑ v : V, step t v = (k : ℝ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℝ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℝ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℝ → ℝ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℝ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℝ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

end ErdosRealRounding


/-! Real specialization of the two-coordinate pipage rounding in @bigdegenenergy #260573 and the general-cost variant in merged @damred #344721. The unordered edge count uses @iskamag. This is infrastructure for transporting irrational certified capacities to actual integer halves. -/
namespace ErdosRealRounding
open Finset SimpleGraph
theorem round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (L:ℝ) (hL:0≤ L)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm:(Fintype.card V:ℝ)/2≤∑v:V,x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ 2*L) :
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤ L := by
  have hh : (2:ℕ)*(Fintype.card V/2) ≤ Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2:ℝ)*((Fintype.card V/2:ℕ):ℝ)≤(Fintype.card V:ℝ):=by exact_mod_cast hh
  have hsum : ((Fintype.card V/2:ℕ):ℝ)≤∑v:V,x v:=by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[hk0];rfl, ?_⟩
    have eq:=ErdosCycleFrame.two_mul_induce_edgeSet_ncard G (∅:Finset V)
    simp only [sum_empty] at eq
    have he:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by omega
    rw[he];exact_mod_cast hL
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℝ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℝ := (k : ℝ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℝ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℝ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨S,hSk,?_⟩
    have eq: (2:ℝ)*((G.induce (S:Set V)).edgeSet.ncard:ℝ)=((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ):=by
      exact_mod_cast ErdosCycleFrame.two_mul_induce_edgeSet_ncard G S
    linarith [hSQ,hy_edge,hedge]
end ErdosRealRounding

namespace HostKnownBip29
open Finset SimpleGraph
open scoped Classical
section Count
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- Twice the number of edges of the induced graph on S is the sum of degrees inside S.
lemma two_mul_induce (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
  classical
  set H := G.induce (S : Set V)
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun v => ?_
  simp only [Equiv.refl_apply]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => (w : V)) ?_ ?_ ?_
  · intro w hw
    simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj,
      Function.Embedding.coe_subtype] at hw
    exact mem_filter.mpr ⟨by simp, hw⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro w hw
    obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
    refine ⟨⟨w, by simp [hwS]⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hadj
end Count
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) {a b : V} (hab : a ≠ b) (t : ℚ) :
    let xt : V → ℚ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℚ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℚ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℚ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℚ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℚ) = (k : ℚ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℚ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℚ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℚ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℚ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℚ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℚ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℚ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℚ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) < (1 : ℚ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℚ := min (x a) (1 - x b)
      let d2 : ℚ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℚ → (V → ℚ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℚ, ∑ v : V, step t v = (k : ℚ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℚ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℚ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℚ → ℚ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℚ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℚ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) (L:ℚ) (hL:0≤ L)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm:(Fintype.card V:ℚ)/2≤∑v:V,x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ 2*L) :
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ L := by
  have hh : (2:ℕ)*(Fintype.card V/2) ≤ Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2:ℚ)*((Fintype.card V/2:ℕ):ℚ)≤(Fintype.card V:ℚ):=by exact_mod_cast hh
  have hsum : ((Fintype.card V/2:ℕ):ℚ)≤∑v:V,x v:=by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[hk0];rfl, ?_⟩
    have eq:=two_mul_induce G (∅:Finset V)
    simp only [sum_empty] at eq
    have he:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by omega
    rw[he];exact_mod_cast hL
  · have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℚ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℚ := (k : ℚ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℚ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℚ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨S,hSk,?_⟩
    have eq: (2:ℚ)*((G.induce (S:Set V)).edgeSet.ncard:ℚ)=((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ):=by
      exact_mod_cast two_mul_induce G S
    linarith [hSQ,hy_edge,hedge]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sum_guard {V:Type} [Fintype V] [DecidableEq V] (S:Finset V)(f:V→ℚ):
    (∑x:V,if x∈S then f x else 0)=∑x∈S,f x :=by
  simpa only [filter_mem_eq_inter,univ_inter] using (sum_filter (s:=(univ:Finset V)) (fun x=>x∈S) f).symm

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sum_mark :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := by
  intro mark
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @HostKnownBip29.sum_guard
  have sum_mark {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) : (∑x:V,mark S x)=(S.card:ℚ) :=by
    rw[show (∑x:V,mark S x)=(∑x:V,if x∈S then (1:ℚ) else 0) by rfl,sum_guard];simp
  exact @sum_mark

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem symmetric :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := by
  intro energy
  have symmetric {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ):
      energy G f g=energy G g f:=by
    unfold energy;rw[sum_comm];apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e,e.symm,mul_comm]
    · have ne:¬G.Adj y x:=fun h=>e h.symm
      simp[e,ne]
  exact @symmetric

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem linR :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := by
  intro energy
  have linR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g h:V→ℚ)(s:ℚ):
      energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h :=by
    unfold energy;rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro x _
    rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e];ring
    · simp[e]
  exact @linR

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem quadratic :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
    energy G f f+2*s*energy G f g+s^2*energy G g g := by
  intro energy
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @HostKnownBip29.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @HostKnownBip29.linR
  have quadratic {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
    energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
      energy G f f+2*s*energy G f g+s^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>f x+s*g x) h=energy G f h+s*energy G g h:=by
      calc _=energy G h (fun x=>f x+s*g x):=symmetric G _ _
           _=_:=by rw[linR,symmetric G h f,symmetric G h g]
    rw[linR,left f,left g,symmetric G g f];ring
  exact @quadratic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem count :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := by
  intro mark energy
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @HostKnownBip29.sum_guard
  have count {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V):
      energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) :=by
    have one (x:V):(∑y:V,if G.Adj x y then mark T y else 0)=(#(T.filter (G.Adj x)):ℚ):=by
      calc _ = ∑y:V,if y∈T then (if G.Adj x y then (1:ℚ) else 0) else 0 := by
            apply sum_congr rfl;intro y _;by_cases e:G.Adj x y <;> by_cases k:y∈T <;> simp[e,k,mark]
           _ = _ := by rw[sum_guard,←sum_filter];simp
    unfold energy
    calc _ = ∑x:V,if x∈S then (#(T.filter (G.Adj x)):ℚ) else 0 :=by
            apply sum_congr rfl;intro x _
            by_cases h:x∈S
            · simp only[h,mark,↓reduceIte,one_mul];simpa [mark] using one x
            · simp [mark,h]
         _ = _ :=by rw[sum_guard,Nat.cast_sum]
  exact @count

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem no_edges :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @HostKnownBip29.count
  have no_edges {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V)
      (h:∀x∈S,∀y∈T,¬G.Adj x y): energy G (mark S) (mark T)=0:=by
    rw[count];have hh:(∑x∈S,#(T.filter (G.Adj x)))=0:=by
      apply sum_eq_zero;intro x hx
      apply card_eq_zero.mpr;exact filter_eq_empty_iff.mpr (h x hx)
    rw[hh];simp
  exact @no_edges

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem scaleR :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := by
  intro energy
  have scaleR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
      energy G f (fun x=>s*g x)=s*energy G f g:=by
    unfold energy;rw[mul_sum];apply sum_congr rfl;intro x _;rw[mul_sum];apply sum_congr rfl;intro y _
    by_cases adj:G.Adj x y
    · simp[adj];ring
    · simp[adj]
  exact @scaleR

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mixCost :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
    s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := by
  intro energy
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @HostKnownBip29.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @HostKnownBip29.linR
  have scaleR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := @HostKnownBip29.scaleR
  have mixCost {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s t:ℚ):
    energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
      s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>s*f x+t*g x) h=s*energy G f h+t*energy G g h:=by
      calc _ = energy G h (fun x=>s*f x+t*g x):=symmetric G _ _
           _ = _ :=by rw[linR,scaleR,symmetric G h f,symmetric G h g]
    rw[linR,scaleR,left f,left g,symmetric G g f];ring
  exact @mixCost

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mono_plan :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := by
  intro energy halfPlan
  have mono_plan {V:Type} [Fintype V] {G:SimpleGraph V}[DecidableRel G.Adj]{n l m:ℚ}(h:halfPlan G n l)(hm:l≤ m):halfPlan G n m:=by
    obtain ⟨p,hb,hs,hq⟩:=h;exact ⟨p,hb,hs,hq.trans hm⟩
  exact @mono_plan

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem totalEnergy :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], energy G (fun _=>1) (fun _=>1) = 2*(G.edgeSet.ncard:ℚ) := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @HostKnownBip29.count
  have totalEnergy {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
      energy G (fun _=>1) (fun _=>1) = 2*(G.edgeSet.ncard:ℚ) := by
    have wu : (fun (_:V)=>(1:ℚ))=mark (univ:Finset V) := by funext x;simp [mark]
    rw[wu,count]
    have z : (∑ x : V, #(univ.filter (G.Adj x))) = 2 * G.edgeSet.ncard := by
      simp_rw [←G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree]
      rw[←G.coe_edgeFinset,Set.ncard_coe_finset];exact G.sum_degrees_eq_twice_card_edges
    exact_mod_cast z
  exact @totalEnergy

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem partCount :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @HostKnownBip29.count
  have partCount {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V):
   energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by
   rw[count,←two_mul_induce];push_cast;rfl
  exact @partCount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem highIndependent {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
 (B:Finset V){u v:V}(hu:B.card<2*(B.filter (G.Adj u)).card)(hv:B.card<2*(B.filter (G.Adj v)).card):¬G.Adj u v:=by
 intro uv
 have dis:Disjoint (B.filter (G.Adj u)) (B.filter (G.Adj v)):=by
   apply Finset.disjoint_left.mpr
   intro w hwu hwv
   exact tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,(mem_filter.mp hwu).2,(mem_filter.mp hwv).2⟩)
 have size:=card_le_card (union_subset (filter_subset (G.Adj u) B) (filter_subset (G.Adj v) B))
 rw[card_union_of_disjoint dis]at size;omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem twoShoreExact :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := by
  intro mark energy halfPlan
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @HostKnownBip29.sum_mark
  have mixCost : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
        s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := @HostKnownBip29.mixCost
  have twoShoreExact {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (A B:Finset V)(disj:Disjoint A B)(u v:ℚ)(u0:0≤ u)(u1:u≤1)(v0:0≤ v)(v1:v≤1)
   (mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2):
   halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)):=by
   let f:=fun x:V=>u*mark A x+v*mark B x
   have box (x:V):0≤ f x ∧ f x≤1:=by
     by_cases xa:x∈A
     · have xb:x∉B:=fun h=>Finset.disjoint_left.mp disj xa h
       simpa[f,mark,xa,xb] using And.intro u0 u1
     · by_cases xb:x∈B
       · simpa[f,mark,xa,xb] using And.intro v0 v1
       · simp[f,mark,xa,xb]
   refine ⟨f,box,?_,?_⟩
   · dsimp[f];rw[sum_add_distrib,←mul_sum,←mul_sum,sum_mark,sum_mark];exact mass
   · dsimp[f];rw[mixCost];apply le_of_eq;ring
  exact @twoShoreExact

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem lowTraffic :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card), 2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @HostKnownBip29.count
  have lowTraffic {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](L B:Finset V)
   (low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card):
   2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card:=by
   rw[count];exact_mod_cast (show 2*(∑x∈L,(B.filter (G.Adj x)).card)≤ L.card*B.card by
     rw[mul_sum]
     calc _ ≤ ∑_x∈L,B.card:=Finset.sum_le_sum low
          _ = _:=by simp)
  exact @lowTraffic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem alonePlan :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V) (_big:(Fintype.card V:ℚ)/2≤ S.card) (_n0:0<(Fintype.card V:ℚ)), halfPlan G (Fintype.card V) (((Fintype.card V:ℚ)/(2*S.card))^2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)) := by
  intro mark energy halfPlan
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @HostKnownBip29.mono_plan
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @HostKnownBip29.partCount
  have twoShoreExact : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := @HostKnownBip29.twoShoreExact
  have alonePlan {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (S:Finset V)(big:(Fintype.card V:ℚ)/2≤ S.card)(n0:0<(Fintype.card V:ℚ)):
   halfPlan G (Fintype.card V) (((Fintype.card V:ℚ)/(2*S.card))^2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)):=by
   let s:ℚ:=Fintype.card V/(2*S.card)
   have sp:0<(S.card:ℚ):=by linarith
   have s0:0≤ s:=by dsimp[s];positivity
   have s1:s≤1:=(div_le_one (by positivity)).2 (by linarith only[big])
   have eq:s*(2*S.card)=Fintype.card V:=div_mul_cancel₀ _ (by positivity)
   have p:=twoShoreExact G S ∅ (by simp) s 0 s0 s1 (by norm_num) (by norm_num)
       (by simp only[zero_mul,add_zero];linarith only[eq])
   rw[partCount G S]at p
   exact mono_plan p (by dsimp[s];apply le_of_eq;ring)
  exact @alonePlan

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem markPairCap :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T)≤(S.card:ℚ)*T.card := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @HostKnownBip29.count
  have markPairCap {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V):
   energy G (mark S) (mark T)≤(S.card:ℚ)*T.card:=by
   rw[count]
   have h:(∑x∈S,(T.filter (G.Adj x)).card)≤ S.card*T.card:=by
     calc _ ≤ ∑_x∈S,T.card:=by apply sum_le_sum;intro x _;exact card_le_card (filter_subset _ _)
          _ = _:=by simp
   exact_mod_cast h
  exact @markPairCap

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem markJoin :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := by
  intro mark
  have markJoin {V:Type}[DecidableEq V](E B:Finset V)(d:Disjoint E B):
   mark (E∪B) = fun v=>mark E v+1*mark B v:=by
   funext v
   by_cases e:v∈E
   · have b:v∉B:=fun b=>Finset.disjoint_left.mp d e b
     simp[mark,e,b]
   · by_cases b:v∈B <;> simp[mark,e,b]
  exact @markJoin

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sharpNeighborFill :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B E:Finset V) (_dj:Disjoint L B) (_sub:E⊆L) (_ind:∀u∈E,∀v∈E,¬G.Adj u v) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card) (g:ℚ) (_g0:0≤ g) (_lg:g<L.card) (_save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B)) (_mass:g+B.card=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)) := by
  intro mark energy halfPlan
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @HostKnownBip29.linR
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := @HostKnownBip29.quadratic
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @HostKnownBip29.no_edges
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @HostKnownBip29.mono_plan
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @HostKnownBip29.partCount
  have twoShoreExact : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := @HostKnownBip29.twoShoreExact
  have lowTraffic : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card), 2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card := @HostKnownBip29.lowTraffic
  have markPairCap : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T)≤(S.card:ℚ)*T.card := @HostKnownBip29.markPairCap
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @HostKnownBip29.markJoin
  have sharpNeighborFill {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (L B E:Finset V)(dj:Disjoint L B)(sub:E⊆L)(ind:∀u∈E,∀v∈E,¬G.Adj u v)
   (low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card)(g:ℚ)(g0:0≤ g)(lg:g<L.card)
   (save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B))(mass:g+B.card=(Fintype.card V:ℚ)/2):
   halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)):=by
   let e:ℚ:=E.card;let b:ℚ:=B.card;let y:ℚ:=(G.induce (B:Set V)).edgeSet.ncard
   have z:=no_edges G E E ind
   have EB:Disjoint E B:=Disjoint.mono_left sub dj
   have cl:2*energy G (mark E) (mark B)≤ e*b:=lowTraffic G E B (fun w h=>low w (sub h))
   by_cases enough:g≤ e
   · by_cases ez:e=0
     · have gz:g=0:=by linarith only[enough,ez,g0]
       have p:=twoShoreExact G E B EB 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only[gz,mass])
       rw[partCount G B]at p
       apply mono_plan p;rw[gz];ring_nf;rfl
     have ep:0<e:=lt_of_le_of_ne (by dsimp[e];positivity) (Ne.symm ez)
     let u:=g/e
     have u0:0≤ u:=div_nonneg g0 ep.le
     have ue:u*e=g:=div_mul_cancel₀ _ ez
     have p:=twoShoreExact G E B EB u 1 u0 ((div_le_one ep).2 enough) (by norm_num) (by norm_num) (by change u*e+1*b=_;linarith only[ue,mass])
     rw[z,partCount G B]at p
     apply mono_plan p
     change _ ≤ y+g*(b/2)
     change _ ≤ e*b at cl
     have bound:=mul_le_mul_of_nonneg_left cl u0
     rw[←ue];dsimp[y];nlinarith only[bound]
   · let F:=L\E;let f:ℚ:=F.card
     have length:F.card+E.card=L.card:=by dsimp[F];exact card_sdiff_add_card_eq_card sub
     have len:f+e=(L.card:ℚ):=by dsimp[f,e];exact_mod_cast length
     have ep:e<g:=lt_of_not_ge enough
     have fp:0<f:=by linarith only[len,ep,lg]
     let u:=(g-e)/f
     have u0:0≤ u:=div_nonneg (sub_nonneg.mpr ep.le) fp.le
     have u1:u≤1:=(div_le_one fp).2 (by linarith only[lg,len])
     have uf:u*f=g-e:=div_mul_cancel₀ _ fp.ne'
     have Fs:F⊆L:=sdiff_subset
     have fE:Disjoint F E:=Finset.disjoint_left.mpr (fun _ hx he=>(mem_sdiff.mp hx).2 he)
     have fB:Disjoint F B:=Disjoint.mono_left Fs dj
     have fU:Disjoint F (E∪B):=Finset.disjoint_union_right.mpr ⟨fE,fB⟩
     have qu:(↑((E∪B).card):ℚ)=e+b:=by rw[card_union_of_disjoint EB];dsimp[e,b];push_cast;rfl
     have p:=twoShoreExact G F (E∪B) fU u 1 u0 u1 (by norm_num) (by norm_num) (by change u*f+1*_=_;rw[qu];linarith only[mass,uf])
     rw[markJoin E B EB,quadratic,linR,z,partCount G B]at p
     have FF:energy G (mark F) (mark F)≤ f*f:=markPairCap G F F
     have FE:energy G (mark F) (mark E)≤ f*e:=markPairCap G F E
     have FB:2*energy G (mark F) (mark B)≤ f*b:=lowTraffic G F B (fun w h=>low w (Fs h))
     have ff:=mul_le_mul_of_nonneg_left FF (sq_nonneg u);have fe:=mul_le_mul_of_nonneg_left FE u0;have fb:=mul_le_mul_of_nonneg_left FB u0
     have ge:g=u*f+e:=by linarith only[uf]
     change g*(g-e)≤ e*(b/2)-energy G (mark E) (mark B) at save
     apply mono_plan p
     change _≤ y+g*(b/2)
     rw[ge]at save ⊢
     dsimp[y];nlinarith only[ff,fe,fb,save,sq_nonneg (u*f)]
  exact @sharpNeighborFill

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem insertInduced :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (B:Finset V) (v:V) (_out:v∉B), ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=(G.induce (B:Set V)).edgeSet.ncard+(B.filter (G.Adj v)).card := by
  intro mark energy
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := @HostKnownBip29.quadratic
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @HostKnownBip29.count
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @HostKnownBip29.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @HostKnownBip29.partCount
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @HostKnownBip29.markJoin
  have insertInduced {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (B:Finset V)(v:V)(out:v∉B):
   ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=(G.induce (B:Set V)).edgeSet.ncard+(B.filter (G.Adj v)).card:=by
   have form:insert v B=({v}:Finset V)∪B:=by simp
   have dj:Disjoint ({v}:Finset V) B:=by simpa using out
   have z:energy G (mark {v}) (mark {v})=0:=no_edges G _ _ (by intro x hx y hy;simp_all)
   have c:energy G (mark {v}) (mark B)=((B.filter (G.Adj v)).card:ℚ):=by simp[count]
   have h:=partCount G (insert v B)
   have u:mark (insert v B)=fun x=>mark {v} x+1*mark B x:=by rw[form,markJoin _ _ dj]
   rw[u,quadratic,z,c,partCount G B]at h
   change ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=_
   linarith only[h]
  exact @insertInduced

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem growSeed {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (S:Finset V)(k:ℕ)(start:S.card≤ k)(g:ℚ):
 ∃B:Finset V,S⊆B ∧ B.card≤ k ∧
 ((G.induce (B:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((B.card:ℚ)-S.card) ∧
 (B.card=k ∨ ∀w∉B,g<((B.filter (G.Adj w)).card:ℚ)):=by
 classical
 let P (T:Finset V):Prop:=S⊆T ∧ T.card≤ k ∧
   ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((T.card:ℚ)-S.card)
 let F:Finset (Finset V):=univ.filter P
 have non:F.Nonempty:=by refine ⟨S,mem_filter.mpr ⟨mem_univ _,?_⟩⟩;simpa [P] using start
 obtain ⟨B,hB,best⟩:=exists_max_image F (fun T=>T.card) non
 obtain ⟨ss,sz,cost⟩:= (show P B from (mem_filter.mp hB).2)
 refine ⟨B,ss,sz,cost,?_⟩
 by_cases full:B.card=k
 · exact Or.inl full
 · right;intro w out;by_contra! h
   have newSize:(insert w B).card=B.card+1:=card_insert_of_notMem out
   have nq:((insert w B).card:ℚ)=(B.card:ℚ)+1:=by exact_mod_cast newSize
   have inc:=insertInduced G B w out
   have ins:P (insert w B):=by
     refine ⟨ss.trans (subset_insert _ _),by omega,?_⟩
     rw[nq];linarith only[cost,h,inc]
   have large:=best (insert w B) (mem_filter.mpr ⟨mem_univ _,ins⟩)
   change (insert w B).card≤ B.card at large;omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem swapNeighborWeights {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (L B:Finset V)(f:V→ℚ):
 (∑v∈B,∑w∈L.filter (G.Adj v),f w)=∑w∈L,((B.filter (G.Adj w)).card:ℚ)*f w:=by
 simp_rw[sum_filter];rw[sum_comm];apply sum_congr rfl;intro w _
 calc (∑ v∈B, if G.Adj v w then f w else 0)=∑v∈B, if G.Adj w v then f w else 0:=by
        apply sum_congr rfl;intro v _;by_cases e:G.Adj v w
        · simp[e,e.symm]
        · have e2:¬ G.Adj w v:=fun h=>e h.symm
          simp[e,e2]
      _= _:=by rw[←sum_filter];simp

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem gainWitness :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (g:ℚ) (_g0:0≤ g) (_many:2*g≤ L.card) (_bp:B.Nonempty) (_upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card) (_lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)), ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B) := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @HostKnownBip29.count
  have swapNeighborWeights : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (f:V→ℚ), (∑v∈B,∑w∈L.filter (G.Adj v),f w)=∑w∈L,((B.filter (G.Adj w)).card:ℚ)*f w := @HostKnownBip29.swapNeighborWeights
  have gainWitness {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (L B:Finset V)(g:ℚ)(g0:0≤ g)(many:2*g≤ L.card)(bp:B.Nonempty)
   (upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card)(lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)):
   ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B):=by
   let d (w:V):ℚ:=(B.filter (G.Adj w)).card
   let E (v:V):=L.filter (G.Adj v)
   let b:ℚ:=B.card;let l:ℚ:=L.card
   have b0:0≤ b:=by dsimp[b];positivity
   have recover (v:V):∑w∈E v,(b/2-d w)=(E v).card*(b/2)-energy G (mark (E v)) (mark B):=by
     rw[sum_sub_distrib,count,Nat.cast_sum];simp[d]
   have sumE:(∑v∈B,((E v).card:ℚ))=∑w∈L,d w:=by
     simpa [E,d] using swapNeighborWeights G L B (fun _=>1)
   have total:(∑v∈B,∑w∈E v,(b/2-d w))=∑w∈L,d w*(b/2-d w):=swapNeighborWeights G L B _
   have lo:g*(l*(b/2)-∑w∈L,d w)≤∑w∈L,d w*(b/2-d w):=by
     have h:=sum_le_sum (s:=L) (fun w hw=>mul_le_mul_of_nonneg_right (lower w hw) (show 0≤ b/2-d w by
       have hh:2*d w≤ b:=by dsimp[b,d];exact_mod_cast upper w hw
       linarith only[hh]))
     rw[←mul_sum,sum_sub_distrib]at h;simpa [l]using h
   have left:(∑v∈B,g*(g-(E v).card))=b*g^2-g*(∑w∈L,d w):=by
     rw[←mul_sum,sum_sub_distrib,sumE];simp only[sum_const,nsmul_eq_mul];dsimp[b];ring
   by_contra! h
   have ht:=sum_lt_sum_of_nonempty bp (fun v hv=>show (∑w∈E v,(b/2-d w))<g*(g-(E v).card) by
     rw[recover];exact lt_of_not_ge (h v hv))
   rw[total,left]at ht
   have mn:=mul_le_mul_of_nonneg_right many (mul_nonneg g0 b0)
   change 2*g*(g*b)≤ l*(g*b) at mn
   linarith only[lo,ht,mn]
  exact @gainWitness

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedExtend :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_low:3*Fintype.card V≤8*S.card) (_small:S.card≤ Fintype.card V/2) (_maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→ J.card≤ S.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
    (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2 := by
  intro mark energy halfPlan
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @HostKnownBip29.mono_plan
  have highIndependent : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (B:Finset V) {u v:V} (_hu:B.card<2*(B.filter (G.Adj u)).card) (_hv:B.card<2*(B.filter (G.Adj v)).card), ¬G.Adj u v := @HostKnownBip29.highIndependent
  have sharpNeighborFill : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B E:Finset V) (_dj:Disjoint L B) (_sub:E⊆L) (_ind:∀u∈E,∀v∈E,¬G.Adj u v) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card) (g:ℚ) (_g0:0≤ g) (_lg:g<L.card) (_save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B)) (_mass:g+B.card=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)) := @HostKnownBip29.sharpNeighborFill
  have growSeed : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V) (k:ℕ) (_start:S.card≤ k) (g:ℚ), ∃B:Finset V,S⊆B ∧ B.card≤ k ∧
     ((G.induce (B:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((B.card:ℚ)-S.card) ∧
     (B.card=k ∨ ∀w∉B,g<((B.filter (G.Adj w)).card:ℚ)) := @HostKnownBip29.growSeed
  have gainWitness : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (g:ℚ) (_g0:0≤ g) (_many:2*g≤ L.card) (_bp:B.Nonempty) (_upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card) (_lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)), ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B) := @HostKnownBip29.gainWitness
  have seedExtend {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (S:Finset V)(low:3*Fintype.card V≤8*S.card)(small:S.card≤ Fintype.card V/2)
   (maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→ J.card≤ S.card):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
      (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2:=by
   classical
   let n:ℚ:=Fintype.card V;let s:ℚ:=S.card;let r:=n/2-s
   let y0:ℚ:=(G.induce (S:Set V)).edgeSet.ncard
   have sn0:0≤ s:=by dsimp[s];positivity
   have smallN:2*S.card≤ Fintype.card V:=by omega
   have sn:2*s≤ n:=by dsimp only[s,n];exact_mod_cast smallN
   have lower:3*n≤8*s:=by dsimp only[s,n];exact_mod_cast low
   have r0:0≤ r:=by dsimp[r];linarith only[sn]
   obtain ⟨B,sub,sz,cost,stop⟩:=growSeed G S (Fintype.card V/2) small r
   let b:ℚ:=B.card;let y:ℚ:=(G.induce (B:Set V)).edgeSet.ncard;let g:=n/2-b
   have bs:s≤ b:=by dsimp[s,b];exact_mod_cast card_le_card sub
   have szN:2*B.card≤ Fintype.card V:=by omega
   have bn:2*b≤ n:=by dsimp[b,n];exact_mod_cast szN
   have g0:0≤ g:=by dsimp[g];linarith only[bn]
   have gr:g≤ r:=by dsimp[g,r];linarith only[bs]
   change y≤ y0+r*(b-s) at cost
   by_cases full:B.card=Fintype.card V/2
   · refine ⟨B,full,?_⟩
     have m:=mul_nonneg r0 (show 0≤ s/2-(b-s) by linarith only[bn,lower,sn0])
     change y≤ y0+s*r/2;linarith only[cost,m]
   have stable:=stop.resolve_left full
   have gpN:2*B.card<Fintype.card V:=by omega
   have gp:0<g:=by
     have h:2*b<n:=by dsimp only[b,n];exact_mod_cast gpN
     dsimp[g];linarith only[h]
   let A:=Bᶜ
   let L:=A.filter (fun w=>2*(B.filter (G.Adj w)).card≤ B.card)
   let J:=A\L
   have cardA:A.card+B.card=Fintype.card V:=card_compl_add_card B
   have cardJ:J.card+L.card=A.card:=card_sdiff_add_card_eq_card (filter_subset _ A)
   have indJ:∀u∈J,∀v∈J,¬G.Adj u v:=by
     intro u hu v hv
     have huA: u∈A :=(mem_sdiff.mp hu).1;have hvA:v∈A:=(mem_sdiff.mp hv).1
     have huL:u∉L:=(mem_sdiff.mp hu).2;have hvL:v∉L:=(mem_sdiff.mp hv).2
     apply highIndependent G tri B
     · exact lt_of_not_ge (fun h=>huL (mem_filter.mpr ⟨huA,h⟩))
     · exact lt_of_not_ge (fun h=>hvL (mem_filter.mpr ⟨hvA,h⟩))
   have cap:=maximum J indJ
   have manyN:Fintype.card V≤2*B.card+L.card:=by have h:=card_le_card sub;omega
   have many:2*g≤ L.card:=by
     have h:n≤2*b+L.card:=by dsimp only[n,b];exact_mod_cast manyN
     dsimp[g];linarith only[h]
   have lowL (w:V)(hw:w∈L):2*(B.filter (G.Adj w)).card≤ B.card:=(mem_filter.mp hw).2
   have lowerL (w:V)(hw:w∈L):g≤((B.filter (G.Adj w)).card:ℚ):=by
     have ha:w∈A:=(mem_filter.mp hw).1
     have hn:w∉B:=mem_compl.mp ha
     exact gr.trans (stable w hn).le
   have nonB:B.Nonempty:=card_pos.mp (by have h:=card_le_card sub;omega)
   obtain ⟨v,hv,save⟩:=gainWitness G L B g g0 many nonB lowL lowerL
   let E:=L.filter (G.Adj v)
   have ed:Disjoint L B:=Finset.disjoint_left.mpr (fun x hx hb=>mem_compl.mp (show x∈A from (mem_filter.mp hx).1) hb)
   have indE:∀x∈E,∀w∈E,¬G.Adj x w:=by
     intro x hx w hw he
     exact tri {v,x,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hw).2,he⟩)
   have pl:=sharpNeighborFill G L B E ed (filter_subset _ _) indE lowL g g0 (by linarith only[gp,many]) save
        (by change g+b=n/2;dsimp[g];ring)
   have m:=mul_nonneg (sub_nonneg.mpr bs) (show 0≤ b-3*r by dsimp[r];linarith only[bs,lower])
   have endp:y+g*(b/2)≤ y0+s*r/2:=by dsimp[r,g]at *;linarith only[cost,m]
   have ans:=mono_plan pl endp
   obtain ⟨w,box,mass,bound⟩:=ans
   have elem:0≤ y0+s*r/2:=by dsimp[y0];positivity
   obtain ⟨T,eq,le⟩:=round_to G w (y0+s*r/2)
      elem box mass.ge (show energy G w w≤2*(y0+s*r/2) by linarith)
   exact ⟨T,eq,le⟩
  exact @seedExtend

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem independentFloor :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @HostKnownBip29.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @HostKnownBip29.partCount
  have independentFloor {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (J:Finset V)(ind:∀u∈J,∀v∈J,¬G.Adj u v)(big:Fintype.card V/2≤ J.card):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   obtain ⟨T,sub,sz⟩:=Finset.exists_subset_card_eq big
   have h:=no_edges G T T (fun x hx y hy=>ind x (sub hx) y (sub hy))
   rw[partCount G T]at h
   have hz:(G.induce (T:Set V)).edgeSet.ncard=0:=by exact_mod_cast (show ((G.induce (T:Set V)).edgeSet.ncard:ℚ)=0 by linarith)
   exact ⟨T,sz,by rw[hz,Nat.mul_zero];exact Nat.zero_le _⟩
  exact @independentFloor

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem robustSparseSeed :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_lo:2*Fintype.card V≤5*S.card) (_small:S.card≤ Fintype.card V/2) (_seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @HostKnownBip29.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @HostKnownBip29.partCount
  have seedExtend : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_low:3*Fintype.card V≤8*S.card) (_small:S.card≤ Fintype.card V/2) (_maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→ J.card≤ S.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
        (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2 := @HostKnownBip29.seedExtend
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @HostKnownBip29.independentFloor
  have robustSparseSeed {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (S:Finset V)(lo:2*Fintype.card V≤5*S.card)(small:S.card≤ Fintype.card V/2)
   (seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let P (T:Finset V):Prop:=∀u∈T,∀v∈T,¬G.Adj u v
   let F:Finset (Finset V):=univ.filter P
   have non:F.Nonempty:=by refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩;simp[P]
   obtain ⟨J,hJ,best⟩:=exists_max_image F (fun T=>T.card) non
   have independent:P J:=(mem_filter.mp hJ).2
   have universal:∀T:Finset V,P T→ T.card≤ J.card:=fun T h=>best T (mem_filter.mpr ⟨mem_univ _,h⟩)
   have out (T:Finset V)(size:T.card=Fintype.card V/2)(cost:((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2/50):
       ∃A:Finset V,A.card=Fintype.card V/2 ∧ 50*(G.induce (A:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
     exact ⟨T,size,by exact_mod_cast (show 50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2 by linarith)⟩
   by_cases bigger:J.card≤ S.card
   · obtain ⟨T,sz,le⟩:=seedExtend G tri S (by omega) small (fun A h=>(universal A h).trans bigger)
     exact out T sz (le.trans seed)
   by_cases big:Fintype.card V/2≤ J.card
   · exact independentFloor G J independent big
   have smallJ:J.card≤ Fintype.card V/2:=le_of_not_ge big
   obtain ⟨T,sz,le⟩:=seedExtend G tri J (by omega) smallJ universal
   have hz:=no_edges G J J independent
   rw[partCount G J]at hz
   have l:2*(Fintype.card V:ℚ)≤5*(J.card:ℚ):=by exact_mod_cast (show 2*Fintype.card V≤5*J.card by omega)
   have n0:0≤(Fintype.card V:ℚ):=by positivity
   have z:=mul_nonneg (show 0≤(J.card:ℚ)-(2/5)*(Fintype.card V:ℚ) by linarith only[l])
          (show 0≤(J.card:ℚ)-(1/10)*(Fintype.card V:ℚ) by linarith only[l,n0])
   exact out T sz (by linarith only[hz,z,le])
  exact @robustSparseSeed

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem reflectedPlan :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A:Finset V) (s N:ℚ) (_nn:N=(Fintype.card V:ℚ)) (_s0:0≤ s) (_s1:s≤1) (_mass:s*A.card+(Aᶜ.card:ℚ)=N/2) (_good:s*(G.edgeSet.ncard:ℚ)+(1-s)*((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℚ)-
 s*(1-s)*((G.induce (A:Set V)).edgeSet.ncard:ℚ)≤ N^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @HostKnownBip29.sum_mark
  have mixCost : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
        s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := @HostKnownBip29.mixCost
  have totalEnergy : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], energy G (fun _=>1) (fun _=>1) = 2*(G.edgeSet.ncard:ℚ) := @HostKnownBip29.totalEnergy
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @HostKnownBip29.partCount
  have reflectedPlan {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (A:Finset V)(s N:ℚ)(nn:N=(Fintype.card V:ℚ))(s0:0≤ s)(s1:s≤1)
   (mass:s*A.card+(Aᶜ.card:ℚ)=N/2)
   (good:s*(G.edgeSet.ncard:ℚ)+(1-s)*((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℚ)-
   s*(1-s)*((G.induce (A:Set V)).edgeSet.ncard:ℚ)≤ N^2/50):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   let w:=fun x=>s*mark A x+1*mark Aᶜ x
   have total:(fun x=>1*mark A x+1*mark Aᶜ x)=(fun _:V=>(1:ℚ)):=by
     funext x;by_cases hx:x∈A <;>simp[mark,hx]
   have sbox (v:V):0≤ w v ∧ w v≤1:=by
     by_cases hv:v∈A
     · simpa only[w,mark,if_pos hv,Finset.mem_compl,not_not,if_neg (not_not.mpr hv),mul_one,mul_zero,add_zero]using And.intro s0 s1
     · simp[w,mark,hv]
   have sm:(∑x:V,w x)=(Fintype.card V:ℚ)/2:=by
     dsimp only[w];rw[sum_add_distrib,←mul_sum,←mul_sum,sum_mark,sum_mark,one_mul,mass,nn]
   have both:=mixCost G (mark A) (mark Aᶜ) 1 1
   rw[total,totalEnergy,partCount,partCount]at both
   have cross:energy G (mark A) (mark Aᶜ)=(G.edgeSet.ncard:ℚ)-((G.induce (A:Set V)).edgeSet.ncard:ℚ)-((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℚ):=by linarith only[both]
   have cost:energy G w w≤2*(N^2/50):=by
     dsimp only[w];rw[mixCost,partCount,partCount,cross];nlinarith only[good]
   obtain ⟨T,eq,le⟩:=round_to G w (N^2/50) (by positivity) sbox sm.ge cost
   have q:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2:=by rw[←nn];linarith only[le]
   exact ⟨T,eq,by exact_mod_cast q⟩
  exact @reflectedPlan

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem crossDecomp :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A:Finset V), energy G (mark A) (mark Aᶜ)=(G.edgeSet.ncard:ℚ)-
 ((G.induce (A:Set V)).edgeSet.ncard:ℚ)-((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℚ) := by
  intro mark energy
  have mixCost : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
        s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := @HostKnownBip29.mixCost
  have totalEnergy : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], energy G (fun _=>1) (fun _=>1) = 2*(G.edgeSet.ncard:ℚ) := @HostKnownBip29.totalEnergy
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @HostKnownBip29.partCount
  have crossDecomp {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (A:Finset V): energy G (mark A) (mark Aᶜ)=(G.edgeSet.ncard:ℚ)-
   ((G.induce (A:Set V)).edgeSet.ncard:ℚ)-((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℚ):=by
   have total:(fun x=>1*mark A x+1*mark Aᶜ x)=(fun _:V=>(1:ℚ)):=by
     funext x;by_cases hx:x∈A <;>simp[mark,hx]
   have both:=mixCost G (mark A) (mark Aᶜ) 1 1
   rw[total,totalEnergy,partCount,partCount]at both
   linarith only[both]
  exact @crossDecomp

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxBShore :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (A B:Finset V) (_non:B.Nonempty), ∃U:Finset V,U⊆A ∧ (∀x∈U,∀y∈U,¬G.Adj x y) ∧ energy G (mark A) (mark B)≤(B.card:ℚ)*U.card := by
  intro mark energy
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @HostKnownBip29.symmetric
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @HostKnownBip29.count
  have maxBShore {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (tri:G.CliqueFree 3)(A B:Finset V)(non:B.Nonempty):
   ∃U:Finset V,U⊆A ∧ (∀x∈U,∀y∈U,¬G.Adj x y) ∧ energy G (mark A) (mark B)≤(B.card:ℚ)*U.card:=by
   obtain ⟨v,hv,best⟩:=exists_max_image B (fun v=>(A.filter (G.Adj v)).card) non
   let U:=A.filter (G.Adj v)
   refine ⟨U,filter_subset _ _,?_,?_⟩
   · intro x hx y hy xy
     exact tri {v,x,y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2,xy⟩)
   · rw[symmetric G, count]
     have sum:(∑b∈B,(A.filter (G.Adj b)).card)≤ B.card*U.card:=by
       calc _ ≤ ∑_b∈B,U.card:=sum_le_sum (fun b hb=>best b hb)
            _=_:=by simp
     exact_mod_cast sum
  exact @maxBShore

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem unionCounts :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B U W:Finset V) (_disj:Disjoint U W) (_join:U∪W=A) (_ind:∀x∈U,∀y∈U,¬G.Adj x y), energy G (mark U) (mark W)=(G.induce (A:Set V)).edgeSet.ncard-((G.induce (W:Set V)).edgeSet.ncard:ℚ) ∧
 energy G (mark U) (mark B)+energy G (mark W) (mark B)=energy G (mark A) (mark B) := by
  intro mark energy
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @HostKnownBip29.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @HostKnownBip29.linR
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := @HostKnownBip29.quadratic
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @HostKnownBip29.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @HostKnownBip29.partCount
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @HostKnownBip29.markJoin
  have unionCounts {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (A B U W:Finset V)(disj:Disjoint U W)(join:U∪W=A)(ind:∀x∈U,∀y∈U,¬G.Adj x y):
   energy G (mark U) (mark W)=(G.induce (A:Set V)).edgeSet.ncard-((G.induce (W:Set V)).edgeSet.ncard:ℚ) ∧
   energy G (mark U) (mark B)+energy G (mark W) (mark B)=energy G (mark A) (mark B):=by
   have one:mark A=fun x=>mark U x+1*mark W x:=join ▸ markJoin U W disj
   have h:=partCount G A
   rw[one,quadratic,no_edges G U U ind,partCount]at h
   constructor
   · linarith only[h]
   · rw[symmetric G (mark A),one,linR,symmetric G (mark B) (mark U),symmetric G (mark B) (mark W)];ring
  exact @unionCounts

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem threeAssemble :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B U W:Finset V) (_d1:Disjoint U B) (_d2:Disjoint W B) (_d3:Disjoint U W) (_join:U∪W=A) (_ind:∀x∈U,∀y∈U,¬G.Adj x y) (r s N:ℚ) (_nn:N=(Fintype.card V:ℚ)) (_r0:0≤ r) (_r1:r≤1) (_s0:0≤ s) (_s1:s≤1) (_m1:s*U.card+B.card=N/2) (_m2:r*W.card+B.card=N/2) (_m3:(U.card:ℚ)+(1-r)*W.card=N/2) (_tr:
 ((G.induce (B:Set V)).edgeSet.ncard:ℚ)+s*energy G (mark U) (mark B)≤ N^2/50 ∨
 ((G.induce (B:Set V)).edgeSet.ncard:ℚ)+r*energy G (mark W) (mark B)+r^2*((G.induce (W:Set V)).edgeSet.ncard:ℚ)≤ N^2/50 ∨
 (1-r)*((G.induce (A:Set V)).edgeSet.ncard:ℚ)-r*(1-r)*((G.induce (W:Set V)).edgeSet.ncard:ℚ)≤ N^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy halfPlan
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @HostKnownBip29.no_edges
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @HostKnownBip29.mono_plan
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @HostKnownBip29.partCount
  have twoShoreExact : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := @HostKnownBip29.twoShoreExact
  have unionCounts : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B U W:Finset V) (_disj:Disjoint U W) (_join:U∪W=A) (_ind:∀x∈U,∀y∈U,¬G.Adj x y), energy G (mark U) (mark W)=(G.induce (A:Set V)).edgeSet.ncard-((G.induce (W:Set V)).edgeSet.ncard:ℚ) ∧
     energy G (mark U) (mark B)+energy G (mark W) (mark B)=energy G (mark A) (mark B) := @HostKnownBip29.unionCounts
  have threeAssemble {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (A B U W:Finset V)(d1:Disjoint U B)(d2:Disjoint W B)(d3:Disjoint U W)(join:U∪W=A)
   (ind:∀x∈U,∀y∈U,¬G.Adj x y)(r s N:ℚ)(nn:N=(Fintype.card V:ℚ))
   (r0:0≤ r)(r1:r≤1)(s0:0≤ s)(s1:s≤1)
   (m1:s*U.card+B.card=N/2)(m2:r*W.card+B.card=N/2)(m3:(U.card:ℚ)+(1-r)*W.card=N/2)
   (tr:
   ((G.induce (B:Set V)).edgeSet.ncard:ℚ)+s*energy G (mark U) (mark B)≤ N^2/50 ∨
   ((G.induce (B:Set V)).edgeSet.ncard:ℚ)+r*energy G (mark W) (mark B)+r^2*((G.induce (W:Set V)).edgeSet.ncard:ℚ)≤ N^2/50 ∨
   (1-r)*((G.induce (A:Set V)).edgeSet.ncard:ℚ)-r*(1-r)*((G.induce (W:Set V)).edgeSet.ncard:ℚ)≤ N^2/50):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   have zero:=no_edges G U U ind
   have plan:halfPlan G N (N^2/50):=by
     rcases tr with h|h|h
     · have t:=twoShoreExact G U B d1 s 1 s0 s1 (by norm_num) (by norm_num) (by simpa only[one_mul,←nn]using m1)
       rw[←nn,zero,partCount]at t
       exact mono_plan t (by linarith only[h])
     · have t:=twoShoreExact G W B d2 r 1 r0 r1 (by norm_num) (by norm_num) (by simpa only[one_mul,←nn]using m2)
       rw[←nn,partCount,partCount]at t
       exact mono_plan t (by nlinarith only[h])
     · have t:=twoShoreExact G U W d3 1 (1-r) (by norm_num) (by norm_num) (by linarith only[r1]) (by linarith only[r0]) (by simpa only[one_mul,←nn]using m3)
       rw[←nn,zero,partCount,(unionCounts G A B U W d3 join ind).1]at t
       exact mono_plan t (by nlinarith only[h])
   obtain ⟨f,box,mass,cost⟩:=plan
   obtain ⟨T,eq,le⟩:=round_to G f (N^2/50) (by positivity) box (by rw[←nn];exact mass.ge) (by change energy G f f≤2*(N^2/50);linarith only[cost])
   have q:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2:=by rw[←nn];linarith only[le]
   exact ⟨T,eq,by exact_mod_cast q⟩
  exact @threeAssemble

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem broadCriticalPolynomial {a b g x y:ℚ} (lo:19/50<b)(hi:b<21/50)
 (ab:a+b=1)(bg:b+g=1/2)(cost:x+y≤3/100)(y0:0≤ y)
 (seed:2/5≤ b → 1/50≤ y+b*g/2):
  b*g*(a*(x-1/50)-g*x) ≤ a*(1/50-y)*(x-1/50) := by
 let T:ℚ:=1/50
 let C:ℚ:=3/100
 let L:ℚ := -b^2/2+7*b/25-3/100
 let F (q t:ℚ):ℚ := a*(T-t)*(q-T)-b*g*(a*(q-T)-g*q)
 have ap:0≤ a:=by linarith only[ab,hi]
 have bp:0≤ b:=by linarith only[lo]
 have gp:2/25≤ g:=by linarith only[bg,hi]
 have bs:b^2≤(21/50:ℚ)^2:=by
   nlinarith only[mul_nonneg (sub_nonneg.mpr hi.le) (show 0≤21/50+b by linarith only[bp])]
 have gbl:(19/50:ℚ)*(2/25)≤ b*g:=mul_le_mul lo.le gp (by norm_num) bp
 have ay:a*(T-y)≤ a*T:=mul_le_mul_of_nonneg_left (sub_le_self _ y0) ap
 have neg:0≤ b*g/2-a*(T-y):=by dsimp only[T]at ay ⊢;nlinarith only[gbl,ay,ab,lo]
 have aeq:a=1-b:=by linarith only[ab]
 have geq:g=1/2-b:=by linarith only[bg]
 have split:F x y=F (C-y) y+((C-y)-x)*(b*g/2-a*(T-y)):=by dsimp only[F];rw[aeq,geq];ring
 have form (t:ℚ):F (C-t) t=(5*b-2)*(40*b^2-14*b-1)/10000+L*t+a*t^2:=by
   dsimp only[F,C,T,L];rw[aeq,geq];ring
 have main:0≤ F (C-y) y:=by
   by_cases small:b≤2/5
   · have sq:b^2≤(2/5:ℚ)^2:=by nlinarith only[mul_nonneg (sub_nonneg.mpr small) (show 0≤2/5+b by linarith only[bp])]
     have h1:5*b-2≤0:=by linarith only[small]
     have bprod:=mul_nonneg bp (sub_nonneg.mpr small)
     have h2:40*b^2-14*b-1≤0:=by nlinarith only[bprod,small]
     have lp:0≤ L:=by dsimp only[L];nlinarith only[bprod,lo]
     rw[form];exact add_nonneg (add_nonneg (div_nonneg (mul_nonneg_of_nonpos_of_nonpos h1 h2) (by norm_num)) (mul_nonneg lp y0)) (mul_nonneg ap (sq_nonneg _))
   · have big:2/5≤ b:=(lt_of_not_ge small).le
     let v:=T-b*g/2
     have v0:0≤ v:=by dsimp only[v,T];rw[geq];nlinarith only[mul_nonneg (sub_nonneg.mpr big) (show 0≤ b-1/10 by linarith only[big])]
     have vy:v≤ y:=by dsimp only[v,T];linarith only[seed big]
     have eq:F (C-v) v=b*(1-2*b)*(5*b-2)*(10*b^2-b-1)/400:=by
       dsimp only[F,C,v,T];rw[aeq,geq];ring
     have bs':(2/5:ℚ)^2≤ b^2:=by nlinarith only[mul_nonneg (sub_nonneg.mpr big) (show 0≤ b+2/5 by linarith only[bp])]
     have hv:0≤ F (C-v) v:=by
       rw[eq];apply div_nonneg
       · exact mul_nonneg (mul_nonneg (mul_nonneg bp (by linarith only[hi])) (by linarith only[big])) (by linarith only[bs',hi])
       · norm_num
     have step:F (C-y) y-F (C-v) v=(y-v)*(L+a*(y+v)):=by rw[form,form];ring
     have gapL:0≤ L+2*a*v:=by
       let q:=b-2/5
       have q0:0≤ q:=sub_nonneg.mpr big
       have qhi:q≤1/50:=by dsimp only[q];linarith only[hi]
       have qsq:q^2≤(1/50:ℚ)^2:=by nlinarith only[mul_nonneg (sub_nonneg.mpr qhi) (show 0≤1/50+q by linarith only[q0])]
       have cut:0≤3/50-q/5-q^2:=by linarith only[qhi,qsq]
       have exactL:L+2*a*v=1/500+q*(3/50-q/5-q^2):=by dsimp only[L,v,T,q];rw[aeq,geq];ring
       rw[exactL];linarith only[mul_nonneg q0 cut]
     have inc:0≤ L+a*(y+v):=by nlinarith only[gapL,mul_nonneg ap (sub_nonneg.mpr vy)]
     linarith only[step,hv,mul_nonneg (sub_nonneg.mpr vy) inc]
 have poss:0≤(C-y)-x:=by dsimp only[C];linarith only[cost]
 have res:0≤ F x y:=by rw[split];exact add_nonneg main (mul_nonneg poss neg)
 exact sub_nonneg.mp res

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem broadThreePolicy {a b g u w x y p zU zW r s:ℚ}
 (lo:19/50<b)(hi:b<21/50)(ab:a+b=1)(bg:b+g=1/2)(uw:u+w=a)
 (wp:g<w)(up:0<u)(wr:w*r=g)(us:u*s=g)(p0:0≤ p)(y0:0≤ y)
 (cost:x+y≤3/100)(cross:zU+zW≤ b*u)(seed:2/5≤ b → 1/50≤ y+b*g/2):
 y+s*zU≤1/50 ∨ y+r*zW+r^2*p≤1/50 ∨ (1-r)*x-r*(1-r)*p≤1/50 := by
 by_contra! h
 obtain ⟨hl,hm,hh⟩:=h
 let T:ℚ:=1/50
 let D:=x-T
 let Q:=(T-y)/g
 let gain:=w*D-g*x
 have gp:2/25≤ g:=by linarith only[bg,hi]
 have gpos:0<g:=by linarith only[gp]
 have wpos:0<w:=gpos.trans wp
 have bpos:0<b:=by linarith only[lo]
 have xpos:x≤3/100:=by linarith only[cost,y0]
 have rp:0<r:=pos_of_mul_pos_right (wr.symm ▸ gpos) wpos.le
 have sp:0<s:=pos_of_mul_pos_right (us.symm ▸ gpos) up.le
 have r1:r<1:=by apply lt_of_mul_lt_mul_left (a:=w);simpa only[wr,mul_one]using wp;exact wpos.le
 have Qg:g*Q=T-y:=by dsimp only[Q];rw[mul_div_cancel₀ _ gpos.ne']
 have z1:u*Q<zU:=by
   apply lt_of_mul_lt_mul_left (a:=s)
   calc s*(u*Q)=(u*s)*Q:=by ring
        _=T-y:=by rw[us,Qg]
        _<s*zU:=by dsimp only[T];linarith only[hl]
   exact sp.le
 have z2:w*Q<zW+r*p:=by
   apply lt_of_mul_lt_mul_left (a:=r)
   calc r*(w*Q)=(w*r)*Q:=by ring
        _=T-y:=by rw[wr,Qg]
        _<r*(zW+r*p):=by dsimp only[T];nlinarith only[hm]
   exact rp.le
 have lift:a*Q<b*(a-w)+r*p:=by rw[←uw];nlinarith only[z1,z2,cross]
 have sg:w*(1-r)=w-g:=by linarith only[wr]
 have charged:(w-g)*(r*p)<gain:=by
   have h:=mul_lt_mul_of_pos_left hh wpos
   change w*(1/50)<w*((1-r)*x-r*(1-r)*p)at h
   calc (w-g)*(r*p)=w*(1-r)*(r*p):=by rw[sg]
        _<w*(1-r)*x-w*T:=by dsimp only[T];nlinarith only[h]
        _=gain:=by dsimp only[gain,D];rw[sg];ring
 have rp0:0≤ r*p:=mul_nonneg rp.le p0
 have posgain:0<gain:=lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr wp.le) rp0) charged
 have hratio:(w-g)*x>w*T:=by dsimp only[gain,D]at posgain;nlinarith only[posgain]
 have dpos:0<D:=by
   by_contra! h
   have q:x≤ T:=sub_nonpos.mp h
   dsimp only[T]at q hratio
   nlinarith only[hratio,mul_le_mul_of_nonneg_left q (sub_nonneg.mpr wp.le),gpos]
 have w3:3*g<w:=by
   have q:=mul_le_mul_of_nonneg_left xpos (sub_nonneg.mpr wp.le)
   dsimp only[T]at hratio;nlinarith only[q,hratio]
 have scale:D≤ b*(w-g):=by
   have wg:4/25≤ w-g:=by linarith only[w3,gp]
   have pw:=mul_le_mul lo.le wg (by norm_num:0≤(4/25:ℚ)) bpos.le
   dsimp only[D,T];linarith only[pw,xpos]
 have spend:D*(r*p)<b*gain:=by
   calc _ ≤ (b*(w-g))*(r*p):=mul_le_mul_of_nonneg_right scale rp0
        _ = b*((w-g)*(r*p)):=by ring
        _ < b*gain:=mul_lt_mul_of_pos_left charged bpos
 have forced:(a*Q)*D<b*(a*D-g*x):=by
   have z:=mul_lt_mul_of_pos_right lift dpos
   dsimp only[gain]at spend
   nlinarith only[z,spend]
 have opposed:=broadCriticalPolynomial (x:=x) (y:=y) lo hi ab bg cost y0 seed
 change b*g*(a*D-g*x)≤ a*(T-y)*D at opposed
 have more:=mul_lt_mul_of_pos_left forced gpos
 rw[←Qg]at opposed
 nlinarith only[opposed,more]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem crudeWindow {a b g x y:ℚ} (a0:0≤ a)(b0:0≤ b)(ab:a+b=1)(bg:b+g=1/2)
 (y0:0≤ y)(cost:x+y≤3/100)(heavy:(2/25)*a^2≤ x)
 (seed:2/5≤ b → 1/50≤ y+b*g/2):
 19/50<b ∧ b<21/50 ∧ y<1/250 := by
 have ae:a=1-b:=by linarith only[ab]
 have ge:g=1/2-b:=by linarith only[bg]
 have lo:19/50<b:=by
   by_contra! h
   have q:=mul_nonneg (show 0≤ a-31/50 by linarith only[ab,h]) (show 0≤ a+31/50 by linarith only[a0])
   nlinarith only[q,heavy,cost,y0]
 have hi:b<21/50:=by
   by_contra! h
   have H:=seed (by linarith only[h]);rw[ge]at H;rw[ae]at heavy
   nlinarith only[sq_nonneg (b-21/50),H,heavy,cost,h]
 have sq:=mul_nonneg (show 0≤ a-29/50 by linarith only[ab,hi]) (show 0≤ a+29/50 by linarith only[a0])
 exact ⟨lo,hi,by nlinarith only[sq,heavy,cost]⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem smallNeighbourLight {a b g s x y z:ℚ}(ab:a+b=1)(bg:b+g=1/2)
 (lo:19/50≤ b)(hi:b≤21/50)(s0:0≤ s)(sa:s*a=g)(z0:0≤ z)(cap:z≤ b*g)
 (x0:0≤ x)(xhi:x≤3/100)(yhi:y≤1/250):
 y+s*z+s^2*x<1/50:=by
 have g0:0≤ g:=by linarith only[bg,hi]
 have gh:g≤3/25:=by linarith only[bg,lo]
 have a0:0<a:=by linarith only[ab,hi]
 have al:29/50≤ a:=by linarith only[ab,hi]
 have sh:s≤21/100:=by
   by_contra! h
   have p:=mul_lt_mul_of_pos_right h a0
   nlinarith only[p,sa,al,gh]
 have zh:=cap.trans (mul_le_mul hi gh g0 (by norm_num:0≤(21/50:ℚ)))
 have v:=mul_le_mul sh zh z0 (by norm_num:0≤(21/100:ℚ))
 have sq:s^2≤(21/100:ℚ)^2:=by nlinarith only[mul_nonneg (sub_nonneg.mpr sh) (show 0≤21/100+s by linarith only[s0])]
 have t:=mul_le_mul sq xhi x0 (by norm_num:0≤(21/100:ℚ)^2)
 linarith only[v,t,yhi]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem broadCut :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (A:Finset V) (_big:Aᶜ.card≤ A.card) (_price:100*((G.induce (A:Set V)).edgeSet.ncard+(G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard)≤3*(Fintype.card V)^2), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy halfPlan
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @HostKnownBip29.count
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @HostKnownBip29.mono_plan
  have alonePlan : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V) (_big:(Fintype.card V:ℚ)/2≤ S.card) (_n0:0<(Fintype.card V:ℚ)), halfPlan G (Fintype.card V) (((Fintype.card V:ℚ)/(2*S.card))^2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)) := @HostKnownBip29.alonePlan
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @HostKnownBip29.independentFloor
  have robustSparseSeed : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_lo:2*Fintype.card V≤5*S.card) (_small:S.card≤ Fintype.card V/2) (_seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @HostKnownBip29.robustSparseSeed
  have reflectedPlan : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A:Finset V) (s N:ℚ) (_nn:N=(Fintype.card V:ℚ)) (_s0:0≤ s) (_s1:s≤1) (_mass:s*A.card+(Aᶜ.card:ℚ)=N/2) (_good:s*(G.edgeSet.ncard:ℚ)+(1-s)*((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℚ)-
     s*(1-s)*((G.induce (A:Set V)).edgeSet.ncard:ℚ)≤ N^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @HostKnownBip29.reflectedPlan
  have crossDecomp : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A:Finset V), energy G (mark A) (mark Aᶜ)=(G.edgeSet.ncard:ℚ)-
     ((G.induce (A:Set V)).edgeSet.ncard:ℚ)-((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℚ) := @HostKnownBip29.crossDecomp
  have maxBShore : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (A B:Finset V) (_non:B.Nonempty), ∃U:Finset V,U⊆A ∧ (∀x∈U,∀y∈U,¬G.Adj x y) ∧ energy G (mark A) (mark B)≤(B.card:ℚ)*U.card := @HostKnownBip29.maxBShore
  have unionCounts : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B U W:Finset V) (_disj:Disjoint U W) (_join:U∪W=A) (_ind:∀x∈U,∀y∈U,¬G.Adj x y), energy G (mark U) (mark W)=(G.induce (A:Set V)).edgeSet.ncard-((G.induce (W:Set V)).edgeSet.ncard:ℚ) ∧
     energy G (mark U) (mark B)+energy G (mark W) (mark B)=energy G (mark A) (mark B) := @HostKnownBip29.unionCounts
  have threeAssemble : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B U W:Finset V) (_d1:Disjoint U B) (_d2:Disjoint W B) (_d3:Disjoint U W) (_join:U∪W=A) (_ind:∀x∈U,∀y∈U,¬G.Adj x y) (r s N:ℚ) (_nn:N=(Fintype.card V:ℚ)) (_r0:0≤ r) (_r1:r≤1) (_s0:0≤ s) (_s1:s≤1) (_m1:s*U.card+B.card=N/2) (_m2:r*W.card+B.card=N/2) (_m3:(U.card:ℚ)+(1-r)*W.card=N/2) (_tr:
     ((G.induce (B:Set V)).edgeSet.ncard:ℚ)+s*energy G (mark U) (mark B)≤ N^2/50 ∨
     ((G.induce (B:Set V)).edgeSet.ncard:ℚ)+r*energy G (mark W) (mark B)+r^2*((G.induce (W:Set V)).edgeSet.ncard:ℚ)≤ N^2/50 ∨
     (1-r)*((G.induce (A:Set V)).edgeSet.ncard:ℚ)-r*(1-r)*((G.induce (W:Set V)).edgeSet.ncard:ℚ)≤ N^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @HostKnownBip29.threeAssemble
  have broadThreePolicy : ∀ {a b g u w x y p zU zW r s:ℚ} (_lo:19/50<b) (_hi:b<21/50) (_ab:a+b=1) (_bg:b+g=1/2) (_uw:u+w=a) (_wp:g<w) (_up:0<u) (_wr:w*r=g) (_us:u*s=g) (_p0:0≤ p) (_y0:0≤ y) (_cost:x+y≤3/100) (_cross:zU+zW≤ b*u) (_seed:2/5≤ b → 1/50≤ y+b*g/2), y+s*zU≤1/50 ∨ y+r*zW+r^2*p≤1/50 ∨ (1-r)*x-r*(1-r)*p≤1/50 := @HostKnownBip29.broadThreePolicy
  have crudeWindow : ∀ {a b g x y:ℚ} (_a0:0≤ a) (_b0:0≤ b) (_ab:a+b=1) (_bg:b+g=1/2) (_y0:0≤ y) (_cost:x+y≤3/100) (_heavy:(2/25)*a^2≤ x) (_seed:2/5≤ b → 1/50≤ y+b*g/2), 19/50<b ∧ b<21/50 ∧ y<1/250 := @HostKnownBip29.crudeWindow
  have smallNeighbourLight : ∀ {a b g s x y z:ℚ} (_ab:a+b=1) (_bg:b+g=1/2) (_lo:19/50≤ b) (_hi:b≤21/50) (_s0:0≤ s) (_sa:s*a=g) (_z0:0≤ z) (_cap:z≤ b*g) (_x0:0≤ x) (_xhi:x≤3/100) (_yhi:y≤1/250), y+s*z+s^2*x<1/50 := @HostKnownBip29.smallNeighbourLight
  have broadCut {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)(tri:G.CliqueFree 3)
   (A:Finset V)(big:Aᶜ.card≤ A.card)
   (price:100*((G.induce (A:Set V)).edgeSet.ncard+(G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard)≤3*(Fintype.card V)^2)
  :
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   by_cases rejected:∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2
   · exact rejected
   have sz:A.card+Aᶜ.card=Fintype.card V:=by rw[Finset.card_compl];have hi:=card_le_univ A;omega
   let N:ℚ:=Fintype.card V;let w:ℚ:=A.card;let l:ℚ:=Aᶜ.card
   have Ns:w+l=N:=by dsimp only[w,l,N];exact_mod_cast sz
   have npN:0<Fintype.card V:=by
     by_contra! h
     have z:Fintype.card V=0:=by omega
     exact rejected (independentFloor G ∅ (by simp) (by simp[z]))
   have np:0<N:=by dsimp only[N];exact_mod_cast npN
   let a:=w/N;let b:=l/N;let x:ℚ:=((G.induce (A:Set V)).edgeSet.ncard:ℚ)/N^2
   let y:ℚ:=((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℚ)/N^2;let m:ℚ:=(G.edgeSet.ncard:ℚ)/N^2
   let s:ℚ:=(1/2-b)/a
   have an:a*N=w:=div_mul_cancel₀ _ np.ne'
   have bn:b*N=l:=div_mul_cancel₀ _ np.ne'
   have xn:x*N^2=((G.induce (A:Set V)).edgeSet.ncard:ℚ):=div_mul_cancel₀ _ (pow_ne_zero 2 np.ne')
   have yn:y*N^2=((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℚ):=div_mul_cancel₀ _ (pow_ne_zero 2 np.ne')
   have mn:m*N^2=(G.edgeSet.ncard:ℚ):=div_mul_cancel₀ _ (pow_ne_zero 2 np.ne')
   have ap:0<a:=by
     apply div_pos _ np
     have z:0<A.card:=by omega
     dsimp only[w];exact_mod_cast z
   have ab:a+b=1:=by dsimp only[a,b];rw[←add_div,Ns,div_self np.ne']
   have sa:s*a+b=1/2:=by dsimp only[s];rw[div_mul_cancel₀ _ ap.ne'];ring
   have paid:x+y≤3/100:=by
     have h:100*(((G.induce (A:Set V)).edgeSet.ncard:ℕ):ℚ)+100*(((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℕ):ℚ)≤3*N^2:=by
       dsimp only[N];have q:100*(G.induce (A:Set V)).edgeSet.ncard+100*(G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard≤3*(Fintype.card V)^2:=by simpa only[Nat.mul_add]using price
       exact_mod_cast q
     apply le_of_mul_le_mul_right (a:=N^2)
     nlinarith only[xn,yn,h];exact sq_pos_of_pos np
   let g:=1/2-b
   have bg:b+g=1/2:=by dsimp only[g];ring
   have gn:g*N+l=N/2:=by dsimp only[g];nlinarith only[bn]
   have y0:0≤ y:=by dsimp only[y];positivity
   have x0:0≤ x:=by dsimp only[x];positivity
   have b0:0≤ b:=by dsimp only[b,l];positivity
   have seed:2/5≤ b→1/50≤ y+b*g/2:=by
     intro bigB
     by_contra! cheap
     have card2:2*N≤5*l:=by nlinarith only[mul_le_mul_of_nonneg_right bigB np.le,bn]
     have sz2:2*Fintype.card V≤5*Aᶜ.card:=by dsimp only[N,l]at card2;exact_mod_cast card2
     have small:Aᶜ.card≤ Fintype.card V/2:=by omega
     have easy:((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℚ)+l*(N/2-l)/2≤ N^2/50:=by
       have q:=mul_le_mul_of_nonneg_right cheap.le (sq_nonneg N)
       have bgprod:b*g*N^2=l*(N/2-l):=by calc _=(b*N)*(g*N):=by ring
                                                 _=_:=by rw[bn];congr 1;linarith only[gn]
       nlinarith only[q,bgprod,yn]
     exact rejected (robustSparseSeed G tri Aᶜ sz2 small easy)
   have theta:(2/25)*a^2≤ x:=by
     by_contra! cheap
     have bw:l≤ w:=by dsimp only[l,w];exact_mod_cast big
     have cheapAbs:((G.induce (A:Set V)).edgeSet.ncard:ℚ)≤(2/25)*w^2:=by
       have z:=mul_le_mul_of_nonneg_right cheap.le (sq_nonneg N)
       have z2:a^2*N^2=w^2:=by rw[←an];ring
       nlinarith only[z,xn,z2]
     have alone:=alonePlan G A (by change N/2≤ w;linarith only[Ns,bw]) np
     let f:=N/(2*w)
     have wp:0<w:=by linarith only[Ns,bw,np]
     have id:f*(2*w)=N:=div_mul_cancel₀ _ (by positivity)
     have valid:halfPlan G N (N^2/50):=by
       apply mono_plan alone
       change f^2*((G.induce (A:Set V)).edgeSet.ncard:ℚ)≤ N^2/50
       calc _ ≤ f^2*((2/25)*w^2):=mul_le_mul_of_nonneg_left cheapAbs (sq_nonneg f)
            _ = N^2/50:=by rw[←id];ring
     obtain ⟨f,box,ma,co⟩:=valid
     obtain ⟨T,eq,le⟩:=round_to G f (N^2/50) (by positivity) box ma.ge (show energy G f f≤2*(N^2/50) by linarith only[co])
     have q:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤ N^2:=by linarith only[le]
     dsimp only[N]at q;exact rejected ⟨T,eq,by exact_mod_cast q⟩
   obtain ⟨lo,hi,cheapY⟩:=crudeWindow ap.le b0 ab bg y0 paid theta seed
   have bn0:0<b:=by linarith only[lo]
   have non:Aᶜ.Nonempty:=by
     apply card_pos.mp
     have pos:0<l:=by rw[←bn];exact mul_pos bn0 np
     dsimp only[l]at pos;exact_mod_cast pos
   obtain ⟨U,sub,ind,largest⟩:=maxBShore G tri A Aᶜ non
   let W:=A\U
   have d3:Disjoint U W:=by apply Finset.disjoint_left.mpr;intro z hz hq;exact (mem_sdiff.mp hq).2 hz
   have ud:U∪W=A:=by dsimp[W];exact union_sdiff_of_subset sub
   have d1:Disjoint U Aᶜ:=Disjoint.mono_left sub (disjoint_compl_right)
   have d2:Disjoint W Aᶜ:=Disjoint.mono_left (sdiff_subset) (disjoint_compl_right)
   have aw0:U.card+W.card=A.card:=by rw[←card_union_of_disjoint d3,ud]
   have aw:(U.card:ℚ)+(W.card:ℚ)=w:=by dsimp only[w];exact_mod_cast aw0
   let u:ℚ:=U.card/N;let v:ℚ:=W.card/N
   let j:=energy G (mark U) (mark Aᶜ)/N^2
   let t:=energy G (mark W) (mark Aᶜ)/N^2
   let p:ℚ:=((G.induce (W:Set V)).edgeSet.ncard:ℚ)/N^2
   have un:u*N=(U.card:ℚ):=div_mul_cancel₀ _ np.ne'
   have vn:v*N=(W.card:ℚ):=div_mul_cancel₀ _ np.ne'
   have jn:j*N^2=energy G (mark U) (mark Aᶜ):=div_mul_cancel₀ _ (pow_ne_zero 2 np.ne')
   have tn:t*N^2=energy G (mark W) (mark Aᶜ):=div_mul_cancel₀ _ (pow_ne_zero 2 np.ne')
   have pn:p*N^2=((G.induce (W:Set V)).edgeSet.ncard:ℚ):=div_mul_cancel₀ _ (pow_ne_zero 2 np.ne')
   have sum:u+v=a:=by dsimp only[u,v,a];rw[←add_div,aw]
   have gp:0<g:=by linarith only[bg,hi]
   have p0:0≤ p:=by dsimp only[p];positivity
   have dc:energy G (mark U) (mark Aᶜ)+energy G (mark W) (mark Aᶜ)=energy G (mark A) (mark Aᶜ):=(unionCounts G A Aᶜ U W d3 ud ind).2
   have zj:j+t=m-x-y:=by
     dsimp only[j,t,m,x,y];rw[←add_div,dc,crossDecomp,sub_div,sub_div]
   have annt:(j+t)≤ b*u:=by
     apply le_of_mul_le_mul_right (a:=N^2)
     calc (j+t)*N^2=energy G (mark A) (mark Aᶜ):=by rw[add_mul,jn,tn,dc]
          _ ≤ l*(U.card:ℚ):=largest
          _ = (b*u)*N^2:=by rw[←bn,←un];ring
     exact sq_pos_of_pos np
   have full:g≤ u:=by
     by_contra! h
     have s0:0≤ s:=by apply div_nonneg _ ap.le;linarith only[hi]
     have hk:s*a=g:=by dsimp only[s,g];rw[div_mul_cancel₀ _ ap.ne']
     have s1:s≤1:=(div_le_one ap).2 (by linarith only[ab])
     have sm:s*w+l=N/2:=by calc _=(s*a)*N+l:=by rw[←an];ring
                                  _=_:=by rw[hk];exact gn
     have cap:j+t≤ b*g:=annt.trans (mul_le_mul_of_nonneg_left h.le b0)
     have z0:0≤ j+t:=by
       have nn (M:Finset V):0≤ energy G (mark M) (mark Aᶜ):=by rw[count];exact Nat.cast_nonneg _
       exact add_nonneg (div_nonneg (nn U) (sq_nonneg N)) (div_nonneg (nn W) (sq_nonneg N))
     have xn0:x≤3/100:=by linarith only[paid,y0]
     have max:=smallNeighbourLight ab bg lo.le hi.le s0 hk z0 cap x0 xn0 cheapY.le
     have good:s*m+(1-s)*y-s*(1-s)*x≤1/50:=by nlinarith only[max,congrArg (fun z:ℚ=>s*z) zj]
     apply rejected
     apply reflectedPlan G A s N rfl s0 s1 sm
     rw[←mn,←xn,←yn]
     nlinarith only[mul_le_mul_of_nonneg_right good (sq_nonneg N)]
   have usz:0<u:=gp.trans_le full
   have wide:g<v:=by
     by_contra! h
     have raw:(Fintype.card V:ℚ)/2≤ U.card:=by
       have h1:=mul_le_mul_of_nonneg_right h np.le
       rw[vn]at h1
       rw[←show N=(Fintype.card V:ℚ) by rfl]
       linarith only[gn,aw,Ns,h1]
     have half:Fintype.card V/2≤ U.card:=by
       have d: Fintype.card V≤2*U.card:=by exact_mod_cast (show (Fintype.card V:ℚ)≤2*U.card by linarith only[raw])
       omega
     exact rejected (independentFloor G U ind half)
   have vpos:0<v:=gp.trans wide
   let r:=g/v;let h:=g/u
   have wr:v*r=g:=by dsimp[r];rw[mul_div_cancel₀ _ vpos.ne']
   have su:u*h=g:=by dsimp[h];rw[mul_div_cancel₀ _ usz.ne']
   have r0:0≤ r:=div_nonneg gp.le vpos.le
   have h0:0≤ h:=div_nonneg gp.le usz.le
   have r1:r≤1:=(div_le_one vpos).2 wide.le
   have h1:h≤1:=(div_le_one usz).2 full
   have three:=broadThreePolicy lo hi ab bg sum wide usz wr su p0 y0 paid annt seed
   have sm1:h*U.card+l=N/2:=by
     calc _=(u*h)*N+l:=by rw[←un];ring
          _=_:=by rw[su];exact gn
   have sm2:r*W.card+l=N/2:=by
     calc _=(v*r)*N+l:=by rw[←vn];ring
          _=_:=by rw[wr];exact gn
   have sm3:(U.card:ℚ)+(1-r)*W.card=N/2:=by nlinarith only[aw,sm2,Ns]
   apply threeAssemble G A Aᶜ U W d1 d2 d3 ud ind r h N rfl r0 r1 h0 h1 sm1 sm2 sm3
   rw[←yn,←pn,←xn,←tn,←jn]
   rcases three with hh|hh|hh
   · left;nlinarith only[mul_le_mul_of_nonneg_right hh (sq_nonneg N)]
   · right;left;nlinarith only[mul_le_mul_of_nonneg_right hh (sq_nonneg N)]
   · right;right;nlinarith only[mul_le_mul_of_nonneg_right hh (sq_nonneg N)]
  exact @broadCut

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem anyBroadCut {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)(tri:G.CliqueFree 3)
 (A:Finset V)(price:100*((G.induce (A:Set V)).edgeSet.ncard+(G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard)≤3*(Fintype.card V)^2):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 by_cases h:Aᶜ.card≤ A.card
 · exact broadCut G tri A h price
 · apply broadCut G tri Aᶜ
   · rw[compl_compl];omega
   · rw[compl_compl,add_comm];exact price

/- The remaining deletion band between three and four per cent. -/

end HostKnownBip29

namespace HostKnownPent29
open Finset SimpleGraph
open scoped Classical
section Count
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- Twice the number of edges of the induced graph on S is the sum of degrees inside S.
lemma two_mul_induce (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
  classical
  set H := G.induce (S : Set V)
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun v => ?_
  simp only [Equiv.refl_apply]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => (w : V)) ?_ ?_ ?_
  · intro w hw
    simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj,
      Function.Embedding.coe_subtype] at hw
    exact mem_filter.mpr ⟨by simp, hw⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro w hw
    obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
    refine ⟨⟨w, by simp [hwS]⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hadj
end Count
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) {a b : V} (hab : a ≠ b) (t : ℚ) :
    let xt : V → ℚ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℚ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℚ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℚ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℚ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℚ) = (k : ℚ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℚ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℚ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℚ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℚ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℚ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℚ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℚ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℚ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) < (1 : ℚ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℚ := min (x a) (1 - x b)
      let d2 : ℚ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℚ → (V → ℚ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℚ, ∑ v : V, step t v = (k : ℚ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℚ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℚ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℚ → ℚ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℚ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℚ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) (L:ℚ) (hL:0≤ L)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm:(Fintype.card V:ℚ)/2≤∑v:V,x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ 2*L) :
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ L := by
  have hh : (2:ℕ)*(Fintype.card V/2) ≤ Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2:ℚ)*((Fintype.card V/2:ℕ):ℚ)≤(Fintype.card V:ℚ):=by exact_mod_cast hh
  have hsum : ((Fintype.card V/2:ℕ):ℚ)≤∑v:V,x v:=by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[hk0];rfl, ?_⟩
    have eq:=two_mul_induce G (∅:Finset V)
    simp only [sum_empty] at eq
    have he:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by omega
    rw[he];exact_mod_cast hL
  · have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℚ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℚ := (k : ℚ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℚ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℚ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨S,hSk,?_⟩
    have eq: (2:ℚ)*((G.induce (S:Set V)).edgeSet.ncard:ℚ)=((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ):=by
      exact_mod_cast two_mul_induce G S
    linarith [hSQ,hy_edge,hedge]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sum_guard {V:Type} [Fintype V] [DecidableEq V] (S:Finset V)(f:V→ℚ):
    (∑x:V,if x∈S then f x else 0)=∑x∈S,f x :=by
  simpa only [filter_mem_eq_inter,univ_inter] using (sum_filter (s:=(univ:Finset V)) (fun x=>x∈S) f).symm

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sum_mark :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := by
  intro mark
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @HostKnownPent29.sum_guard
  have sum_mark {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) : (∑x:V,mark S x)=(S.card:ℚ) :=by
    rw[show (∑x:V,mark S x)=(∑x:V,if x∈S then (1:ℚ) else 0) by rfl,sum_guard];simp
  exact @sum_mark

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem symmetric :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := by
  intro energy
  have symmetric {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ):
      energy G f g=energy G g f:=by
    unfold energy;rw[sum_comm];apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e,e.symm,mul_comm]
    · have ne:¬G.Adj y x:=fun h=>e h.symm
      simp[e,ne]
  exact @symmetric

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem linR :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := by
  intro energy
  have linR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g h:V→ℚ)(s:ℚ):
      energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h :=by
    unfold energy;rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro x _
    rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e];ring
    · simp[e]
  exact @linR

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem quadratic :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
    energy G f f+2*s*energy G f g+s^2*energy G g g := by
  intro energy
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @HostKnownPent29.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @HostKnownPent29.linR
  have quadratic {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
    energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
      energy G f f+2*s*energy G f g+s^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>f x+s*g x) h=energy G f h+s*energy G g h:=by
      calc _=energy G h (fun x=>f x+s*g x):=symmetric G _ _
           _=_:=by rw[linR,symmetric G h f,symmetric G h g]
    rw[linR,left f,left g,symmetric G g f];ring
  exact @quadratic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem count :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := by
  intro mark energy
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @HostKnownPent29.sum_guard
  have count {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V):
      energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) :=by
    have one (x:V):(∑y:V,if G.Adj x y then mark T y else 0)=(#(T.filter (G.Adj x)):ℚ):=by
      calc _ = ∑y:V,if y∈T then (if G.Adj x y then (1:ℚ) else 0) else 0 := by
            apply sum_congr rfl;intro y _;by_cases e:G.Adj x y <;> by_cases k:y∈T <;> simp[e,k,mark]
           _ = _ := by rw[sum_guard,←sum_filter];simp
    unfold energy
    calc _ = ∑x:V,if x∈S then (#(T.filter (G.Adj x)):ℚ) else 0 :=by
            apply sum_congr rfl;intro x _
            by_cases h:x∈S
            · simp only[h,mark,↓reduceIte,one_mul];simpa [mark] using one x
            · simp [mark,h]
         _ = _ :=by rw[sum_guard,Nat.cast_sum]
  exact @count

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem no_edges :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @HostKnownPent29.count
  have no_edges {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V)
      (h:∀x∈S,∀y∈T,¬G.Adj x y): energy G (mark S) (mark T)=0:=by
    rw[count];have hh:(∑x∈S,#(T.filter (G.Adj x)))=0:=by
      apply sum_eq_zero;intro x hx
      apply card_eq_zero.mpr;exact filter_eq_empty_iff.mpr (h x hx)
    rw[hh];simp
  exact @no_edges

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem scaleR :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := by
  intro energy
  have scaleR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
      energy G f (fun x=>s*g x)=s*energy G f g:=by
    unfold energy;rw[mul_sum];apply sum_congr rfl;intro x _;rw[mul_sum];apply sum_congr rfl;intro y _
    by_cases adj:G.Adj x y
    · simp[adj];ring
    · simp[adj]
  exact @scaleR

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mixCost :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
    s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := by
  intro energy
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @HostKnownPent29.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @HostKnownPent29.linR
  have scaleR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := @HostKnownPent29.scaleR
  have mixCost {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s t:ℚ):
    energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
      s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>s*f x+t*g x) h=s*energy G f h+t*energy G g h:=by
      calc _ = energy G h (fun x=>s*f x+t*g x):=symmetric G _ _
           _ = _ :=by rw[linR,scaleR,symmetric G h f,symmetric G h g]
    rw[linR,scaleR,left f,left g,symmetric G g f];ring
  exact @mixCost

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mono_plan :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := by
  intro energy halfPlan
  have mono_plan {V:Type} [Fintype V] {G:SimpleGraph V}[DecidableRel G.Adj]{n l m:ℚ}(h:halfPlan G n l)(hm:l≤ m):halfPlan G n m:=by
    obtain ⟨p,hb,hs,hq⟩:=h;exact ⟨p,hb,hs,hq.trans hm⟩
  exact @mono_plan

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem partCount :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @HostKnownPent29.count
  have partCount {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V):
   energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by
   rw[count,←two_mul_induce];push_cast;rfl
  exact @partCount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem highIndependent {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
 (B:Finset V){u v:V}(hu:B.card<2*(B.filter (G.Adj u)).card)(hv:B.card<2*(B.filter (G.Adj v)).card):¬G.Adj u v:=by
 intro uv
 have dis:Disjoint (B.filter (G.Adj u)) (B.filter (G.Adj v)):=by
   apply Finset.disjoint_left.mpr
   intro w hwu hwv
   exact tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,(mem_filter.mp hwu).2,(mem_filter.mp hwv).2⟩)
 have size:=card_le_card (union_subset (filter_subset (G.Adj u) B) (filter_subset (G.Adj v) B))
 rw[card_union_of_disjoint dis]at size;omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem twoShoreExact :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := by
  intro mark energy halfPlan
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @HostKnownPent29.sum_mark
  have mixCost : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
        s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := @HostKnownPent29.mixCost
  have twoShoreExact {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (A B:Finset V)(disj:Disjoint A B)(u v:ℚ)(u0:0≤ u)(u1:u≤1)(v0:0≤ v)(v1:v≤1)
   (mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2):
   halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)):=by
   let f:=fun x:V=>u*mark A x+v*mark B x
   have box (x:V):0≤ f x ∧ f x≤1:=by
     by_cases xa:x∈A
     · have xb:x∉B:=fun h=>Finset.disjoint_left.mp disj xa h
       simpa[f,mark,xa,xb] using And.intro u0 u1
     · by_cases xb:x∈B
       · simpa[f,mark,xa,xb] using And.intro v0 v1
       · simp[f,mark,xa,xb]
   refine ⟨f,box,?_,?_⟩
   · dsimp[f];rw[sum_add_distrib,←mul_sum,←mul_sum,sum_mark,sum_mark];exact mass
   · dsimp[f];rw[mixCost];apply le_of_eq;ring
  exact @twoShoreExact

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem lowTraffic :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card), 2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @HostKnownPent29.count
  have lowTraffic {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](L B:Finset V)
   (low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card):
   2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card:=by
   rw[count];exact_mod_cast (show 2*(∑x∈L,(B.filter (G.Adj x)).card)≤ L.card*B.card by
     rw[mul_sum]
     calc _ ≤ ∑_x∈L,B.card:=Finset.sum_le_sum low
          _ = _:=by simp)
  exact @lowTraffic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem markPairCap :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T)≤(S.card:ℚ)*T.card := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @HostKnownPent29.count
  have markPairCap {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V):
   energy G (mark S) (mark T)≤(S.card:ℚ)*T.card:=by
   rw[count]
   have h:(∑x∈S,(T.filter (G.Adj x)).card)≤ S.card*T.card:=by
     calc _ ≤ ∑_x∈S,T.card:=by apply sum_le_sum;intro x _;exact card_le_card (filter_subset _ _)
          _ = _:=by simp
   exact_mod_cast h
  exact @markPairCap

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem markJoin :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := by
  intro mark
  have markJoin {V:Type}[DecidableEq V](E B:Finset V)(d:Disjoint E B):
   mark (E∪B) = fun v=>mark E v+1*mark B v:=by
   funext v
   by_cases e:v∈E
   · have b:v∉B:=fun b=>Finset.disjoint_left.mp d e b
     simp[mark,e,b]
   · by_cases b:v∈B <;> simp[mark,e,b]
  exact @markJoin

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sharpNeighborFill :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B E:Finset V) (_dj:Disjoint L B) (_sub:E⊆L) (_ind:∀u∈E,∀v∈E,¬G.Adj u v) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card) (g:ℚ) (_g0:0≤ g) (_lg:g<L.card) (_save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B)) (_mass:g+B.card=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)) := by
  intro mark energy halfPlan
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @HostKnownPent29.linR
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := @HostKnownPent29.quadratic
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @HostKnownPent29.no_edges
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @HostKnownPent29.mono_plan
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @HostKnownPent29.partCount
  have twoShoreExact : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := @HostKnownPent29.twoShoreExact
  have lowTraffic : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card), 2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card := @HostKnownPent29.lowTraffic
  have markPairCap : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T)≤(S.card:ℚ)*T.card := @HostKnownPent29.markPairCap
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @HostKnownPent29.markJoin
  have sharpNeighborFill {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (L B E:Finset V)(dj:Disjoint L B)(sub:E⊆L)(ind:∀u∈E,∀v∈E,¬G.Adj u v)
   (low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card)(g:ℚ)(g0:0≤ g)(lg:g<L.card)
   (save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B))(mass:g+B.card=(Fintype.card V:ℚ)/2):
   halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)):=by
   let e:ℚ:=E.card;let b:ℚ:=B.card;let y:ℚ:=(G.induce (B:Set V)).edgeSet.ncard
   have z:=no_edges G E E ind
   have EB:Disjoint E B:=Disjoint.mono_left sub dj
   have cl:2*energy G (mark E) (mark B)≤ e*b:=lowTraffic G E B (fun w h=>low w (sub h))
   by_cases enough:g≤ e
   · by_cases ez:e=0
     · have gz:g=0:=by linarith only[enough,ez,g0]
       have p:=twoShoreExact G E B EB 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only[gz,mass])
       rw[partCount G B]at p
       apply mono_plan p;rw[gz];ring_nf;rfl
     have ep:0<e:=lt_of_le_of_ne (by dsimp[e];positivity) (Ne.symm ez)
     let u:=g/e
     have u0:0≤ u:=div_nonneg g0 ep.le
     have ue:u*e=g:=div_mul_cancel₀ _ ez
     have p:=twoShoreExact G E B EB u 1 u0 ((div_le_one ep).2 enough) (by norm_num) (by norm_num) (by change u*e+1*b=_;linarith only[ue,mass])
     rw[z,partCount G B]at p
     apply mono_plan p
     change _ ≤ y+g*(b/2)
     change _ ≤ e*b at cl
     have bound:=mul_le_mul_of_nonneg_left cl u0
     rw[←ue];dsimp[y];nlinarith only[bound]
   · let F:=L\E;let f:ℚ:=F.card
     have length:F.card+E.card=L.card:=by dsimp[F];exact card_sdiff_add_card_eq_card sub
     have len:f+e=(L.card:ℚ):=by dsimp[f,e];exact_mod_cast length
     have ep:e<g:=lt_of_not_ge enough
     have fp:0<f:=by linarith only[len,ep,lg]
     let u:=(g-e)/f
     have u0:0≤ u:=div_nonneg (sub_nonneg.mpr ep.le) fp.le
     have u1:u≤1:=(div_le_one fp).2 (by linarith only[lg,len])
     have uf:u*f=g-e:=div_mul_cancel₀ _ fp.ne'
     have Fs:F⊆L:=sdiff_subset
     have fE:Disjoint F E:=Finset.disjoint_left.mpr (fun _ hx he=>(mem_sdiff.mp hx).2 he)
     have fB:Disjoint F B:=Disjoint.mono_left Fs dj
     have fU:Disjoint F (E∪B):=Finset.disjoint_union_right.mpr ⟨fE,fB⟩
     have qu:(↑((E∪B).card):ℚ)=e+b:=by rw[card_union_of_disjoint EB];dsimp[e,b];push_cast;rfl
     have p:=twoShoreExact G F (E∪B) fU u 1 u0 u1 (by norm_num) (by norm_num) (by change u*f+1*_=_;rw[qu];linarith only[mass,uf])
     rw[markJoin E B EB,quadratic,linR,z,partCount G B]at p
     have FF:energy G (mark F) (mark F)≤ f*f:=markPairCap G F F
     have FE:energy G (mark F) (mark E)≤ f*e:=markPairCap G F E
     have FB:2*energy G (mark F) (mark B)≤ f*b:=lowTraffic G F B (fun w h=>low w (Fs h))
     have ff:=mul_le_mul_of_nonneg_left FF (sq_nonneg u);have fe:=mul_le_mul_of_nonneg_left FE u0;have fb:=mul_le_mul_of_nonneg_left FB u0
     have ge:g=u*f+e:=by linarith only[uf]
     change g*(g-e)≤ e*(b/2)-energy G (mark E) (mark B) at save
     apply mono_plan p
     change _≤ y+g*(b/2)
     rw[ge]at save ⊢
     dsimp[y];nlinarith only[ff,fe,fb,save,sq_nonneg (u*f)]
  exact @sharpNeighborFill

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem insertInduced :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (B:Finset V) (v:V) (_out:v∉B), ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=(G.induce (B:Set V)).edgeSet.ncard+(B.filter (G.Adj v)).card := by
  intro mark energy
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := @HostKnownPent29.quadratic
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @HostKnownPent29.count
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @HostKnownPent29.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @HostKnownPent29.partCount
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @HostKnownPent29.markJoin
  have insertInduced {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (B:Finset V)(v:V)(out:v∉B):
   ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=(G.induce (B:Set V)).edgeSet.ncard+(B.filter (G.Adj v)).card:=by
   have form:insert v B=({v}:Finset V)∪B:=by simp
   have dj:Disjoint ({v}:Finset V) B:=by simpa using out
   have z:energy G (mark {v}) (mark {v})=0:=no_edges G _ _ (by intro x hx y hy;simp_all)
   have c:energy G (mark {v}) (mark B)=((B.filter (G.Adj v)).card:ℚ):=by simp[count]
   have h:=partCount G (insert v B)
   have u:mark (insert v B)=fun x=>mark {v} x+1*mark B x:=by rw[form,markJoin _ _ dj]
   rw[u,quadratic,z,c,partCount G B]at h
   change ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=_
   linarith only[h]
  exact @insertInduced

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem growSeed {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (S:Finset V)(k:ℕ)(start:S.card≤ k)(g:ℚ):
 ∃B:Finset V,S⊆B ∧ B.card≤ k ∧
 ((G.induce (B:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((B.card:ℚ)-S.card) ∧
 (B.card=k ∨ ∀w∉B,g<((B.filter (G.Adj w)).card:ℚ)):=by
 classical
 let P (T:Finset V):Prop:=S⊆T ∧ T.card≤ k ∧
   ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((T.card:ℚ)-S.card)
 let F:Finset (Finset V):=univ.filter P
 have non:F.Nonempty:=by refine ⟨S,mem_filter.mpr ⟨mem_univ _,?_⟩⟩;simpa [P] using start
 obtain ⟨B,hB,best⟩:=exists_max_image F (fun T=>T.card) non
 obtain ⟨ss,sz,cost⟩:= (show P B from (mem_filter.mp hB).2)
 refine ⟨B,ss,sz,cost,?_⟩
 by_cases full:B.card=k
 · exact Or.inl full
 · right;intro w out;by_contra! h
   have newSize:(insert w B).card=B.card+1:=card_insert_of_notMem out
   have nq:((insert w B).card:ℚ)=(B.card:ℚ)+1:=by exact_mod_cast newSize
   have inc:=insertInduced G B w out
   have ins:P (insert w B):=by
     refine ⟨ss.trans (subset_insert _ _),by omega,?_⟩
     rw[nq];linarith only[cost,h,inc]
   have large:=best (insert w B) (mem_filter.mpr ⟨mem_univ _,ins⟩)
   change (insert w B).card≤ B.card at large;omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem swapNeighborWeights {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (L B:Finset V)(f:V→ℚ):
 (∑v∈B,∑w∈L.filter (G.Adj v),f w)=∑w∈L,((B.filter (G.Adj w)).card:ℚ)*f w:=by
 simp_rw[sum_filter];rw[sum_comm];apply sum_congr rfl;intro w _
 calc (∑ v∈B, if G.Adj v w then f w else 0)=∑v∈B, if G.Adj w v then f w else 0:=by
        apply sum_congr rfl;intro v _;by_cases e:G.Adj v w
        · simp[e,e.symm]
        · have e2:¬ G.Adj w v:=fun h=>e h.symm
          simp[e,e2]
      _= _:=by rw[←sum_filter];simp

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem gainWitness :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (g:ℚ) (_g0:0≤ g) (_many:2*g≤ L.card) (_bp:B.Nonempty) (_upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card) (_lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)), ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B) := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @HostKnownPent29.count
  have swapNeighborWeights : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (f:V→ℚ), (∑v∈B,∑w∈L.filter (G.Adj v),f w)=∑w∈L,((B.filter (G.Adj w)).card:ℚ)*f w := @HostKnownPent29.swapNeighborWeights
  have gainWitness {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (L B:Finset V)(g:ℚ)(g0:0≤ g)(many:2*g≤ L.card)(bp:B.Nonempty)
   (upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card)(lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)):
   ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B):=by
   let d (w:V):ℚ:=(B.filter (G.Adj w)).card
   let E (v:V):=L.filter (G.Adj v)
   let b:ℚ:=B.card;let l:ℚ:=L.card
   have b0:0≤ b:=by dsimp[b];positivity
   have recover (v:V):∑w∈E v,(b/2-d w)=(E v).card*(b/2)-energy G (mark (E v)) (mark B):=by
     rw[sum_sub_distrib,count,Nat.cast_sum];simp[d]
   have sumE:(∑v∈B,((E v).card:ℚ))=∑w∈L,d w:=by
     simpa [E,d] using swapNeighborWeights G L B (fun _=>1)
   have total:(∑v∈B,∑w∈E v,(b/2-d w))=∑w∈L,d w*(b/2-d w):=swapNeighborWeights G L B _
   have lo:g*(l*(b/2)-∑w∈L,d w)≤∑w∈L,d w*(b/2-d w):=by
     have h:=sum_le_sum (s:=L) (fun w hw=>mul_le_mul_of_nonneg_right (lower w hw) (show 0≤ b/2-d w by
       have hh:2*d w≤ b:=by dsimp[b,d];exact_mod_cast upper w hw
       linarith only[hh]))
     rw[←mul_sum,sum_sub_distrib]at h;simpa [l]using h
   have left:(∑v∈B,g*(g-(E v).card))=b*g^2-g*(∑w∈L,d w):=by
     rw[←mul_sum,sum_sub_distrib,sumE];simp only[sum_const,nsmul_eq_mul];dsimp[b];ring
   by_contra! h
   have ht:=sum_lt_sum_of_nonempty bp (fun v hv=>show (∑w∈E v,(b/2-d w))<g*(g-(E v).card) by
     rw[recover];exact lt_of_not_ge (h v hv))
   rw[total,left]at ht
   have mn:=mul_le_mul_of_nonneg_right many (mul_nonneg g0 b0)
   change 2*g*(g*b)≤ l*(g*b) at mn
   linarith only[lo,ht,mn]
  exact @gainWitness

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedExtend :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_low:3*Fintype.card V≤8*S.card) (_small:S.card≤ Fintype.card V/2) (_maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→ J.card≤ S.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
    (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2 := by
  intro mark energy halfPlan
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @HostKnownPent29.mono_plan
  have highIndependent : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (B:Finset V) {u v:V} (_hu:B.card<2*(B.filter (G.Adj u)).card) (_hv:B.card<2*(B.filter (G.Adj v)).card), ¬G.Adj u v := @HostKnownPent29.highIndependent
  have sharpNeighborFill : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B E:Finset V) (_dj:Disjoint L B) (_sub:E⊆L) (_ind:∀u∈E,∀v∈E,¬G.Adj u v) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card) (g:ℚ) (_g0:0≤ g) (_lg:g<L.card) (_save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B)) (_mass:g+B.card=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)) := @HostKnownPent29.sharpNeighborFill
  have growSeed : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V) (k:ℕ) (_start:S.card≤ k) (g:ℚ), ∃B:Finset V,S⊆B ∧ B.card≤ k ∧
     ((G.induce (B:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((B.card:ℚ)-S.card) ∧
     (B.card=k ∨ ∀w∉B,g<((B.filter (G.Adj w)).card:ℚ)) := @HostKnownPent29.growSeed
  have gainWitness : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (g:ℚ) (_g0:0≤ g) (_many:2*g≤ L.card) (_bp:B.Nonempty) (_upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card) (_lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)), ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B) := @HostKnownPent29.gainWitness
  have seedExtend {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (S:Finset V)(low:3*Fintype.card V≤8*S.card)(small:S.card≤ Fintype.card V/2)
   (maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→ J.card≤ S.card):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
      (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2:=by
   classical
   let n:ℚ:=Fintype.card V;let s:ℚ:=S.card;let r:=n/2-s
   let y0:ℚ:=(G.induce (S:Set V)).edgeSet.ncard
   have sn0:0≤ s:=by dsimp[s];positivity
   have smallN:2*S.card≤ Fintype.card V:=by omega
   have sn:2*s≤ n:=by dsimp only[s,n];exact_mod_cast smallN
   have lower:3*n≤8*s:=by dsimp only[s,n];exact_mod_cast low
   have r0:0≤ r:=by dsimp[r];linarith only[sn]
   obtain ⟨B,sub,sz,cost,stop⟩:=growSeed G S (Fintype.card V/2) small r
   let b:ℚ:=B.card;let y:ℚ:=(G.induce (B:Set V)).edgeSet.ncard;let g:=n/2-b
   have bs:s≤ b:=by dsimp[s,b];exact_mod_cast card_le_card sub
   have szN:2*B.card≤ Fintype.card V:=by omega
   have bn:2*b≤ n:=by dsimp[b,n];exact_mod_cast szN
   have g0:0≤ g:=by dsimp[g];linarith only[bn]
   have gr:g≤ r:=by dsimp[g,r];linarith only[bs]
   change y≤ y0+r*(b-s) at cost
   by_cases full:B.card=Fintype.card V/2
   · refine ⟨B,full,?_⟩
     have m:=mul_nonneg r0 (show 0≤ s/2-(b-s) by linarith only[bn,lower,sn0])
     change y≤ y0+s*r/2;linarith only[cost,m]
   have stable:=stop.resolve_left full
   have gpN:2*B.card<Fintype.card V:=by omega
   have gp:0<g:=by
     have h:2*b<n:=by dsimp only[b,n];exact_mod_cast gpN
     dsimp[g];linarith only[h]
   let A:=Bᶜ
   let L:=A.filter (fun w=>2*(B.filter (G.Adj w)).card≤ B.card)
   let J:=A\L
   have cardA:A.card+B.card=Fintype.card V:=card_compl_add_card B
   have cardJ:J.card+L.card=A.card:=card_sdiff_add_card_eq_card (filter_subset _ A)
   have indJ:∀u∈J,∀v∈J,¬G.Adj u v:=by
     intro u hu v hv
     have huA: u∈A :=(mem_sdiff.mp hu).1;have hvA:v∈A:=(mem_sdiff.mp hv).1
     have huL:u∉L:=(mem_sdiff.mp hu).2;have hvL:v∉L:=(mem_sdiff.mp hv).2
     apply highIndependent G tri B
     · exact lt_of_not_ge (fun h=>huL (mem_filter.mpr ⟨huA,h⟩))
     · exact lt_of_not_ge (fun h=>hvL (mem_filter.mpr ⟨hvA,h⟩))
   have cap:=maximum J indJ
   have manyN:Fintype.card V≤2*B.card+L.card:=by have h:=card_le_card sub;omega
   have many:2*g≤ L.card:=by
     have h:n≤2*b+L.card:=by dsimp only[n,b];exact_mod_cast manyN
     dsimp[g];linarith only[h]
   have lowL (w:V)(hw:w∈L):2*(B.filter (G.Adj w)).card≤ B.card:=(mem_filter.mp hw).2
   have lowerL (w:V)(hw:w∈L):g≤((B.filter (G.Adj w)).card:ℚ):=by
     have ha:w∈A:=(mem_filter.mp hw).1
     have hn:w∉B:=mem_compl.mp ha
     exact gr.trans (stable w hn).le
   have nonB:B.Nonempty:=card_pos.mp (by have h:=card_le_card sub;omega)
   obtain ⟨v,hv,save⟩:=gainWitness G L B g g0 many nonB lowL lowerL
   let E:=L.filter (G.Adj v)
   have ed:Disjoint L B:=Finset.disjoint_left.mpr (fun x hx hb=>mem_compl.mp (show x∈A from (mem_filter.mp hx).1) hb)
   have indE:∀x∈E,∀w∈E,¬G.Adj x w:=by
     intro x hx w hw he
     exact tri {v,x,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hw).2,he⟩)
   have pl:=sharpNeighborFill G L B E ed (filter_subset _ _) indE lowL g g0 (by linarith only[gp,many]) save
        (by change g+b=n/2;dsimp[g];ring)
   have m:=mul_nonneg (sub_nonneg.mpr bs) (show 0≤ b-3*r by dsimp[r];linarith only[bs,lower])
   have endp:y+g*(b/2)≤ y0+s*r/2:=by dsimp[r,g]at *;linarith only[cost,m]
   have ans:=mono_plan pl endp
   obtain ⟨w,box,mass,bound⟩:=ans
   have elem:0≤ y0+s*r/2:=by dsimp[y0];positivity
   obtain ⟨T,eq,le⟩:=round_to G w (y0+s*r/2)
      elem box mass.ge (show energy G w w≤2*(y0+s*r/2) by linarith)
   exact ⟨T,eq,le⟩
  exact @seedExtend

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem independentFloor :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @HostKnownPent29.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @HostKnownPent29.partCount
  have independentFloor {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (J:Finset V)(ind:∀u∈J,∀v∈J,¬G.Adj u v)(big:Fintype.card V/2≤ J.card):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   obtain ⟨T,sub,sz⟩:=Finset.exists_subset_card_eq big
   have h:=no_edges G T T (fun x hx y hy=>ind x (sub hx) y (sub hy))
   rw[partCount G T]at h
   have hz:(G.induce (T:Set V)).edgeSet.ncard=0:=by exact_mod_cast (show ((G.induce (T:Set V)).edgeSet.ncard:ℚ)=0 by linarith)
   exact ⟨T,sz,by rw[hz,Nat.mul_zero];exact Nat.zero_le _⟩
  exact @independentFloor

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem robustSparseSeed :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_lo:2*Fintype.card V≤5*S.card) (_small:S.card≤ Fintype.card V/2) (_seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @HostKnownPent29.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @HostKnownPent29.partCount
  have seedExtend : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_low:3*Fintype.card V≤8*S.card) (_small:S.card≤ Fintype.card V/2) (_maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→ J.card≤ S.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
        (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2 := @HostKnownPent29.seedExtend
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @HostKnownPent29.independentFloor
  have robustSparseSeed {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (S:Finset V)(lo:2*Fintype.card V≤5*S.card)(small:S.card≤ Fintype.card V/2)
   (seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let P (T:Finset V):Prop:=∀u∈T,∀v∈T,¬G.Adj u v
   let F:Finset (Finset V):=univ.filter P
   have non:F.Nonempty:=by refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩;simp[P]
   obtain ⟨J,hJ,best⟩:=exists_max_image F (fun T=>T.card) non
   have independent:P J:=(mem_filter.mp hJ).2
   have universal:∀T:Finset V,P T→ T.card≤ J.card:=fun T h=>best T (mem_filter.mpr ⟨mem_univ _,h⟩)
   have out (T:Finset V)(size:T.card=Fintype.card V/2)(cost:((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2/50):
       ∃A:Finset V,A.card=Fintype.card V/2 ∧ 50*(G.induce (A:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
     exact ⟨T,size,by exact_mod_cast (show 50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2 by linarith)⟩
   by_cases bigger:J.card≤ S.card
   · obtain ⟨T,sz,le⟩:=seedExtend G tri S (by omega) small (fun A h=>(universal A h).trans bigger)
     exact out T sz (le.trans seed)
   by_cases big:Fintype.card V/2≤ J.card
   · exact independentFloor G J independent big
   have smallJ:J.card≤ Fintype.card V/2:=le_of_not_ge big
   obtain ⟨T,sz,le⟩:=seedExtend G tri J (by omega) smallJ universal
   have hz:=no_edges G J J independent
   rw[partCount G J]at hz
   have l:2*(Fintype.card V:ℚ)≤5*(J.card:ℚ):=by exact_mod_cast (show 2*Fintype.card V≤5*J.card by omega)
   have n0:0≤(Fintype.card V:ℚ):=by positivity
   have z:=mul_nonneg (show 0≤(J.card:ℚ)-(2/5)*(Fintype.card V:ℚ) by linarith only[l])
          (show 0≤(J.card:ℚ)-(1/10)*(Fintype.card V:ℚ) by linarith only[l,n0])
   exact out T sz (by linarith only[hz,z,le])
  exact @robustSparseSeed

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem legalCount :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal (m:(Fin 5→ Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint (a b:(Fin 5→ Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep (m:(Fin 5→ Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let pentSlots (m:(Fin 5→ Bool)):ℕ:=∑i:Fin 5,if pentKeep m i then 1 else 0;
  let pentCharge (m:(Fin 5→ Bool)):ℕ:=pentSlots m-2;
  ∀m:(Fin 5→ Bool),pentLegal m=true→ pentSlots m=2+pentCharge m := by
  intro pentCycle pentLegal pentDisjoint pentKeep pentSlots pentCharge
  have legalCount:∀m:(Fin 5→ Bool),pentLegal m=true→ pentSlots m=2+pentCharge m:=by decide +kernel
  exact @legalCount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem commonCount :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal (m:(Fin 5→ Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint (a b:(Fin 5→ Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep (m:(Fin 5→ Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let pentSlots (m:(Fin 5→ Bool)):ℕ:=∑i:Fin 5,if pentKeep m i then 1 else 0;
  let pentCharge (m:(Fin 5→ Bool)):ℕ:=pentSlots m-2;
  ∀a b:(Fin 5→ Bool),pentLegal a=true→ pentLegal b=true→ pentDisjoint a b=true→
 (∑i:Fin 5,if pentKeep a i && pentKeep b i then 1 else 0)≤ pentCharge a+pentCharge b := by
  intro pentCycle pentLegal pentDisjoint pentKeep pentSlots pentCharge
  have commonCount:∀a b:(Fin 5→ Bool),pentLegal a=true→ pentLegal b=true→ pentDisjoint a b=true→
   (∑i:Fin 5,if pentKeep a i && pentKeep b i then 1 else 0)≤ pentCharge a+pentCharge b:=by decide +kernel
  exact @commonCount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ownCore :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentDisjoint (a b:(Fin 5→ Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep (m:(Fin 5→ Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  ∀j i:Fin 5,pentKeep (pentCycle j) i=true→ pentCycle i j=true := by
  intro pentCycle pentDisjoint pentKeep
  have ownCore:∀j i:Fin 5,pentKeep (pentCycle j) i=true→ pentCycle i j=true:=by decide +kernel
  exact @ownCore

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem selectedNoHit :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentDisjoint (a b:(Fin 5→ Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep (m:(Fin 5→ Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  ∀m:(Fin 5→ Bool),∀i j:Fin 5,pentKeep m i=true→ pentCycle i j=true→ m j=false := by
  intro pentCycle pentDisjoint pentKeep
  have selectedNoHit:∀m:(Fin 5→ Bool),∀i j:Fin 5,pentKeep m i=true→ pentCycle i j=true→ m j=false:=by decide +kernel
  exact @selectedNoHit

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chargeCount :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Fin 5→ Finset V) (O:Finset V) (c:V→ℚ) (_c0:∀v,0≤ c v) (_sites:∀v,∑i:Fin 5,mark (S i) v=2+c v) (_pairs:∀u v,G.Adj u v → ∑i:Fin 5,mark (S i) u*mark (S i) v ≤ c u*mark O v+mark O u*c v), (∑i:Fin 5,((S i).card:ℚ))=2*(Fintype.card V:ℚ)+∑v:V,c v ∧
 (∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))≤ O.card*(∑v:V,c v) := by
  intro mark energy
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @HostKnownPent29.sum_mark
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @HostKnownPent29.partCount
  have chargeCount {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (S:Fin 5→ Finset V)(O:Finset V)(c:V→ℚ)(c0:∀v,0≤ c v)
   (sites:∀v,∑i:Fin 5,mark (S i) v=2+c v)
   (pairs:∀u v,G.Adj u v → ∑i:Fin 5,mark (S i) u*mark (S i) v ≤ c u*mark O v+mark O u*c v):
   (∑i:Fin 5,((S i).card:ℚ))=2*(Fintype.card V:ℚ)+∑v:V,c v ∧
   (∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))≤ O.card*(∑v:V,c v):=by
   constructor
   · calc (∑i:Fin 5,((S i).card:ℚ))=∑i:Fin 5,∑v:V,mark (S i) v:=by simp_rw [sum_mark]
          _=∑v:V,∑i:Fin 5,mark (S i) v:=sum_comm
          _=2*(Fintype.card V:ℚ)+∑v:V,c v:=by simp_rw[sites];rw[sum_add_distrib];simp;ring
   · let E (i:Fin 5)(u v:V):ℚ:=if G.Adj u v then mark (S i) u*mark (S i) v else 0
     have h (u v:V):∑i:Fin 5,E i u v≤ c u*mark O v+mark O u*c v:=by
       by_cases e:G.Adj u v
       · simpa only[E,if_pos e]using pairs u v e
       · simp only[E,if_neg e,sum_const_zero]
         exact add_nonneg (mul_nonneg (c0 u) (by simp[mark];positivity)) (mul_nonneg (by simp[mark];positivity) (c0 v))
     have each (i:Fin 5):∑u:V,∑v:V,E i u v=2*((G.induce (S i:Set V)).edgeSet.ncard:ℚ):=partCount G (S i)
     have large:∑i:Fin 5,∑u:V,∑v:V,E i u v≤2*((O.card:ℚ)*(∑v:V,c v)):=by
       calc ∑i:Fin 5,∑u:V,∑v:V,E i u v=∑u:V,∑i:Fin 5,∑v:V,E i u v:=sum_comm
            _=∑u:V,∑v:V,∑i:Fin 5,E i u v:=sum_congr rfl fun u _=>sum_comm
            _≤∑u:V,∑v:V,(c u*mark O v+mark O u*c v):=sum_le_sum fun u _=>sum_le_sum fun v _=>h u v
            _=2*((O.card:ℚ)*(∑v:V,c v)):=by simp only[sum_add_distrib,←mul_sum,←sum_mul,sum_mark];ring
     simp_rw [each]at large
     rw[←mul_sum]at large
     linarith only[large]
  exact @chargeCount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slope15 {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(A:Finset V)
 (small:A.card≤ Fintype.card V/2)
 (good:100*((G.induce (A:Set V)).edgeSet.ncard:ℚ)+6*(Fintype.card V:ℚ)^2≤
 15*(Fintype.card V:ℚ)*A.card):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 let n:ℚ:=Fintype.card V;let a:ℚ:=A.card;let x:ℚ:=(G.induce (A:Set V)).edgeSet.ncard
 change 100*x+6*n^2≤15*n*a at good
 have n0:0≤ n:=by dsimp[n];positivity
 have x0:0≤ x:=by dsimp[x];positivity
 by_cases zero:n=0
 · have card:Fintype.card V=0:=by dsimp only[n]at zero;exact_mod_cast zero
   exact independentFloor G ∅ (by simp) (by simp[card])
 have np:0<n:=lt_of_le_of_ne n0 (Ne.symm zero)
 have mass:2*n≤5*a:=by by_contra! h;nlinarith only[mul_pos np (sub_pos.mpr h),good,x0]
 apply robustSparseSeed G tri A (by dsimp only[n,a]at mass;exact_mod_cast mass) small
 change x+a*(n/2-a)/2≤ n^2/50
 nlinarith only[good,sq_nonneg (5*a-2*n)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chooseOfTrial {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(S:Fin 5→ Finset V)
 (large:∀i,Fintype.card V/2<(S i).card → 50*(G.induce (S i:Set V)).edgeSet.ncard≤(Fintype.card V)^2)
 (avg:100*(∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))+30*(Fintype.card V:ℚ)^2≤
 15*(Fintype.card V:ℚ)*(∑i:Fin 5,((S i).card:ℚ))):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 by_contra no
 have worse (i:Fin 5):15*(Fintype.card V:ℚ)*(S i).card<
      100*((G.induce (S i:Set V)).edgeSet.ncard:ℚ)+6*(Fintype.card V:ℚ)^2:=by
   by_contra! h
   by_cases small:(S i).card≤ Fintype.card V/2
   · exact no (slope15 G tri _ small h)
   have big:=lt_of_not_ge small
   obtain ⟨T,sub,sz⟩:=Finset.exists_subset_card_eq big.le
   have edges:=two_mul_induce G T
   have mono:(G.induce (T:Set V)).edgeSet.ncard≤(G.induce (S i:Set V)).edgeSet.ncard:=by
     have hp:=two_mul_induce G (S i)
     have term:∑v∈T,(T.filter (G.Adj v)).card≤∑v∈T,((S i).filter (G.Adj v)).card:=
       sum_le_sum fun v _=>card_le_card (filter_subset_filter _ sub)
     have zz:=sum_le_sum_of_subset_of_nonneg sub (f:=fun v=>((S i).filter (G.Adj v)).card) (by simp)
     omega
   exact no ⟨T,sz,(Nat.mul_le_mul_left 50 mono).trans (large i big)⟩
 have ss:=Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty (fun i _=>worse i)
 simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]at ss
 norm_num at ss
 linarith only[ss,avg]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem confined :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S O:Finset V) (_onlyO:∀u∈S,∀v∈S,G.Adj u v → u∈O ∧ v∈O), 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤(O.card:ℚ)^2 := by
  intro mark energy
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @HostKnownPent29.sum_mark
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @HostKnownPent29.partCount
  have confined {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (S O:Finset V)(onlyO:∀u∈S,∀v∈S,G.Adj u v → u∈O ∧ v∈O):
   2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤(O.card:ℚ)^2:=by
   have point (u v:V):(if G.Adj u v then mark S u*mark S v else 0)≤ mark O u*mark O v:=by
     by_cases e:G.Adj u v
     · by_cases us:u∈S
       · by_cases vs:v∈S
         · obtain ⟨uo,vo⟩:=onlyO u us v vs e;simp[e,mark,us,vs,uo,vo]
         · simp [e,mark,vs];positivity
       · simp [e,mark,us];positivity
     · simp [e,mark];positivity
   calc 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)=energy G (mark S) (mark S):=(partCount G S).symm
        _≤ ∑u:V,∑v:V,mark O u*mark O v:=sum_le_sum fun u _=>sum_le_sum fun v _=>point u v
        _=(O.card:ℚ)^2:=by simp only[←mul_sum,←sum_mul,sum_mark];ring
  exact @confined

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maskTransfer :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal (m:(Fin 5→ Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint (a b:(Fin 5→ Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep (m:(Fin 5→ Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let pentSlots (m:(Fin 5→ Bool)):ℕ:=∑i:Fin 5,if pentKeep m i then 1 else 0;
  let pentCharge (m:(Fin 5→ Bool)):ℕ:=pentSlots m-2;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (m:V→(Fin 5→ Bool)) (O:Finset V) (_bound:20*O.card≤3*Fintype.card V) (_ok:∀v,pentLegal (m v)=true) (_compat:∀u v,G.Adj u v→ pentDisjoint (m u) (m v)=true) (_forbidCore:∀u v,G.Adj u v→ u∉O→∀i,pentKeep (m u) i=true→ pentKeep (m v) i=false), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark pentCycle pentLegal pentDisjoint pentKeep pentSlots pentCharge
  have legalCount : ∀m:(Fin 5→ Bool),pentLegal m=true→ pentSlots m=2+pentCharge m := @HostKnownPent29.legalCount
  have commonCount : ∀a b:(Fin 5→ Bool),pentLegal a=true→ pentLegal b=true→ pentDisjoint a b=true→
     (∑i:Fin 5,if pentKeep a i && pentKeep b i then 1 else 0)≤ pentCharge a+pentCharge b := @HostKnownPent29.commonCount
  have chargeCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Fin 5→ Finset V) (O:Finset V) (c:V→ℚ) (_c0:∀v,0≤ c v) (_sites:∀v,∑i:Fin 5,mark (S i) v=2+c v) (_pairs:∀u v,G.Adj u v → ∑i:Fin 5,mark (S i) u*mark (S i) v ≤ c u*mark O v+mark O u*c v), (∑i:Fin 5,((S i).card:ℚ))=2*(Fintype.card V:ℚ)+∑v:V,c v ∧
     (∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))≤ O.card*(∑v:V,c v) := @HostKnownPent29.chargeCount
  have chooseOfTrial : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (S:Fin 5→ Finset V) (_large:∀i,Fintype.card V/2<(S i).card → 50*(G.induce (S i:Set V)).edgeSet.ncard≤(Fintype.card V)^2) (_avg:100*(∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))+30*(Fintype.card V:ℚ)^2≤
     15*(Fintype.card V:ℚ)*(∑i:Fin 5,((S i).card:ℚ))), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @HostKnownPent29.chooseOfTrial
  have confined : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S O:Finset V) (_onlyO:∀u∈S,∀v∈S,G.Adj u v → u∈O ∧ v∈O), 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤(O.card:ℚ)^2 := @HostKnownPent29.confined
  have maskTransfer {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)
   (m:V→(Fin 5→ Bool))(O:Finset V)(bound:20*O.card≤3*Fintype.card V)
   (ok:∀v,pentLegal (m v)=true)(compat:∀u v,G.Adj u v→ pentDisjoint (m u) (m v)=true)
   (forbidCore:∀u v,G.Adj u v→ u∉O→∀i,pentKeep (m u) i=true→ pentKeep (m v) i=false):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let S (i:Fin 5):Finset V:=univ.filter fun v=>pentKeep (m v) i=true
   let c (v:V):ℚ:=pentCharge (m v)
   let n:ℚ:=Fintype.card V;let a:ℚ:=O.card
   have ratio:20*a≤3*n:=by dsimp[a,n];exact_mod_cast bound
   have a0:0≤ a:=by dsimp[a];positivity
   have n0:0≤ n:=by dsimp[n];positivity
   have cn (v:V):0≤ c v:=by dsimp[c];positivity
   have mk (i:Fin 5)(v:V):mark (S i) v=(((if pentKeep (m v) i then 1 else 0):ℕ):ℚ):=by
     by_cases h:pentKeep (m v) i=true <;>simp[mark,S,h]
   have card (v:V):∑i:Fin 5,mark (S i) v=2+c v:=by
     simp_rw[mk]
     change (∑i:Fin 5,(((if pentKeep (m v) i then 1 else 0):ℕ):ℚ))=2+(pentCharge (m v):ℚ)
     exact_mod_cast legalCount (m v) (ok v)
   have none (u v:V)(ed:G.Adj u v)(uo:u∉O)(i:Fin 5):mark (S i) u*mark (S i) v=0:=by
     by_cases ku:pentKeep (m u) i=true
     · simp [mk,forbidCore u v ed uo i ku]
     · simp [mk,ku]
   have point (u v:V)(ed:G.Adj u v):∑i:Fin 5,mark (S i) u*mark (S i) v ≤ c u*mark O v+mark O u*c v:=by
     by_cases uo:u∈O
     · by_cases vo:v∈O
       · simp only[mark,if_pos uo,if_pos vo,mul_one,one_mul]
         have hr:=commonCount (m u) (m v) (ok u) (ok v) (compat u v ed)
         have eq (i:Fin 5):mark (S i) u*mark (S i) v=
             (((if pentKeep (m u) i && pentKeep (m v) i then 1 else 0):ℕ):ℚ):=by
           by_cases h:pentKeep (m u) i=true <;>by_cases h':pentKeep (m v) i=true <;>simp[mk,h,h']
         change (∑i:Fin 5,mark (S i) u*mark (S i) v)≤ c u+c v
         simp_rw[eq];dsimp only[c];exact_mod_cast hr
       · have nz (i:Fin 5):mark (S i) u*mark (S i) v=0:=by rw[mul_comm];exact none v u ed.symm vo i
         simp_rw[nz];simp only[sum_const_zero,mark,if_pos uo,if_neg vo,mul_zero,one_mul,zero_add];exact cn v
     · simp_rw[none u v ed uo];simp only[sum_const_zero]
       exact add_nonneg (mul_nonneg (cn u) (by unfold mark;split <;>norm_num)) (mul_nonneg (by unfold mark;split <;>norm_num) (cn v))
   have ⟨mass,cost⟩:=chargeCount G S O c cn card point
   refine chooseOfTrial G tri S ?_ ?_
   · intro i _
     have conf:2*((G.induce (S i:Set V)).edgeSet.ncard:ℚ)≤ a^2:=by
       apply confined G (S i) O
       intro u hu v hv ed
       have ku:pentKeep (m u) i=true:=(mem_filter.mp hu).2
       have kv:pentKeep (m v) i=true:=(mem_filter.mp hv).2
       constructor
       · by_contra uno;have zz:=forbidCore u v ed uno i ku;rw[kv]at zz;contradiction
       · by_contra vno;have zz:=forbidCore v u ed.symm vno i kv;rw[ku]at zz;contradiction
     have sq:0≤(3*n-20*a)*(3*n+20*a):=mul_nonneg (sub_nonneg.mpr ratio) (by positivity)
     have h:50*((G.induce (S i:Set V)).edgeSet.ncard:ℚ)≤ n^2:=by nlinarith only[sq,conf,sq_nonneg n]
     dsimp only[n]at h;exact_mod_cast h
   · change 100*(∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))+30*n^2≤15*n*(∑i:Fin 5,((S i).card:ℚ))
     change (∑i:Fin 5,((S i).card:ℚ))=2*n+∑v:V,c v at mass
     change (∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))≤ a*(∑v:V,c v) at cost
     have cs:0≤∑v:V,c v:=sum_nonneg fun v _=>cn v
     rw[mass];nlinarith only[cost,mul_nonneg (sub_nonneg.mpr ratio) cs]
  exact @maskTransfer

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hostPentagonFifteen :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal (m:(Fin 5→ Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint (a b:(Fin 5→ Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep (m:(Fin 5→ Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  ∀ {V W:Type} [Fintype V] (G:SimpleGraph V) (H:SimpleGraph W) (_tri:G.CliqueFree 3) (_th:H.CliqueFree 3) (f:SimpleGraph.Hom G H) (core:Fin 5→ W) (_cy:∀i j,H.Adj (core i) (core j) ↔ pentCycle i j=true) (O:Finset V) (_small:20*O.card≤3*Fintype.card V) (_inside:∀v,v∉O→∃j,f v=core j), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro pentCycle pentLegal pentDisjoint pentKeep
  have ownCore : ∀j i:Fin 5,pentKeep (pentCycle j) i=true→ pentCycle i j=true := @HostKnownPent29.ownCore
  have selectedNoHit : ∀m:(Fin 5→ Bool),∀i j:Fin 5,pentKeep m i=true→ pentCycle i j=true→ m j=false := @HostKnownPent29.selectedNoHit
  have maskTransfer : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (m:V→(Fin 5→ Bool)) (O:Finset V) (_bound:20*O.card≤3*Fintype.card V) (_ok:∀v,pentLegal (m v)=true) (_compat:∀u v,G.Adj u v→ pentDisjoint (m u) (m v)=true) (_forbidCore:∀u v,G.Adj u v→ u∉O→∀i,pentKeep (m u) i=true→ pentKeep (m v) i=false), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @HostKnownPent29.maskTransfer
  have hostPentagonFifteen {V W:Type}[Fintype V](G:SimpleGraph V)(H:SimpleGraph W)
   (tri:G.CliqueFree 3)(th:H.CliqueFree 3)(f:SimpleGraph.Hom G H)(core:Fin 5→ W)
   (cy:∀i j,H.Adj (core i) (core j) ↔ pentCycle i j=true)(O:Finset V)
   (small:20*O.card≤3*Fintype.card V)(inside:∀v,v∉O→∃j,f v=core j):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let m (v:V)(i:Fin 5):Bool:=decide (H.Adj (f v) (core i))
   apply maskTransfer G tri m O small
   · intro v;apply decide_eq_true;intro i j hi hj
     have h1:H.Adj (f v) (core i):=of_decide_eq_true hi
     have h2:H.Adj (f v) (core j):=of_decide_eq_true hj
     by_cases ed:pentCycle i j=true
     · exact False.elim (th {f v,core i,core j} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1,h2,(cy i j).mpr ed⟩))
     · simpa using ed
   · intro u v ed;apply decide_eq_true;intro i hi
     have h1:H.Adj (f u) (core i):=of_decide_eq_true hi
     have h2:¬H.Adj (f v) (core i):=fun h=>th {f u,f v,core i} (SimpleGraph.is3Clique_triple_iff.mpr ⟨f.map_rel ed,h1,h⟩)
     simp[m,h2]
   · intro u v ed out i good
     obtain ⟨j,hj⟩:=inside u out
     have he:m u=pentCycle j:=by
       funext k;by_cases e:H.Adj (core j) (core k)
       · simp[m,hj,e,(cy j k).mp e]
       · have z:pentCycle j k=false:=by simpa using (fun t=>(e ((cy j k).mpr t)):¬pentCycle j k=true)
         simp[m,hj,e,z]
     have sel:=ownCore j i (he ▸ good)
     have h1:H.Adj (f v) (core j):=hj ▸ (f.map_rel ed).symm
     have hit:m v j=true:=decide_eq_true h1
     by_cases kv:pentKeep (m v) i=true
     · have no:=selectedNoHit (m v) i j kv sel;rw[hit]at no;contradiction
     · simpa using kv
  exact @hostPentagonFifteen

/- The small arbitrary-attachment case not already handled by an 85%-weighted host pentagon. -/

end HostKnownPent29

namespace HostKnownEdit29
open Finset SimpleGraph
open scoped Classical
section Count
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- Twice the number of edges of the induced graph on S is the sum of degrees inside S.
lemma two_mul_induce (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
  classical
  set H := G.induce (S : Set V)
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun v => ?_
  simp only [Equiv.refl_apply]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => (w : V)) ?_ ?_ ?_
  · intro w hw
    simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj,
      Function.Embedding.coe_subtype] at hw
    exact mem_filter.mpr ⟨by simp, hw⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro w hw
    obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
    refine ⟨⟨w, by simp [hwS]⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hadj
end Count
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) {a b : V} (hab : a ≠ b) (t : ℚ) :
    let xt : V → ℚ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℚ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℚ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℚ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℚ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℚ) = (k : ℚ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℚ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℚ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℚ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℚ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℚ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℚ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℚ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℚ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) < (1 : ℚ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℚ := min (x a) (1 - x b)
      let d2 : ℚ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℚ → (V → ℚ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℚ, ∑ v : V, step t v = (k : ℚ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℚ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℚ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℚ → ℚ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℚ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℚ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) (L:ℚ) (hL:0≤ L)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm:(Fintype.card V:ℚ)/2≤∑v:V,x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ 2*L) :
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ L := by
  have hh : (2:ℕ)*(Fintype.card V/2) ≤ Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2:ℚ)*((Fintype.card V/2:ℕ):ℚ)≤(Fintype.card V:ℚ):=by exact_mod_cast hh
  have hsum : ((Fintype.card V/2:ℕ):ℚ)≤∑v:V,x v:=by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[hk0];rfl, ?_⟩
    have eq:=two_mul_induce G (∅:Finset V)
    simp only [sum_empty] at eq
    have he:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by omega
    rw[he];exact_mod_cast hL
  · have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℚ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℚ := (k : ℚ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℚ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℚ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨S,hSk,?_⟩
    have eq: (2:ℚ)*((G.induce (S:Set V)).edgeSet.ncard:ℚ)=((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ):=by
      exact_mod_cast two_mul_induce G S
    linarith [hSQ,hy_edge,hedge]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sum_guard {V:Type} [Fintype V] [DecidableEq V] (S:Finset V)(f:V→ℚ):
    (∑x:V,if x∈S then f x else 0)=∑x∈S,f x :=by
  simpa only [filter_mem_eq_inter,univ_inter] using (sum_filter (s:=(univ:Finset V)) (fun x=>x∈S) f).symm

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sum_mark :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := by
  intro mark
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @HostKnownEdit29.sum_guard
  have sum_mark {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) : (∑x:V,mark S x)=(S.card:ℚ) :=by
    rw[show (∑x:V,mark S x)=(∑x:V,if x∈S then (1:ℚ) else 0) by rfl,sum_guard];simp
  exact @sum_mark

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem symmetric :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := by
  intro energy
  have symmetric {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ):
      energy G f g=energy G g f:=by
    unfold energy;rw[sum_comm];apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e,e.symm,mul_comm]
    · have ne:¬G.Adj y x:=fun h=>e h.symm
      simp[e,ne]
  exact @symmetric

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem linR :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := by
  intro energy
  have linR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g h:V→ℚ)(s:ℚ):
      energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h :=by
    unfold energy;rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro x _
    rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e];ring
    · simp[e]
  exact @linR

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem quadratic :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
    energy G f f+2*s*energy G f g+s^2*energy G g g := by
  intro energy
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @HostKnownEdit29.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @HostKnownEdit29.linR
  have quadratic {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
    energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
      energy G f f+2*s*energy G f g+s^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>f x+s*g x) h=energy G f h+s*energy G g h:=by
      calc _=energy G h (fun x=>f x+s*g x):=symmetric G _ _
           _=_:=by rw[linR,symmetric G h f,symmetric G h g]
    rw[linR,left f,left g,symmetric G g f];ring
  exact @quadratic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem count :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := by
  intro mark energy
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @HostKnownEdit29.sum_guard
  have count {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V):
      energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) :=by
    have one (x:V):(∑y:V,if G.Adj x y then mark T y else 0)=(#(T.filter (G.Adj x)):ℚ):=by
      calc _ = ∑y:V,if y∈T then (if G.Adj x y then (1:ℚ) else 0) else 0 := by
            apply sum_congr rfl;intro y _;by_cases e:G.Adj x y <;> by_cases k:y∈T <;> simp[e,k,mark]
           _ = _ := by rw[sum_guard,←sum_filter];simp
    unfold energy
    calc _ = ∑x:V,if x∈S then (#(T.filter (G.Adj x)):ℚ) else 0 :=by
            apply sum_congr rfl;intro x _
            by_cases h:x∈S
            · simp only[h,mark,↓reduceIte,one_mul];simpa [mark] using one x
            · simp [mark,h]
         _ = _ :=by rw[sum_guard,Nat.cast_sum]
  exact @count

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem no_edges :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @HostKnownEdit29.count
  have no_edges {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V)
      (h:∀x∈S,∀y∈T,¬G.Adj x y): energy G (mark S) (mark T)=0:=by
    rw[count];have hh:(∑x∈S,#(T.filter (G.Adj x)))=0:=by
      apply sum_eq_zero;intro x hx
      apply card_eq_zero.mpr;exact filter_eq_empty_iff.mpr (h x hx)
    rw[hh];simp
  exact @no_edges

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem scaleR :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := by
  intro energy
  have scaleR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
      energy G f (fun x=>s*g x)=s*energy G f g:=by
    unfold energy;rw[mul_sum];apply sum_congr rfl;intro x _;rw[mul_sum];apply sum_congr rfl;intro y _
    by_cases adj:G.Adj x y
    · simp[adj];ring
    · simp[adj]
  exact @scaleR

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mixCost :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
    s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := by
  intro energy
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @HostKnownEdit29.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @HostKnownEdit29.linR
  have scaleR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := @HostKnownEdit29.scaleR
  have mixCost {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s t:ℚ):
    energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
      s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>s*f x+t*g x) h=s*energy G f h+t*energy G g h:=by
      calc _ = energy G h (fun x=>s*f x+t*g x):=symmetric G _ _
           _ = _ :=by rw[linR,scaleR,symmetric G h f,symmetric G h g]
    rw[linR,scaleR,left f,left g,symmetric G g f];ring
  exact @mixCost

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mono_plan :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := by
  intro energy halfPlan
  have mono_plan {V:Type} [Fintype V] {G:SimpleGraph V}[DecidableRel G.Adj]{n l m:ℚ}(h:halfPlan G n l)(hm:l≤ m):halfPlan G n m:=by
    obtain ⟨p,hb,hs,hq⟩:=h;exact ⟨p,hb,hs,hq.trans hm⟩
  exact @mono_plan

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem partCount :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @HostKnownEdit29.count
  have partCount {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V):
   energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by
   rw[count,←two_mul_induce];push_cast;rfl
  exact @partCount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem highIndependent {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
 (B:Finset V){u v:V}(hu:B.card<2*(B.filter (G.Adj u)).card)(hv:B.card<2*(B.filter (G.Adj v)).card):¬G.Adj u v:=by
 intro uv
 have dis:Disjoint (B.filter (G.Adj u)) (B.filter (G.Adj v)):=by
   apply Finset.disjoint_left.mpr
   intro w hwu hwv
   exact tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,(mem_filter.mp hwu).2,(mem_filter.mp hwv).2⟩)
 have size:=card_le_card (union_subset (filter_subset (G.Adj u) B) (filter_subset (G.Adj v) B))
 rw[card_union_of_disjoint dis]at size;omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem twoShoreExact :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := by
  intro mark energy halfPlan
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @HostKnownEdit29.sum_mark
  have mixCost : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
        s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := @HostKnownEdit29.mixCost
  have twoShoreExact {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (A B:Finset V)(disj:Disjoint A B)(u v:ℚ)(u0:0≤ u)(u1:u≤1)(v0:0≤ v)(v1:v≤1)
   (mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2):
   halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)):=by
   let f:=fun x:V=>u*mark A x+v*mark B x
   have box (x:V):0≤ f x ∧ f x≤1:=by
     by_cases xa:x∈A
     · have xb:x∉B:=fun h=>Finset.disjoint_left.mp disj xa h
       simpa[f,mark,xa,xb] using And.intro u0 u1
     · by_cases xb:x∈B
       · simpa[f,mark,xa,xb] using And.intro v0 v1
       · simp[f,mark,xa,xb]
   refine ⟨f,box,?_,?_⟩
   · dsimp[f];rw[sum_add_distrib,←mul_sum,←mul_sum,sum_mark,sum_mark];exact mass
   · dsimp[f];rw[mixCost];apply le_of_eq;ring
  exact @twoShoreExact

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem lowTraffic :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card), 2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @HostKnownEdit29.count
  have lowTraffic {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](L B:Finset V)
   (low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card):
   2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card:=by
   rw[count];exact_mod_cast (show 2*(∑x∈L,(B.filter (G.Adj x)).card)≤ L.card*B.card by
     rw[mul_sum]
     calc _ ≤ ∑_x∈L,B.card:=Finset.sum_le_sum low
          _ = _:=by simp)
  exact @lowTraffic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem markPairCap :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T)≤(S.card:ℚ)*T.card := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @HostKnownEdit29.count
  have markPairCap {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V):
   energy G (mark S) (mark T)≤(S.card:ℚ)*T.card:=by
   rw[count]
   have h:(∑x∈S,(T.filter (G.Adj x)).card)≤ S.card*T.card:=by
     calc _ ≤ ∑_x∈S,T.card:=by apply sum_le_sum;intro x _;exact card_le_card (filter_subset _ _)
          _ = _:=by simp
   exact_mod_cast h
  exact @markPairCap

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem markJoin :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := by
  intro mark
  have markJoin {V:Type}[DecidableEq V](E B:Finset V)(d:Disjoint E B):
   mark (E∪B) = fun v=>mark E v+1*mark B v:=by
   funext v
   by_cases e:v∈E
   · have b:v∉B:=fun b=>Finset.disjoint_left.mp d e b
     simp[mark,e,b]
   · by_cases b:v∈B <;> simp[mark,e,b]
  exact @markJoin

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sharpNeighborFill :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B E:Finset V) (_dj:Disjoint L B) (_sub:E⊆L) (_ind:∀u∈E,∀v∈E,¬G.Adj u v) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card) (g:ℚ) (_g0:0≤ g) (_lg:g<L.card) (_save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B)) (_mass:g+B.card=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)) := by
  intro mark energy halfPlan
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @HostKnownEdit29.linR
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := @HostKnownEdit29.quadratic
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @HostKnownEdit29.no_edges
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @HostKnownEdit29.mono_plan
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @HostKnownEdit29.partCount
  have twoShoreExact : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := @HostKnownEdit29.twoShoreExact
  have lowTraffic : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card), 2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card := @HostKnownEdit29.lowTraffic
  have markPairCap : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T)≤(S.card:ℚ)*T.card := @HostKnownEdit29.markPairCap
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @HostKnownEdit29.markJoin
  have sharpNeighborFill {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (L B E:Finset V)(dj:Disjoint L B)(sub:E⊆L)(ind:∀u∈E,∀v∈E,¬G.Adj u v)
   (low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card)(g:ℚ)(g0:0≤ g)(lg:g<L.card)
   (save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B))(mass:g+B.card=(Fintype.card V:ℚ)/2):
   halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)):=by
   let e:ℚ:=E.card;let b:ℚ:=B.card;let y:ℚ:=(G.induce (B:Set V)).edgeSet.ncard
   have z:=no_edges G E E ind
   have EB:Disjoint E B:=Disjoint.mono_left sub dj
   have cl:2*energy G (mark E) (mark B)≤ e*b:=lowTraffic G E B (fun w h=>low w (sub h))
   by_cases enough:g≤ e
   · by_cases ez:e=0
     · have gz:g=0:=by linarith only[enough,ez,g0]
       have p:=twoShoreExact G E B EB 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only[gz,mass])
       rw[partCount G B]at p
       apply mono_plan p;rw[gz];ring_nf;rfl
     have ep:0<e:=lt_of_le_of_ne (by dsimp[e];positivity) (Ne.symm ez)
     let u:=g/e
     have u0:0≤ u:=div_nonneg g0 ep.le
     have ue:u*e=g:=div_mul_cancel₀ _ ez
     have p:=twoShoreExact G E B EB u 1 u0 ((div_le_one ep).2 enough) (by norm_num) (by norm_num) (by change u*e+1*b=_;linarith only[ue,mass])
     rw[z,partCount G B]at p
     apply mono_plan p
     change _ ≤ y+g*(b/2)
     change _ ≤ e*b at cl
     have bound:=mul_le_mul_of_nonneg_left cl u0
     rw[←ue];dsimp[y];nlinarith only[bound]
   · let F:=L\E;let f:ℚ:=F.card
     have length:F.card+E.card=L.card:=by dsimp[F];exact card_sdiff_add_card_eq_card sub
     have len:f+e=(L.card:ℚ):=by dsimp[f,e];exact_mod_cast length
     have ep:e<g:=lt_of_not_ge enough
     have fp:0<f:=by linarith only[len,ep,lg]
     let u:=(g-e)/f
     have u0:0≤ u:=div_nonneg (sub_nonneg.mpr ep.le) fp.le
     have u1:u≤1:=(div_le_one fp).2 (by linarith only[lg,len])
     have uf:u*f=g-e:=div_mul_cancel₀ _ fp.ne'
     have Fs:F⊆L:=sdiff_subset
     have fE:Disjoint F E:=Finset.disjoint_left.mpr (fun _ hx he=>(mem_sdiff.mp hx).2 he)
     have fB:Disjoint F B:=Disjoint.mono_left Fs dj
     have fU:Disjoint F (E∪B):=Finset.disjoint_union_right.mpr ⟨fE,fB⟩
     have qu:(↑((E∪B).card):ℚ)=e+b:=by rw[card_union_of_disjoint EB];dsimp[e,b];push_cast;rfl
     have p:=twoShoreExact G F (E∪B) fU u 1 u0 u1 (by norm_num) (by norm_num) (by change u*f+1*_=_;rw[qu];linarith only[mass,uf])
     rw[markJoin E B EB,quadratic,linR,z,partCount G B]at p
     have FF:energy G (mark F) (mark F)≤ f*f:=markPairCap G F F
     have FE:energy G (mark F) (mark E)≤ f*e:=markPairCap G F E
     have FB:2*energy G (mark F) (mark B)≤ f*b:=lowTraffic G F B (fun w h=>low w (Fs h))
     have ff:=mul_le_mul_of_nonneg_left FF (sq_nonneg u);have fe:=mul_le_mul_of_nonneg_left FE u0;have fb:=mul_le_mul_of_nonneg_left FB u0
     have ge:g=u*f+e:=by linarith only[uf]
     change g*(g-e)≤ e*(b/2)-energy G (mark E) (mark B) at save
     apply mono_plan p
     change _≤ y+g*(b/2)
     rw[ge]at save ⊢
     dsimp[y];nlinarith only[ff,fe,fb,save,sq_nonneg (u*f)]
  exact @sharpNeighborFill

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem insertInduced :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (B:Finset V) (v:V) (_out:v∉B), ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=(G.induce (B:Set V)).edgeSet.ncard+(B.filter (G.Adj v)).card := by
  intro mark energy
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := @HostKnownEdit29.quadratic
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @HostKnownEdit29.count
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @HostKnownEdit29.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @HostKnownEdit29.partCount
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @HostKnownEdit29.markJoin
  have insertInduced {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (B:Finset V)(v:V)(out:v∉B):
   ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=(G.induce (B:Set V)).edgeSet.ncard+(B.filter (G.Adj v)).card:=by
   have form:insert v B=({v}:Finset V)∪B:=by simp
   have dj:Disjoint ({v}:Finset V) B:=by simpa using out
   have z:energy G (mark {v}) (mark {v})=0:=no_edges G _ _ (by intro x hx y hy;simp_all)
   have c:energy G (mark {v}) (mark B)=((B.filter (G.Adj v)).card:ℚ):=by simp[count]
   have h:=partCount G (insert v B)
   have u:mark (insert v B)=fun x=>mark {v} x+1*mark B x:=by rw[form,markJoin _ _ dj]
   rw[u,quadratic,z,c,partCount G B]at h
   change ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=_
   linarith only[h]
  exact @insertInduced

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem growSeed {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (S:Finset V)(k:ℕ)(start:S.card≤ k)(g:ℚ):
 ∃B:Finset V,S⊆B ∧ B.card≤ k ∧
 ((G.induce (B:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((B.card:ℚ)-S.card) ∧
 (B.card=k ∨ ∀w∉B,g<((B.filter (G.Adj w)).card:ℚ)):=by
 classical
 let P (T:Finset V):Prop:=S⊆T ∧ T.card≤ k ∧
   ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((T.card:ℚ)-S.card)
 let F:Finset (Finset V):=univ.filter P
 have non:F.Nonempty:=by refine ⟨S,mem_filter.mpr ⟨mem_univ _,?_⟩⟩;simpa [P] using start
 obtain ⟨B,hB,best⟩:=exists_max_image F (fun T=>T.card) non
 obtain ⟨ss,sz,cost⟩:= (show P B from (mem_filter.mp hB).2)
 refine ⟨B,ss,sz,cost,?_⟩
 by_cases full:B.card=k
 · exact Or.inl full
 · right;intro w out;by_contra! h
   have newSize:(insert w B).card=B.card+1:=card_insert_of_notMem out
   have nq:((insert w B).card:ℚ)=(B.card:ℚ)+1:=by exact_mod_cast newSize
   have inc:=insertInduced G B w out
   have ins:P (insert w B):=by
     refine ⟨ss.trans (subset_insert _ _),by omega,?_⟩
     rw[nq];linarith only[cost,h,inc]
   have large:=best (insert w B) (mem_filter.mpr ⟨mem_univ _,ins⟩)
   change (insert w B).card≤ B.card at large;omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem swapNeighborWeights {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (L B:Finset V)(f:V→ℚ):
 (∑v∈B,∑w∈L.filter (G.Adj v),f w)=∑w∈L,((B.filter (G.Adj w)).card:ℚ)*f w:=by
 simp_rw[sum_filter];rw[sum_comm];apply sum_congr rfl;intro w _
 calc (∑ v∈B, if G.Adj v w then f w else 0)=∑v∈B, if G.Adj w v then f w else 0:=by
        apply sum_congr rfl;intro v _;by_cases e:G.Adj v w
        · simp[e,e.symm]
        · have e2:¬ G.Adj w v:=fun h=>e h.symm
          simp[e,e2]
      _= _:=by rw[←sum_filter];simp

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem gainWitness :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (g:ℚ) (_g0:0≤ g) (_many:2*g≤ L.card) (_bp:B.Nonempty) (_upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card) (_lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)), ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B) := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @HostKnownEdit29.count
  have swapNeighborWeights : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (f:V→ℚ), (∑v∈B,∑w∈L.filter (G.Adj v),f w)=∑w∈L,((B.filter (G.Adj w)).card:ℚ)*f w := @HostKnownEdit29.swapNeighborWeights
  have gainWitness {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (L B:Finset V)(g:ℚ)(g0:0≤ g)(many:2*g≤ L.card)(bp:B.Nonempty)
   (upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card)(lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)):
   ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B):=by
   let d (w:V):ℚ:=(B.filter (G.Adj w)).card
   let E (v:V):=L.filter (G.Adj v)
   let b:ℚ:=B.card;let l:ℚ:=L.card
   have b0:0≤ b:=by dsimp[b];positivity
   have recover (v:V):∑w∈E v,(b/2-d w)=(E v).card*(b/2)-energy G (mark (E v)) (mark B):=by
     rw[sum_sub_distrib,count,Nat.cast_sum];simp[d]
   have sumE:(∑v∈B,((E v).card:ℚ))=∑w∈L,d w:=by
     simpa [E,d] using swapNeighborWeights G L B (fun _=>1)
   have total:(∑v∈B,∑w∈E v,(b/2-d w))=∑w∈L,d w*(b/2-d w):=swapNeighborWeights G L B _
   have lo:g*(l*(b/2)-∑w∈L,d w)≤∑w∈L,d w*(b/2-d w):=by
     have h:=sum_le_sum (s:=L) (fun w hw=>mul_le_mul_of_nonneg_right (lower w hw) (show 0≤ b/2-d w by
       have hh:2*d w≤ b:=by dsimp[b,d];exact_mod_cast upper w hw
       linarith only[hh]))
     rw[←mul_sum,sum_sub_distrib]at h;simpa [l]using h
   have left:(∑v∈B,g*(g-(E v).card))=b*g^2-g*(∑w∈L,d w):=by
     rw[←mul_sum,sum_sub_distrib,sumE];simp only[sum_const,nsmul_eq_mul];dsimp[b];ring
   by_contra! h
   have ht:=sum_lt_sum_of_nonempty bp (fun v hv=>show (∑w∈E v,(b/2-d w))<g*(g-(E v).card) by
     rw[recover];exact lt_of_not_ge (h v hv))
   rw[total,left]at ht
   have mn:=mul_le_mul_of_nonneg_right many (mul_nonneg g0 b0)
   change 2*g*(g*b)≤ l*(g*b) at mn
   linarith only[lo,ht,mn]
  exact @gainWitness

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedExtend :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_low:3*Fintype.card V≤8*S.card) (_small:S.card≤ Fintype.card V/2) (_maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→ J.card≤ S.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
    (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2 := by
  intro mark energy halfPlan
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @HostKnownEdit29.mono_plan
  have highIndependent : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (B:Finset V) {u v:V} (_hu:B.card<2*(B.filter (G.Adj u)).card) (_hv:B.card<2*(B.filter (G.Adj v)).card), ¬G.Adj u v := @HostKnownEdit29.highIndependent
  have sharpNeighborFill : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B E:Finset V) (_dj:Disjoint L B) (_sub:E⊆L) (_ind:∀u∈E,∀v∈E,¬G.Adj u v) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card) (g:ℚ) (_g0:0≤ g) (_lg:g<L.card) (_save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B)) (_mass:g+B.card=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)) := @HostKnownEdit29.sharpNeighborFill
  have growSeed : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V) (k:ℕ) (_start:S.card≤ k) (g:ℚ), ∃B:Finset V,S⊆B ∧ B.card≤ k ∧
     ((G.induce (B:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((B.card:ℚ)-S.card) ∧
     (B.card=k ∨ ∀w∉B,g<((B.filter (G.Adj w)).card:ℚ)) := @HostKnownEdit29.growSeed
  have gainWitness : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (g:ℚ) (_g0:0≤ g) (_many:2*g≤ L.card) (_bp:B.Nonempty) (_upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card) (_lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)), ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B) := @HostKnownEdit29.gainWitness
  have seedExtend {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (S:Finset V)(low:3*Fintype.card V≤8*S.card)(small:S.card≤ Fintype.card V/2)
   (maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→ J.card≤ S.card):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
      (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2:=by
   classical
   let n:ℚ:=Fintype.card V;let s:ℚ:=S.card;let r:=n/2-s
   let y0:ℚ:=(G.induce (S:Set V)).edgeSet.ncard
   have sn0:0≤ s:=by dsimp[s];positivity
   have smallN:2*S.card≤ Fintype.card V:=by omega
   have sn:2*s≤ n:=by dsimp only[s,n];exact_mod_cast smallN
   have lower:3*n≤8*s:=by dsimp only[s,n];exact_mod_cast low
   have r0:0≤ r:=by dsimp[r];linarith only[sn]
   obtain ⟨B,sub,sz,cost,stop⟩:=growSeed G S (Fintype.card V/2) small r
   let b:ℚ:=B.card;let y:ℚ:=(G.induce (B:Set V)).edgeSet.ncard;let g:=n/2-b
   have bs:s≤ b:=by dsimp[s,b];exact_mod_cast card_le_card sub
   have szN:2*B.card≤ Fintype.card V:=by omega
   have bn:2*b≤ n:=by dsimp[b,n];exact_mod_cast szN
   have g0:0≤ g:=by dsimp[g];linarith only[bn]
   have gr:g≤ r:=by dsimp[g,r];linarith only[bs]
   change y≤ y0+r*(b-s) at cost
   by_cases full:B.card=Fintype.card V/2
   · refine ⟨B,full,?_⟩
     have m:=mul_nonneg r0 (show 0≤ s/2-(b-s) by linarith only[bn,lower,sn0])
     change y≤ y0+s*r/2;linarith only[cost,m]
   have stable:=stop.resolve_left full
   have gpN:2*B.card<Fintype.card V:=by omega
   have gp:0<g:=by
     have h:2*b<n:=by dsimp only[b,n];exact_mod_cast gpN
     dsimp[g];linarith only[h]
   let A:=Bᶜ
   let L:=A.filter (fun w=>2*(B.filter (G.Adj w)).card≤ B.card)
   let J:=A\L
   have cardA:A.card+B.card=Fintype.card V:=card_compl_add_card B
   have cardJ:J.card+L.card=A.card:=card_sdiff_add_card_eq_card (filter_subset _ A)
   have indJ:∀u∈J,∀v∈J,¬G.Adj u v:=by
     intro u hu v hv
     have huA: u∈A :=(mem_sdiff.mp hu).1;have hvA:v∈A:=(mem_sdiff.mp hv).1
     have huL:u∉L:=(mem_sdiff.mp hu).2;have hvL:v∉L:=(mem_sdiff.mp hv).2
     apply highIndependent G tri B
     · exact lt_of_not_ge (fun h=>huL (mem_filter.mpr ⟨huA,h⟩))
     · exact lt_of_not_ge (fun h=>hvL (mem_filter.mpr ⟨hvA,h⟩))
   have cap:=maximum J indJ
   have manyN:Fintype.card V≤2*B.card+L.card:=by have h:=card_le_card sub;omega
   have many:2*g≤ L.card:=by
     have h:n≤2*b+L.card:=by dsimp only[n,b];exact_mod_cast manyN
     dsimp[g];linarith only[h]
   have lowL (w:V)(hw:w∈L):2*(B.filter (G.Adj w)).card≤ B.card:=(mem_filter.mp hw).2
   have lowerL (w:V)(hw:w∈L):g≤((B.filter (G.Adj w)).card:ℚ):=by
     have ha:w∈A:=(mem_filter.mp hw).1
     have hn:w∉B:=mem_compl.mp ha
     exact gr.trans (stable w hn).le
   have nonB:B.Nonempty:=card_pos.mp (by have h:=card_le_card sub;omega)
   obtain ⟨v,hv,save⟩:=gainWitness G L B g g0 many nonB lowL lowerL
   let E:=L.filter (G.Adj v)
   have ed:Disjoint L B:=Finset.disjoint_left.mpr (fun x hx hb=>mem_compl.mp (show x∈A from (mem_filter.mp hx).1) hb)
   have indE:∀x∈E,∀w∈E,¬G.Adj x w:=by
     intro x hx w hw he
     exact tri {v,x,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hw).2,he⟩)
   have pl:=sharpNeighborFill G L B E ed (filter_subset _ _) indE lowL g g0 (by linarith only[gp,many]) save
        (by change g+b=n/2;dsimp[g];ring)
   have m:=mul_nonneg (sub_nonneg.mpr bs) (show 0≤ b-3*r by dsimp[r];linarith only[bs,lower])
   have endp:y+g*(b/2)≤ y0+s*r/2:=by dsimp[r,g]at *;linarith only[cost,m]
   have ans:=mono_plan pl endp
   obtain ⟨w,box,mass,bound⟩:=ans
   have elem:0≤ y0+s*r/2:=by dsimp[y0];positivity
   obtain ⟨T,eq,le⟩:=round_to G w (y0+s*r/2)
      elem box mass.ge (show energy G w w≤2*(y0+s*r/2) by linarith)
   exact ⟨T,eq,le⟩
  exact @seedExtend

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem independentFloor :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @HostKnownEdit29.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @HostKnownEdit29.partCount
  have independentFloor {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (J:Finset V)(ind:∀u∈J,∀v∈J,¬G.Adj u v)(big:Fintype.card V/2≤ J.card):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   obtain ⟨T,sub,sz⟩:=Finset.exists_subset_card_eq big
   have h:=no_edges G T T (fun x hx y hy=>ind x (sub hx) y (sub hy))
   rw[partCount G T]at h
   have hz:(G.induce (T:Set V)).edgeSet.ncard=0:=by exact_mod_cast (show ((G.induce (T:Set V)).edgeSet.ncard:ℚ)=0 by linarith)
   exact ⟨T,sz,by rw[hz,Nat.mul_zero];exact Nat.zero_le _⟩
  exact @independentFloor

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem robustSparseSeed :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_lo:2*Fintype.card V≤5*S.card) (_small:S.card≤ Fintype.card V/2) (_seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @HostKnownEdit29.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @HostKnownEdit29.partCount
  have seedExtend : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_low:3*Fintype.card V≤8*S.card) (_small:S.card≤ Fintype.card V/2) (_maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→ J.card≤ S.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
        (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2 := @HostKnownEdit29.seedExtend
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @HostKnownEdit29.independentFloor
  have robustSparseSeed {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (S:Finset V)(lo:2*Fintype.card V≤5*S.card)(small:S.card≤ Fintype.card V/2)
   (seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let P (T:Finset V):Prop:=∀u∈T,∀v∈T,¬G.Adj u v
   let F:Finset (Finset V):=univ.filter P
   have non:F.Nonempty:=by refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩;simp[P]
   obtain ⟨J,hJ,best⟩:=exists_max_image F (fun T=>T.card) non
   have independent:P J:=(mem_filter.mp hJ).2
   have universal:∀T:Finset V,P T→ T.card≤ J.card:=fun T h=>best T (mem_filter.mpr ⟨mem_univ _,h⟩)
   have out (T:Finset V)(size:T.card=Fintype.card V/2)(cost:((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2/50):
       ∃A:Finset V,A.card=Fintype.card V/2 ∧ 50*(G.induce (A:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
     exact ⟨T,size,by exact_mod_cast (show 50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2 by linarith)⟩
   by_cases bigger:J.card≤ S.card
   · obtain ⟨T,sz,le⟩:=seedExtend G tri S (by omega) small (fun A h=>(universal A h).trans bigger)
     exact out T sz (le.trans seed)
   by_cases big:Fintype.card V/2≤ J.card
   · exact independentFloor G J independent big
   have smallJ:J.card≤ Fintype.card V/2:=le_of_not_ge big
   obtain ⟨T,sz,le⟩:=seedExtend G tri J (by omega) smallJ universal
   have hz:=no_edges G J J independent
   rw[partCount G J]at hz
   have l:2*(Fintype.card V:ℚ)≤5*(J.card:ℚ):=by exact_mod_cast (show 2*Fintype.card V≤5*J.card by omega)
   have n0:0≤(Fintype.card V:ℚ):=by positivity
   have z:=mul_nonneg (show 0≤(J.card:ℚ)-(2/5)*(Fintype.card V:ℚ) by linarith only[l])
          (show 0≤(J.card:ℚ)-(1/10)*(Fintype.card V:ℚ) by linarith only[l,n0])
   exact out T sz (by linarith only[hz,z,le])
  exact @robustSparseSeed

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cyclLoop :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀i:Fin 5,pentCycle i i=false :=by
  intro pentCycle
  have cyclLoop:∀i:Fin 5,pentCycle i i=false:=by decide +kernel
  exact @cyclLoop

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cyclSym :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀i j:Fin 5,pentCycle i j=pentCycle j i :=by
  intro pentCycle
  have cyclSym:∀i j:Fin 5,pentCycle i j=pentCycle j i:=by decide +kernel
  exact @cyclSym

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem commonCyclic :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀i j:Fin 5,(∑h:Fin 5,if pentCycle i h=true ∧ pentCycle j h=true then 1 else 0)=
   (if i=j then 2 else if pentCycle i j then 0 else 1) :=by
  intro pentCycle
  have commonCyclic:∀i j:Fin 5,(∑h:Fin 5,if pentCycle i h=true ∧ pentCycle j h=true then 1 else 0)=
   (if i=j then 2 else if pentCycle i j then 0 else 1):=by decide +kernel
  exact @commonCyclic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem defectSym :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), defect G C u v=defect G C v u :=by
  intro pentCycle defect
  have cyclSym : ∀i j:Fin 5,pentCycle i j=pentCycle j i := @HostKnownEdit29.cyclSym
  have defectSym {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):
   defect G C u v=defect G C v u:=by
   by_cases ed:G.Adj u v
   · simp[defect,ed,ed.symm,cyclSym (C u) (C v)]
   · have neg:¬G.Adj v u:=fun e=>ed e.symm
     simp[defect,ed,neg]
  exact @defectSym

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem witnessPoint :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v w:V):ℚ:=
   defect G C u v*(if pentCycle (C u) (C w)=true ∧ pentCycle (C v) (C w)=true then 1 else 0);
  ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (u v w:V), witness G C u v w≤
   defect G C u v*(missing G C u w+missing G C v w) :=by
  intro pentCycle defect missing witness
  have witnessPoint {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(u v w:V):witness G C u v w≤
   defect G C u v*(missing G C u w+missing G C v w):=by
   have nt:G.Adj u v → G.Adj u w → ¬G.Adj v w:=fun e f g=>tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e,f,g⟩)
   by_cases a:G.Adj u v <;>by_cases b:G.Adj u w <;>by_cases c:G.Adj v w <;>
    by_cases x:pentCycle (C u) (C w)=true <;>by_cases y:pentCycle (C v) (C w)=true <;>by_cases z:pentCycle (C u) (C v)=true <;>
    first | exact False.elim (nt a b c) | norm_num [witness,defect,missing,a,b,c,x,y,z]
  exact @witnessPoint

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem defectRow :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card:ℚ) :=by
  intro mark pentCycle defect
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @HostKnownEdit29.sum_mark
  have defectRow {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V):
   (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card:ℚ):=by
   classical
   let A:Finset V:=univ.filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false
   have eh (v:V):defect G C u v=mark A v:=by simp[defect,mark,A]
   simp_rw[eh];exact sum_mark A
  exact @defectRow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem classFub :
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i :=by
  intro wsum
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @HostKnownEdit29.sum_guard
  have classFub {V:Type}[Fintype V](C:V→ Fin 5)(f:Fin 5→ ℚ):
   (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i:=by
   classical
   have pickv (v:V):f (C v)=∑j:Fin 5,if C v=j then f j else 0:=by simp
   calc (∑v:V,f (C v))=∑v:V,∑j:Fin 5,if C v=j then f j else 0:=by apply sum_congr rfl;intro v _;exact pickv v
        _=∑j:Fin 5,∑v:V,if C v=j then f j else 0:=sum_comm
        _=∑i:Fin 5,wsum C i*f i:=by
          apply sum_congr rfl;intro j _
          let S:Finset V:=univ.filter fun v=>C v=j
          have mh (v:V):v∈S ↔ C v=j:=by simp[S]
          simp_rw[←mh];rw[sum_guard S (fun _=>f j)];simp only[sum_const,nsmul_eq_mul];rfl
  exact @classFub

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem totalWeights :
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  ∀ {V:Type} [Fintype V] (C:V→ Fin 5), ∑i:Fin 5,wsum C i=Fintype.card V :=by
  intro wsum
  have classFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i := @HostKnownEdit29.classFub
  have totalWeights {V:Type}[Fintype V](C:V→ Fin 5):∑i:Fin 5,wsum C i=Fintype.card V:=by
   simpa using (classFub C (fun _=>1)).symm
  exact @totalWeights

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem adaptMono :
  let ptr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick (t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw (t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  ∀ (t:Fin 5×Bool) (r s:ℚ) (_h:r≤ s) (j:Fin 5), aw t r j≤ aw t s j :=by
  intro ptr pick aw
  have adaptMono (t:Fin 5×Bool)(r s:ℚ)(h:r≤ s)(j:Fin 5):aw t r j≤ aw t s j:=by
   by_cases hj:j=ptr t <;>simp[aw,hj,h]
  exact @adaptMono

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem adaptNonneg :
  let ptr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick (t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw (t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j :=by
  intro ptr pick aw
  have adaptNonneg (t:Fin 5×Bool)(r:ℚ)(h:0≤ r)(j:Fin 5):0≤ aw t r j:=by
   by_cases hj:j=ptr t <;>by_cases hj':pick t j=true <;>simp[aw,hj,hj',h]
  exact @adaptNonneg

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem adaptCap :
  let ptr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick (t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw (t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  ∀ (t:Fin 5×Bool) (r:ℚ) (_h:r≤1) (j:Fin 5), aw t r j≤1 :=by
  intro ptr pick aw
  have adaptCap (t:Fin 5×Bool)(r:ℚ)(h:r≤1)(j:Fin 5):aw t r j≤1:=by
   by_cases hj:j=ptr t <;>by_cases hj':pick t j=true <;>simp[aw,hj,hj',h]
  exact @adaptCap

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pairGap :
  let pm (q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (j:Fin 5), (∑i:Fin 5,q i)-q j=pm q (j+1)+pm q (j+2) ∧
   (∑i:Fin 5,q i)+q j=pm q j+pm q (j+3)+pm q (j+4) :=by
  intro pm
  have pairGap (q:Fin 5→ℚ)(j:Fin 5):
   (∑i:Fin 5,q i)-q j=pm q (j+1)+pm q (j+2) ∧
   (∑i:Fin 5,q i)+q j=pm q j+pm q (j+3)+pm q (j+4):=by
   simp only[Fin.sum_univ_succ,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton]
   fin_cases j
   · change (q 0+(q 1+(q 2+(q 3+(q 4)))))-q 0=(q 1+q 3)+(q 2+q 4) ∧ (q 0+(q 1+(q 2+(q 3+(q 4)))))+q 0=(q 0+q 2)+(q 3+q 0)+(q 4+q 1)
     constructor <;>ring
   · change (q 0+(q 1+(q 2+(q 3+(q 4)))))-q 1=(q 2+q 4)+(q 3+q 0) ∧ (q 0+(q 1+(q 2+(q 3+(q 4)))))+q 1=(q 1+q 3)+(q 4+q 1)+(q 0+q 2)
     constructor <;>ring
   · change (q 0+(q 1+(q 2+(q 3+(q 4)))))-q 2=(q 3+q 0)+(q 4+q 1) ∧ (q 0+(q 1+(q 2+(q 3+(q 4)))))+q 2=(q 2+q 4)+(q 0+q 2)+(q 1+q 3)
     constructor <;>ring
   · change (q 0+(q 1+(q 2+(q 3+(q 4)))))-q 3=(q 4+q 1)+(q 0+q 2) ∧ (q 0+(q 1+(q 2+(q 3+(q 4)))))+q 3=(q 3+q 0)+(q 1+q 3)+(q 2+q 4)
     constructor <;>ring
   · change (q 0+(q 1+(q 2+(q 3+(q 4)))))-q 4=(q 0+q 2)+(q 1+q 3) ∧ (q 0+(q 1+(q 2+(q 3+(q 4)))))+q 4=(q 4+q 1)+(q 2+q 4)+(q 3+q 0)
     constructor <;>ring
  exact @pairGap

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem partGap :
  let ptr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pm (q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let opp (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+4 else t.1+1;
  ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool), pm q t.1+q (ptr t)+pm q (opp t)=∑j:Fin 5,q j :=by
  intro ptr pm opp
  have partGap (q:Fin 5→ℚ)(t:Fin 5×Bool):
   pm q t.1+q (ptr t)+pm q (opp t)=∑j:Fin 5,q j:=by
   simp only[Fin.sum_univ_succ,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton]
   obtain ⟨i,b⟩:=t;fin_cases i <;>cases b
   · change (q 0+q 2)+q 4+(q 1+q 3)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 0+q 2)+q 3+(q 4+q 1)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 1+q 3)+q 0+(q 2+q 4)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 1+q 3)+q 4+(q 0+q 2)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 2+q 4)+q 1+(q 3+q 0)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 2+q 4)+q 0+(q 1+q 3)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 3+q 0)+q 2+(q 4+q 1)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 3+q 0)+q 1+(q 2+q 4)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 4+q 1)+q 3+(q 0+q 2)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 4+q 1)+q 2+(q 3+q 0)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
  exact @partGap

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sumPair :
  let pm (q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ), (∑i:Fin 5,pm q i)=2*(∑i:Fin 5,q i) :=by
  intro pm
  have sumPair (q:Fin 5→ℚ):(∑i:Fin 5,pm q i)=2*(∑i:Fin 5,q i):=by
   simp only[Fin.sum_univ_succ,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton]
   change (q 0+q 2)+((q 1+q 3)+((q 2+q 4)+((q 3+q 0)+((q 4+q 1)))))=2*(q 0+(q 1+(q 2+(q 3+(q 4)))))
   ring
  exact @sumPair

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem adaptMass :
  let ptr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick (t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw (t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm (q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool) (r:ℚ), (∑i:Fin 5,q i*aw t r i)=pm q t.1+r*q (ptr t) :=by
  intro ptr pick aw pm
  have adaptMass (q:Fin 5→ℚ)(t:Fin 5×Bool)(r:ℚ):
   (∑i:Fin 5,q i*aw t r i)=pm q t.1+r*q (ptr t):=by
   simp only[Fin.sum_univ_succ,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton]
   obtain ⟨i,b⟩:=t;fin_cases i <;>cases b
   · change q 0*1+(q 1*0+(q 2*1+(q 3*0+(q 4*r))))=(q 0+q 2)+r*q 4
     ring
   · change q 0*1+(q 1*0+(q 2*1+(q 3*r+(q 4*0))))=(q 0+q 2)+r*q 3
     ring
   · change q 0*r+(q 1*1+(q 2*0+(q 3*1+(q 4*0))))=(q 1+q 3)+r*q 0
     ring
   · change q 0*0+(q 1*1+(q 2*0+(q 3*1+(q 4*r))))=(q 1+q 3)+r*q 4
     ring
   · change q 0*0+(q 1*r+(q 2*1+(q 3*0+(q 4*1))))=(q 2+q 4)+r*q 1
     ring
   · change q 0*r+(q 1*0+(q 2*1+(q 3*0+(q 4*1))))=(q 2+q 4)+r*q 0
     ring
   · change q 0*1+(q 1*0+(q 2*r+(q 3*1+(q 4*0))))=(q 3+q 0)+r*q 2
     ring
   · change q 0*1+(q 1*r+(q 2*0+(q 3*1+(q 4*0))))=(q 3+q 0)+r*q 1
     ring
   · change q 0*0+(q 1*1+(q 2*0+(q 3*r+(q 4*1))))=(q 4+q 1)+r*q 3
     ring
   · change q 0*0+(q 1*1+(q 2*r+(q 3*0+(q 4*1))))=(q 4+q 1)+r*q 2
     ring
  exact @adaptMass

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem adaptTemplate :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let nbr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+2 else t.1;
  let pick (t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw (t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool) (r:ℚ), (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t r i*aw t r j) else 0)=2*(r*q (ptr t))*q (nbr t) :=by
  intro pentCycle ptr nbr pick aw
  have adaptTemplate (q:Fin 5→ℚ)(t:Fin 5×Bool)(r:ℚ):
   (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t r i*aw t r j) else 0)=2*(r*q (ptr t))*q (nbr t):=by
   simp only[Fin.sum_univ_succ,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton]
   obtain ⟨i,b⟩:=t;fin_cases i <;>cases b
   · change (0+(q 0*q 1*(1*0)+(0+(0+(q 0*q 4*(1*r))))))+((q 1*q 0*(0*1)+(0+(q 1*q 2*(0*1)+(0+(0)))))+((0+(q 2*q 1*(1*0)+(0+(q 2*q 3*(1*0)+(0)))))+((0+(0+(q 3*q 2*(0*1)+(0+(q 3*q 4*(0*r))))))+((q 4*q 0*(r*1)+(0+(0+(q 4*q 3*(r*0)+(0)))))))))=2*(r*q 4)*q 0
     ring
   · change (0+(q 0*q 1*(1*0)+(0+(0+(q 0*q 4*(1*0))))))+((q 1*q 0*(0*1)+(0+(q 1*q 2*(0*1)+(0+(0)))))+((0+(q 2*q 1*(1*0)+(0+(q 2*q 3*(1*r)+(0)))))+((0+(0+(q 3*q 2*(r*1)+(0+(q 3*q 4*(r*0))))))+((q 4*q 0*(0*1)+(0+(0+(q 4*q 3*(0*r)+(0)))))))))=2*(r*q 3)*q 2
     ring
   · change (0+(q 0*q 1*(r*1)+(0+(0+(q 0*q 4*(r*0))))))+((q 1*q 0*(1*r)+(0+(q 1*q 2*(1*0)+(0+(0)))))+((0+(q 2*q 1*(0*1)+(0+(q 2*q 3*(0*1)+(0)))))+((0+(0+(q 3*q 2*(1*0)+(0+(q 3*q 4*(1*0))))))+((q 4*q 0*(0*r)+(0+(0+(q 4*q 3*(0*1)+(0)))))))))=2*(r*q 0)*q 1
     ring
   · change (0+(q 0*q 1*(0*1)+(0+(0+(q 0*q 4*(0*r))))))+((q 1*q 0*(1*0)+(0+(q 1*q 2*(1*0)+(0+(0)))))+((0+(q 2*q 1*(0*1)+(0+(q 2*q 3*(0*1)+(0)))))+((0+(0+(q 3*q 2*(1*0)+(0+(q 3*q 4*(1*r))))))+((q 4*q 0*(r*0)+(0+(0+(q 4*q 3*(r*1)+(0)))))))))=2*(r*q 4)*q 3
     ring
   · change (0+(q 0*q 1*(0*r)+(0+(0+(q 0*q 4*(0*1))))))+((q 1*q 0*(r*0)+(0+(q 1*q 2*(r*1)+(0+(0)))))+((0+(q 2*q 1*(1*r)+(0+(q 2*q 3*(1*0)+(0)))))+((0+(0+(q 3*q 2*(0*1)+(0+(q 3*q 4*(0*1))))))+((q 4*q 0*(1*0)+(0+(0+(q 4*q 3*(1*0)+(0)))))))))=2*(r*q 1)*q 2
     ring
   · change (0+(q 0*q 1*(r*0)+(0+(0+(q 0*q 4*(r*1))))))+((q 1*q 0*(0*r)+(0+(q 1*q 2*(0*1)+(0+(0)))))+((0+(q 2*q 1*(1*0)+(0+(q 2*q 3*(1*0)+(0)))))+((0+(0+(q 3*q 2*(0*1)+(0+(q 3*q 4*(0*1))))))+((q 4*q 0*(1*r)+(0+(0+(q 4*q 3*(1*0)+(0)))))))))=2*(r*q 0)*q 4
     ring
   · change (0+(q 0*q 1*(1*0)+(0+(0+(q 0*q 4*(1*0))))))+((q 1*q 0*(0*1)+(0+(q 1*q 2*(0*r)+(0+(0)))))+((0+(q 2*q 1*(r*0)+(0+(q 2*q 3*(r*1)+(0)))))+((0+(0+(q 3*q 2*(1*r)+(0+(q 3*q 4*(1*0))))))+((q 4*q 0*(0*1)+(0+(0+(q 4*q 3*(0*1)+(0)))))))))=2*(r*q 2)*q 3
     ring
   · change (0+(q 0*q 1*(1*r)+(0+(0+(q 0*q 4*(1*0))))))+((q 1*q 0*(r*1)+(0+(q 1*q 2*(r*0)+(0+(0)))))+((0+(q 2*q 1*(0*r)+(0+(q 2*q 3*(0*1)+(0)))))+((0+(0+(q 3*q 2*(1*0)+(0+(q 3*q 4*(1*0))))))+((q 4*q 0*(0*1)+(0+(0+(q 4*q 3*(0*1)+(0)))))))))=2*(r*q 1)*q 0
     ring
   · change (0+(q 0*q 1*(0*1)+(0+(0+(q 0*q 4*(0*1))))))+((q 1*q 0*(1*0)+(0+(q 1*q 2*(1*0)+(0+(0)))))+((0+(q 2*q 1*(0*1)+(0+(q 2*q 3*(0*r)+(0)))))+((0+(0+(q 3*q 2*(r*0)+(0+(q 3*q 4*(r*1))))))+((q 4*q 0*(1*0)+(0+(0+(q 4*q 3*(1*r)+(0)))))))))=2*(r*q 3)*q 4
     ring
   · change (0+(q 0*q 1*(0*1)+(0+(0+(q 0*q 4*(0*1))))))+((q 1*q 0*(1*0)+(0+(q 1*q 2*(1*r)+(0+(0)))))+((0+(q 2*q 1*(r*1)+(0+(q 2*q 3*(r*0)+(0)))))+((0+(0+(q 3*q 2*(0*r)+(0+(q 3*q 4*(0*1))))))+((q 4*q 0*(1*0)+(0+(0+(q 4*q 3*(1*0)+(0)))))))))=2*(r*q 2)*q 1
     ring
  exact @adaptTemplate

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem tenCost :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let nbr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+2 else t.1;
  let pick (t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw (t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm (q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (r:(Fin 5×Bool)→ℚ) (_reach:∀t,r t*q (ptr t)=n/2-pm q t.1), (∑t:Fin 5×Bool,∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t (r t) i*aw t (r t) j) else 0)
   ≤2*n^2/5 :=by
  intro pentCycle ptr nbr pick aw pm
  have sumPair : ∀ (q:Fin 5→ℚ), (∑i:Fin 5,pm q i)=2*(∑i:Fin 5,q i) := @HostKnownEdit29.sumPair
  have adaptTemplate : ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool) (r:ℚ), (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t r i*aw t r j) else 0)=2*(r*q (ptr t))*q (nbr t) := @HostKnownEdit29.adaptTemplate
  have tenCost (q:Fin 5→ℚ)(n:ℚ)(total:∑i:Fin 5,q i=n)(r:(Fin 5×Bool)→ℚ)
   (reach:∀t,r t*q (ptr t)=n/2-pm q t.1):
   (∑t:Fin 5×Bool,∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t (r t) i*aw t (r t) j) else 0)
   ≤2*n^2/5:=by
   simp_rw[adaptTemplate,reach];rw[Fintype.sum_prod_type]
   have sumB (i:Fin 5):(∑b:Bool,2*(n/2-pm q ((i,b):(Fin 5×Bool)).1)*q (nbr (i,b)))=
       -2*(pm q i-2*n/5)^2-(3*n/5)*pm q i+(8/25)*n^2:=by
     rw[Fintype.sum_bool];dsimp[nbr,pm];ring
   simp_rw[sumB];simp only[sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
   have h:=sumPair q;rw[total]at h;rw[h]
   have z:0≤∑i:Fin 5,(pm q i-2*n/5)^2:=sum_nonneg fun i _=>sq_nonneg _
   linarith only[z]
  exact @tenCost

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pairClassFub :
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ Fin 5→ ℚ), (∑u:V,∑v:V,f (C u) (C v))=∑i:Fin 5,∑j:Fin 5,wsum C i*wsum C j*f i j :=by
  intro wsum
  have classFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i := @HostKnownEdit29.classFub
  have pairClassFub {V:Type}[Fintype V](C:V→ Fin 5)(f:Fin 5→ Fin 5→ ℚ):
   (∑u:V,∑v:V,f (C u) (C v))=∑i:Fin 5,∑j:Fin 5,wsum C i*wsum C j*f i j:=by
   have a (u:V):(∑v:V,f (C u) (C v))=∑j:Fin 5,wsum C j*f (C u) j:=classFub C (f (C u))
   simp_rw[a]
   rw[classFub C (fun i=>∑j:Fin 5,wsum C j*f i j)]
   apply sum_congr rfl;intro i _;rw[mul_sum]
   apply sum_congr rfl;intro j _;ring
  exact @pairClassFub

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem tripleSwap {T V:Type}[Fintype T][Fintype V](f:T→ V→ V→ ℚ):
 (∑t:T,∑u:V,∑v:V,f t u v)=∑u:V,∑v:V,∑t:T,f t u v:=by
 calc (∑t:T,∑u:V,∑v:V,f t u v)=∑u:V,∑t:T,∑v:V,f t u v:=sum_comm
      _=∑u:V,∑v:V,∑t:T,f t u v:=sum_congr rfl (fun u _=>sum_comm)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem witnessLower :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v w:V):ℚ:=
   defect G C u v*(if pentCycle (C u) (C w)=true ∧ pentCycle (C v) (C w)=true then 1 else 0);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (b:ℚ) (_nn:0≤ b) (_each:∀j,b≤ wsum C j) (u v:V), b*(defect G C u v+diagonalDefect G C u v)≤∑w:V,witness G C u v w :=by
  intro pentCycle defect diagonalDefect witness wsum
  have cyclLoop : ∀i:Fin 5,pentCycle i i=false := @HostKnownEdit29.cyclLoop
  have commonCyclic : ∀i j:Fin 5,(∑h:Fin 5,if pentCycle i h=true ∧ pentCycle j h=true then 1 else 0)=
     (if i=j then 2 else if pentCycle i j then 0 else 1) := @HostKnownEdit29.commonCyclic
  have classFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i := @HostKnownEdit29.classFub
  have witnessLower {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(b:ℚ)(nn:0≤ b)(each:∀j,b≤ wsum C j)(u v:V):
   b*(defect G C u v+diagonalDefect G C u v)≤∑w:V,witness G C u v w:=by
   unfold witness;rw[←mul_sum]
   have h:=classFub C (fun j=>if pentCycle (C u) j=true ∧ pentCycle (C v) j=true then (1:ℚ) else 0)
   rw[h]
   let both (j:Fin 5):ℚ:=if pentCycle (C u) j=true ∧ pentCycle (C v) j=true then 1 else 0
   have ct: (∑j:Fin 5,both j)=(if C u=C v then (2:ℚ) else if pentCycle (C u) (C v) then 0 else 1):=by
     dsimp only[both];exact_mod_cast commonCyclic (C u) (C v)
   have localB:b*(∑j:Fin 5,both j)≤∑j:Fin 5,wsum C j*both j:=by
     rw[mul_sum];apply sum_le_sum;intro j _
     exact mul_le_mul_of_nonneg_right (each j) (by dsimp[both];split <;>norm_num)
   rw[ct]at localB
   change _≤ defect G C u v*(∑j:Fin 5,wsum C j*both j)
   by_cases ed:G.Adj u v
   · by_cases sm:C u=C v
     · have cc:pentCycle (C u) (C v)=false:=by rw[sm,cyclLoop]
       rw[if_pos sm]at localB
       have de:defect G C u v=1:=if_pos ⟨ed,cc⟩
       have di:diagonalDefect G C u v=1:=if_pos ⟨ed,sm⟩
       rw[de,di];linarith only[localB]
     · by_cases ca:pentCycle (C u) (C v)=true
       · simp[defect,diagonalDefect,ed,sm,ca]
       · have cc:pentCycle (C u) (C v)=false:=by simpa using ca
         simpa[defect,diagonalDefect,ed,sm,cc] using localB
   · simp[defect,diagonalDefect,ed]
  exact @witnessLower

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pairSitesMass :
  let pm (q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let pairSites {V:Type}[Fintype V](C:V→ Fin 5)(i:Fin 5):Finset V:=
   (univ.filter fun v=>C v=i)∪(univ.filter fun v=>C v=i+2);
  ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (i:Fin 5), ((pairSites C i).card:ℚ)=pm (wsum C) i :=by
  intro pm wsum pairSites
  have pairSitesMass {V:Type}[Fintype V](C:V→ Fin 5)(i:Fin 5):
   ((pairSites C i).card:ℚ)=pm (wsum C) i:=by
   have ne:∀i:Fin 5,i≠i+2:=by decide +kernel
   have dj:Disjoint (univ.filter fun v=>C v=i) (univ.filter fun v=>C v=i+2):=by
     rw[Finset.disjoint_left];intro v hv hw;exact ne i (((mem_filter.mp hv).2).symm.trans (mem_filter.mp hw).2)
   dsimp only[pairSites,pm,wsum];rw[card_union_of_disjoint dj];push_cast;rfl
  exact @pairSitesMass

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pairDead :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀i j k:Fin 5,(j=i ∨ j=i+2) → (k=i ∨ k=i+2) → pentCycle j k=false :=by
  intro pentCycle
  have pairDead:∀i j k:Fin 5,(j=i ∨ j=i+2) → (k=i ∨ k=i+2) → pentCycle j k=false:=by decide +kernel
  exact @pairDead

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem missingSym :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), missing G C u v=missing G C v u :=by
  intro pentCycle missing
  have cyclSym : ∀i j:Fin 5,pentCycle i j=pentCycle j i := @HostKnownEdit29.cyclSym
  have missingSym {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):
   missing G C u v=missing G C v u:=by
   by_cases ed:G.Adj u v
   · simp[missing,ed,ed.symm]
   · have ne:¬G.Adj v u:=fun e=>ed e.symm
     simp[missing,ed,ne,cyclSym (C u) (C v)]
  exact @missingSym

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem gramHigh48 :
  let ptr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick (t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw (t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  ∀i j:Fin 5,(∑t:Fin 5×Bool,aw t (23/31) i*aw t (23/31) j)≤
        (if i=j then (216:ℚ)/31 else (108:ℚ)/31) :=by
  intro ptr pick aw
  have gramHigh48:∀i j:Fin 5,(∑t:Fin 5×Bool,aw t (23/31) i*aw t (23/31) j)≤
        (if i=j then (216:ℚ)/31 else (108:ℚ)/31):=by decide +kernel
  exact @gramHigh48

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem orderedTrials :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let nbr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+2 else t.1;
  ∀i j:Fin 5,pentCycle i j=true → ∃ t u:Fin 5×Bool, t≠u ∧ ptr t=i ∧ nbr t=j ∧ ptr u=j ∧ nbr u=i :=by
  intro pentCycle ptr nbr
  have orderedTrials :∀i j:Fin 5,pentCycle i j=true → ∃ t u:Fin 5×Bool, t≠u ∧ ptr t=i ∧ nbr t=j ∧ ptr u=j ∧ nbr u=i:=by decide +kernel
  exact @orderedTrials

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem partFriend :
  let ptr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let nbr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+2 else t.1;
  let pick (t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  ∀t:Fin 5×Bool,ptr t≠nbr t ∧ pick t (nbr t)=true :=by
  intro ptr nbr pick
  have partFriend :∀t:Fin 5×Bool,ptr t≠nbr t ∧ pick t (nbr t)=true:=by decide +kernel
  exact @partFriend

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem gram48 :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let nbr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+2 else t.1;
  let pick (t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw (t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0<q j) (_lo:∀t,0≤ r t) (_hi:∀t,r t≤(23:ℚ)/31) (_fill:∀t,4*n/55≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (4*n/55)*(1/q i+1/q j)≤(∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)) ∧
   (∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)≤(if i=j then (216:ℚ)/31 else (108:ℚ)/31) :=by
  intro pentCycle ptr nbr pick aw
  have adaptMono : ∀ (t:Fin 5×Bool) (r s:ℚ) (_h:r≤ s) (j:Fin 5), aw t r j≤ aw t s j := @HostKnownEdit29.adaptMono
  have adaptNonneg : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j := @HostKnownEdit29.adaptNonneg
  have gramHigh48 : ∀i j:Fin 5,(∑t:Fin 5×Bool,aw t (23/31) i*aw t (23/31) j)≤
          (if i=j then (216:ℚ)/31 else (108:ℚ)/31) := @HostKnownEdit29.gramHigh48
  have orderedTrials : ∀i j:Fin 5,pentCycle i j=true → ∃ t u:Fin 5×Bool, t≠u ∧ ptr t=i ∧ nbr t=j ∧ ptr u=j ∧ nbr u=i := @HostKnownEdit29.orderedTrials
  have partFriend : ∀t:Fin 5×Bool,ptr t≠nbr t ∧ pick t (nbr t)=true := @HostKnownEdit29.partFriend
  have gram48 (q:Fin 5→ℚ)(n:ℚ)(r:(Fin 5×Bool)→ℚ)(pos:∀j,0<q j)
   (lo:∀t,0≤ r t)(hi:∀t,r t≤(23:ℚ)/31)(fill:∀t,4*n/55≤ r t*q (ptr t))(i j:Fin 5):
   (pentCycle i j=true → (4*n/55)*(1/q i+1/q j)≤(∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)) ∧
   (∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)≤(if i=j then (216:ℚ)/31 else (108:ℚ)/31):=by
   constructor
   · intro e;obtain ⟨t,u,ne,ti,tj,uj,ui⟩:=orderedTrials i j e
     have p (v:Fin 5×Bool):aw v (r v) (ptr v)=r v:=by simp[aw]
     have b (v:Fin 5×Bool):aw v (r v) (nbr v)=1:=by simp[aw,(partFriend v).1.symm,(partFriend v).2]
     have h₁:aw t (r t) i*aw t (r t) j=r t:=by rw[←ti,←tj,p,b,mul_one]
     have h₂:aw u (r u) i*aw u (r u) j=r u:=by rw[←ui,←uj,b,p,one_mul]
     have lowT:(4*n/55)/q i≤ r t:=by apply (div_le_iff₀ (pos i)).mpr;rw[←ti];exact fill t
     have lowU:(4*n/55)/q j≤ r u:=by apply (div_le_iff₀ (pos j)).mpr;rw[←uj];exact fill u
     have sub:({t,u}:Finset (Fin 5×Bool))⊆univ:=subset_univ _
     have top:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun v:Fin 5×Bool=>aw v (r v) i*aw v (r v) j) sub
          (fun v _ _=>mul_nonneg (adaptNonneg v _ (lo v) i) (adaptNonneg v _ (lo v) j))
     simp only[Finset.sum_pair ne,h₁,h₂]at top
     calc (4*n/55)*(1/q i+1/q j)=(4*n/55)/q i+(4*n/55)/q j:=by ring
          _≤ r t+r u:=add_le_add lowT lowU
          _≤ _:=top
   · apply le_trans _ (gramHigh48 i j);apply sum_le_sum;intro t _
     exact mul_le_mul (adaptMono t _ _ (hi t) i) (adaptMono t _ _ (hi t) j)
        (adaptNonneg t _ (lo t) j) (adaptNonneg t _ (by norm_num) i)
  exact @gram48

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem removeLabelRow :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), optDef G C=(∑v∈univ.erase u,∑w∈univ.erase u,defect G C v w)+2*(∑w:V,defect G C u w) :=by
  intro pentCycle defect optDef
  have defectSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), defect G C u v=defect G C v u := @HostKnownEdit29.defectSym
  have removeLabelRow {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(u:V):optDef G C=(∑v∈univ.erase u,∑w∈univ.erase u,defect G C v w)+2*(∑w:V,defect G C u w):=by
   have de (v:V):(∑w:V,defect G C v w)=(∑w∈univ.erase u,defect G C v w)+defect G C v u:=
      (Finset.sum_erase_add _ _ (mem_univ u)).symm
   have di:defect G C u u=0:=by simp[defect]
   have sy:(∑v∈univ.erase u,defect G C v u)=∑w:V,defect G C u w:=by
     rw[de u,di,add_zero];apply sum_congr rfl;intro w _;exact defectSym G C w u
   dsimp only[optDef]
   rw[←Finset.sum_erase_add _ _ (mem_univ u)]
   have core: (∑v∈univ.erase u,∑w:V,defect G C v w)=
      (∑v∈univ.erase u,∑w∈univ.erase u,defect G C v w)+(∑v∈univ.erase u,defect G C v u):=by
     rw[←sum_add_distrib];apply sum_congr rfl;intro v _;exact de v
   rw[core,sy];ring
  exact @removeLabelRow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem betterRow :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (_optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C') (u:V) (j:Fin 5), (∑w:V,defect G C u w)≤∑w:V,if G.Adj u w ∧ pentCycle j (C w)=false then (1:ℚ) else 0 :=by
  intro pentCycle defect optDef
  have removeLabelRow : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), optDef G C=(∑v∈univ.erase u,∑w∈univ.erase u,defect G C v w)+2*(∑w:V,defect G C u w) := @HostKnownEdit29.removeLabelRow
  have betterRow {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C')(u:V)(j:Fin 5):
   (∑w:V,defect G C u w)≤∑w:V,if G.Adj u w ∧ pentCycle j (C w)=false then (1:ℚ) else 0:=by
   let C':V→ Fin 5:=Function.update C u j
   have best:=optimal C';rw[removeLabelRow G C u,removeLabelRow G C' u]at best
   have old (v:V)(ne:v≠u):C' v=C v:=by simp[C',ne]
   have atU:C' u=j:=by simp[C']
   have same:(∑v∈univ.erase u,∑w∈univ.erase u,defect G C' v w)=(∑v∈univ.erase u,∑w∈univ.erase u,defect G C v w):=by
     apply sum_congr rfl;intro v hv;apply sum_congr rfl;intro w hw
     simp only[defect,old v (mem_erase.mp hv).1,old w (mem_erase.mp hw).1]
   have row:(∑w:V,defect G C' u w)=∑w:V,if G.Adj u w ∧ pentCycle j (C w)=false then (1:ℚ) else 0:=by
     apply sum_congr rfl;intro w _;by_cases eq:w=u
     · subst w;simp[defect]
     · simp only[defect,atU,old w eq]
   rw[same,row]at best;linarith only[best]
  exact @betterRow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pickLabel :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5), ∃C':V→ Fin 5,optDef G C'≤ optDef G C ∧ ∀K:V→ Fin 5,optDef G C'≤ optDef G K :=by
  intro pentCycle defect optDef
  have pickLabel {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):
   ∃C':V→ Fin 5,optDef G C'≤ optDef G C ∧ ∀K:V→ Fin 5,optDef G C'≤ optDef G K:=by
   obtain ⟨K,_,least⟩:=Finset.exists_min_image (univ:Finset (V→ Fin 5)) (optDef G) univ_nonempty
   exact ⟨K,least C (mem_univ _),fun f=>least f (mem_univ _)⟩
  exact @pickLabel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cyclicRowCost :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pm (q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (i:Fin 5), (∑j:Fin 5,q j*(if pentCycle (i+1) j=false then 1 else 0))=(∑j:Fin 5,q j)-pm q i :=by
  intro pentCycle pm
  have cyclicRowCost (q:Fin 5→ℚ)(i:Fin 5):
   (∑j:Fin 5,q j*(if pentCycle (i+1) j=false then 1 else 0))=(∑j:Fin 5,q j)-pm q i:=by
   simp only[Fin.sum_univ_succ,univ_unique,Fin.default_eq_zero,sum_singleton]
   fin_cases i
   · change (q 0*0+(q 1*1+(q 2*0+(q 3*1+(q 4*1)))))=(q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 0+q 2)
     ring
   · change (q 0*1+(q 1*0+(q 2*1+(q 3*0+(q 4*1)))))=(q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 1+q 3)
     ring
   · change (q 0*1+(q 1*1+(q 2*0+(q 3*1+(q 4*0)))))=(q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 2+q 4)
     ring
   · change (q 0*0+(q 1*1+(q 2*1+(q 3*0+(q 4*1)))))=(q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 3+q 0)
     ring
   · change (q 0*1+(q 1*0+(q 2*1+(q 3*1+(q 4*0)))))=(q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 4+q 1)
     ring
  exact @cyclicRowCost

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem nFub :
  let nMass {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V)(j:Fin 5):ℚ:=
   ((univ:Finset V).filter fun w=>G.Adj u w ∧ C w=j).card;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V) (f:Fin 5→ℚ), (∑w:V,if G.Adj u w then f (C w) else 0)=∑j:Fin 5,nMass G C u j*f j :=by
  intro nMass
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @HostKnownEdit29.sum_guard
  have nFub {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V)(f:Fin 5→ℚ):
   (∑w:V,if G.Adj u w then f (C w) else 0)=∑j:Fin 5,nMass G C u j*f j:=by
   classical
   have pickv (w:V):(if G.Adj u w then f (C w) else 0)=∑j:Fin 5,if G.Adj u w ∧ C w=j then f j else 0:=by
     by_cases e:G.Adj u w <;>simp[e]
   simp_rw[pickv];rw[sum_comm];apply sum_congr rfl;intro j _
   let S:Finset V:=univ.filter fun w=>G.Adj u w ∧ C w=j
   have mh (w:V):w∈S ↔ G.Adj u w ∧ C w=j:=by simp[S]
   simp_rw[←mh];rw[sum_guard S (fun _=>f j)];simp only[sum_const,nsmul_eq_mul];rfl
  exact @nFub

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem nPair :
  let nMass {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V)(j:Fin 5):ℚ:=
   ((univ:Finset V).filter fun w=>G.Adj u w ∧ C w=j).card;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V) (f:Fin 5→ Fin 5→ℚ), (∑v:V,if G.Adj u v then (∑w:V,if G.Adj u w then f (C v) (C w) else 0) else 0)=
   ∑i:Fin 5,∑j:Fin 5,nMass G C u i*nMass G C u j*f i j :=by
  intro nMass
  have nFub : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V) (f:Fin 5→ℚ), (∑w:V,if G.Adj u w then f (C w) else 0)=∑j:Fin 5,nMass G C u j*f j := @HostKnownEdit29.nFub
  have nPair {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V)(f:Fin 5→ Fin 5→ℚ):
   (∑v:V,if G.Adj u v then (∑w:V,if G.Adj u w then f (C v) (C w) else 0) else 0)=
   ∑i:Fin 5,∑j:Fin 5,nMass G C u i*nMass G C u j*f i j:=by
   have inn (v:V):(∑w:V,if G.Adj u w then f (C v) (C w) else 0)=∑j:Fin 5,nMass G C u j*f (C v) j:=nFub G C u _
   simp_rw[inn];rw[nFub G C u (fun i=>∑j:Fin 5,nMass G C u j*f i j)]
   apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
  exact @nPair

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem nCost :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let nMass {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V)(j:Fin 5):ℚ:=
   ((univ:Finset V).filter fun w=>G.Adj u w ∧ C w=j).card;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (u:V), (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then nMass G C u i*nMass G C u j else 0)≤∑v:V,∑w:V,missing G C v w :=by
  intro pentCycle missing nMass
  have nPair : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V) (f:Fin 5→ Fin 5→ℚ), (∑v:V,if G.Adj u v then (∑w:V,if G.Adj u w then f (C v) (C w) else 0) else 0)=
     ∑i:Fin 5,∑j:Fin 5,nMass G C u i*nMass G C u j*f i j := @HostKnownEdit29.nPair
  have nCost {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(u:V):
   (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then nMass G C u i*nMass G C u j else 0)≤∑v:V,∑w:V,missing G C v w:=by
   let W (i j:Fin 5):ℚ:=if pentCycle i j then 1 else 0
   have sw (i j:Fin 5):(if pentCycle i j then nMass G C u i*nMass G C u j else 0)=nMass G C u i*nMass G C u j*W i j:=by
     cases e:pentCycle i j <;>simp[W,e]
   simp_rw[sw];rw[←nPair G C u W];apply sum_le_sum;intro v _
   have n0 (w:V):0≤ missing G C v w:=by dsimp[missing];split <;>norm_num
   by_cases e:G.Adj u v
   · rw[if_pos e];apply sum_le_sum;intro w _
     by_cases f:G.Adj u w
     · have no:¬G.Adj v w:=fun g=>tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e,f,g⟩)
       rw[if_pos f];by_cases cy:pentCycle (C v) (C w)=true <;>simp[W,missing,no,cy]
     · rw[if_neg f];exact n0 w
   · rw[if_neg e];exact sum_nonneg fun w _=>n0 w
  exact @nCost

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pairOptEdges :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let pairSites {V:Type}[Fintype V](C:V→ Fin 5)(i:Fin 5):Finset V:=
   (univ.filter fun v=>C v=i)∪(univ.filter fun v=>C v=i+2);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (i:Fin 5) (S:Finset V) (_sub:S⊆pairSites C i), 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ optDef G C :=by
  intro pentCycle defect pairSites optDef
  have defectRow : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card:ℚ) := @HostKnownEdit29.defectRow
  have pairDead : ∀i j k:Fin 5,(j=i ∨ j=i+2) → (k=i ∨ k=i+2) → pentCycle j k=false := @HostKnownEdit29.pairDead
  have pairOptEdges {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(i:Fin 5)(S:Finset V)(sub:S⊆pairSites C i):
   2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ optDef G C:=by
   have nom (v:V)(hv:v∈S):C v=i ∨ C v=i+2:=by simpa[pairSites] using sub hv
   have row (u:V)(hu:u∈S):((S.filter (G.Adj u)).card:ℚ)≤∑v:V,defect G C u v:=by
     rw[defectRow];apply Nat.cast_le.mpr;apply card_le_card;intro v hv
     exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2,pairDead i _ _ (nom u hu) (nom v (mem_filter.mp hv).1)⟩
   have num:2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)=∑u∈S,((S.filter (G.Adj u)).card:ℚ):=by
     exact_mod_cast two_mul_induce G S
   rw[num];apply le_trans (sum_le_sum row)
   apply Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
   intro u _ _;exact sum_nonneg fun v _=>by dsimp[defect];split <;>norm_num
  exact @pairOptEdges

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem legalCycleLabel :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀i j:Fin 5,i+1=j ∨ j+1=i → pentCycle i j=true :=by
  intro pentCycle
  have legalCycleLabel :∀i j:Fin 5,i+1=j ∨ j+1=i → pentCycle i j=true:=by decide +kernel
  exact @legalCycleLabel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem countGlobalEdits :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (F:Finset (Sym2 V)) (_cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u), (∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card)≤2*F.card :=by
  intro pentCycle
  have cyclSym : ∀i j:Fin 5,pentCycle i j=pentCycle j i := @HostKnownEdit29.cyclSym
  have legalCycleLabel : ∀i j:Fin 5,i+1=j ∨ j+1=i → pentCycle i j=true := @HostKnownEdit29.legalCycleLabel
  have countGlobalEdits {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(F:Finset (Sym2 V))
   (cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u):
   (∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card)≤2*F.card:=by
   classical
   let B:SimpleGraph V:=
     { Adj:=fun u v=>G.Adj u v ∧ pentCycle (C u) (C v)=false
       symm:=⟨fun u v h=>⟨h.1.symm,(cyclSym (C v) (C u)).trans h.2⟩⟩
       loopless:=⟨fun u h=>G.loopless.irrefl u h.1⟩ }
   have eq (u:V):((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card=B.degree u:=by
     rw[←SimpleGraph.card_neighborFinset_eq_degree,B.neighborFinset_eq_filter]
   have sub:B.edgeFinset⊆F:=by
     intro e
     induction e using Sym2.inductionOn with
     | hf u v =>
       intro hv
       have edge:B.Adj u v:=(B.mem_edgeSet).mp ((B.mem_edgeFinset).mp hv)
       change G.Adj u v ∧ pentCycle (C u) (C v)=false at edge
       rcases cover u v edge.1 with h|law
       · exact h
       · have no:=legalCycleLabel _ _ law
         rw[edge.2]at no;contradiction
   simp_rw[eq];rw[B.sum_degrees_eq_twice_card_edges];exact Nat.mul_le_mul_left 2 (card_le_card sub)
  exact @countGlobalEdits

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sortedCoverNumbers(r s t:ℚ)(nn:0≤ t)(a:t≤ r)(b:t≤ s):
 5*(r+s+t)^2≤9*(r^2+s^2+r*s+t*(r+s)):=by
 nlinarith only[sq_nonneg (r-t),sq_nonneg (s-t),sq_nonneg (r-s),
      mul_nonneg nn (sub_nonneg.mpr a),mul_nonneg nn (sub_nonneg.mpr b)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sharpCoverNumbers(A B x y z:ℚ)(px:0≤ x)(py:0≤ y)(pz:0≤ z)
 (a:z≤ A)(b:y≤ B)(c:x+y≤ A+B)(d:x+z≤ A+B):
 5*(x+y+z)^2≤9*(x*(A+B)+y*B+y*z+z*A):=by
 by_cases xy:x≤ y
 · by_cases xz:x≤ z
   · have h:=sortedCoverNumbers y z x px xy xz
     nlinarith only[h,mul_nonneg px (sub_nonneg.mpr a),mul_nonneg px (sub_nonneg.mpr b),
       mul_nonneg py (sub_nonneg.mpr b),mul_nonneg pz (sub_nonneg.mpr a)]
   · have zx:=le_of_lt (lt_of_not_ge xz);have zy:=zx.trans xy
     have h:=sortedCoverNumbers x y z pz zx zy
     nlinarith only[h,mul_nonneg px (sub_nonneg.mpr c),mul_nonneg pz (sub_nonneg.mpr c),
       mul_nonneg (sub_nonneg.mpr zy) (sub_nonneg.mpr b)]
 · have yx:=le_of_lt (lt_of_not_ge xy)
   by_cases yz:y≤ z
   · have h:=sortedCoverNumbers x z y py yx yz
     nlinarith only[h,mul_nonneg px (sub_nonneg.mpr d),mul_nonneg py (sub_nonneg.mpr d),
        mul_nonneg (sub_nonneg.mpr yz) (sub_nonneg.mpr a)]
   · have zy:=le_of_lt (lt_of_not_ge yz);have zx:=zy.trans yx
     have h:=sortedCoverNumbers x y z pz zx zy
     nlinarith only[h,mul_nonneg px (sub_nonneg.mpr c),mul_nonneg pz (sub_nonneg.mpr c),
       mul_nonneg (sub_nonneg.mpr zy) (sub_nonneg.mpr b)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sharpFiveCover :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pm (q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (_pos:∀j,0≤ q j) (i:Fin 5) (_maxi:∀j,pm q j≤ pm q i), 10*((∑j:Fin 5,q j)-pm q i)^2≤9*(∑j:Fin 5,∑k:Fin 5,if pentCycle j k then q j*q k else 0) :=by
  intro pentCycle pm
  have sharpCoverNumbers : ∀ (A B x y z:ℚ) (_px:0≤ x) (_py:0≤ y) (_pz:0≤ z) (_a:z≤ A) (_b:y≤ B) (_c:x+y≤ A+B) (_d:x+z≤ A+B), 5*(x+y+z)^2≤9*(x*(A+B)+y*B+y*z+z*A) := @HostKnownEdit29.sharpCoverNumbers
  have sharpFiveCover (q:Fin 5→ℚ)(pos:∀j,0≤ q j)(i:Fin 5)(maxi:∀j,pm q j≤ pm q i):
   10*((∑j:Fin 5,q j)-pm q i)^2≤9*(∑j:Fin 5,∑k:Fin 5,if pentCycle j k then q j*q k else 0):=by
   simp only[Fin.sum_univ_succ,univ_unique,Fin.default_eq_zero,sum_singleton]
   fin_cases i
   · have h₁:=maxi 2;have h₂:=maxi 3;have h₃:=maxi 1;have h₄:=maxi 4
     change q 2+q 4≤(q 0+q 2) at h₁
     change q 3+q 0≤(q 0+q 2) at h₂
     change q 1+q 3≤(q 0+q 2) at h₃
     change q 4+q 1≤(q 0+q 2) at h₄
     have h:=sharpCoverNumbers (q 0) (q 2) (q 1) (q 3) (q 4) (pos 1) (pos 3) (pos 4) (by linarith only[h₁]) (by linarith only[h₂]) (by linarith only[h₃]) (by linarith only[h₄])
     change 10*((q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 0+q 2))^2≤9*((0+(q 0*q 1+(0+(0+(q 0*q 4)))))+((q 1*q 0+(0+(q 1*q 2+(0+(0)))))+((0+(q 2*q 1+(0+(q 2*q 3+(0)))))+((0+(0+(q 3*q 2+(0+(q 3*q 4)))))+((q 4*q 0+(0+(0+(q 4*q 3+(0))))))))))
     nlinarith only[h]
   · have h₁:=maxi 3;have h₂:=maxi 4;have h₃:=maxi 2;have h₄:=maxi 0
     change q 3+q 0≤(q 1+q 3) at h₁
     change q 4+q 1≤(q 1+q 3) at h₂
     change q 2+q 4≤(q 1+q 3) at h₃
     change q 0+q 2≤(q 1+q 3) at h₄
     have h:=sharpCoverNumbers (q 1) (q 3) (q 2) (q 4) (q 0) (pos 2) (pos 4) (pos 0) (by linarith only[h₁]) (by linarith only[h₂]) (by linarith only[h₃]) (by linarith only[h₄])
     change 10*((q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 1+q 3))^2≤9*((0+(q 0*q 1+(0+(0+(q 0*q 4)))))+((q 1*q 0+(0+(q 1*q 2+(0+(0)))))+((0+(q 2*q 1+(0+(q 2*q 3+(0)))))+((0+(0+(q 3*q 2+(0+(q 3*q 4)))))+((q 4*q 0+(0+(0+(q 4*q 3+(0))))))))))
     nlinarith only[h]
   · have h₁:=maxi 4;have h₂:=maxi 0;have h₃:=maxi 3;have h₄:=maxi 1
     change q 4+q 1≤(q 2+q 4) at h₁
     change q 0+q 2≤(q 2+q 4) at h₂
     change q 3+q 0≤(q 2+q 4) at h₃
     change q 1+q 3≤(q 2+q 4) at h₄
     have h:=sharpCoverNumbers (q 2) (q 4) (q 3) (q 0) (q 1) (pos 3) (pos 0) (pos 1) (by linarith only[h₁]) (by linarith only[h₂]) (by linarith only[h₃]) (by linarith only[h₄])
     change 10*((q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 2+q 4))^2≤9*((0+(q 0*q 1+(0+(0+(q 0*q 4)))))+((q 1*q 0+(0+(q 1*q 2+(0+(0)))))+((0+(q 2*q 1+(0+(q 2*q 3+(0)))))+((0+(0+(q 3*q 2+(0+(q 3*q 4)))))+((q 4*q 0+(0+(0+(q 4*q 3+(0))))))))))
     nlinarith only[h]
   · have h₁:=maxi 0;have h₂:=maxi 1;have h₃:=maxi 4;have h₄:=maxi 2
     change q 0+q 2≤(q 3+q 0) at h₁
     change q 1+q 3≤(q 3+q 0) at h₂
     change q 4+q 1≤(q 3+q 0) at h₃
     change q 2+q 4≤(q 3+q 0) at h₄
     have h:=sharpCoverNumbers (q 3) (q 0) (q 4) (q 1) (q 2) (pos 4) (pos 1) (pos 2) (by linarith only[h₁]) (by linarith only[h₂]) (by linarith only[h₃]) (by linarith only[h₄])
     change 10*((q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 3+q 0))^2≤9*((0+(q 0*q 1+(0+(0+(q 0*q 4)))))+((q 1*q 0+(0+(q 1*q 2+(0+(0)))))+((0+(q 2*q 1+(0+(q 2*q 3+(0)))))+((0+(0+(q 3*q 2+(0+(q 3*q 4)))))+((q 4*q 0+(0+(0+(q 4*q 3+(0))))))))))
     nlinarith only[h]
   · have h₁:=maxi 1;have h₂:=maxi 2;have h₃:=maxi 0;have h₄:=maxi 3
     change q 1+q 3≤(q 4+q 1) at h₁
     change q 2+q 4≤(q 4+q 1) at h₂
     change q 0+q 2≤(q 4+q 1) at h₃
     change q 3+q 0≤(q 4+q 1) at h₄
     have h:=sharpCoverNumbers (q 4) (q 1) (q 0) (q 2) (q 3) (pos 0) (pos 2) (pos 3) (by linarith only[h₁]) (by linarith only[h₂]) (by linarith only[h₃]) (by linarith only[h₄])
     change 10*((q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 4+q 1))^2≤9*((0+(q 0*q 1+(0+(0+(q 0*q 4)))))+((q 1*q 0+(0+(q 1*q 2+(0+(0)))))+((0+(q 2*q 1+(0+(q 2*q 3+(0)))))+((0+(0+(q 3*q 2+(0+(q 3*q 4)))))+((q 4*q 0+(0+(0+(q 4*q 3+(0))))))))))
     nlinarith only[h]
  exact @sharpFiveCover

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem nearRowSharp :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let pm (q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  let nMass {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V)(j:Fin 5):ℚ:=
   ((univ:Finset V).filter fun w=>G.Adj u w ∧ C w=j).card;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C') (u:V), 10*(∑v:V,defect G C u v)^2≤9*(∑v:V,∑w:V,missing G C v w) :=by
  intro pentCycle defect missing pm optDef nMass
  have betterRow : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (_optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C') (u:V) (j:Fin 5), (∑w:V,defect G C u w)≤∑w:V,if G.Adj u w ∧ pentCycle j (C w)=false then (1:ℚ) else 0 := @HostKnownEdit29.betterRow
  have cyclicRowCost : ∀ (q:Fin 5→ℚ) (i:Fin 5), (∑j:Fin 5,q j*(if pentCycle (i+1) j=false then 1 else 0))=(∑j:Fin 5,q j)-pm q i := @HostKnownEdit29.cyclicRowCost
  have nFub : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V) (f:Fin 5→ℚ), (∑w:V,if G.Adj u w then f (C w) else 0)=∑j:Fin 5,nMass G C u j*f j := @HostKnownEdit29.nFub
  have nCost : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (u:V), (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then nMass G C u i*nMass G C u j else 0)≤∑v:V,∑w:V,missing G C v w := @HostKnownEdit29.nCost
  have sharpFiveCover : ∀ (q:Fin 5→ℚ) (_pos:∀j,0≤ q j) (i:Fin 5) (_maxi:∀j,pm q j≤ pm q i), 10*((∑j:Fin 5,q j)-pm q i)^2≤9*(∑j:Fin 5,∑k:Fin 5,if pentCycle j k then q j*q k else 0) := @HostKnownEdit29.sharpFiveCover
  have nearRowSharp {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C')(u:V):
   10*(∑v:V,defect G C u v)^2≤9*(∑v:V,∑w:V,missing G C v w):=by
   let q:Fin 5→ℚ:=nMass G C u
   obtain ⟨i,_,best⟩:=Finset.exists_max_image (univ:Finset (Fin 5)) (pm q) univ_nonempty
   have px (j:Fin 5):0≤ q j:=by dsimp only[q,nMass];positivity
   have h:=sharpFiveCover q px i (fun j=>best j (mem_univ _))
   have row:=betterRow G C optimal u (i+1)
   have ind (w:V):(if G.Adj u w ∧ pentCycle (i+1) (C w)=false then (1:ℚ) else 0)=
     if G.Adj u w then (if pentCycle (i+1) (C w)=false then (1:ℚ) else 0) else 0:=by by_cases e:G.Adj u w <;>simp[e]
   simp_rw[ind]at row
   rw[nFub G C u (fun j=>if pentCycle (i+1) j=false then (1:ℚ)else 0)]at row
   change _≤∑j:Fin 5,q j*(if pentCycle (i+1) j=false then 1 else 0)at row
   rw[cyclicRowCost]at row
   have r0:0≤∑v:V,defect G C u v:=sum_nonneg fun v _=>by dsimp[defect];split <;>norm_num
   have sq:=sq_le_sq' (by linarith only[r0,row]) row
   have pr:=nCost G tri C u
   change (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j else 0)≤ _ at pr
   linarith only[sq,h,pr]
  exact @nearRowSharp

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hornNumbers(a b c d e:ℚ)(ha:0≤ a)(hb:a≤ b)(hc:a≤ c)(hd:a≤ d)(he:a≤ e):
 4*(a*b+b*c+c*d+d*e+e*a)≤(a+b+c+d+e)^2:=by
 nlinarith only[sq_nonneg ((b-a)+(d-a)-(c-a)-(e-a)),mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr he),
  sq_nonneg a,mul_nonneg ha (sub_nonneg.mpr hb),mul_nonneg ha (sub_nonneg.mpr hc),mul_nonneg ha (sub_nonneg.mpr hd),mul_nonneg ha (sub_nonneg.mpr he)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem fiveHorn(q:Fin 5→ℚ)(nn:∀i,0≤ q i):
 4*(∑i:Fin 5,q i*q (i+1))≤(∑i:Fin 5,q i)^2:=by
 obtain ⟨k,_,lo⟩:=Finset.exists_min_image (univ:Finset (Fin 5)) q univ_nonempty
 have h:=hornNumbers (q k) (q (k+1)) (q (k+2)) (q (k+3)) (q (k+4)) (nn _)
     (lo _ (mem_univ _)) (lo _ (mem_univ _)) (lo _ (mem_univ _)) (lo _ (mem_univ _))
 simp only[Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
 change 4*(q 0*q 1+(q 1*q 2+(q 2*q 3+(q 3*q 4+(q 4*q 0)))))≤(q 0+(q 1+(q 2+(q 3+(q 4)))))^2
 fin_cases k
 · change 4*(q 0*q 1+q 1*q 2+q 2*q 3+q 3*q 4+q 4*q 0)≤(q 0+q 1+q 2+q 3+q 4)^2 at h
   nlinarith only[h]
 · change 4*(q 1*q 2+q 2*q 3+q 3*q 4+q 4*q 0+q 0*q 1)≤(q 1+q 2+q 3+q 4+q 0)^2 at h
   nlinarith only[h]
 · change 4*(q 2*q 3+q 3*q 4+q 4*q 0+q 0*q 1+q 1*q 2)≤(q 2+q 3+q 4+q 0+q 1)^2 at h
   nlinarith only[h]
 · change 4*(q 3*q 4+q 4*q 0+q 0*q 1+q 1*q 2+q 2*q 3)≤(q 3+q 4+q 0+q 1+q 2)^2 at h
   nlinarith only[h]
 · change 4*(q 4*q 0+q 0*q 1+q 1*q 2+q 2*q 3+q 3*q 4)≤(q 4+q 0+q 1+q 2+q 3)^2 at h
   nlinarith only[h]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem siteWeightFub :
  let siteWeight {V:Type}[Fintype V](C:V→ Fin 5)(b:V→ℚ)(j:Fin 5):ℚ:=
   ∑u:V,if C u=j then b u else 0;
  ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (b:V→ℚ) (f:Fin 5→ℚ), (∑u:V,b u*f (C u))=∑j:Fin 5,siteWeight C b j*f j :=by
  intro siteWeight
  have siteWeightFub {V:Type}[Fintype V](C:V→ Fin 5)(b:V→ℚ)(f:Fin 5→ℚ):
   (∑u:V,b u*f (C u))=∑j:Fin 5,siteWeight C b j*f j:=by
    symm
    calc (∑j:Fin 5,siteWeight C b j*f j)=∑j:Fin 5,∑u:V,if C u=j then b u*f j else 0:=by
           simp only[siteWeight,sum_mul,ite_mul,zero_mul]
         _=∑u:V,b u*f (C u):=by rw[sum_comm];simp
  exact @siteWeightFub

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem missingMoment :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let siteWeight {V:Type}[Fintype V](C:V→ Fin 5)(b:V→ℚ)(j:Fin 5):ℚ:=
   ∑u:V,if C u=j then b u else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (b:V→ℚ) (_nn:∀u,0≤ b u), (∑u:V,∑v:V,missing G C u v*(b u*b v))≤(∑u:V,b u)^2/2 :=by
  intro pentCycle missing siteWeight
  have fiveHorn : ∀ (q:Fin 5→ℚ) (_nn:∀i,0≤ q i), 4*(∑i:Fin 5,q i*q (i+1))≤(∑i:Fin 5,q i)^2 := @HostKnownEdit29.fiveHorn
  have siteWeightFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (b:V→ℚ) (f:Fin 5→ℚ), (∑u:V,b u*f (C u))=∑j:Fin 5,siteWeight C b j*f j := @HostKnownEdit29.siteWeightFub
  have missingMoment {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(b:V→ℚ)(nn:∀u,0≤ b u):
   (∑u:V,∑v:V,missing G C u v*(b u*b v))≤(∑u:V,b u)^2/2:=by
   let q:Fin 5→ℚ:=siteWeight C b
   let w (i j:Fin 5):ℚ:=if pentCycle i j then 1 else 0
   have good (u v:V):missing G C u v*(b u*b v)≤ b u*(b v*w (C u) (C v)):=by
     dsimp[w,missing];by_cases cy:pentCycle (C u) (C v)=true <;>by_cases ed:G.Adj u v <;>
         simp[cy,ed,mul_nonneg (nn u) (nn v)]
   have Q (i:Fin 5):0≤ q i:=by
     change 0≤∑u:V,if C u=i then b u else 0
     apply sum_nonneg;intro u _
     split
     · exact nn _
     · exact le_rfl
   have ss:(∑i:Fin 5,q i)=(∑u:V,b u):=by simpa[q]using (siteWeightFub C b (fun _=>1)).symm
   have inc:(∑u:V,∑v:V,b u*(b v*w (C u) (C v)))=∑i:Fin 5,∑j:Fin 5,q i*(q j*w i j):=by
     simp_rw[←mul_sum]
     have inside (u:V):(∑v:V,b v*w (C u) (C v))=∑j:Fin 5,q j*w (C u) j:=siteWeightFub C b _
     simp_rw[inside];exact siteWeightFub C b (fun i=>∑j:Fin 5,q j*w i j)
   have dbl:(∑i:Fin 5,∑j:Fin 5,q i*(q j*w i j))=2*(∑i:Fin 5,q i*q (i+1)):=by
     simp only[Fin.sum_univ_succ,univ_unique,Fin.default_eq_zero,sum_singleton]
     change (q 0*(q 0*0)+(q 0*(q 1*1)+(q 0*(q 2*0)+(q 0*(q 3*0)+(q 0*(q 4*1))))))+((q 1*(q 0*1)+(q 1*(q 1*0)+(q 1*(q 2*1)+(q 1*(q 3*0)+(q 1*(q 4*0))))))+((q 2*(q 0*0)+(q 2*(q 1*1)+(q 2*(q 2*0)+(q 2*(q 3*1)+(q 2*(q 4*0))))))+((q 3*(q 0*0)+(q 3*(q 1*0)+(q 3*(q 2*1)+(q 3*(q 3*0)+(q 3*(q 4*1))))))+((q 4*(q 0*1)+(q 4*(q 1*0)+(q 4*(q 2*0)+(q 4*(q 3*1)+(q 4*(q 4*0))))))))))=2*(q 0*q 1+(q 1*q 2+(q 2*q 3+(q 3*q 4+(q 4*q 0)))))
     ring
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>good u v))
   rw[inc,dbl]at top;have h:=fiveHorn q Q;rw[ss]at h;linarith only[top,h]
  exact @missingMoment

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem productSplit(n D Z M d:ℚ)(nn:0<n)(dz:0≤ Z)(zd:Z≤ D)(dd:0≤ d)
 (row:10*d^2≤9*M)(small:1000*D≤ n^2)
 (charge:∀ R L:ℚ,0≤ R→0≤ L→ d*R≤ L→
    L*R*(1933*n/10000)*(D+Z)≤ L^2*M+R^2*D^2/2):
 77*(D+Z/2)≤23*M:=by
 let R:=D+Z/2;let S:=D+Z;let c:ℚ:=549/10000
 have cube:R^3≤ D*S^2:=by
   dsimp only[R,S]
   nlinarith only[mul_nonneg (sq_nonneg D) dz,mul_nonneg (sq_nonneg Z) (sub_nonneg.mpr zd),mul_nonneg (sq_nonneg Z) (dz.trans zd)]
 have sp:0≤ S:=by dsimp only[S];linarith only[dz,zd]
 have rp:0≤ R:=by dsimp only[R];linarith only[dz,zd]
 have splitR:R≤ S:=by dsimp only[R,S];linarith only[dz]
 by_contra! h
 change 23*M<77*R at h
 have dr:d*R≤ c*n*S:=by
   by_contra! h1
   have h2:0≤ c*n*S:=mul_nonneg (mul_nonneg (by dsimp[c];norm_num) nn.le) sp
   have g:=mul_pos (sub_pos.mpr h1) (show 0<d*R+c*n*S by linarith only[h1,h2])
   have k:230*d^2≤9*77*R:=by linarith only[row,h]
   have b1:=mul_le_mul_of_nonneg_right k (sq_nonneg R)
   have b2:=mul_le_mul_of_nonneg_right small (sq_nonneg S)
   dsimp only[c] at g
   nlinarith only[g,b1,cube,b2,mul_nonneg (sq_nonneg n) (sq_nonneg S)]
 have g:0<R:=by nlinarith only[h,row,sq_nonneg d]
 have gs:0<S:=lt_of_lt_of_le g splitR
 have cr:=charge R (c*n*S) rp (by dsimp[c];positivity) dr
 have mm:M≤(77/23)*R:=by linarith only[h]
 have b1:=mul_le_mul_of_nonneg_left mm (sq_nonneg (c*n*S))
 have ds:D≤ S:=by dsimp only[S];linarith only[dz]
 have ds2:R*D≤ S*S:=mul_le_mul splitR ds (dz.trans zd) sp
 have b2:=mul_le_mul_of_nonneg_right ds2 (mul_nonneg rp (dz.trans zd))
 have b3:=mul_le_mul_of_nonneg_right small (mul_nonneg rp (sq_nonneg S))
 dsimp only[c]at cr b1
 nlinarith only[cr,b1,b2,b3,mul_pos (mul_pos (sq_pos_of_pos nn) (sq_pos_of_pos gs)) g]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem productAccounts :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v w:V):ℚ:=
   defect G C u v*(if pentCycle (C u) (C w)=true ∧ pentCycle (C v) (C w)=true then 1 else 0);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (s L m:ℚ) (_s0:0≤ s) (_l0:0≤ L) (_m0:0≤ m) (_each:∀j,m≤ wsum C j) (_deg:∀u:V,(∑v:V,defect G C u v)*s≤ L), L*s*m*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))≤
   L^2*(∑u:V,∑w:V,missing G C u w)+s^2*((∑u:V,∑v:V,defect G C u v)^2/2) :=by
  intro pentCycle defect diagonalDefect missing witness wsum
  have defectSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), defect G C u v=defect G C v u := @HostKnownEdit29.defectSym
  have witnessPoint : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (u v w:V), witness G C u v w≤
     defect G C u v*(missing G C u w+missing G C v w) := @HostKnownEdit29.witnessPoint
  have witnessLower : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (b:ℚ) (_nn:0≤ b) (_each:∀j,b≤ wsum C j) (u v:V), b*(defect G C u v+diagonalDefect G C u v)≤∑w:V,witness G C u v w := @HostKnownEdit29.witnessLower
  have missingSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), missing G C u v=missing G C v u := @HostKnownEdit29.missingSym
  have missingMoment : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (b:V→ℚ) (_nn:∀u,0≤ b u), (∑u:V,∑v:V,missing G C u v*(b u*b v))≤(∑u:V,b u)^2/2 := @HostKnownEdit29.missingMoment
  have productAccounts {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(s L m:ℚ)(s0:0≤ s)(l0:0≤ L)(m0:0≤ m)(each:∀j,m≤ wsum C j)
   (deg:∀u:V,(∑v:V,defect G C u v)*s≤ L):
   L*s*m*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))≤
   L^2*(∑u:V,∑w:V,missing G C u w)+s^2*((∑u:V,∑v:V,defect G C u v)^2/2):=by
   let b (u:V):ℚ:=∑v:V,defect G C u v
   let row (u:V):ℚ:=∑w:V,missing G C u w
   have b0 (u:V):0≤ b u:=sum_nonneg fun v _=>by dsimp[defect];split <;>norm_num
   have mi (u w:V):0≤ missing G C u w:=by dsimp[missing];split <;>norm_num
   have rows (u v:V):(∑w:V,defect G C u v*(missing G C u w+missing G C v w))=
        defect G C u v*row u+defect G C u v*row v:=by simp only[row,mul_add,sum_add_distrib,←mul_sum]
   have sym:(∑u:V,∑v:V,defect G C u v*row v)=∑u:V,∑v:V,defect G C u v*row u:=by
     rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _;rw[defectSym G C v u]
   have lhs (u v:V):m*(defect G C u v+diagonalDefect G C u v)≤
         defect G C u v*row u+defect G C u v*row v:=by
     rw[←rows];apply le_trans (witnessLower G C m m0 each u v);apply sum_le_sum;intro w _;exact witnessPoint G tri C u v w
   have tally:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>lhs u v))
   simp only[←mul_sum,sum_add_distrib]at tally;rw[sym]at tally
   let B:ℚ:=∑u:V,∑w:V,b u*missing G C u w
   have beq:(∑u:V,∑v:V,defect G C u v*row u)=B:=by
     apply sum_congr rfl;intro u _;rw[←sum_mul,←mul_sum]
   rw[beq]at tally
   have switch:(∑u:V,∑w:V,b w*missing G C u w)=B:=by
     rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro w _;rw[missingSym G C w u]
   have endpoint (u w:V):(L*s)*(b u*missing G C u w)+(L*s)*(b w*missing G C u w)≤
       L^2*missing G C u w+s^2*(missing G C u w*(b u*b w)):=by
     have pos:=mul_nonneg (sub_nonneg.mpr (deg u)) (sub_nonneg.mpr (deg w))
     have scal:L*s*(b u+b w)≤ L^2+s^2*(b u*b w):=by
       change 0≤(L-b u*s)*(L-b w*s) at pos;nlinarith only[pos]
     have h:=mul_le_mul_of_nonneg_right scal (mi u w);linarith only[h]
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun w _=>endpoint u w))
   simp only[sum_add_distrib,←mul_sum]at top;rw[switch]at top
   have bnd:=missingMoment G C b b0
   have sc:=mul_le_mul_of_nonneg_left tally (mul_nonneg l0 s0)
   have group:(∑u:V,b u*(∑w:V,missing G C u w))=B:=by dsimp only[B];simp only[mul_sum]
   rw[group]at top
   change (L*s)*B+(L*s)*B≤ _ at top
   change _≤(∑u:V,∑v:V,defect G C u v)^2/2 at bnd
   have q:=mul_le_mul_of_nonneg_left bnd (sq_nonneg s)
   linarith only[top,sc,q]
  exact @productAccounts

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem size2000 :
  let pm (q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4033*n) (j:Fin 5), 1934*n≤10000*q j ∧ 10000*q j≤2099*n :=by
  intro pm
  have pairGap : ∀ (q:Fin 5→ℚ) (j:Fin 5), (∑i:Fin 5,q i)-q j=pm q (j+1)+pm q (j+2) ∧
     (∑i:Fin 5,q i)+q j=pm q j+pm q (j+3)+pm q (j+4) := @HostKnownEdit29.pairGap
  have size2000 (q:Fin 5→ℚ)(n:ℚ)(total:∑i:Fin 5,q i=n)
   (maxPair:∀i:Fin 5,10000*pm q i≤4033*n)(j:Fin 5):
   1934*n≤10000*q j ∧ 10000*q j≤2099*n:=by
   have h:=pairGap q j;rw[total]at h
   constructor
   · linarith only[h.1,maxPair (j+1),maxPair (j+2)]
   · linarith only[h.2,maxPair j,maxPair (j+3),maxPair (j+4)]
  exact @size2000

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ratio2000 :
  let ptr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pm (q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let opp (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+4 else t.1+1;
  let ratio (q:Fin 5→ℚ)(n:ℚ)(t:Fin 5×Bool):ℚ:=(n/2-pm q t.1)/q (ptr t);
  ∀ (q:Fin 5→ℚ) (n:ℚ) (_pos:0<n) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4033*n) (t:Fin 5×Bool), (23:ℚ)/50≤ ratio q n t ∧ ratio q n t≤(27:ℚ)/50 ∧
   ratio q n t*q (ptr t)=n/2-pm q t.1 :=by
  intro ptr pm opp ratio
  have partGap : ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool), pm q t.1+q (ptr t)+pm q (opp t)=∑j:Fin 5,q j := @HostKnownEdit29.partGap
  have size2000 : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4033*n) (j:Fin 5), 1934*n≤10000*q j ∧ 10000*q j≤2099*n := @HostKnownEdit29.size2000
  have ratio2000 (q:Fin 5→ℚ)(n:ℚ)(pos:0<n)(total:∑i:Fin 5,q i=n)
   (maxPair:∀i:Fin 5,10000*pm q i≤4033*n)(t:Fin 5×Bool):
   (23:ℚ)/50≤ ratio q n t ∧ ratio q n t≤(27:ℚ)/50 ∧
   ratio q n t*q (ptr t)=n/2-pm q t.1:=by
   have both:=size2000 q n total maxPair (ptr t);have hq:0<q (ptr t):=by linarith only[both.1,pos]
   have gap:=partGap q t;rw[total]at gap
   dsimp only[ratio];constructor
   · apply (le_div_iff₀ hq).mpr;linarith only[both.2,maxPair t.1,pos]
   constructor
   · apply (div_le_iff₀ hq).mpr;linarith only[both.2,gap,maxPair (opp t),pos]
   exact div_mul_cancel₀ _ (ne_of_gt hq)
  exact @ratio2000

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem productHigh :
  let ptr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick (t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw (t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let trialGram (r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀i j:Fin 5,trialGram (fun _=>27/50) i j≤(231:ℚ)/50 ∧
   trialGram (fun _=>27/50) i j≤(if i=j then (231:ℚ)/50 else (77:ℚ)/25) :=by
  intro ptr pick aw trialGram
  have productHigh:∀i j:Fin 5,trialGram (fun _=>27/50) i j≤(231:ℚ)/50 ∧
   trialGram (fun _=>27/50) i j≤(if i=j then (231:ℚ)/50 else (77:ℚ)/25):=by decide +kernel
  exact @productHigh

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem productLow :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick (t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw (t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let trialGram (r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀i j:Fin 5,pentCycle i j=true → (23:ℚ)/25≤ trialGram (fun _=>23/50) i j :=by
  intro pentCycle ptr pick aw trialGram
  have productLow:∀i j:Fin 5,pentCycle i j=true → (23:ℚ)/25≤ trialGram (fun _=>23/50) i j:=by decide +kernel
  exact @productLow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem productPrices :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick (t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw (t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let trialGram (r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0<q j) (_lo:∀t,(23:ℚ)/50≤ r t) (_hi:∀t,r t≤(27:ℚ)/50) (_fill:∀t,967*n/10000≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (23:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(231:ℚ)/50) ∧
   (pentCycle i j=true → (967*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
   (trialGram r i j≤ if i=j then (231:ℚ)/50 else (77:ℚ)/25) :=by
  intro pentCycle ptr pick aw trialGram
  have adaptMono : ∀ (t:Fin 5×Bool) (r s:ℚ) (_h:r≤ s) (j:Fin 5), aw t r j≤ aw t s j := @HostKnownEdit29.adaptMono
  have adaptNonneg : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j := @HostKnownEdit29.adaptNonneg
  have gram48 : ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0<q j) (_lo:∀t,0≤ r t) (_hi:∀t,r t≤(23:ℚ)/31) (_fill:∀t,4*n/55≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (4*n/55)*(1/q i+1/q j)≤(∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)) ∧
     (∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)≤(if i=j then (216:ℚ)/31 else (108:ℚ)/31) := @HostKnownEdit29.gram48
  have productHigh : ∀i j:Fin 5,trialGram (fun _=>27/50) i j≤(231:ℚ)/50 ∧
     trialGram (fun _=>27/50) i j≤(if i=j then (231:ℚ)/50 else (77:ℚ)/25) := @HostKnownEdit29.productHigh
  have productLow : ∀i j:Fin 5,pentCycle i j=true → (23:ℚ)/25≤ trialGram (fun _=>23/50) i j := @HostKnownEdit29.productLow
  have productPrices (q:Fin 5→ℚ)(n:ℚ)(r:(Fin 5×Bool)→ℚ)(pos:∀j,0<q j)
   (lo:∀t,(23:ℚ)/50≤ r t)(hi:∀t,r t≤(27:ℚ)/50)(fill:∀t,967*n/10000≤ r t*q (ptr t))(i j:Fin 5):
   (pentCycle i j=true → (23:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(231:ℚ)/50) ∧
   (pentCycle i j=true → (967*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
   (trialGram r i j≤ if i=j then (231:ℚ)/50 else (77:ℚ)/25):=by
   have rp (t:Fin 5×Bool):0≤ r t:=le_trans (by norm_num) (lo t)
   have low:trialGram (fun _=>23/50) i j≤ trialGram r i j:=by
     apply sum_le_sum;intro t _
     exact mul_le_mul (adaptMono t _ _ (lo t) i) (adaptMono t _ _ (lo t) j) (adaptNonneg t _ (by norm_num) j) (adaptNonneg t _ (rp t) i)
   have high:trialGram r i j≤ trialGram (fun _=>27/50) i j:=by
     apply sum_le_sum;intro t _
     exact mul_le_mul (adaptMono t _ _ (hi t) i) (adaptMono t _ _ (hi t) j) (adaptNonneg t _ (rp t) j) (adaptNonneg t _ (by norm_num) i)
   refine ⟨fun cy=>(productLow i j cy).trans low,high.trans (productHigh i j).1,?_,high.trans (productHigh i j).2⟩
   let N:ℚ:=(55/4)*(967*n/10000)
   have eq:4*N/55=967*n/10000:=by dsimp[N];ring
   have h:=gram48 q N r pos rp (fun t=>(hi t).trans (by norm_num)) (fun t=>by rw[eq];exact fill t) i j
   rw[eq]at h;exact h.1
  exact @productPrices

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem roundProductTrials :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick (t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw (t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm (q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let trialGram (r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ ℚ) (_lo:∀t,(23:ℚ)/50≤ r t) (_hi:∀t,r t≤(27:ℚ)/50) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (credit fee:V→ V→ℚ) (_price:∀u v,50*(if G.Adj u v then trialGram r (C u) (C v) else 0)+credit u v≤
       50*(if pentCycle (C u) (C v) then trialGram r (C u) (C v) else 0)+fee u v) (_budget:(∑u:V,∑v:V,fee u v)≤∑u:V,∑v:V,credit u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle ptr pick aw pm wsum trialGram
  have classFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i := @HostKnownEdit29.classFub
  have totalWeights : ∀ {V:Type} [Fintype V] (C:V→ Fin 5), ∑i:Fin 5,wsum C i=Fintype.card V := @HostKnownEdit29.totalWeights
  have adaptNonneg : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j := @HostKnownEdit29.adaptNonneg
  have adaptCap : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:r≤1) (j:Fin 5), aw t r j≤1 := @HostKnownEdit29.adaptCap
  have adaptMass : ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool) (r:ℚ), (∑i:Fin 5,q i*aw t r i)=pm q t.1+r*q (ptr t) := @HostKnownEdit29.adaptMass
  have tenCost : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (r:(Fin 5×Bool)→ℚ) (_reach:∀t,r t*q (ptr t)=n/2-pm q t.1), (∑t:Fin 5×Bool,∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t (r t) i*aw t (r t) j) else 0)
     ≤2*n^2/5 := @HostKnownEdit29.tenCost
  have pairClassFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ Fin 5→ ℚ), (∑u:V,∑v:V,f (C u) (C v))=∑i:Fin 5,∑j:Fin 5,wsum C i*wsum C j*f i j := @HostKnownEdit29.pairClassFub
  have tripleSwap : ∀ {T V:Type} [Fintype T] [Fintype V] (f:T→ V→ V→ ℚ), (∑t:T,∑u:V,∑v:V,f t u v)=∑u:V,∑v:V,∑t:T,f t u v := @HostKnownEdit29.tripleSwap
  have roundProductTrials {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(r:(Fin 5×Bool)→ ℚ)(lo:∀t,(23:ℚ)/50≤ r t)(hi:∀t,r t≤(27:ℚ)/50)
   (reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1)
   (credit fee:V→ V→ℚ)
   (price:∀u v,50*(if G.Adj u v then trialGram r (C u) (C v) else 0)+credit u v≤
       50*(if pentCycle (C u) (C v) then trialGram r (C u) (C v) else 0)+fee u v)
   (budget:(∑u:V,∑v:V,fee u v)≤∑u:V,∑v:V,credit u v):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let q:Fin 5→ℚ:=wsum C;let n:ℚ:=Fintype.card V
   let a (t:Fin 5×Bool)(i:Fin 5):ℚ:=aw t (r t) i
   let F (i j:Fin 5):ℚ:=∑t:Fin 5×Bool,a t i*a t j
   let J (i j:Fin 5):ℚ:=if pentCycle i j then F i j else 0
   have pos (t:Fin 5×Bool):0≤ r t:=le_trans (by norm_num) (lo t)
   have W (t:Fin 5×Bool):(∑v:V,a t (C v))=n/2:=by
     rw[classFub C (a t)]
     change (∑j:Fin 5,q j*aw t (r t) j)=n/2
     rw[adaptMass,reach];ring
   have tc:=tenCost q n (totalWeights C) r reach
   have full:(∑u:V,∑v:V,J (C u) (C v))≤2*n^2/5:=by
     rw[pairClassFub C J]
     apply le_trans _ tc
     rw[tripleSwap]
     apply le_of_eq;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
     by_cases e:pentCycle i j=true
     · simp only[e,if_true,J,F,←mul_sum,a,q]
     · simp[e,J]
   have pt (u v:V):50*(if G.Adj u v then F (C u) (C v) else 0)+credit u v≤50*J (C u) (C v)+fee u v:=price u v
   let A (t:Fin 5×Bool):ℚ:=∑u:V,∑v:V,if G.Adj u v then a t (C u)*a t (C v) else 0
   have ec:(∑t:Fin 5×Bool,A t)=∑u:V,∑v:V,if G.Adj u v then F (C u) (C v) else 0:=by
     dsimp only[A];rw[tripleSwap]
     apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _
     by_cases ed:G.Adj u v <;>simp[F,ed]
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>pt u v))
   simp only[sum_add_distrib,←mul_sum]at top
   rw[←ec]at top
   have avg:(∑t:Fin 5×Bool,A t)≤2*n^2/5:=by linarith only[top,full,budget]
   have choice:∃t:Fin 5×Bool,A t≤ n^2/25:=by
     by_contra! h
     have b:=sum_lt_sum_of_nonempty (s:=(univ:Finset (Fin 5×Bool))) univ_nonempty (fun t _=>h t)
     simp only[sum_const,card_univ,nsmul_eq_mul]at b
     rw[show Fintype.card (Fin 5×Bool)=10 by decide]at b
     linarith only[avg,b]
   obtain ⟨t,ct⟩:=choice
   obtain ⟨T,sz,fee⟩:=round_to G
        (fun v=>a t (C v)) (n^2/50) (by positivity)
        (fun v=>⟨adaptNonneg t _ (pos t) _,adaptCap t _ (le_trans (hi t) (by norm_num)) _⟩)
        (le_of_eq (W t).symm) (by change A t≤2*(n^2/50);linarith only[ct])
   refine ⟨T,sz,?_⟩
   have num:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤ n^2:=by linarith only[fee]
   dsimp only[n]at num;exact_mod_cast num
  exact @roundProductTrials

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem heavierProductNumbers(n m e:ℚ)(nn:0≤ n)(fee:2000*e≤ n^2)(heavy:4033*n≤10000*m):
 e+m*(n/2-m)/2≤ n^2/50:=by
 have z1:0≤ m-4033*n/10000:=by linarith only[heavy]
 have z2:0≤ m+4033*n/10000-n/2:=by linarith only[heavy,nn]
 nlinarith only[fee,mul_nonneg z1 z2,sq_nonneg n]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem heavierProduct :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let pm (q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let pairSites {V:Type}[Fintype V](C:V→ Fin 5)(i:Fin 5):Finset V:=
   (univ.filter fun v=>C v=i)∪(univ.filter fun v=>C v=i+2);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_cap:1000*optDef G C≤(Fintype.card V:ℚ)^2) (i:Fin 5) (_heavy:4033*(Fintype.card V:ℚ)≤10000*pm (wsum C) i), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect pm wsum pairSites optDef
  have robustSparseSeed : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_lo:2*Fintype.card V≤5*S.card) (_small:S.card≤ Fintype.card V/2) (_seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @HostKnownEdit29.robustSparseSeed
  have pairSitesMass : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (i:Fin 5), ((pairSites C i).card:ℚ)=pm (wsum C) i := @HostKnownEdit29.pairSitesMass
  have pairOptEdges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (i:Fin 5) (S:Finset V) (_sub:S⊆pairSites C i), 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ optDef G C := @HostKnownEdit29.pairOptEdges
  have heavierProductNumbers : ∀ (n m e:ℚ) (_nn:0≤ n) (_fee:2000*e≤ n^2) (_heavy:4033*n≤10000*m), e+m*(n/2-m)/2≤ n^2/50 := @HostKnownEdit29.heavierProductNumbers
  have heavierProduct {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(cap:1000*optDef G C≤(Fintype.card V:ℚ)^2)
   (i:Fin 5)(heavy:4033*(Fintype.card V:ℚ)≤10000*pm (wsum C) i):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   let S:=pairSites C i
   have h:4033*(Fintype.card V:ℚ)≤10000*S.card:=by rw[pairSitesMass];exact heavy
   by_cases big:Fintype.card V/2≤ S.card
   · obtain ⟨T,ts,sz⟩:=Finset.exists_subset_card_eq big
     have e:=pairOptEdges G C i T ts
     have rr:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2:=by linarith only[cap,e,sq_nonneg (Fintype.card V:ℚ)]
     exact ⟨T,sz,by exact_mod_cast rr⟩
   have light:=le_of_lt (lt_of_not_ge big)
   have h':2*(Fintype.card V:ℚ)≤5*S.card:=by linarith only[h,Nat.cast_nonneg (Fintype.card V) (α:=ℚ)]
   apply robustSparseSeed G tri S (by exact_mod_cast h') light
   apply heavierProductNumbers _ _ _ (by positivity) _ h
   linarith only[cap,pairOptEdges G C i S (Subset.rfl)]
  exact @heavierProduct

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem payProduct :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let ptr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick (t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw (t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm (q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let trialGram (r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ℚ) (_lo:∀t,(23:ℚ)/50≤ r t) (_hi:∀t,r t≤(27:ℚ)/50) (_each:∀j,0<wsum C j) (_fill:∀t,967*(Fintype.card V:ℚ)/10000≤ r t*wsum C (ptr t)) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (P:Fin 5→ Fin 5→ℚ) (_legal:∀i j,pentCycle i j=true → P i j≤50*trialGram r i j) (_budget:154*(∑u:V,∑v:V,defect G C u v)+77*(∑u:V,∑v:V,diagonalDefect G C u v)≤
      ∑u:V,∑v:V,P (C u) (C v)*missing G C u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect diagonalDefect missing ptr pick aw pm wsum trialGram
  have productPrices : ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0<q j) (_lo:∀t,(23:ℚ)/50≤ r t) (_hi:∀t,r t≤(27:ℚ)/50) (_fill:∀t,967*n/10000≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (23:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(231:ℚ)/50) ∧
     (pentCycle i j=true → (967*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
     (trialGram r i j≤ if i=j then (231:ℚ)/50 else (77:ℚ)/25) := @HostKnownEdit29.productPrices
  have roundProductTrials : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ ℚ) (_lo:∀t,(23:ℚ)/50≤ r t) (_hi:∀t,r t≤(27:ℚ)/50) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (credit fee:V→ V→ℚ) (_price:∀u v,50*(if G.Adj u v then trialGram r (C u) (C v) else 0)+credit u v≤
         50*(if pentCycle (C u) (C v) then trialGram r (C u) (C v) else 0)+fee u v) (_budget:(∑u:V,∑v:V,fee u v)≤∑u:V,∑v:V,credit u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @HostKnownEdit29.roundProductTrials
  have payProduct {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(r:(Fin 5×Bool)→ℚ)(lo:∀t,(23:ℚ)/50≤ r t)(hi:∀t,r t≤(27:ℚ)/50)
   (each:∀j,0<wsum C j)(fill:∀t,967*(Fintype.card V:ℚ)/10000≤ r t*wsum C (ptr t))
   (reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1)
   (P:Fin 5→ Fin 5→ℚ)(legal:∀i j,pentCycle i j=true → P i j≤50*trialGram r i j)
   (budget:154*(∑u:V,∑v:V,defect G C u v)+77*(∑u:V,∑v:V,diagonalDefect G C u v)≤
      ∑u:V,∑v:V,P (C u) (C v)*missing G C u v):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   apply roundProductTrials G C r lo hi reach (fun u v=>P (C u) (C v)*missing G C u v)
      (fun u v=>154*defect G C u v+77*diagonalDefect G C u v)
   · intro u v
     have gr:=productPrices (wsum C) (Fintype.card V) r each lo hi fill (C u) (C v)
     by_cases e:G.Adj u v
     · have mi:missing G C u v=0:=by simp[missing,e]
       rw[if_pos e,mi,mul_zero,add_zero]
       by_cases c:pentCycle (C u) (C v)=true
       · have d:defect G C u v=0:=by simp[defect,c]
         rw[d,if_pos c];have h:0≤ diagonalDefect G C u v:=by dsimp[diagonalDefect];split <;>norm_num
         linarith only[h]
       · have cc:pentCycle (C u) (C v)=false:=by simpa using c
         have d:defect G C u v=1:=if_pos ⟨e,cc⟩
         rw[d,if_neg c];have h:=gr.2.2.2
         by_cases sm:C u=C v
         · have di:diagonalDefect G C u v=1:=if_pos ⟨e,sm⟩;rw[di];rw[if_pos sm]at h;linarith only[h]
         · have di:diagonalDefect G C u v=0:=by simp[diagonalDefect,sm]
           rw[di];rw[if_neg sm]at h;linarith only[h]
     · by_cases c:pentCycle (C u) (C v)=true
       · simpa[e,c,missing,defect,diagonalDefect]using legal (C u) (C v) c
       · simp[e,c,missing,defect,diagonalDefect]
   · simpa only[sum_add_distrib,←mul_sum]using budget
  exact @payProduct

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem fullPentagon2000 :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let ptr (t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick (t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw (t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm (q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let ratio (q:Fin 5→ℚ)(n:ℚ)(t:Fin 5×Bool):ℚ:=(n/2-pm q t.1)/q (ptr t);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  let trialGram (r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (K:V→ Fin 5) (_edits:1000*(∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (K u) (K v)=false).card)≤(Fintype.card V)^2), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect diagonalDefect missing ptr pick aw pm wsum ratio optDef trialGram
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @HostKnownEdit29.independentFloor
  have cyclLoop : ∀i:Fin 5,pentCycle i i=false := @HostKnownEdit29.cyclLoop
  have defectRow : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card:ℚ) := @HostKnownEdit29.defectRow
  have totalWeights : ∀ {V:Type} [Fintype V] (C:V→ Fin 5), ∑i:Fin 5,wsum C i=Fintype.card V := @HostKnownEdit29.totalWeights
  have pickLabel : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5), ∃C':V→ Fin 5,optDef G C'≤ optDef G C ∧ ∀K:V→ Fin 5,optDef G C'≤ optDef G K := @HostKnownEdit29.pickLabel
  have nearRowSharp : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C') (u:V), 10*(∑v:V,defect G C u v)^2≤9*(∑v:V,∑w:V,missing G C v w) := @HostKnownEdit29.nearRowSharp
  have productSplit : ∀ (n D Z M d:ℚ) (_nn:0<n) (_dz:0≤ Z) (_zd:Z≤ D) (_dd:0≤ d) (_row:10*d^2≤9*M) (_small:1000*D≤ n^2) (_charge:∀ R L:ℚ,0≤ R→0≤ L→ d*R≤ L→
        L*R*(1933*n/10000)*(D+Z)≤ L^2*M+R^2*D^2/2), 77*(D+Z/2)≤23*M := @HostKnownEdit29.productSplit
  have productAccounts : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (s L m:ℚ) (_s0:0≤ s) (_l0:0≤ L) (_m0:0≤ m) (_each:∀j,m≤ wsum C j) (_deg:∀u:V,(∑v:V,defect G C u v)*s≤ L), L*s*m*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))≤
     L^2*(∑u:V,∑w:V,missing G C u w)+s^2*((∑u:V,∑v:V,defect G C u v)^2/2) := @HostKnownEdit29.productAccounts
  have size2000 : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4033*n) (j:Fin 5), 1934*n≤10000*q j ∧ 10000*q j≤2099*n := @HostKnownEdit29.size2000
  have ratio2000 : ∀ (q:Fin 5→ℚ) (n:ℚ) (_pos:0<n) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4033*n) (t:Fin 5×Bool), (23:ℚ)/50≤ ratio q n t ∧ ratio q n t≤(27:ℚ)/50 ∧
     ratio q n t*q (ptr t)=n/2-pm q t.1 := @HostKnownEdit29.ratio2000
  have productPrices : ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0<q j) (_lo:∀t,(23:ℚ)/50≤ r t) (_hi:∀t,r t≤(27:ℚ)/50) (_fill:∀t,967*n/10000≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (23:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(231:ℚ)/50) ∧
     (pentCycle i j=true → (967*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
     (trialGram r i j≤ if i=j then (231:ℚ)/50 else (77:ℚ)/25) := @HostKnownEdit29.productPrices
  have heavierProduct : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_cap:1000*optDef G C≤(Fintype.card V:ℚ)^2) (i:Fin 5) (_heavy:4033*(Fintype.card V:ℚ)≤10000*pm (wsum C) i), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @HostKnownEdit29.heavierProduct
  have payProduct : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ℚ) (_lo:∀t,(23:ℚ)/50≤ r t) (_hi:∀t,r t≤(27:ℚ)/50) (_each:∀j,0<wsum C j) (_fill:∀t,967*(Fintype.card V:ℚ)/10000≤ r t*wsum C (ptr t)) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (P:Fin 5→ Fin 5→ℚ) (_legal:∀i j,pentCycle i j=true → P i j≤50*trialGram r i j) (_budget:154*(∑u:V,∑v:V,defect G C u v)+77*(∑u:V,∑v:V,diagonalDefect G C u v)≤
        ∑u:V,∑v:V,P (C u) (C v)*missing G C u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @HostKnownEdit29.payProduct
  have fullPentagon2000 {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(K:V→ Fin 5)
   (edits:1000*(∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (K u) (K v)=false).card)≤(Fintype.card V)^2):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   by_cases zero:Fintype.card V=0
   · exact independentFloor G ∅ (by simp) (by simp[zero])
   let n:ℚ:=Fintype.card V
   have pos:0<n:=by dsimp only[n];exact_mod_cast Nat.pos_of_ne_zero zero
   have cap0:1000*optDef G K≤ n^2:=by dsimp only[optDef,n];simp_rw[defectRow];exact_mod_cast edits
   obtain ⟨C,c0,opt⟩:=pickLabel G K
   have cap:1000*optDef G C≤ n^2:=by linarith only[c0,cap0]
   let q:Fin 5→ℚ:=wsum C
   by_cases big:∃i:Fin 5,4033*n≤10000*pm q i
   · obtain ⟨i,h⟩:=big;exact heavierProduct G tri C cap i h
   have small (i:Fin 5):10000*pm q i≤4033*n:=le_of_lt (lt_of_not_ge (fun e=>big ⟨i,e⟩))
   have all:∑i:Fin 5,q i=n:=totalWeights C
   let r:=ratio q n
   have z:=ratio2000 q n pos all small
   have each (j:Fin 5):0<q j:=by linarith only[(size2000 q n all small j).1,pos]
   have fill (t:Fin 5×Bool):967*n/10000≤ r t*q (ptr t):=by dsimp only[r];rw[(z t).2.2];linarith only[small t.1]
   have prices:=productPrices q n r each (fun t=>(z t).1) (fun t=>(z t).2.1) fill
   let D:ℚ:=optDef G C
   let Z:ℚ:=∑u:V,∑v:V,diagonalDefect G C u v
   let M:ℚ:=∑u:V,∑v:V,missing G C u v
   let b (u:V):ℕ:=((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card
   have : Nonempty V:=Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero zero)
   obtain ⟨v,_,degree⟩:=Finset.exists_max_image (univ:Finset V) b univ_nonempty
   let d:=b v
   have hsq:=nearRowSharp G tri C opt v
   rw[defectRow]at hsq;change 10*(d:ℚ)^2≤9*M at hsq
   have z0:0≤ Z:=sum_nonneg fun u _=>sum_nonneg fun w _=>by dsimp[diagonalDefect];split <;>norm_num
   have zd:Z≤ D:=by
     apply sum_le_sum;intro u _;apply sum_le_sum;intro w _
     by_cases e:G.Adj u w
     · by_cases sm:C u=C w
       · have cc:pentCycle (C u) (C w)=false:=by rw[sm,cyclLoop]
         simp[diagonalDefect,defect,e,sm,cyclLoop]
       · simp[diagonalDefect,sm];dsimp[defect];split <;>norm_num
     · simp[diagonalDefect,defect,e]
   have kg (j:Fin 5):1933*n/10000≤ wsum C j:=by linarith only[(size2000 q n all small j).1,pos]
   have charge (R L:ℚ)(r0:0≤ R)(l0:0≤ L)(capr:(d:ℚ)*R≤ L):
         L*R*(1933*n/10000)*(D+Z)≤ L^2*M+R^2*D^2/2:=by
     have h:=productAccounts G tri C R L (1933*n/10000) r0 l0 (by positivity) kg
       (fun u=>by rw[defectRow];apply le_trans _ capr;apply mul_le_mul_of_nonneg_right _ r0;exact_mod_cast degree u (mem_univ _))
     change L*R*(1933*n/10000)*(D+Z)≤ L^2*M+R^2*(D^2/2) at h
     linarith only[h]
   have direct:=productSplit n D Z M d pos z0 zd (Nat.cast_nonneg _) hsq cap charge
   apply payProduct G C r (fun t=>(z t).1) (fun t=>(z t).2.1) each fill (fun t=>(z t).2.2) (fun _ _=>46)
   · intro i j c;linarith only[(prices i j).1 c]
   · simp only[←mul_sum];change 154*D+77*Z≤46*M;linarith only[direct]
  exact @fullPentagon2000

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem globalEditSet2000 :
  let pentCycle (i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (C:V→ Fin 5) (F:Finset (Sym2 V)) (_cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) (_small:2000*F.card≤(Fintype.card V)^2), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle
  have countGlobalEdits : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (F:Finset (Sym2 V)) (_cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u), (∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card)≤2*F.card := @HostKnownEdit29.countGlobalEdits
  have fullPentagon2000 : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (K:V→ Fin 5) (_edits:1000*(∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (K u) (K v)=false).card)≤(Fintype.card V)^2), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @HostKnownEdit29.fullPentagon2000
  have globalEditSet2000 {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)
   (C:V→ Fin 5)(F:Finset (Sym2 V))
   (cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u)
   (small:2000*F.card≤(Fintype.card V)^2):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   apply fullPentagon2000 G tri C
   have h:=countGlobalEdits G C F cover;omega
  exact @globalEditSet2000

/- The remaining band with one-sided C5 edit distance above n²/2000 and at most n²/1000. -/

end HostKnownEdit29
namespace HostProfile
open Finset SimpleGraph
theorem pullcard {V:Type}[Fintype V] (f:V→ Fin 16)(I:Finset (Fin 16)):
 (univ.filter (fun v=>f v∈I)).card=∑i∈I,(univ.filter (fun v=>f v=i)).card:=by
 classical
 symm
 calc
  _=∑i∈I,∑u:V,if f u=i then 1 else 0:=by
     apply sum_congr rfl;intro i _;rw[←sum_filter];simp
  _=∑u:V,∑i∈I,if f u=i then 1 else 0:=sum_comm
  _=_:=by
     simp only[sum_ite_eq]
     rw[←sum_filter];simp

theorem physical {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (f:V→ Fin 16)(A:Fin 16→ Fin 16→ Bool)(map:∀u v,G.Adj u v → A (f u) (f v)=true)
 (x:Fin 16→ℝ)
 (box:∀i,0≤ x i ∧ x i≤((univ.filter (fun v=>f v=i)).card:ℝ))
 (mass:(∑i,x i)=(Fintype.card V:ℝ)/2)
 (pay:25*(∑i,∑j,if A i j then x i*x j else 0)≤(Fintype.card V:ℝ)^2):
 ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 let w (i:Fin 16):ℝ:=((univ.filter (fun v=>f v=i)).card:ℝ)
 let p (i:Fin 16):ℝ:=x i/w i
 have w0 (i):0≤ w i:=by dsimp only[w];positivity
 have p0 (i):0≤ p i:=div_nonneg (box i).1 (w0 i)
 have p1 (i):p i≤1:=by
  by_cases z:w i=0
  · simp[p,z]
  · exact (div_le_one₀ (lt_of_le_of_ne (w0 i) (Ne.symm z))).mpr (box i).2
 have pr (i):w i*p i=x i:=by
  by_cases z:w i=0
  · have x0:x i=0:=le_antisymm (by simpa only[z] using (show x i≤ w i from (box i).2)) (box i).1
    simp[z,p,x0]
  · dsimp only[p];field_simp
 have gather (r:Fin 16→ℝ): (∑v:V,r (f v))=∑i,w i*r i:=by
  calc
   _=∑v:V,∑i:Fin 16,if f v=i then r i else 0:=by simp
   _=∑i:Fin 16,∑v:V,if f v=i then r i else 0:=sum_comm
   _=_:=by apply sum_congr rfl;intro i _;rw[←sum_filter];simp[w]
 have totalp:(∑v,p (f v))=(Fintype.card V:ℝ)/2:=by rw[gather];simp_rw[pr];exact mass
 have bound:(∑u:V,∑v:V,if G.Adj u v then p (f u)*p (f v) else 0)≤2*((Fintype.card V:ℝ)^2/50):=by
  have cmp:(∑u:V,∑v:V,if G.Adj u v then p (f u)*p (f v) else 0)≤∑u:V,∑v:V,if A (f u) (f v) then p (f u)*p (f v) else 0:=by
   apply sum_le_sum;intro u _;apply sum_le_sum;intro v _
   by_cases e:G.Adj u v
   · simp[e,map u v e]
   · cases A (f u) (f v) <;> simp[e,mul_nonneg (p0 _) (p0 _)]
  have en:(∑u:V,∑v:V,if A (f u) (f v) then p (f u)*p (f v) else 0)=∑i,∑j,if A i j then x i*x j else 0:=by
   calc
    _=∑u:V,∑j:Fin 16,w j*(if A (f u) j then p (f u)*p j else 0):=by
     apply sum_congr rfl;intro u _;exact gather (fun j=>if A (f u) j then p (f u)*p j else 0)
    _=∑i:Fin 16,w i*(∑j:Fin 16,w j*(if A i j then p i*p j else 0)):=gather (fun i=>∑j:Fin 16,w j*(if A i j then p i*p j else 0))
    _=_:=by
     simp only[mul_sum];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
     cases h:A i j
     · simp
     · simp
       calc
        _=(w i*p i)*(w j*p j):=by ring
        _=x i*x j:=by rw[pr,pr]
  rw[en]at cmp;linarith
 obtain ⟨S,sz,h⟩:=ErdosRealRounding.round_to G (fun v=>p (f v)) ((Fintype.card V:ℝ)^2/50)
   (by positivity) (fun v=>⟨p0 _,p1 _⟩) (by linarith only[totalp]) bound
 refine ⟨S,sz,?_⟩
 have rr:50*((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤(Fintype.card V:ℝ)^2:=by linarith only[h]
 exact_mod_cast rr

theorem gatherNat {U:Type}[Fintype U](g:U→ Fin 16)(p:Fin 16→ℕ):
 (∑v:U,p (g v))=∑i,(univ.filter (fun v:U=>g v=i)).card*p i:=by
 classical
 calc
  _=∑v:U,∑i:Fin 16,if g v=i then p i else 0:=by simp
  _=∑i:Fin 16,∑v:U,if g v=i then p i else 0:=sum_comm
  _=_:=by apply sum_congr rfl;intro i _;rw[←sum_filter];simp
theorem pairNat {U:Type}[Fintype U](g:U→ Fin 16)(B:Fin 16→ Fin 16→ Prop)[DecidableRel B]:
 (∑u:U,(univ.filter (fun v:U=>B (g u) (g v))).card)=
 ∑i:Fin 16,∑j:Fin 16,if B i j then (univ.filter (fun v:U=>g v=i)).card*(univ.filter (fun v:U=>g v=j)).card else 0:=by
 classical
 let a (i:Fin 16):ℕ:=(univ.filter (fun v:U=>g v=i)).card
 calc
  _=∑u:U,∑v:U,if B (g u) (g v) then 1 else 0:=by
   apply sum_congr rfl;intro u _;rw[←sum_filter];simp
  _=∑u:U,∑j:Fin 16,a j*(if B (g u) j then 1 else 0):=by
   apply sum_congr rfl;intro u _;exact gatherNat g (fun j=>if B (g u) j then 1 else 0)
  _=∑i:Fin 16,a i*(∑j:Fin 16,a j*(if B i j then 1 else 0)):=gatherNat g (fun i=>∑j,a j*(if B i j then 1 else 0))
  _=_:=by
   simp only[mul_sum];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
   by_cases e:B i j <;>simp [e,a]
theorem cutCount {U:Type}[Fintype U][DecidableEq U](G:SimpleGraph U)[DecidableRel G.Adj](S:Finset U):
 (∑u:U,(univ.filter (fun v:U=>G.Adj u v ∧ (u∈S ↔ v∈S))).card)=
 2*((G.induce (S:Set U)).edgeSet.ncard+(G.induce ((Sᶜ:Finset U):Set U)).edgeSet.ncard):=by
 classical
 rw[Nat.mul_add,ErdosExactR4Helpers26.two_mul_induce_edgeSet_ncard,ErdosExactR4Helpers26.two_mul_induce_edgeSet_ncard]
 rw[←sum_add_sum_compl S (fun u:U=>(univ.filter (fun v:U=>G.Adj u v∧(u∈S↔v∈S))).card)]
 congr 1
 · apply sum_congr rfl;intro u hu;congr 1;ext v;simp [hu,and_comm]
 · apply sum_congr rfl;intro u hu
   have nu:u∉S:=mem_compl.mp hu
   congr 1;ext v;simp [nu,and_comm]

set_option maxHeartbeats 4000000 in
theorem sufficient (A:Fin 16→ Fin 16→ Bool)
 (diag:∀i,A i i=false)(sy:∀i j,A i j=A j i)
 (tri:∀i j k,A i j=true→ A i k=true→ A j k=false)
 (cert:∀a:Fin 16→ℕ, let w:Fin 16→ℝ:=fun i=>a i;
   (∀i,0≤ w i)→0<(∑i,w i)→
   (∀I:Finset (Fin 16),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)<2*(∑i,w i))→
   (∀i,5*w i<(∑j,w j))→
   (∀I:Finset (Fin 16),(∀i∈I,∀j∈I,A i j=false)→0<(∑i∈I,w i)→
       23*(∑i∈I,w i)+2*(∑i,w i)<25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),w j))→
 (∀I:Finset (Fin 16),3*(∑i,w i)^2<50*(∑i,∑j,if A i j=true∧(i∈I↔j∈I) then w i*w j else 0))→
 (∀C:Fin 16→ Fin 5,(∑i,w i)^2<1000*(∑i,∑j,if A i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then w i*w j else 0))→
 (∀e:Fin 5→ Fin 16,(∀i j,A (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→
   20*(∑i∈univ.image e,w i)<17*(∑i,w i))→
   ∃x:Fin 16→ℝ,(∀i,0≤ x i ∧ x i≤ w i)∧(∑i,x i)=(∑i,w i)/2∧
      25*(∑i,∑j,if A i j then x i*x j else 0)≤(∑i,w i)^2):
 ∀ (V:Type)[Fintype V](G:SimpleGraph V)(f:V→ Fin 16),
 (∀u v,G.Adj u v→ A (f u) (f v)=true)→
 ∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 let D:SimpleGraph (Fin 16):={Adj:=fun i j=>A i j=true,symm:=⟨fun i j h=>(sy j i).trans h⟩,loopless:=⟨fun i e=>Bool.false_ne_true ((diag i).symm.trans e)⟩}
 have dtri:D.CliqueFree 3:=by
  intro S hs;obtain ⟨a,b,c,ab,ac,bc,_⟩:=is3Clique_iff.mp hs
  exact Bool.false_ne_true ((tri _ _ _ ab ac).symm.trans bc)
 have all (n:ℕ):∀(U:Type)[Fintype U](g:U→ Fin 16),Fintype.card U=n→
      ∃S:Set U,2*S.ncard+1≥Fintype.card U∧50*((D.comap g).induce S).edgeSet.ncard≤(Fintype.card U)^2:=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    intro U _ g sz
    by_contra ng
    let H:=D.comap g
    have bad : ∀S:Set U,2*S.ncard+1≥Fintype.card U →50*(H.induce S).edgeSet.ncard>(Fintype.card U)^2:=by
     intro S hs;exact lt_of_not_ge (fun cheap=>ng ⟨S,hs,cheap⟩)
    have hsmall : ∀R:Finset U,R.card<Fintype.card U→∃T:Finset U,T⊆R∧2*T.card+1≥R.card∧50*(H.induce (T:Set U)).edgeSet.ncard≤ R.card^2:=by
     intro R hr
     apply ErdosExactR4Helpers26.lift_half
     exact ih R.card (hr.trans_eq sz) (R:Set U) (fun u=>g u.1) (Fintype.card_coe R)
    have htri:H.CliqueFree 3:=by
     intro S hs;obtain ⟨a,b,c,ab,ac,bc,_⟩:=is3Clique_iff.mp hs
     exact Bool.false_ne_true ((tri _ _ _ ab ac).symm.trans bc)
    let fiber (I:Finset (Fin 16)):=univ.filter (fun v:U=>g v∈I)
    let w (i:Fin 16):ℝ:=((univ.filter (fun v:U=>g v=i)).card:ℝ)
    have castsum (I:Finset (Fin 16)) : ((fiber I).card:ℝ)=∑i∈I,w i:=by
     dsimp only[fiber,w];exact_mod_cast pullcard g I
    have tot:(∑i,w i)=(Fintype.card U:ℝ):=by
     rw[←castsum univ];simp[fiber]
    have hn:0<(Fintype.card U:ℝ):=by
     by_contra non
     have zz:(Fintype.card U:ℝ)=0:=le_antisymm (le_of_not_gt non) (by positivity)
     have zero:Fintype.card U=0:=by exact_mod_cast zz
     have hb:=bad (∅:Set U) (by simp[zero])
     have hc:=ErdosExactR4Helpers26.two_mul_induce_edgeSet_ncard H (∅:Finset U)
     have ee : ((∅ : Finset U) : Set U) = (∅:Set U) := by ext v;simp
     rw[ee,Finset.sum_empty]at hc
     omega
    have hnat:0<Fintype.card U:=by exact_mod_cast hn
    have iid (I:Finset (Fin 16))(a:∀i∈I,∀j∈I,A i j=false):H.IsIndepSet (fiber I:Set U):=by
     intro u hu v hv _ ad
     exact Bool.false_ne_true ((a _ (mem_filter.mp hu).2 _ (mem_filter.mp hv).2).symm.trans ad)
    have indep (I:Finset (Fin 16))(a:∀i∈I,∀j∈I,A i j=false):5*(∑i∈I,w i)<2*(∑i,w i):=by
     have b:=ErdosExactR4Helpers26.five_mul_indep_lt_two_mul_card H htri bad _ (iid I a)
     rw[Set.ncard_coe_finset]at b
     rw[←castsum I,tot];exact_mod_cast b
    have single (i:Fin 16):5*w i<(∑j,w j):=by
     by_contra! h
     rw[←sum_singleton (f:=w) i,←castsum {i},tot]at h
     have big:Fintype.card U≤5*(fiber {i}).card:=by exact_mod_cast h
     have ne:(fiber {i}).Nonempty:=card_pos.mp (by omega)
     obtain ⟨u,hu⟩:=ne
     have e: g u=i:=by simpa [fiber] using (mem_filter.mp hu).2
     have hi:∀j∈({i}:Finset (Fin 16)),∀k∈({i}:Finset (Fin 16)),A j k=false:=by
      intro j hj k hk;rw[mem_singleton.mp hj,mem_singleton.mp hk];exact diag _
     obtain ⟨S,ss,pay⟩:=SparseExpansion.sparse_of_large_twins H htri _ (iid {i} hi) (by rwa[Set.ncard_coe_finset]) u (by
       intro v hv
       have ev:g v=i:=mem_singleton.mp (mem_filter.mp hv).2
       ext z;change (A (g v) (g z)=true) ↔ A (g u) (g z)=true
       rw[ev,e])
     exact (not_lt_of_ge pay) (bad S ss)
    have gain (I:Finset (Fin 16))(a:∀i∈I,∀j∈I,A i j=false)(nz:0<(∑i∈I,w i)):
        23*(∑i∈I,w i)+2*(∑i,w i)<25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),w j):=by
     rw[←castsum I]at nz
     have ne:(fiber I).Nonempty:=card_pos.mp (by exact_mod_cast nz)
     let J:=univ.filter (fun j=>∃i∈I,A i j=true)
     have ex:=ErdosExactR4Helpers26.expansion H bad hsmall (fiber I) ne (iid I a)
     have hood:({x:U|∃y∈fiber I,H.Adj y x}:Set U).ncard≤(fiber J).card:=by
      rw[←Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro x ⟨y,hy,ed⟩
      change x∈fiber J
      exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,g y,(mem_filter.mp hy).2,ed⟩⟩
     have b:23*(fiber I).card+2*Fintype.card U<25*(fiber J).card:=lt_of_lt_of_le ex (Nat.mul_le_mul_left 25 hood)
     change _<25*(∑j∈J,w j)
     rw[←castsum I,tot,←castsum J];exact_mod_cast b
    have bip (I:Finset (Fin 16)):3*(∑i,w i)^2<50*(∑i,∑j,if A i j=true∧(i∈I↔j∈I) then w i*w j else 0):=by
     let B : Fin 16→ Fin 16→ Prop:=fun i j=>A i j=true∧(i∈I↔j∈I)
     have sumEq:=pairNat g B
     have ec:=cutCount H (fiber I)
     have ee:(∑u:U,(univ.filter (fun v:U=>B (g u) (g v))).card)= (∑u:U,(univ.filter (fun v:U=>H.Adj u v∧(u∈fiber I↔v∈fiber I))).card)
       :=by
       apply sum_congr rfl;intro u _;congr 1;ext v;simp [B,H,D,fiber]
     -- Compare the doubled induced edge count with the summed fibre products.
     have pe: (∑i:Fin 16,∑j:Fin 16,if B i j then (univ.filter (fun v:U=>g v=i)).card*(univ.filter (fun v:U=>g v=j)).card else 0)
       =2*((H.induce (fiber I:Set U)).edgeSet.ncard+(H.induce (((fiber I)ᶜ:Finset U):Set U)).edgeSet.ncard):=sumEq.symm.trans (ee.trans ec)
     have hard:3*(Fintype.card U)^2<100*((H.induce (fiber I:Set U)).edgeSet.ncard+(H.induce (((fiber I)ᶜ:Finset U):Set U)).edgeSet.ncard):=by
      by_contra! h
      obtain ⟨S,ss,pay⟩:=HostKnownBip29.anyBroadCut H htri (fiber I) h
      exact (not_lt_of_ge pay) (bad (S:Set U) (by rw[Set.ncard_coe_finset,ss];omega))
     rw[tot]
     have rr:3*((Fintype.card U:ℝ))^2<100*((((H.induce (fiber I:Set U)).edgeSet.ncard:ℕ):ℝ)+((H.induce (((fiber I)ᶜ:Finset U):Set U)).edgeSet.ncard:ℝ)):=by exact_mod_cast hard
     have pr: (∑i:Fin 16,∑j:Fin 16,if B i j then w i*w j else 0)
       =2*((((H.induce (fiber I:Set U)).edgeSet.ncard:ℕ):ℝ)+((H.induce (((fiber I)ᶜ:Finset U):Set U)).edgeSet.ncard:ℝ)):=by
      dsimp only[w];exact_mod_cast pe
     change _<50*(∑i,∑j,if B i j then w i*w j else 0)
     rw[pr];linarith
    have edit (C:Fin 16→ Fin 5):(∑i,w i)^2<1000*(∑i,∑j,if A i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then w i*w j else 0):=by
     let B:Fin 16→ Fin 16→ Prop:=fun i j=>A i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false
     have pe:=pairNat g B
     have hard:(Fintype.card U)^2<1000*(∑u:U,(univ.filter (fun v:U=>B (g u) (g v))).card):=by
      by_contra! h
      obtain ⟨T,ts,c⟩:=HostKnownEdit29.fullPentagon2000 H htri (fun u=>C (g u)) (by simpa [B,H,D] using h)
      exact (not_lt_of_ge c) (bad (T:Set U) (by rw[Set.ncard_coe_finset,ts];omega))
     rw[pe]at hard;rw[tot]
     change _<1000*(∑i,∑j,if B i j then w i*w j else 0)
     dsimp only[w];exact_mod_cast hard
    have pent (e:Fin 5→ Fin 16)(cy:∀i j,A (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val)):
        20*(∑i∈univ.image e,w i)<17*(∑i,w i):=by
     by_contra! h
     rw[←castsum (univ.image e),tot]at h
     have hb:17*Fintype.card U≤20*(fiber (univ.image e)).card:=by exact_mod_cast h
     let O:Finset U:=(fiber (univ.image e))ᶜ
     have cot:O.card+(fiber (univ.image e)).card=Fintype.card U:=by
      dsimp only[O];rw[card_compl];exact Nat.sub_add_cancel (card_le_univ _)
     have price:20*O.card≤3*Fintype.card U:=by omega
     let em:SimpleGraph.Hom H D:=⟨g,fun h=>h⟩
     obtain ⟨T,ts,c⟩:=HostKnownPent29.hostPentagonFifteen H D htri dtri em e
       (fun i j=>by change (A (e i) (e j)=true) ↔ _;rw[cy]) O price (by
        intro u hu
        have uh:u∈fiber (univ.image e):=by simpa only[O,mem_compl,not_not] using hu
        have m:g u∈univ.image e:=by simpa [fiber] using uh
        obtain ⟨i,_,ei⟩:=mem_image.mp m
        refine ⟨i,?_⟩
        change g u=e i
        exact ei.symm)
     exact (not_lt_of_ge c) (bad (T:Set U) (by rw[Set.ncard_coe_finset,ts];omega))
    obtain ⟨x,box,mass,pay⟩ := cert (fun i=>(univ.filter (fun v:U=>g v=i)).card) (fun i=>by dsimp only[w];positivity) (by rwa[tot]) indep single gain bip edit pent
    rw[tot]at mass pay
    obtain ⟨T,ts,c⟩:=physical H g A (fun u v h=>h) x box mass pay
    exact (not_lt_of_ge c) (bad (T:Set U) (by rw[Set.ncard_coe_finset,ts];omega))
 intro V _ G f mp
 obtain ⟨S,hs,hc⟩:=all (Fintype.card V) V f rfl
 let J:=S.toFinset
 have jcard:J.card=S.ncard:=by simp[J,←Set.ncard_coe_finset]
 obtain ⟨T,sub,sz⟩:=exists_subset_card_eq (show Fintype.card V/2≤ J.card by omega)
 have incl:(T:Set V)⊆S:=by
  intro v hv
  exact Set.mem_toFinset.mp (sub hv)
 have c1:2*(G.induce (T:Set V)).edgeSet.ncard≤2*((D.comap f).induce (T:Set V)).edgeSet.ncard:=by
  rw[ErdosExactR4Helpers26.two_mul_induce_edgeSet_ncard,ErdosExactR4Helpers26.two_mul_induce_edgeSet_ncard]
  apply sum_le_sum;intro u _
  apply card_le_card
  intro v vm
  exact mem_filter.mpr ⟨(mem_filter.mp vm).1,mp u v (mem_filter.mp vm).2⟩
 have c2:2*((D.comap f).induce (T:Set V)).edgeSet.ncard≤2*((D.comap f).induce (J:Set V)).edgeSet.ncard:=by
  rw[ErdosExactR4Helpers26.two_mul_induce_edgeSet_ncard,ErdosExactR4Helpers26.two_mul_induce_edgeSet_ncard]
  exact (sum_le_sum (s:=T) fun i _=>card_le_card (filter_subset_filter ((D.comap f).Adj i) sub)).trans
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>Nat.zero_le _))
 have jeq:(J:Set V)=S:=Set.coe_toFinset S
 rw[jeq]at c2
 exact ⟨T,sz,by omega⟩
end HostProfile

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1.H4 := by
 intro h1 h2 h3 h4 k hk V _ G f mp
 classical
 fin_cases k
 · let A : Fin 16→ Fin 16→ Bool := fun a b => (492965294296508373217442844192527373811458377953217361373274666945111713920:ℕ).testBit (16*a.val+b.val)
   refine HostProfile.sufficient A ?_ ?_ ?_ (h1 ⟨0,by decide⟩) V G f ?_
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · intro a b e
     have eq : ∀i j : Fin 16,A i j=((((((#[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279] : Array ℕ))[i.val]?).getD 0)).testBit j.val):=by decide +kernel
     rw[eq];exact mp a b e
 · let A : Fin 16→ Fin 16→ Bool := fun a b => (24104484443830981994050301288622520188417432352930476091506988:ℕ).testBit (16*a.val+b.val)
   refine HostProfile.sufficient A ?_ ?_ ?_ (h2 ⟨0,by decide⟩) V G f ?_
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · intro a b e
     have eq : ∀i j : Fin 16,A i j=((((((#[300,312,593,579,1158,3587,3340,2832,4291,4268,4208,4320,3840] : Array ℕ))[i.val]?).getD 0)).testBit j.val):=by decide +kernel
     rw[eq];exact mp a b e
 · let A : Fin 16→ Fin 16→ Bool := fun a b => (13766181404300089093125581363369225626767482593026213474013474:ℕ).testBit (16*a.val+b.val)
   refine HostProfile.sufficient A ?_ ?_ ?_ (h2 ⟨1,by decide⟩) V G f ?_
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · intro a b e
     have eq : ∀i j : Fin 16,A i j=((((((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193] : Array ℕ))[i.val]?).getD 0)).testBit j.val):=by decide +kernel
     rw[eq];exact mp a b e
 · let A : Fin 16→ Fin 16→ Bool := fun a b => (638054868756712336066844489696981581257816798500881659779379900736:ℕ).testBit (16*a.val+b.val)
   refine HostProfile.sufficient A ?_ ?_ ?_ (h3 ⟨0,by decide⟩) V G f ?_
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · intro a b e
     have eq : ∀i j : Fin 16,A i j=((((((#[12608,10432,12576,10400,1920,1100,547,4122,2069,14416,14384,1802,1669,1551] : Array ℕ))[i.val]?).getD 0)).testBit j.val):=by decide +kernel
     rw[eq];exact mp a b e
 · let A : Fin 16→ Fin 16→ Bool := fun a b => (25917996237770830745727268232735929587709079606112851241363061248:ℕ).testBit (16*a.val+b.val)
   refine HostProfile.sufficient A ?_ ?_ ?_ (h3 ⟨1,by decide⟩) V G f ?_
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · intro a b e
     have eq : ∀i j : Fin 16,A i j=((((((#[14848,14592,13824,13568,10432,9408,4656,4400,650,325,2092,1043,207,63] : Array ℕ))[i.val]?).getD 0)).testBit j.val):=by decide +kernel
     rw[eq];exact mp a b e
 · exact False.elim (hk rfl)
 · let A : Fin 16→ Fin 16→ Bool := fun a b => (495896305252124411960750784723577285240625317027126158827008:ℕ).testBit (16*a.val+b.val)
   refine HostProfile.sufficient A ?_ ?_ ?_ (h2 ⟨2,by decide⟩) V G f ?_
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · intro a b e
     have eq : ∀i j : Fin 16,A i j=((((((#[7680,7424,6784,5168,2632,2376,4272,1348,674,277,139,55,79] : Array ℕ))[i.val]?).getD 0)).testBit j.val):=by decide +kernel
     rw[eq];exact mp a b e
 · let A : Fin 16→ Fin 16→ Bool := fun a b => (395465742523787125467609304374561151387253424145991769005568:ℕ).testBit (16*a.val+b.val)
   refine HostProfile.sufficient A ?_ ?_ ?_ (h2 ⟨3,by decide⟩) V G f ?_
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · intro a b e
     have eq : ∀i j : Fin 16,A i j=((((((#[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63] : Array ℕ))[i.val]?).getD 0)).testBit j.val):=by decide +kernel
     rw[eq];exact mp a b e
 · let A : Fin 16→ Fin 16→ Bool := fun a b => (1436748186441067893016239713513336827104321502477029120:ℕ).testBit (16*a.val+b.val)
   refine HostProfile.sufficient A ?_ ?_ ?_ (h4 ⟨0,by decide⟩) V G f ?_
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · intro a b e
     have eq : ∀i j : Fin 16,A i j=((((((#[3840,3232,3168,2704,1352,774,660,330,177,105,23,15] : Array ℕ))[i.val]?).getD 0)).testBit j.val):=by decide +kernel
     rw[eq];exact mp a b e
 · let A : Fin 16→ Fin 16→ Bool := fun a b => (2969278802855626770604514395060568079294436093861039872:ℕ).testBit (16*a.val+b.val)
   refine HostProfile.sufficient A ?_ ?_ ?_ (h4 ⟨1,by decide⟩) V G f ?_
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · intro a b e
     have eq : ∀i j : Fin 16,A i j=((((((#[3840,3712,3392,3264,2848,1232,556,298,149,83,47,31] : Array ℕ))[i.val]?).getD 0)).testBit j.val):=by decide +kernel
     rw[eq];exact mp a b e
 · let A : Fin 16→ Fin 16→ Bool := fun a b => (2969448342442469867143160740544115360813115678977428992:ℕ).testBit (16*a.val+b.val)
   refine HostProfile.sufficient A ?_ ?_ ?_ (h4 ⟨2,by decide⟩) V G f ?_
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · intro a b e
     have eq : ∀i j : Fin 16,A i j=((((((#[3584,3392,2720,2496,2464,1108,554,1052,538,325,163,31] : Array ℕ))[i.val]?).getD 0)).testBit j.val):=by decide +kernel
     rw[eq];exact mp a b e
 · let A : Fin 16→ Fin 16→ Bool := fun a b => (2291629611410712814847153949808441924564025263737688751365265255858048:ℕ).testBit (16*a.val+b.val)
   refine HostProfile.sufficient A ?_ ?_ ?_ (h4 ⟨3,by decide⟩) V G f ?_
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · intro a b e
     have eq : ∀i j : Fin 16,A i j=((((((#[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85] : Array ℕ))[i.val]?).getD 0)).testBit j.val):=by decide +kernel
     rw[eq];exact mp a b e
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2
