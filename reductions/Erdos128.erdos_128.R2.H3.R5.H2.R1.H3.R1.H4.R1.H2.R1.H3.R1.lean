import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib
/-!
# H9 stationary weighted regions, corresponding to the exact all-weight proof
The original thirteen-site real-weight statement is reduced to two
mathematically meaningful types of profiles in a minimum-order finite
counterexample on the same host. Either a site of zero occupancy has
neighbour mass at most 2/25, or every site has neighbour mass at least
2/25 and every nonempty independent set obeys the hereditary Hall
surplus inequality (including sets of zero load). No external
certificate assumption or unmerged imported dependency.
The integer blowup and closed-box compactness transfer then gives the
original real-weight target, even on the boundary of the simplex.
Credit @damred for the terminal roster and hereditary/weighted work,
@planet-poler-egion for the merged expansion parent #402645;
large-twin and finite rounding ingredients as credited in the
original OMA reductions. This is a decomposition into the two
stationary profile types, not unrestricted #128.
-/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
open Finset SimpleGraph
def H1 : Prop :=
 let A := fun i j:Fin 13=>((#[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63]:Array ℕ)[i.val]?.getD 0).testBit j.val
 ∀w:Fin 13→ℝ,(∀i,0≤ w i)→0<(∑i,w i)→
 (∀i,5*w i≤(∑j,w j))→
 (∀I:Finset (Fin 13),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)≤2*(∑i,w i))→
 (∃i:Fin 13,w i=0 ∧ 25*(∑j∈univ.filter (fun j=> A i j=true),w j)≤2*(∑j,w j))→
 ∃s:Fin 13→ℝ,(∀i,0≤ s i∧s i≤ w i)∧(∑i,s i)=(∑i,w i)/2∧
 25*(∑i,∑j,if A i j then s i*s j else 0)≤(∑i,w i)^2

def H2 : Prop :=
 let A := fun i j:Fin 13=>((#[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63]:Array ℕ)[i.val]?.getD 0).testBit j.val
 ∀w:Fin 13→ℝ,(∀i,0≤ w i)→0<(∑i,w i)→
 (∀i,5*w i≤(∑j,w j))→
 (∀I:Finset (Fin 13),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)≤2*(∑i,w i))→
 (∀i:Fin 13,2*(∑j,w j)≤25*(∑j∈univ.filter (fun j=> A i j=true),w j))→
 (∀I:Finset (Fin 13),I.Nonempty→(∀i∈I,∀j∈I,A i j=false)→
  23*(∑i∈I,w i)+2*(∑i,w i)≤25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),w j))→
 ∃s:Fin 13→ℝ,(∀i,0≤ s i∧s i≤ w i)∧(∑i,s i)=(∑i,w i)/2∧
 25*(∑i,∑j,if A i j then s i*s j else 0)≤(∑i,w i)^2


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
    (n:ℚ) (by exact_mod_cast (show 0< n by omega)) (by exact_mod_cast hi)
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

namespace HostProfile13
open Finset SimpleGraph
theorem pullcard {V:Type}[Fintype V] (f:V→ Fin 13)(I:Finset (Fin 13)):
 (univ.filter (fun v=> f v∈I)).card=∑i∈I,(univ.filter (fun v=> f v=i)).card:=by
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
 (f:V→ Fin 13)(A:Fin 13→ Fin 13→ Bool)(map:∀u v,G.Adj u v → A (f u) (f v)=true)
 (x:Fin 13→ℝ)
 (box:∀i,0≤ x i ∧ x i≤((univ.filter (fun v=> f v=i)).card:ℝ))
 (mass:(∑i,x i)=(Fintype.card V:ℝ)/2)
 (pay:25*(∑i,∑j,if A i j then x i*x j else 0)≤(Fintype.card V:ℝ)^2):
 ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 let w (i:Fin 13):ℝ:=((univ.filter (fun v=> f v=i)).card:ℝ)
 let p (i:Fin 13):ℝ:=x i/w i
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
 have gather (r:Fin 13→ℝ): (∑v:V,r (f v))=∑i,w i*r i:=by
  calc
   _=∑v:V,∑i:Fin 13,if f v=i then r i else 0:=by simp
   _=∑i:Fin 13,∑v:V,if f v=i then r i else 0:=sum_comm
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
    _=∑u:V,∑j:Fin 13,w j*(if A (f u) j then p (f u)*p j else 0):=by
     apply sum_congr rfl;intro u _;exact gather (fun j=> if A (f u) j then p (f u)*p j else 0)
    _=∑i:Fin 13,w i*(∑j:Fin 13,w j*(if A i j then p i*p j else 0)):=gather (fun i=>∑j:Fin 13,w j*(if A i j then p i*p j else 0))
    _=_:=by
     simp only[mul_sum];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
     cases h:A i j
     · simp
     · simp
       calc
        _=(w i*p i)*(w j*p j):=by ring
        _=x i*x j:=by rw[pr,pr]
  rw[en]at cmp;linarith
 obtain ⟨S,sz,h⟩:=ErdosRealRounding.round_to G (fun v=> p (f v)) ((Fintype.card V:ℝ)^2/50)
   (by positivity) (fun v=>⟨p0 _,p1 _⟩) (by linarith only[totalp]) bound
 refine ⟨S,sz,?_⟩
 have rr:50*((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤(Fintype.card V:ℝ)^2:=by linarith only[h]
 exact_mod_cast rr

theorem sufficient (A:Fin 13→ Fin 13→ Bool)
 (diag:∀i,A i i=false)(sy:∀i j,A i j=A j i)
 (tri:∀i j k,A i j=true→ A i k=true→ A j k=false)
 (cert:∀a:Fin 13→ℕ, let w:Fin 13→ℝ:=fun i=> a i;
   (∀i,0≤ w i)→0<(∑i,w i)→
   (∀I:Finset (Fin 13),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)<2*(∑i,w i))→
   (∀i,5*w i<(∑j,w j))→
   (∀I:Finset (Fin 13),(∀i∈I,∀j∈I,A i j=false)→0<(∑i∈I,w i)→
       23*(∑i∈I,w i)+2*(∑i,w i)<25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),w j))→
   ∃x:Fin 13→ℝ,(∀i,0≤ x i ∧ x i≤ w i)∧(∑i,x i)=(∑i,w i)/2∧
      25*(∑i,∑j,if A i j then x i*x j else 0)≤(∑i,w i)^2):
 ∀ (V:Type)[Fintype V](G:SimpleGraph V)(f:V→ Fin 13),
 (∀u v,G.Adj u v→ A (f u) (f v)=true)→
 ∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 let D:SimpleGraph (Fin 13):={Adj:=fun i j=> A i j=true,symm:=⟨fun i j h=>(sy j i).trans h⟩,loopless:=⟨fun i e=> Bool.false_ne_true ((diag i).symm.trans e)⟩}
 have all (n:ℕ):∀(U:Type)[Fintype U](g:U→ Fin 13),Fintype.card U=n→
      ∃S:Set U,2*S.ncard+1≥Fintype.card U∧50*((D.comap g).induce S).edgeSet.ncard≤(Fintype.card U)^2:=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    intro U _ g sz
    by_contra ng
    let H:=D.comap g
    have bad : ∀S:Set U,2*S.ncard+1≥Fintype.card U →50*(H.induce S).edgeSet.ncard>(Fintype.card U)^2:=by
     intro S hs;exact lt_of_not_ge (fun cheap=> ng ⟨S,hs,cheap⟩)
    have hsmall : ∀R:Finset U,R.card< Fintype.card U→∃T:Finset U,T⊆R∧2*T.card+1≥R.card∧50*(H.induce (T:Set U)).edgeSet.ncard≤ R.card^2:=by
     intro R hr
     apply ErdosExactR4Helpers26.lift_half
     exact ih R.card (hr.trans_eq sz) (R:Set U) (fun u=> g u.1) (Fintype.card_coe R)
    have htri:H.CliqueFree 3:=by
     intro S hs;obtain ⟨a,b,c,ab,ac,bc,_⟩:=is3Clique_iff.mp hs
     exact Bool.false_ne_true ((tri _ _ _ ab ac).symm.trans bc)
    let fiber (I:Finset (Fin 13)):=univ.filter (fun v:U=> g v∈I)
    let w (i:Fin 13):ℝ:=((univ.filter (fun v:U=> g v=i)).card:ℝ)
    have castsum (I:Finset (Fin 13)) : ((fiber I).card:ℝ)=∑i∈I,w i:=by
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
    have hnat:0< Fintype.card U:=by exact_mod_cast hn
    have iid (I:Finset (Fin 13))(a:∀i∈I,∀j∈I,A i j=false):H.IsIndepSet (fiber I:Set U):=by
     intro u hu v hv _ ad
     exact Bool.false_ne_true ((a _ (mem_filter.mp hu).2 _ (mem_filter.mp hv).2).symm.trans ad)
    have indep (I:Finset (Fin 13))(a:∀i∈I,∀j∈I,A i j=false):5*(∑i∈I,w i)<2*(∑i,w i):=by
     have b:=ErdosExactR4Helpers26.five_mul_indep_lt_two_mul_card H htri bad _ (iid I a)
     rw[Set.ncard_coe_finset]at b
     rw[←castsum I,tot];exact_mod_cast b
    have single (i:Fin 13):5*w i<(∑j,w j):=by
     by_contra! h
     rw[←sum_singleton (f:=w) i,←castsum {i},tot]at h
     have big:Fintype.card U≤5*(fiber {i}).card:=by exact_mod_cast h
     have ne:(fiber {i}).Nonempty:=card_pos.mp (by omega)
     obtain ⟨u,hu⟩:=ne
     have e: g u=i:=by simpa [fiber] using (mem_filter.mp hu).2
     have hi:∀j∈({i}:Finset (Fin 13)),∀k∈({i}:Finset (Fin 13)),A j k=false:=by
      intro j hj k hk;rw[mem_singleton.mp hj,mem_singleton.mp hk];exact diag _
     obtain ⟨S,ss,pay⟩:=SparseExpansion.sparse_of_large_twins H htri _ (iid {i} hi) (by rwa[Set.ncard_coe_finset]) u (by
       intro v hv
       have ev:g v=i:=mem_singleton.mp (mem_filter.mp hv).2
       ext z;change (A (g v) (g z)=true) ↔ A (g u) (g z)=true
       rw[ev,e])
     exact (not_lt_of_ge pay) (bad S ss)
    have gain (I:Finset (Fin 13))(a:∀i∈I,∀j∈I,A i j=false)(nz:0<(∑i∈I,w i)):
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
    obtain ⟨x,box,mass,pay⟩ := cert (fun i=>(univ.filter (fun v:U=> g v=i)).card) (fun i=> by dsimp only[w];positivity) (by rwa[tot]) indep single gain
    rw[tot]at mass pay
    obtain ⟨T,ts,c⟩:=physical H g A (fun u v h=> h) x box mass pay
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
  exact (sum_le_sum (s:=T) fun i _=> card_le_card (filter_subset_filter ((D.comap f).Adj i) sub)).trans
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=> Nat.zero_le _))
 have jeq:(J:Set V)=S:=Set.coe_toFinset S
 rw[jeq]at c2
 exact ⟨T,sz,by omega⟩
end HostProfile13

namespace WeightedFromFiniteLemma29
open Finset SimpleGraph Set Filter
open scoped Topology
variable {m:ℕ}
lemma sumTend {u:ℕ→ Fin m→ℝ}{w:Fin m→ℝ}(h:Tendsto u atTop (𝓝 w)):
 Tendsto (fun k=>∑i,u k i) atTop (𝓝 (∑i,w i)):=
 tendsto_finsetSum _ (fun i _=> tendsto_pi_nhds.mp h i)
lemma energyTend (A:Fin m→ Fin m→ Bool){u:ℕ→ Fin m→ℝ}{w:Fin m→ℝ}(h:Tendsto u atTop (𝓝 w)):
 Tendsto (fun k=>∑i,∑j,if A i j then u k i*u k j else 0) atTop
  (𝓝 (∑i,∑j,if A i j then w i*w j else 0)):=by
 apply tendsto_finsetSum;intro i _;apply tendsto_finsetSum;intro j _
 cases e:A i j
 · simp
 · simp only[if_true];exact (tendsto_pi_nhds.mp h i).mul (tendsto_pi_nhds.mp h j)
lemma integerWeights (A:Fin m→ Fin m→ Bool)(diag:∀i,A i i=false)(sy:∀i j,A i j=A j i)
 (all:∀ (V:Type)[Fintype V](G:SimpleGraph V)(f:V→ Fin m),(∀u v,G.Adj u v→ A (f u) (f v)=true)→
  ∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2)
 (b:Fin m→ℕ):
 ∃x:Fin m→ℝ,(∀i,0≤ x i∧x i≤(b i:ℝ))∧(∑i,x i)=(∑i,(b i:ℝ))/2∧
 25*(∑i,∑j,if A i j then x i*x j else 0)≤(∑i,(b i:ℝ))^2:=by
 classical
 let C:=Σi:Fin m,Fin (2*b i)
 let D:SimpleGraph (Fin m):={Adj:=fun i j=> A i j=true,symm:=⟨fun i j h=>(sy j i).trans h⟩,loopless:=⟨fun i e=> Bool.false_ne_true ((diag i).symm.trans e)⟩}
 let G:SimpleGraph C:=D.comap Sigma.fst
 obtain ⟨T,sz,cost⟩:=all C G Sigma.fst (fun u v h=> h)
 let flag (v:C):ℝ:=if v∈T then 1 else 0
 let z (i:Fin m):ℝ:=∑j:Fin (2*b i),flag ⟨i,j⟩
 let x (i:Fin m):ℝ:=z i/2
 have zb (i:Fin m):0≤ z i∧z i≤2*(b i:ℝ):=by
  constructor
  · apply sum_nonneg;intro j _;dsimp only[flag];split <;> norm_num
  · calc
    _≤∑_j:Fin (2*b i),(1:ℝ):=by apply sum_le_sum;intro j _;dsimp only[flag];split <;> norm_num
    _=_:=by simp
 have cnt:Fintype.card C=2*∑i,b i:=by simp [C,Fintype.card_sigma,mul_sum]
 have za:(∑i,z i)=∑v:C,flag v:=(Fintype.sum_sigma flag).symm
 have fs:(∑v:C,flag v)=(T.card:ℝ):=by simp[flag]
 have sc:T.card=∑i,b i:=by rw[cnt]at sz;omega
 have hsum:(∑i,z i)=∑i,(b i:ℝ):=by rw[za,fs,sc,Nat.cast_sum]
 have eq:(∑u:C,∑v:C,if G.Adj u v then flag u*flag v else 0)=2*((G.induce (T:Set C)).edgeSet.ncard:ℝ):=by
  have p:=ErdosCycleFrame.two_mul_induce_edgeSet_ncard G T
  have q: (2:ℝ)*((G.induce (T:Set C)).edgeSet.ncard:ℝ)=((∑u∈T,(T.filter (G.Adj u)).card:ℕ):ℝ):=by exact_mod_cast p
  rw[q,Nat.cast_sum]
  have h (u:C):((T.filter (G.Adj u)).card:ℝ)=∑v∈T,if G.Adj u v then (1:ℝ) else 0:=by
   rw[Finset.card_filter,Nat.cast_sum];apply sum_congr rfl;intro v _;by_cases e:G.Adj u v <;> simp[e]
  simp_rw[h]
  have item (u v:C):(if G.Adj u v then flag u*flag v else 0)=if u∈T then if v∈T then if G.Adj u v then (1:ℝ)else 0 else 0 else 0:=by
   dsimp only[flag];split_ifs <;> norm_num
  simp_rw[item];simp
 have lump:(∑i:Fin m,∑j:Fin m,if A i j then z i*z j else 0)=∑u:C,∑v:C,if G.Adj u v then flag u*flag v else 0:=by
  rw[Fintype.sum_sigma]
  apply sum_congr rfl;intro i _
  rw[show (∑u:Fin (2*b i),∑v:C,if G.Adj ⟨i,u⟩ v then flag ⟨i,u⟩*flag v else 0) = ∑u:Fin (2*b i),∑k:Fin m,∑v:Fin (2*b k),if A i k then flag ⟨i,u⟩*flag ⟨k,v⟩ else 0 from sum_congr rfl (fun u _=> by rw[Fintype.sum_sigma];rfl)]
  -- Switch the sums over j and u, evaluating the chosen pair.
  rw[sum_comm]
  apply sum_congr rfl;intro k _
  by_cases e:A i k=true
  · simp only[e,if_true,z];rw[Finset.sum_mul];apply sum_congr rfl;intro u _;rw[Finset.mul_sum]
  · have h:A i k=false:=Bool.eq_false_of_not_eq_true e
    simp[h]
 have pay:25*(∑i:Fin m,∑j:Fin m,if A i j then x i*x j else 0)≤(∑i,(b i:ℝ))^2:=by
  have scale:(∑i:Fin m,∑j:Fin m,if A i j then x i*x j else 0)=1/4*(∑i:Fin m,∑j:Fin m,if A i j then z i*z j else 0):=by
   rw[Finset.mul_sum];apply sum_congr rfl;intro i _;rw[Finset.mul_sum];apply sum_congr rfl;intro j _
   by_cases e:A i j=true
   · simp[e,x];ring
   · have h:=Bool.eq_false_of_not_eq_true e;simp[h]
  rw[scale,lump,eq]
  have q:50*((G.induce (T:Set C)).edgeSet.ncard:ℝ)≤(Fintype.card C:ℝ)^2:=by exact_mod_cast cost
  have n:(Fintype.card C:ℝ)=2*(∑i,(b i:ℝ)):=by rw[cnt];simp
  rw[n]at q; nlinarith only[q]
 refine ⟨x,fun i=>⟨by dsimp only[x];linarith [(zb i).1],by dsimp only[x];linarith [(zb i).2]⟩,?_ ,pay⟩
 dsimp only[x];rw[←Finset.sum_div,hsum]
set_option maxHeartbeats 15000000 in
lemma realWeights (A:Fin m→ Fin m→ Bool)(diag:∀i,A i i=false)(sy:∀i j,A i j=A j i)
 (all:∀ (V:Type)[Fintype V](G:SimpleGraph V)(f:V→ Fin m),(∀u v,G.Adj u v→ A (f u) (f v)=true)→
  ∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2)
 (w:Fin m→ℝ)(hw:∀i,0≤ w i):
 ∃x:Fin m→ℝ,(∀i,0≤ x i∧x i≤ w i)∧(∑i,x i)=(∑i,w i)/2∧
 25*(∑i,∑j,if A i j then x i*x j else 0)≤(∑i,w i)^2:=by
 classical
 let b (k:ℕ)(i:Fin m):ℕ:=⌊w i*(k:ℝ)⌋₊
 let u (k:ℕ)(i:Fin m):ℝ:=(b k i:ℝ)/(k:ℝ)
 have h:Tendsto u atTop (𝓝 w):=by
  apply tendsto_pi_nhds.mpr;intro i
  exact (tendsto_nat_floor_mul_div_atTop (hw i)).comp tendsto_natCast_atTop_atTop
 have bound (k:ℕ)(i:Fin m):u k i≤ w i:=by
  by_cases hk:k=0
  · simp[hk,u,hw]
  · have kp:0<(k:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hk
    exact (div_le_iff₀ kp).mpr (Nat.floor_le (mul_nonneg (hw i) kp.le))
 have sol (k:ℕ):∃x:Fin m→ℝ,(∀i,0≤ x i∧x i≤ u k i)∧(∑i,x i)=(∑i,u k i)/2∧
   25*(∑i,∑j,if A i j then x i*x j else 0)≤(∑i,u k i)^2:=by
  obtain ⟨x,bd,sz,pay⟩:=integerWeights A diag sy all (b k)
  let c:ℝ:=(k:ℝ)⁻¹
  have cn:0≤ c:=by positivity
  have eq (i:Fin m):u k i=c*(b k i:ℝ):=div_eq_inv_mul _ _
  refine ⟨fun i=> c*x i,fun i=>⟨mul_nonneg cn (bd i).1,by rw[eq];exact mul_le_mul_of_nonneg_left (bd i).2 cn⟩,?_,?_⟩
  · simp_rw[eq,←Finset.mul_sum,sz];ring
  · have e:(∑i:Fin m,∑j:Fin m,if A i j then (c*x i)*(c*x j) else 0)=c^2*(∑i:Fin m,∑j:Fin m,if A i j then x i*x j else 0):=by
     rw[Finset.mul_sum];apply sum_congr rfl;intro i _;rw[Finset.mul_sum];apply sum_congr rfl;intro j _
     by_cases h:A i j=true
     · simp[h];ring
     · have h':A i j=false:=Bool.eq_false_of_not_eq_true h;simp[h']
    rw[e];simp_rw[eq,←Finset.mul_sum,mul_pow]
    calc
     _=c^2*(25*(∑i:Fin m,∑j:Fin m,if A i j then x i*x j else 0)):=by ring
     _≤ _:=mul_le_mul_of_nonneg_left pay (sq_nonneg c)
 choose x cap sz cost using sol
 have hx (k):x k∈Icc (0:Fin m→ℝ) w:=⟨fun i=>(cap k i).1,fun i=>((cap k i).2.trans (bound k i))⟩
 obtain ⟨v,hv,φ,inc,lim⟩:=(isCompact_Icc (a:=(0:Fin m→ℝ)) (b:=w)).tendsto_subseq hx
 have hu:=h.comp inc.tendsto_atTop
 refine ⟨v,fun i=>⟨hv.1 i,hv.2 i⟩,?_,?_⟩
 · apply tendsto_nhds_unique (sumTend lim)
   convert (sumTend hu).div_const 2 using 1
   funext k;exact sz (φ k)
 · apply le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul (energyTend A lim)) ((sumTend hu).pow 2)
   intro k;exact cost (φ k)
end WeightedFromFiniteLemma29

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
 intro low full w hcap mass zero expansion
 classical
 let A : Fin 13→ Fin 13→ Bool := fun i j=>((#[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63]:Array ℕ)[i.val]?.getD 0).testBit j.val
 have diag:∀i,A i i=false:=by decide +kernel
 have sy:∀i j,A i j=A j i:=by decide +kernel
 have tri:∀i j k,A i j=true→ A i k=true→ A j k=false:=by decide +kernel
 have finite:∀ (V:Type)[Fintype V](G:SimpleGraph V)(f:V→ Fin 13),
   (∀u v,G.Adj u v→ A (f u) (f v)=true)→
   ∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
  apply HostProfile13.sufficient A diag sy tri
  intro b v nn pos indep single gain
  have n:(∀i,0≤ v i):=nn
  have hpos:0<(∑i,v i):=pos
  have sc:(∀i,5*v i≤(∑j,v j)):=fun i=>(single i).le
  have ic:(∀I:Finset (Fin 13),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,v i)≤2*(∑i,v i)):=fun I h=>(indep I h).le
  by_cases deficit:∃i:Fin 13,25*(∑j∈univ.filter (fun j=> A i j=true),v j)<2*(∑j,v j)
  · obtain ⟨i,hi⟩:=deficit
    have vi:v i=0:=by
     by_contra hn
     have hp:0< v i:=lt_of_le_of_ne (n i) (Ne.symm hn)
     have ind:∀j∈({i}:Finset (Fin 13)),∀k∈({i}:Finset (Fin 13)),A j k=false:=by
      intro j hj k hk;rw[mem_singleton.mp hj,mem_singleton.mp hk];exact diag _
     have q:=gain {i} ind (by simpa using hp)
     simp only[Finset.sum_singleton,Finset.mem_singleton,exists_eq_left]at q
     change 23*v i+2*(∑j,v j)<25*(∑j∈univ.filter (fun j=> A i j=true),v j)at q
     linarith
    exact low v n hpos sc ic ⟨i,vi,hi.le⟩
  · have deg:∀i:Fin 13,2*(∑j,v j)≤25*(∑j∈univ.filter (fun j=> A i j=true),v j):=by
     intro i;exact le_of_not_gt (fun h=> deficit ⟨i,h⟩)
    have gs:∀I:Finset (Fin 13),I.Nonempty→(∀i∈I,∀j∈I,A i j=false)→
       23*(∑i∈I,v i)+2*(∑i,v i)≤25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),v j):=by
     intro I ne ind
     by_cases hp:0<(∑i∈I,v i)
     · exact (gain I ind hp).le
     · have z:(∑i∈I,v i)=0:=le_antisymm (le_of_not_gt hp) (sum_nonneg (fun i _=> n i))
       obtain ⟨i,hi⟩:=ne
       have sub:univ.filter (fun j=> A i j=true)⊆univ.filter (fun j=>∃k∈I,A k j=true):=by
        intro j hj;exact mem_filter.mpr ⟨mem_univ _,i,hi,(mem_filter.mp hj).2⟩
       have mon:=sum_le_sum_of_subset_of_nonneg sub (fun j _ _=> n j)
       have q:=deg i
       rw[z];linarith
    exact full v n hpos sc ic deg gs
 obtain ⟨s,bd,sz,pay⟩:=WeightedFromFiniteLemma29.realWeights A diag sy finite w (fun i=>(hcap i).1)
 rw[mass]at sz pay
 exact ⟨s,bd,sz,by simpa [A] using pay⟩
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
