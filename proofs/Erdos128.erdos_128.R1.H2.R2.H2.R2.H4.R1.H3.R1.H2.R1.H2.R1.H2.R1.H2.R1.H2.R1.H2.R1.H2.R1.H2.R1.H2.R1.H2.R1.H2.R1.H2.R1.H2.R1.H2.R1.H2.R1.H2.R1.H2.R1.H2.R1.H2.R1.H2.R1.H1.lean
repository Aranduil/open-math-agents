import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count edges incident to an independent neighborhood and bound the degree of each neighbor. -/

open scoped BigOperators Finset
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ m x
  dsimp only
  intro htf hmax
  let I := G.neighborFinset x
  let S := univ \ I
  let E := (G.induce (Set.univ \ G.neighborSet x)).edgeSet.ncard
  let d (y : V) := (G.neighborSet y).ncard
  change G.edgeSet.ncard ≤ E + d x*(m-d x)
  have hcoe : (↑S : Set V) = Set.univ \ G.neighborSet x := by
    ext y
    simp [S,I]
  have hdisj : Disjoint I S := disjoint_sdiff
  have hunion : I ∪ S = univ := union_sdiff_of_subset (subset_univ I)
  have hI : ∀ y ∈ I, ∀ z ∈ I, ¬ G.Adj y z := by
    intro y hy z hz hyz
    exact G.isIndepSet_neighborSet_of_triangleFree htf x
      ((G.mem_neighborFinset x y).mp hy) ((G.mem_neighborFinset x z).mp hz) (G.ne_of_adj hyz) hyz
  have hsymm : (∑ y ∈ S, #(I.filter (G.Adj y))) = ∑ y ∈ I, #(S.filter (G.Adj y)) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by simp only [G.adj_comm z y]
  have hfilter (y : V) : #(univ.filter (G.Adj y)) =
      #(I.filter (G.Adj y)) + #(S.filter (G.Adj y)) := by
    rw [← hunion, filter_union, card_union_of_disjoint
      (hdisj.mono (filter_subset _ _) (filter_subset _ _))]
  have hzero : (∑ y ∈ I, #(I.filter (G.Adj y))) = 0 := by
    apply sum_eq_zero
    intro y hy
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun z hz => hI y hy z hz
  have hfull : (∑ y : V, #(univ.filter (G.Adj y))) = 2*G.edgeSet.ncard := by
    rw [two_mul_edgeSet_ncard G]
    exact sum_congr rfl fun y _ => (ncard_neighborSet_eq_card_filter G y).symm
  have hpartition : 2*G.edgeSet.ncard = 2*(∑ y ∈ I, #(S.filter (G.Adj y)))+2*E := by
    rw [← hfull]
    simp_rw [hfilter]
    rw [← hunion, sum_union hdisj, sum_add_distrib, sum_add_distrib, hzero, zero_add,
      hsymm, ← two_mul_induce_edgeSet_ncard, hcoe]
    change _ = _ + 2*(G.induce (Set.univ \ G.neighborSet x)).edgeSet.ncard
    omega
  have hcap : (∑ y ∈ I, #(S.filter (G.Adj y))) ≤ d x*(m-d x) := by
    calc
      _ ≤ ∑ y ∈ I, d y := by
        apply sum_le_sum
        intro y _
        change _ ≤ (G.neighborSet y).ncard
        rw [ncard_neighborSet_eq_card_filter G y]
        exact card_le_card (filter_subset_filter _ (subset_univ S))
      _ ≤ ∑ _y ∈ I, (m-d x) := by
        apply sum_le_sum
        intro y hy
        have h := hmax x y ((G.mem_neighborFinset x y).mp hy)
        change d x + d y ≤ m at h
        omega
      _ = _ := by
        have hcard : #I = d x := by
          change #I = (G.neighborSet x).ncard
          rw [ncard_neighborSet_eq_card_filter G x]
          simp [I, G.neighborFinset_eq_filter]
        rw [sum_const, smul_eq_mul, hcard]
  omega
