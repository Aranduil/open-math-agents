import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Sum the edge and common-neighbor counts over each cross-class subset. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G A C q T
  dsimp only
  intro hTF edges small hr hfill U hUC
  let r := q - A.card
  let w (x : V) := (A.filter (G.Adj x)).card
  let c (x : V) := (A.filter fun y => ∃ v, G.Adj x v ∧ G.Adj v y).card
  change 0 < r at hr
  change T * max r U.card + r * (∑ x ∈ U, c x) ≤ A.card * r * max r U.card
  by_cases hU : U.card ≤ r
  · have h := small hr hfill U hUC hU
    change T + (∑ x ∈ U, c x) ≤ A.card * r at h
    simpa only [max_eq_left hU, Nat.add_mul, Nat.mul_comm r (∑ x ∈ U, c x)] using
      Nat.mul_le_mul_right r h
  · have hUr : r ≤ U.card := by omega
    have hA : A.card ≤ q := by dsimp [r] at hr; omega
    have hq : q ≤ A.card + U.card := by dsimp [r] at hUr; omega
    have hedge := edges U hUC hA hq
    change T * U.card ≤ r * (∑ x ∈ U, w x) at hedge
    have hrow (x : V) : w x + c x ≤ A.card := by
      have hd : Disjoint (A.filter (G.Adj x))
          (A.filter fun y => ∃ v, G.Adj x v ∧ G.Adj v y) := by
        apply Finset.disjoint_left.mpr
        intro y hy hyC
        obtain ⟨v, hxv, hvy⟩ := (Finset.mem_filter.mp hyC).2
        exact (G.isIndepSet_neighborSet_of_triangleFree hTF x hxv
          (Finset.mem_filter.mp hy).2 hvy.ne) hvy
      rw [← Finset.card_union_of_disjoint hd]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset ..)
        (Finset.filter_subset ..))
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ U) => hrow x
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
    rw [max_eq_right hUr]
    calc
      _ ≤ r * (∑ x ∈ U, w x) + r * (∑ x ∈ U, c x) := Nat.add_le_add_right hedge _
      _ = r * ((∑ x ∈ U, w x) + ∑ x ∈ U, c x) := (Nat.mul_add ..).symm
      _ ≤ r * (U.card * A.card) := Nat.mul_le_mul_left r hsum
      _ = _ := by ac_rfl
