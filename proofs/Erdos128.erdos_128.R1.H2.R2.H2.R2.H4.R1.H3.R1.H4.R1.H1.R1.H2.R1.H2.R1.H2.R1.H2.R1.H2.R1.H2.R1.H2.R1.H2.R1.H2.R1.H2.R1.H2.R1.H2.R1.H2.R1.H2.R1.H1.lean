import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Extend each subset to the full quota and use disjointness of edges and pairs with a common neighbor. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G A B q T
  dsimp only
  intro hTF bound hr hfill U hUB hU
  obtain ⟨W, hUW, hWB, hW⟩ := Finset.exists_subsuperset_card_eq hUB hU hfill
  have hA : A.card ≤ q := by omega
  have hq : q ≤ A.card + W.card := by omega
  have hT := bound W hWB hA hq
  rw [hW, Nat.mul_comm T] at hT
  have hedge : T ≤ ∑ x ∈ W, (A.filter (G.Adj x)).card :=
    Nat.le_of_mul_le_mul_left hT hr
  let C (x : V) := A.filter (fun y => ∃ v, G.Adj x v ∧ G.Adj v y)
  have hrow (x : V) : (A.filter (G.Adj x)).card + (C x).card ≤ A.card := by
    have hd : Disjoint (A.filter (G.Adj x)) (C x) := by
      apply Finset.disjoint_left.mpr
      intro y hy hyC
      obtain ⟨v, hxv, hvy⟩ := (Finset.mem_filter.mp hyC).2
      have hxy := (Finset.mem_filter.mp hy).2
      exact (G.isIndepSet_neighborSet_of_triangleFree hTF x hxv hxy hvy.ne) hvy
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..))
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ W) => hrow x
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hW] at hsum
  have hsub : ∑ x ∈ U, (C x).card ≤ ∑ x ∈ W, (C x).card :=
    Finset.sum_le_sum_of_subset hUW
  rw [Nat.mul_comm] at hsum
  exact (Nat.add_le_add hedge hsub).trans hsum
