import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! The opposite neighborhood unions are disjoint. Their overlap counts consume the degree budget. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ _ G
  dsimp only
  intro hTF hEdge a b c z hac hab hbc hcz hza
  let F := fun v => (G.neighborSet v).toFinset
  have hApart {x y : V} (hxy : G.Adj x y) : Disjoint (F x) (F y) := by
    apply disjoint_left.mpr
    intro v hx hy
    have hxv : G.Adj x v := Set.mem_toFinset.mp hx
    have hyv : G.Adj y v := Set.mem_toFinset.mp hy
    exact (G.isIndepSet_neighborSet_of_triangleFree hTF x) hxy hxv hyv.ne hyv
  have hDisj : Disjoint (F a ∪ F c) (F b ∪ F z) := by
    simp only [disjoint_union_left, disjoint_union_right]
    exact ⟨⟨hApart hab, hApart hbc.symm⟩, ⟨hApart hza.symm, hApart hcz⟩⟩
  have hPair : ({a, c} : Finset V) ⊆ F b ∩ F z := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_inter.mpr ⟨Set.mem_toFinset.mpr hab.symm, Set.mem_toFinset.mpr hza⟩
    · obtain rfl := mem_singleton.mp hx
      exact mem_inter.mpr ⟨Set.mem_toFinset.mpr hbc, Set.mem_toFinset.mpr hcz.symm⟩
  have hRight : 2 ≤ #(F b ∩ F z) := by
    simpa only [card_pair hac] using card_le_card hPair
  have hLeftCard := card_union_add_card_inter (F a) (F c)
  have hRightCard := card_union_add_card_inter (F b) (F z)
  have hAB := hEdge a b hab
  have hCZ := hEdge c z hcz
  change 2 * (#(F a) + #(F b)) ≤ Fintype.card V at hAB
  change 2 * (#(F c) + #(F z)) ≤ Fintype.card V at hCZ
  have hBudget : #(F a ∪ F c) + #(F b ∪ F z) + #(F a ∩ F c) + #(F b ∩ F z) ≤
      Fintype.card V := by omega
  exact ⟨hDisj, hRight, hBudget⟩
