import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

/-! The common neighbors have no edges to either opposite neighborhood. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  classical
  intro V _ _ G hTF a c
  dsimp only
  let F := fun v => (G.neighborSet v).toFinset
  let I := F a ∩ F c
  let L := F a ∪ F c
  have hN (v x y : V) (hx : x ∈ F v) (hy : y ∈ F v) : ¬ G.Adj x y :=
    fun hxy => G.isIndepSet_neighborSet_of_triangleFree hTF v
      (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy) hxy.ne hxy
  have hIL {x y : V} (hx : x ∈ I) (hy : y ∈ L) : ¬ G.Adj x y := by
    rcases mem_union.mp hy with hy | hy
    · exact hN a x y (mem_inter.mp hx).1 hy
    · exact hN c x y (mem_inter.mp hx).2 hy
  have hSubset (e : Sym2 V) (B : Finset V)
      (h : #(e.toFinset ∩ (univ \ B)) = 0) : e.toFinset ⊆ B := by
    intro x hx
    by_contra hn
    have hm : x ∈ e.toFinset ∩ (univ \ B) :=
      mem_inter.mpr ⟨hx, mem_sdiff.mpr ⟨mem_univ _, hn⟩⟩
    simp [card_eq_zero.mp h] at hm
  have hEnds (x y : V) (S : Finset V) (h : s(x, y).toFinset ⊆ S) :
      x ∈ S ∧ y ∈ S :=
    ⟨h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)),
      h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y))⟩
  constructor
  · intro A hA B
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨heG, hB, hC⟩ := mem_filter.mp he
    have hIn : e.toFinset ⊆ A := by
      intro x hx
      rcases mem_union.mp (hSubset e (A ∪ B) hC hx) with ha | hb
      · exact ha
      · have hm := mem_inter.mpr ⟨hx, hb⟩
        simp [card_eq_zero.mp hB] at hm
    induction e using Sym2.inductionOn with
    | hf x y =>
      have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp heG
      obtain ⟨hx, hy⟩ := hEnds x y A hIn
      simp only [mem_insert, mem_singleton] at hA
      rcases hA with rfl | rfl | rfl
      · exact hN a x y (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy
      · exact hN a x y hx hy hxy
      · exact hN c x y hx hy hxy
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨heG, hB, hC⟩ := mem_filter.mp he
    have hIn : e.toFinset ⊆ L := by
      intro x hx
      rcases mem_union.mp (hSubset e (I ∪ (L \ I)) hC hx) with hi | hl
      · exact mem_union_left _ (mem_inter.mp hi).1
      · exact (mem_sdiff.mp hl).1
    induction e using Sym2.inductionOn with
    | hf x y =>
      have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp heG
      obtain ⟨hx, hy⟩ := hEnds x y L hIn
      by_cases hxi : x ∈ I
      · exact hIL hxi hy hxy
      by_cases hyi : y ∈ I
      · exact hIL hyi hx hxy.symm
      have heB : s(x, y).toFinset ⊆ L \ I := by
        simp only [Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff]
        exact ⟨mem_sdiff.mpr ⟨hx, hxi⟩, mem_sdiff.mpr ⟨hy, hyi⟩⟩
      rw [inter_eq_left.mpr heB, Sym2.toFinset_mk_eq, card_pair hxy.ne] at hB
      omega
