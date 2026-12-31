import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset

private lemma cycleGraph_four_isContained
    {V : Type} {G : SimpleGraph V} {u x w y : V}
    (hux : G.Adj u x) (hxw : G.Adj x w) (hwy : G.Adj w y) (hyu : G.Adj y u)
    (h1 : u ≠ x) (h2 : u ≠ w) (h3 : u ≠ y) (h4 : x ≠ w) (h5 : x ≠ y) (h6 : w ≠ y) :
    SimpleGraph.cycleGraph 4 ⊑ G := by
  refine ⟨⟨⟨![u, x, w, y], ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hij (by decide)
        | (dsimp; first | exact hux | exact hux.symm | exact hxw | exact hxw.symm | exact hwy | exact hwy.symm | exact hyu | exact hyu.symm)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    all_goals first
      | exact False.elim (h1 hij) | exact False.elim (h1 hij.symm)
      | exact False.elim (h2 hij) | exact False.elim (h2 hij.symm)
      | exact False.elim (h3 hij) | exact False.elim (h3 hij.symm)
      | exact False.elim (h4 hij) | exact False.elim (h4 hij.symm)
      | exact False.elim (h5 hij) | exact False.elim (h5 hij.symm)
      | exact False.elim (h6 hij) | exact False.elim (h6 hij.symm)

private lemma card_ge_fourteen_of_cubic_bipartite_c4_free
    {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hc : ∃ c : V → Bool, ∀ x y, G.Adj x y → c x ≠ c y)
    (hC4 : ¬ SimpleGraph.cycleGraph 4 ⊑ G) :
    14 ≤ Fintype.card V := by
  classical
  rcases hc with ⟨c, hc⟩
  have hcolor_ge : ∀ u : V, 7 ≤ (Finset.univ.filter (fun w => c w = c u)).card := by
    intro u
    let N : Finset V := G.neighborFinset u
    let M : V → Finset V := fun x => (G.neighborFinset x).erase u
    have hNcard : N.card = 3 := by
      simp [N, SimpleGraph.card_neighborFinset_eq_degree, hdeg u]
    have hMcard : ∀ x ∈ N, (M x).card = 2 := by
      intro x hx
      have hux : G.Adj u x := (SimpleGraph.mem_neighborFinset G u x).mp hx
      have huM : u ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x u).mpr hux.symm
      rw [Finset.card_erase_of_mem huM, SimpleGraph.card_neighborFinset_eq_degree, hdeg x]
    have hdisj : (N : Set V).PairwiseDisjoint M := by
      intro x hx y hy hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hwx hwy
      have hux : G.Adj u x := (SimpleGraph.mem_neighborFinset G u x).mp hx
      have huy : G.Adj u y := (SimpleGraph.mem_neighborFinset G u y).mp hy
      have hwu : w ≠ u := (Finset.mem_erase.mp hwx).1
      have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset G x w).mp (Finset.mem_erase.mp hwx).2
      have hyw : G.Adj y w := (SimpleGraph.mem_neighborFinset G y w).mp (Finset.mem_erase.mp hwy).2
      exact hC4 (cycleGraph_four_isContained hux hxw hyw.symm huy.symm
        hux.ne hwu.symm huy.ne hxw.ne hxy hyw.symm.ne)
    have hsub : insert u (N.biUnion M) ⊆ Finset.univ.filter (fun w => c w = c u) := by
      intro w hw
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ w, ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · rfl
      · rcases Finset.mem_biUnion.mp hw' with ⟨x, hx, hwx⟩
        have hux : G.Adj u x := (SimpleGraph.mem_neighborFinset G u x).mp hx
        have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset G x w).mp (Finset.mem_erase.mp hwx).2
        have h1 := hc u x hux
        have h2 := hc x w hxw
        cases hcu : c u <;> cases hcx : c x <;> cases hcw : c w <;> simp_all
    have hu_not_mem : u ∉ N.biUnion M := by
      intro hu
      rcases Finset.mem_biUnion.mp hu with ⟨x, _, hux⟩
      exact (Finset.mem_erase.mp hux).1 rfl
    have hcard_union : (insert u (N.biUnion M)).card = 7 := by
      rw [Finset.card_insert_of_notMem hu_not_mem, Finset.card_biUnion hdisj]
      have hsum : ∑ x ∈ N, (M x).card = ∑ _x ∈ N, 2 := Finset.sum_congr rfl hMcard
      rw [hsum, Finset.sum_const, smul_eq_mul, hNcard]
    calc
      7 = (insert u (N.biUnion M)).card := hcard_union.symm
      _ ≤ (Finset.univ.filter (fun w => c w = c u)).card := Finset.card_le_card hsub
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hNpos : 0 < (G.neighborFinset u₀).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg u₀]
    omega
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hNpos
  have huv : G.Adj u₀ v₀ := (SimpleGraph.mem_neighborFinset G u₀ v₀).mp hv₀
  have hne : c u₀ ≠ c v₀ := hc u₀ v₀ huv
  have hdisj_colors : Disjoint (Finset.univ.filter (fun w => c w = c u₀))
      (Finset.univ.filter (fun w => c w = c v₀)) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 : c w = c u₀ := (Finset.mem_filter.mp hw1).2
    have h2 : c w = c v₀ := (Finset.mem_filter.mp hw2).2
    exact hne (h1.symm.trans h2)
  have hle : (Finset.univ.filter (fun w => c w = c u₀) ∪
      Finset.univ.filter (fun w => c w = c v₀)).card ≤ (Finset.univ : Finset V).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj_colors, Finset.card_univ] at hle
  have h1 := hcolor_ge u₀
  have h2 := hcolor_ge v₀
  omega


theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ _ hle hdeg hc hC4
  exact False.elim (by
    have h14 := card_ge_fourteen_of_cubic_bipartite_c4_free G hdeg hc hC4
    omega)
