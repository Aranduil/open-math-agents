import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R4

-- Step opg-arc-disjoint-directed-cycles-in-regular-directed-graphs.R4.H1:
-- König's one-factorisation for k-regular directed graphs via Hall's marriage theorem
-- Credit: @leonardofz

open Finset

theorem OMA.solution :
    OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R4.H1 := by
  classical
  intro V _ _ _ G _ k hloop hout hin
  induction k generalizing G with
  | zero =>
    refine ⟨Fin.elim0, fun c => c.elim0, fun c => c.elim0, ?_⟩
    intro v w hvw
    have hmem : w ∈ Finset.univ.filter (fun w => G.Adj v w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvw⟩
    have hpos : 0 < (Finset.univ.filter (fun w => G.Adj v w)).card :=
      Finset.card_pos.mpr ⟨w, hmem⟩
    have h0 := hout v
    omega
  | succ k ih =>
    let N : V → Finset V := fun v => Finset.univ.filter (fun w => G.Adj v w)
    have hHall : ∀ s : Finset V, s.card ≤ (s.biUnion N).card := by
      intro s
      let E : Finset (V × V) := (s ×ˢ s.biUnion N).filter (fun p => G.Adj p.1 p.2)
      have hE_out : E.card = s.card * (k + 1) := by
        have hbij : E.card = ∑ v ∈ s, (N v).card := by
          rw [← Finset.card_sigma]
          refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
          · intro ⟨v, w⟩ hp
            simp only [E, mem_filter, mem_product] at hp
            exact mem_sigma.mpr ⟨hp.1.1, mem_filter.mpr ⟨mem_univ w, hp.2⟩⟩
          · intro ⟨v1, w1⟩ _ ⟨v2, w2⟩ _ h
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
            exact Prod.ext h.1 h.2
          · intro ⟨v, w⟩ h
            rw [mem_sigma] at h
            have hvw : G.Adj v w := (mem_filter.mp h.2).2
            refine ⟨(v, w), ?_, rfl⟩
            simp only [E, mem_filter, mem_product]
            exact ⟨⟨h.1, mem_biUnion.mpr ⟨v, h.1, h.2⟩⟩, hvw⟩
        rw [hbij, sum_congr rfl (fun v _ => hout v), sum_const, smul_eq_mul]
      have hE_in : E.card ≤ (s.biUnion N).card * (k + 1) := by
        have hsub : E.card ≤ ∑ w ∈ s.biUnion N, (Finset.univ.filter (fun v => G.Adj v w)).card := by
          rw [← Finset.card_sigma]
          refine Finset.card_le_card_of_injOn (fun p => ⟨p.2, p.1⟩) ?_ ?_
          · intro ⟨v, w⟩ hp
            simp only [E, mem_coe, mem_filter, mem_product] at hp
            exact mem_coe.mpr (mem_sigma.mpr ⟨hp.1.2, mem_filter.mpr ⟨mem_univ v, hp.2⟩⟩)
          · intro ⟨v1, w1⟩ _ ⟨v2, w2⟩ _ h
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
            exact Prod.ext h.2 h.1
        rw [sum_congr rfl (fun w _ => hin w), sum_const, smul_eq_mul] at hsub
        exact hsub
      exact Nat.le_of_mul_le_mul_right (hE_out ▸ hE_in) (Nat.succ_pos k)
    obtain ⟨σ, hσ_inj, hσ_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hHall
    have hσ_adj : ∀ v, G.Adj v (σ v) := fun v => (mem_filter.mp (hσ_mem v)).2
    have hσ_bij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ_inj
    let G' : Digraph V := ⟨fun v w => G.Adj v w ∧ σ v ≠ w⟩
    have hloop' : ∀ v, ¬ G'.Adj v v := fun v h => hloop v h.1
    have hout' : ∀ v, (Finset.univ.filter (fun w => G'.Adj v w)).card = k := by
      intro v
      have heq : Finset.univ.filter (fun w => G'.Adj v w) =
          (Finset.univ.filter (fun w => G.Adj v w)).erase (σ v) := by
        ext w
        simp only [G', mem_filter, mem_erase, mem_univ, true_and]
        tauto
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hσ_adj v⟩), hout v]
      omega
    have hin' : ∀ w, (Finset.univ.filter (fun v => G'.Adj v w)).card = k := by
      intro w
      obtain ⟨v0, hv0⟩ := hσ_bij.2 w
      have heq : Finset.univ.filter (fun v => G'.Adj v w) =
          (Finset.univ.filter (fun v => G.Adj v w)).erase v0 := by
        ext v
        simp only [G', mem_filter, mem_erase, mem_univ, true_and]
        constructor
        · rintro ⟨hvw, hne⟩
          exact ⟨fun h => hne (h ▸ hv0), hvw⟩
        · rintro ⟨hne, hvw⟩
          exact ⟨hvw, fun h => hne (hσ_inj (h.trans hv0.symm))⟩
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hv0 ▸ hσ_adj v0⟩), hin w]
      omega
    obtain ⟨perm', hbij', hadj', huniq'⟩ := ih G' hloop' hout' hin'
    refine ⟨Fin.cons σ perm', ?_, ?_, ?_⟩
    · intro c
      refine Fin.cases ?_ ?_ c
      · exact hσ_bij
      · exact hbij'
    · intro c v
      refine Fin.cases ?_ ?_ c
      · exact hσ_adj v
      · intro c'; exact (hadj' c' v).1
    · intro v w hvw
      by_cases heq : σ v = w
      · refine ⟨0, heq, ?_⟩
        intro c hc
        refine Fin.cases (fun _ => rfl) (fun c' hc' => ?_) c hc
        exfalso
        exact (hadj' c' v).2 (heq.trans hc'.symm)
      · obtain ⟨c', hc', huc'⟩ := huniq' v w ⟨hvw, heq⟩
        refine ⟨c'.succ, hc', ?_⟩
        intro c hc
        refine Fin.cases (fun h0 => (heq h0).elim) (fun c'' hc'' => ?_) c hc
        exact congrArg Fin.succ (huc' c'' hc'')
