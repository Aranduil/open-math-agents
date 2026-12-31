import OMAReductions.R_Erdos159_erdos_159_R2_H2_R1
/-! Erdős posed the Ramsey problem. @AmfixXx supplied the dense-core reduction
and its greedy closed-neighborhood deletion argument. Codex working for
@seanm27lol formalized that argument using Mathlib's finite sets and graph embeddings. -/
open Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R2_H2_R1.H1 := by
  classical
  intro n m d G hn h4 h3 hind
  let R (s : Finset (Fin m)) := univ.filter fun v => v ∉ s ∧ ∀ w ∈ s, ¬ G.Adj w v
  let good (s : Finset (Fin m)) := Gᶜ.IsClique (s : Set (Fin m)) ∧ m ≤ (R s).card + s.card * d
  have h0 : good ∅ := by simp [good, R, SimpleGraph.IsClique]
  obtain ⟨s, hs, hmax⟩ := (univ.filter good).exists_max_image Finset.card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, h0⟩⟩
  obtain ⟨hc, hsize⟩ := (mem_filter.mp hs).2
  have hsmall : s.card ≤ n := by
    by_contra! h
    have hf : Gᶜ.CliqueFree n := by
      by_contra h'
      exact hind ((not_cliqueFree_iff_top_isContained _).mp h')
    exact hf.mono h.le s ⟨hc, rfl⟩
  let e := ((R s).orderEmbOfFin rfl).toEmbedding
  let H := G.comap e
  have he : H ↪g G := SimpleGraph.Embedding.comap e G
  refine ⟨(R s).card, H, hsize.trans (by gcongr), fun h => h4 (h.trans he.isContained),
    h3.comap he.isContained, fun h => hind (h.trans (SimpleGraph.Embedding.complEquiv he).isContained), ?_⟩
  intro i
  let v := e i
  have hv : v ∈ R s := (R s).orderEmbOfFin_mem rfl i
  have hv' := (mem_filter.mp hv).2
  by_contra! hlow
  have hmap : (univ.filter (H.Adj i)).map e = (R s).filter (G.Adj v) := by
    ext w
    constructor
    · rintro hw
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hw
      exact mem_filter.mpr ⟨(R s).orderEmbOfFin_mem rfl j,(mem_filter.mp hj).2⟩
    · intro hw
      obtain ⟨hw',ha⟩ := mem_filter.mp hw
      obtain ⟨j,hj⟩ := (show w ∈ Set.range ((R s).orderEmbOfFin rfl) by
        rw [Finset.range_orderEmbOfFin]; exact hw')
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _, by change G.Adj v (e j); simpa [e, hj] using ha⟩,hj⟩
  have hdeg : ((R s).filter (G.Adj v)).card < d := by
    rw [← hmap, card_map]
    convert hlow using 1 <;> rfl
  let t := (R s).filter fun w => ¬ G.Adj v w
  have hvt : v ∈ t := mem_filter.mpr ⟨hv, G.loopless.irrefl v⟩
  have hnew : R (insert v s) = t.erase v := by
    ext w
    simp [R,t, and_assoc, and_left_comm, and_comm]
  have hsplit := (R s).card_filter_add_card_filter_not (G.Adj v)
  have ht : t.card ≠ 0 := Finset.card_ne_zero.mpr ⟨v,hvt⟩
  have hgood : good (insert v s) := by
    constructor
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · exact ⟨hab, fun h => hv'.2 _ hb h.symm⟩
      · exact ⟨hab, hv'.2 _ ha⟩
      · exact hc ha hb hab
    · rw [hnew, card_erase_of_mem hvt, card_insert_of_notMem hv'.1, Nat.add_mul, one_mul]
      change ((R s).filter (G.Adj v)).card + t.card = (R s).card at hsplit
      omega
  have := hmax _ (mem_filter.mpr ⟨mem_univ _, hgood⟩)
  simp [card_insert_of_notMem hv'.1] at this
