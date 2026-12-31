import OMAReductions.R_opg_acyclic_edge_coloring_R2_H1_R1_H2_R1

-- Credit: @ordinarybob
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbff6cf57c4077a1532fe3047485462aeb3f54dc/proofs/opg-acyclic-edge-coloring.R2.H1.R1.H2.R1.H1.lean

open SimpleGraph Finset

theorem OMA.solution : OMA.R_opg_acyclic_edge_coloring_R2_H1_R1_H2_R1.H1 := by
  classical
  intro V _ G _ _ _ _ good S hS _ u v huv hbridge ⟨c, hprop, hacyc⟩
  let T : Finset (Sym2 V) := S.erase s(u, v)
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (T : Set (Sym2 V))
  have hHG : H ≤ G := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    exact mem_edgeFinset.mp (hS (mem_of_mem_erase hab.1))
  have hG_uv : G.Adj u v := mem_edgeFinset.mp (hS huv)
  have hnot_reach : ¬ H.Reachable u v := by
    intro hreach
    obtain ⟨pH, hpH_path⟩ := hreach.symm.exists_isPath
    let pG : G.Walk v u := pH.mapLe hHG
    have hpG_path : pG.IsPath := (Walk.isPath_mapLe hHG).mpr hpH_path
    have hpG_sub : ∀ e ∈ pG.edges, e ∈ T := by
      intro e he
      rw [Walk.edges_mapLe_eq_edges] at he
      have hsub : e ∈ H.edgeSet := Walk.edges_subset_edgeSet pH he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj] at hsub
        exact hsub.1
    have hnot_mem : s(u, v) ∉ pG.edges :=
      fun hm => (mem_erase.mp (hpG_sub _ hm)).1 rfl
    have hcyc : (Walk.cons hG_uv pG).IsCycle :=
      (Walk.cons_isCycle_iff pG hG_uv).mpr ⟨hpG_path, hnot_mem⟩
    have hcyc_sub : (Walk.cons hG_uv pG).edges.toFinset ⊆ S := by
      intro e he
      rw [List.mem_toFinset, Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact huv
      · exact mem_of_mem_erase (hpG_sub e he')
    have hcyc_uv : s(u, v) ∈ (Walk.cons hG_uv pG).edges.toFinset :=
      List.mem_toFinset.mpr (by rw [Walk.edges_cons]; exact List.mem_cons_self)
    exact hbridge ⟨u, Walk.cons hG_uv pG, hcyc, hcyc_sub, hcyc_uv⟩
  have exists_missing : ∀ w : V, ∃ i : Fin (G.maxDegree + 2),
      ∀ d ∈ T, w ∈ d → c d ≠ i := by
    intro w
    let used : Finset (Fin (G.maxDegree + 2)) :=
      (T.filter fun d => w ∈ d).image c
    have hsub_inc : T.filter (fun d => w ∈ d) ⊆ G.incidenceFinset w := by
      intro d hd
      rw [G.incidenceFinset_eq_filter]
      exact mem_filter.mpr ⟨hS (mem_of_mem_erase (mem_filter.mp hd).1), (mem_filter.mp hd).2⟩
    have hcard_lt : used.card < (univ : Finset (Fin (G.maxDegree + 2))).card := by
      rw [card_univ, Fintype.card_fin]
      calc
        used.card ≤ (T.filter fun d => w ∈ d).card := card_image_le
        _ ≤ (G.incidenceFinset w).card := card_le_card hsub_inc
        _ = G.degree w := G.card_incidenceFinset_eq_degree w
        _ ≤ G.maxDegree := G.degree_le_maxDegree w
        _ < G.maxDegree + 2 := by omega
    obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hcard_lt
    refine ⟨i, fun d hd hwd hcd => ?_⟩
    exact hi (mem_image.mpr ⟨d, mem_filter.mpr ⟨hd, hwd⟩, hcd⟩)
  obtain ⟨iu, hiu⟩ := exists_missing u
  obtain ⟨iv, hiv⟩ := exists_missing v
  let σ : Equiv.Perm (Fin (G.maxDegree + 2)) := Equiv.swap iu iv
  let inU : Sym2 V → Prop := fun e => ∀ x ∈ e, H.Reachable u x
  let c' : Sym2 V → Fin (G.maxDegree + 2) := fun e => if inU e then c e else σ (c e)
  have hT_to_H : ∀ {a b : V}, s(a, b) ∈ T → H.Adj a b := by
    intro a b hab
    have hG : G.Adj a b := mem_edgeFinset.mp (hS (mem_of_mem_erase hab))
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨hab, G.ne_of_adj hG⟩
  have hreach_mem : ∀ {e : Sym2 V}, e ∈ T → ∀ {x : V}, x ∈ e → (inU e ↔ H.Reachable u x) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := hT_to_H he
      intro x hx
      constructor
      · exact fun h => h x hx
      · intro hrx y hy
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
        · exact hrx
        · exact hrx.trans hab.reachable
        · exact hrx.trans hab.symm.reachable
        · exact hrx
  refine ⟨c', ⟨?_, ?_⟩, iu, ?_⟩
  · intro a b w hab haw hbw hTab hTaw
    have h1 : inU s(a, b) ↔ H.Reachable u a := hreach_mem hTab (Sym2.mem_mk_left a b)
    have h2 : inU s(a, w) ↔ H.Reachable u a := hreach_mem hTaw (Sym2.mem_mk_left a w)
    have hne : c s(a, b) ≠ c s(a, w) := hprop a b w hab haw hbw hTab hTaw
    by_cases hr : H.Reachable u a
    · simp only [c', if_pos (h1.mpr hr), if_pos (h2.mpr hr)]
      exact hne
    · simp only [c', if_neg (mt h1.mp hr), if_neg (mt h2.mp hr)]
      exact σ.injective.ne hne
  · intro x p hp hpT
    have hpH : ∀ e ∈ p.edges, e ∈ H.edgeSet := by
      intro e he
      have heT : e ∈ T := hpT (List.mem_toFinset.mpr he)
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet]
        exact hT_to_H heT
    have heq_inU : ∀ e ∈ p.edges.toFinset, inU e ↔ H.Reachable u x := by
      intro e he
      have heT : e ∈ T := hpT he
      induction e using Sym2.ind with
      | _ a b =>
        have ha : a ∈ p.support := p.fst_mem_support_of_mem_edges (List.mem_toFinset.mp he)
        have hxa : H.Reachable x a :=
          ⟨(p.transfer H hpH).takeUntil a (by rwa [Walk.support_transfer])⟩
        rw [hreach_mem heT (Sym2.mem_mk_left a b)]
        exact ⟨fun hua => hua.trans hxa.symm, fun hux => hux.trans hxa⟩
    by_cases hux : H.Reachable u x
    · have himg : p.edges.toFinset.image c' = p.edges.toFinset.image c := by
        refine Finset.image_congr fun e he => ?_
        simp only [c', if_pos ((heq_inU e he).mpr hux)]
      rw [himg]
      exact hacyc x p hp hpT
    · have himg : p.edges.toFinset.image c' = (p.edges.toFinset.image c).image σ := by
        rw [Finset.image_image]
        refine Finset.image_congr fun e he => ?_
        simp only [c', Function.comp_apply, if_neg (mt (heq_inU e he).mp hux)]
      rw [himg, card_image_of_injective _ σ.injective]
      exact hacyc x p hp hpT
  · intro d hd huvd
    rcases huvd with hud | hvd
    · have hin : inU d := (hreach_mem hd hud).mpr (SimpleGraph.Reachable.refl u)
      simp only [c', if_pos hin]
      exact hiu d hd hud
    · have hnin : ¬ inU d := mt (hreach_mem hd hvd).mp hnot_reach
      simp only [c', if_neg hnin]
      intro hceq
      have hciv : c d = iv := σ.injective (hceq.trans (Equiv.swap_apply_right iu iv).symm)
      exact hiv d hd hvd hciv
