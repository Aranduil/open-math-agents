import OMAReductions.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1
import Mathlib

-- Step ReedOmegaDeltaChi.reed_conjecture_-_6_-_2.R1.H1
-- Credit: @faddat

/-! De Bruijn-Erdős compactness for 5-colourings, from Mathlib's
`SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom`. -/

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1.H1 := by
  unfold OMA.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1.H1
  intro V G h
  classical
  have key : Nonempty (G →g (⊤ : SimpleGraph (Fin 5))) := by
    apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
    intro G' hfin
    let c := (h hfin.toFinset).some
    refine ⟨fun v => c ⟨v.1, by simpa using v.2⟩, ?_⟩
    intro v w hvw
    apply c.map_rel
    show G.Adj v.1 w.1
    exact G'.adj_sub hvw
  obtain ⟨f⟩ := key
  exact ⟨f⟩
