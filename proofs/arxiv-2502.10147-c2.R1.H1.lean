import OMAReductions.R_arxiv_2502_10147_c2_R1

open OMA.S_arxiv_2502_10147_c2

theorem OMA.solution : OMA.R_arxiv_2502_10147_c2_R1.H1 := by
  intro n G k hn source target
  by_cases h0 : n = 0
  · subst h0
    have heq : source = target := by
      ext v
      exact Fin.elim0 v
    rw [heq]
  · have h1 : n = 1 := by omega
    subst h1
    by_cases hsame : source 0 = target 0
    · have heq : source = target := by
        ext v
        have hv : v = 0 := Subsingleton.elim v 0
        rw [hv, hsame]
      rw [heq]
    · apply Relation.ReflTransGen.single
      refine ⟨source 0, target 0, hsame, ⟨0, Or.inl rfl⟩, fun v => ?_⟩
      have hv : v = 0 := Subsingleton.elim v 0
      subst hv
      constructor
      · intro _
        simp [Equiv.swap_apply_left]
      · intro hnot
        exact absurd ⟨Or.inl rfl, SimpleGraph.Reachable.refl _⟩ hnot
