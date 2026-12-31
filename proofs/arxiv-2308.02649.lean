import OMAStatements.S_arxiv_2308_02649

open OMA.S_arxiv_2308_02649

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02649.main := by
  intro n σ hσ i hi
  by_contra hne
  obtain ⟨q, h2⟩ : ∃ q, σ q = (σ i).rev := ⟨_, σ.apply_symm_apply _⟩
  have := (σ i).isLt
  have := i.isLt
  have := q.isLt
  have f1 : (σ i).rev ≠ σ i := by simp [Fin.ext_iff, Fin.val_rev]; omega
  have f2 : σ i.rev ≠ σ i := by simp [σ.injective.eq_iff, Fin.ext_iff, Fin.val_rev]; omega
  have f3 : σ i.rev ≠ (σ i).rev := by simp [Fin.ext_iff, Fin.val_rev]; omega
  obtain ⟨w, hw⟩ := hσ (fun k => if k = σ i then 1 else if k = (σ i).rev then -1 else 0)
    ⟨0, fun j _ => by dsimp only; split_ifs <;> simp_all [Fin.ext_iff, Fin.val_rev] <;> omega⟩
  have h1 := hw i hi
  have := (lt_or_ge (q : ℕ) n).imp (hw q) fun h => hw q.rev (by simp [Fin.val_rev]; omega)
  simp [act, h2, f1, f2, f3] at h1 this
  rcases this with h | h <;> split_ifs at h <;> omega
