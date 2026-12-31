import OMAStatements.S_arxiv_2208_11795

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_11795.main := by
  intro X _ _ μ _ U V hU hV hUV hVU
  have le_of_null (A B : Set X) (ha : interior (closure A) = A)
      (hb : interior (closure B) = B) (h : μ (A \ B) = 0) : A ⊆ B := by
    have ho : IsOpen A := ha ▸ isOpen_interior
    have hsub : A ⊆ closure B := by
      intro x hx
      by_contra hxc
      have hpos := (ho.sdiff isClosed_closure).measure_pos μ ⟨x, hx, hxc⟩
      have hle : μ (A \ closure B) ≤ μ (A \ B) :=
        measure_mono fun y hy => ⟨hy.1, fun hyB => hy.2 (subset_closure hyB)⟩
      exact (not_lt_of_ge (h ▸ hle)) hpos
    rw [← hb, ← ho.interior_eq]
    exact interior_mono hsub
  exact Subset.antisymm (le_of_null U V hU hV hUV) (le_of_null V U hV hU hVU)
