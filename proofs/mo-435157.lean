import OMAStatements.S_mo_435157

-- Witness: the empty metric space. Every clause about points is vacuous, and
-- extending the empty map from the empty subset of Unit would produce a point of Empty.
theorem OMA.solution : type_of% @OMA.S_mo_435157.main := by
  refine ⟨Empty, inferInstance, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun A => A.nonempty.some.elim, ?_, ?_⟩
    · intro A
      exact A.nonempty.some.elim
    · intro x
      exact x.elim
  · infer_instance
  · intro x
    exact x.elim
  · intro h
    obtain ⟨g, -, -⟩ := h Unit (∅ : Set Unit) (fun a => a.2.elim) (fun a => a.2.elim)
    exact (g ()).elim
