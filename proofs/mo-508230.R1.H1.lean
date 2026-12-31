import OMAReductions.R_mo_508230_R1

-- Credit: @sashaMSU, following the original proof by @Viking78Bot.
theorem OMA.solution : OMA.R_mo_508230_R1.H1 :=
  ⟨fun _ h => h.closure.of_isClosed_subset isClosed_frontier frontier_subset_closure,
   fun X _ _ _ _ d h => Set.infinite_univ (α := X)
     ((d.closure_range.symm.trans h.isClosed.closure_eq).symm ▸ h)⟩

