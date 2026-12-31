import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R3_H2_R1

-- Step TotalColoringConjecture.total_coloring_conjecture.R1.H3.R3.H2.R1.H2: hypothesis H2 of reduction TotalColoringConjecture.total_coloring_conjecture.R1.H3.R3.H2.R1
-- Credit: @doncan-orozco
-- With no vertices there are no edges, so any colouring is a total colouring.

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R3_H2_R1.H2 := by
  intro V _ _ G _ D hV _ _ _
  have : IsEmpty V := not_nonempty_iff.mp hV
  refine ⟨fun _ => ⟨0, by omega⟩, fun u => isEmptyElim u, fun e => ?_, fun v => isEmptyElim v⟩
  exact Sym2.ind (f := fun _ => _) (fun a _ => isEmptyElim a) e.1
