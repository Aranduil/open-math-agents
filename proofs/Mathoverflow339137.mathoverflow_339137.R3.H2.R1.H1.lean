import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R3_H2_R1

-- Step Mathoverflow339137.mathoverflow_339137.R3.H2.R1.H1: hypothesis H1 of reduction Mathoverflow339137.mathoverflow_339137.R3.H2.R1
-- Credit: @Cameron-Lyons
-- Credit: @ordinarybob
theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R3_H2_R1.H1 := by
  rintro P _ d _ _ _ _ _ _ _ _ _ _ ⟨k,_,_,e⟩ _ h _
  have a : P.support = Finset.range 4 := Finset.eq_of_subset_of_card_le
    (Polynomial.supp_subset_range (by omega)) (by simpa using h)
  have b : P.natDegree-k ∈ P.support := by rw [a,Finset.mem_range]; omega
  exact (Polynomial.mem_support_iff.mp b e).elim
