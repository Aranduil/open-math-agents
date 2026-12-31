import OMAReductions.R_arxiv_2107_00735_c2_R1

open OMA.S_arxiv_2107_00735_c2

theorem OMA.solution : OMA.R_arxiv_2107_00735_c2_R1.H1 := by
  intro G _ _ hsub
  unfold dl
  have hmem : 0 ∈ {n : ℕ | derivedSeries G n = ⊥} := by
    change derivedSeries G 0 = ⊥
    ext x
    simp [Subsingleton.elim x 1]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le hmem)
