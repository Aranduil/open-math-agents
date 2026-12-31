import OMAReductions.R_oeis_a341883_R1

-- Credit: @mattdax (AI-assisted).

-- Finite base range of OEIS A341883: every odd number 3..101 is a sum of three of the
-- first ten terms 1,3,5,7,13,17,31,35,41,43 of A339506 (the diagonal generation i i).

open OMA.S_oeis_a341883

theorem OMA.solution : OMA.R_oeis_a341883_R1.H1 := by
  let v := ![1,3,5,7,13,17,31,35,41,43]
  have e : ∀ i : Fin 10, generation i i = v i := by decide +kernel
  have p : ∀ n : Fin 50, ∃ i j k : Fin 10, v i + v j + v k = 2*(n.val+1)+1 := by
    decide +kernel
  rintro (_|n) h u
  · omega
  obtain ⟨i,j,k,w⟩ := p ⟨n, by omega⟩
  exact ⟨i,j,k,by rwa [e,e,e]⟩
