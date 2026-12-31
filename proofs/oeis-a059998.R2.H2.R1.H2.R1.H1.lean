import OMAReductions.R_oeis_a059998_R2_H2_R1_H2_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a059998_R2_H2_R1_H2_R1.H1 := λ n _ _ _ ↦ by
  refine (?_ : ∃ c ∈ [18149, 18133, 18131, 18121, 17987, 16759, 3, 14737, 83, 11779, 5009, 6337, 11171, 13], _).elim λ c h ↦ ⟨2 + n % 2, n - (2 + n % 2) - c, c, h.2⟩
  simp
  interval_cases n <;>
    (repeat first | left; norm_num; done | right) <;> norm_num
