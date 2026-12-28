import OMAReductions.R_Erdos50_erdos_50_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H2_R2.H1 := by
  intro q h0 h1 hd
  have e : (q : ℝ) = q.num / q.den := by exact_mod_cast q.num_div_den.symm
  have := q.den_pos
  rw [e, div_pos_iff_of_pos_right (by positivity)] at h0
  rw [e, div_lt_one (by positivity)] at h1
  rw [e]
  generalize q.num = n at *
  generalize q.den = d at *
  norm_cast at h0 h1
  interval_cases d <;> interval_cases n
  · exact ⟨2, two_pos, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num [show Nat.totient 6 = 2 by decide]⟩
  · exact ⟨3, three_pos, by norm_num [Nat.totient_prime Nat.prime_three]⟩
