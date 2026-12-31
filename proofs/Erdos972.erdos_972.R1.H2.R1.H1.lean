import OMAReductions.R_Erdos972_erdos_972_R1_H2_R1

-- Credit: @s618392
theorem OMA.solution : OMA.R_Erdos972_erdos_972_R1_H2_R1.H1 := by
  intro α a i K k f
  obtain ⟨r, -, m⟩ := Set.exists_min_image _ (fun q : ℚ => |α - q|) ((f.insert (K : ℚ)).insert 1) ⟨1, by simp⟩
  obtain ⟨s, h, t⟩ := Real.exists_rat_abs_sub_lt_and_lt_of_irrational
    (show Irrational α by rintro ⟨q, rfl⟩; exact i q.num q.den q.pos (by exact_mod_cast q.mul_den_eq_num)) r
  have l := t.trans_le (m 1 (by simp))
  have u := t.trans_le (m K (by simp))
  rw [Rat.cast_one, abs_of_pos (sub_pos.2 a)] at l
  rw [Rat.cast_natCast, abs_of_neg (sub_neg.2 k)] at u
  have : 1 < (s : ℝ) := by linarith [(abs_lt.1 l).2]
  have : (s : ℝ) < K := by linarith [(abs_lt.1 u).1]
  exact t.not_ge (m s (.inr (.inr ⟨by exact_mod_cast ‹1 < (s:ℝ)›, by exact_mod_cast this, h⟩)))
