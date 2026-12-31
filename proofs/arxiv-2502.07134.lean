import OMAStatements.S_arxiv_2502_07134

-- In each rotated coordinate, place the centre k/2 below the maximum.
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_07134.main := by
  intro k S
  constructor
  · intro h
    rcases S.eq_empty_or_nonempty with rfl|hs
    · exact ⟨0, by simp⟩
    obtain ⟨a,ha,A⟩ := S.exists_max_image (fun v => v.1 + v.2) hs
    obtain ⟨b,hb,B⟩ := S.exists_max_image (fun v => v.1 - v.2) hs
    refine ⟨(((a.1:ℝ)+a.2+(b.1-b.2)-k)/2, ((a.1:ℝ)+a.2-(b.1-b.2))/2),?_⟩
    intro v hv
    have ha' := (add_le_add (le_abs_self _) (le_abs_self _)).trans (h a ha v hv)
    have hb' := (add_le_add (le_abs_self _) (neg_le_abs _)).trans (h b hb v hv)
    specialize A v hv
    specialize B v hv
    dsimp at A B ⊢
    rify at A B ha' hb'
    simp only [abs_eq_max_neg,max_def]
    split_ifs <;> linarith
  · rintro ⟨c,hc⟩ v hv w hw
    apply Int.lt_add_one_iff.mp
    rify
    have h (x y z : ℝ) : |x-y| ≤ |x-z| + |y-z| := by
      rw [abs_sub_comm y z]
      exact abs_sub_le _ _ _
    linarith [h v.1 w.1 c.1,h v.2 w.2 c.2,hc v hv,hc w hw]
