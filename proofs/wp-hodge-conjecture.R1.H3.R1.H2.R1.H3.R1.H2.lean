import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1

-- Credit: @sashaMSU

private lemma somePair {s : ℕ} (r w : Fin (s+1) → Fin s → ℂ)
    (diag : ∀ i, dotProduct (w i) (r i) ≠ 0) :
    ∃ i j, i < j ∧ dotProduct (w j) (r i) ≠ 0 := by
  by_contra! h
  have li : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have he := congrArg (fun v => dotProduct v (r i)) hg
      rw [sum_dotProduct, zero_dotProduct, Finset.sum_eq_single i] at he
      · simpa [smul_dotProduct, diag i] using he
      · intro j _ hji
        rcases lt_or_gt_of_ne hji with hj | hj
        · simp [ih j hj]
        · simp [smul_dotProduct, h i j hj]
      · simp
  simpa [Module.finrank_pi] using li.fintype_card_le_finrank

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro s B C ε he
  let V := Fin (s+1) → Fin s → ℂ
  let ball (b : ℝ) : Set V := {v | ∀ i, v i ∈ Metric.closedBall 0 b}
  have compact (b) : IsCompact (ball b) :=
    isCompact_pi_infinite (s := fun _ : Fin (s+1) => Metric.closedBall (0 : Fin s → ℂ) b)
      fun _ => isCompact_closedBall _ _
  let f (i j : Fin (s+1)) (x : V × V) := ‖dotProduct (x.2 j) (x.1 i)‖
  have cf (i j) : Continuous (f i j) := by unfold f dotProduct; fun_prop
  have hc : IsClosed {x | ∀ i, ε ≤ f i i x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (cf i i)
  let U (a : Set.Ioi (0 : ℝ)) : Set (V × V) := {x | ∃ i j, i < j ∧ a.val < f i j x}
  have ho (a) : IsOpen (U a) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨i,j,hij,h⟩
    exact ⟨_, fun y hy => ⟨i,j,hij,hy⟩, isOpen_lt (continuous_const (y := a.val)) (cf i j), h⟩
  have hm : Antitone U := by
    rintro a b hab x ⟨i,j,hij,h⟩
    exact ⟨i,j,hij,lt_of_le_of_lt hab h⟩
  obtain ⟨a,ha⟩ := (((compact C).prod (compact B)).inter_right hc).elim_directed_cover U ho
    (by
      rintro x ⟨_,hx⟩
      obtain ⟨i,j,hij,h⟩ := somePair x.1 x.2 fun i => norm_pos_iff.mp (he.trans_le (hx i))
      obtain ⟨t,ht,ht'⟩ := exists_between (norm_pos_iff.mpr h)
      exact Set.mem_iUnion.mpr ⟨⟨t,ht⟩, i,j,hij,ht'⟩)
    (fun a b => ⟨min a b, hm (min_le_left _ _), hm (min_le_right _ _)⟩)
  refine ⟨a,a.property,?_⟩
  intro r w hr hw hd
  obtain ⟨i,j,hij,h⟩ := ha (show (r,w) ∈ _ from ⟨⟨by simpa [ball, Metric.mem_closedBall] using hr,
    by simpa [ball, Metric.mem_closedBall] using hw⟩, hd⟩)
  exact ⟨i,j,hij,h.le⟩
