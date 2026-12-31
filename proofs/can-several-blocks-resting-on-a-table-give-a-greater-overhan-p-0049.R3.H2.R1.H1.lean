import OMAReductions.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3_H2_R1

-- Credit: @bigdegenenergy

open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049 Finset in
theorem OMA.solution : OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3_H2_R1.H1 :=
  fun N _ s ⟨hv, F, P, nn, edge, force, moment⟩ ⟨b, base, only⟩ => by
  have hl i : 1 < s.layer i + 1 := Nat.succ_lt_succ (hv.1 i).1
  have active i (h : F i none ≠ 0) : i = b := only i (edge i none h).1
  let q := P b none
  have hq : q ≤ 0 := (edge b none fun h0 => by
    have h := force b
    have bottom j : F b (some j) = 0 :=
      by_contra fun h => (hl j).ne <| base.symm.trans (edge _ _ h).1
    simp [bottom, h0] at h
    linarith [sum_nonneg (s := univ) fun j _ => nn j (some b)]).2.2
  have hm : q ∈ Set.Icc (q - 1/2) (q + 1/2) := by norm_num
  have k i : F i none * P i none = F i none * q := by
    by_cases h : F i none = 0 <;> simp [h]
    rw [active i h]
  exact ⟨⟨Fin.cons q s.x, Fin.cons 1 fun i => s.layer i + 1⟩,
    ⟨⟨Fin.cases ⟨le_rfl, N.succ_pos⟩ fun j => ⟨Nat.succ_pos _, Nat.succ_le_succ (hv.1 j).2⟩,
      Fin.cases (Fin.cases (fun h => (h rfl).elim) fun j _ e => absurd e (hl j).ne)
        fun i => Fin.cases (fun _ e => absurd e (hl i).ne') fun j h e =>
          hv.2 i j (h <| congrArg _ ·) (Nat.succ.inj e)⟩,
      Fin.cons (fun j => j.elim (1 + ∑ i, F i none) 0) fun i j => j.elim 0 (F i ∘ finSuccEquiv N),
      Fin.cons (fun _ => q) fun i j => j.elim q (P i ∘ finSuccEquiv N),
      Fin.cases (Option.forall.2 ⟨add_nonneg zero_le_one (sum_nonneg fun _ _ => nn _ _), fun _ => le_rfl⟩)
        fun i => Option.forall.2 ⟨le_rfl, fun j => nn _ _⟩,
      Fin.cases (Option.forall.2 ⟨fun _ => ⟨rfl, hm, hq⟩, fun _ h => (h rfl).elim⟩)
        fun a => Option.forall.2 ⟨fun h => (h rfl).elim, Fin.cases
          (fun h => by obtain rfl := active a h; exact ⟨congrArg (· + 1) base, (edge _ none h).2.1, hm⟩)
          fun j h => (edge a (some j) h).imp (congrArg (· + 1)) id⟩,
      Fin.cases (by simp [Fin.sum_univ_succ]) fun a => by simpa [Fin.sum_univ_succ] using force a,
      Fin.cases (by simp [Fin.sum_univ_succ, k, ← sum_mul, add_mul])
        fun a => by simpa [Fin.sum_univ_succ] using moment a⟩,
    ⟨0, rfl, Fin.cases (fun _ => rfl) fun j e => absurd e (hl j).ne'⟩,
    sup'_le _ _ fun i _ => le_sup'_of_le _ (mem_univ i.succ) le_rfl⟩
