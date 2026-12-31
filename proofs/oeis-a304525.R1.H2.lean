import OMAReductions.R_oeis_a304525_R1

-- Step oeis-a304525.R1.H2: hypothesis H2 of reduction oeis-a304525.R1
-- Credit: @charlesbreeze

open Finset in
theorem OMA.solution : OMA.R_oeis_a304525_R1.H2 := by
  classical
  intro X _ _ F d hsep hsparse
  have key : ∀ S : Finset X, ∃ f : X → Fin (4 * d + 1), ∀ t ∈ F,
      t.1.1 ∈ S → t.1.2 ∈ S → t.2.1 ∈ S → t.2.2 ∈ S →
        f t.1.1 ≠ f t.1.2 ∨ f t.2.1 ≠ f t.2.2 := by
    intro S
    induction S using strongInduction with
    | _ S ih =>
      obtain rfl | hS := S.eq_empty_or_nonempty
      · exact ⟨fun _ => 0, by simp⟩
      let V : (X × X) × (X × X) → Finset X := fun t => {t.1.1, t.1.2, t.2.1, t.2.2}
      let E := F.filter fun t => t.1.1 ∈ S ∧ t.1.2 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S
      obtain ⟨x, hx, hd⟩ : ∃ x ∈ S, (E.filter fun t => x ∈ V t).card ≤ 4 * d := by
        by_contra! h
        have := card_mul_le_card_mul (fun x t => x ∈ V t) (s := S) (t := E) (n := 4) h
          fun t _ => (card_le_card fun x hx => (mem_filter.1 hx).2).trans card_le_four
        nlinarith [show E.card ≤ d * S.card from hsparse S, hS.card_pos]
      obtain ⟨f, hf⟩ := ih _ (erase_ssubset hx)
      let g : (X × X) × (X × X) → Fin (4 * d + 1) := fun t =>
        f (if x = t.1.1 then t.1.2 else if x = t.1.2 then t.1.1 else
          if x = t.2.1 then t.2.2 else t.2.1)
      obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card (t := univ)
        (((card_image_le (f := g)).trans hd).trans_lt (by simp))
      refine ⟨Function.update f x c, fun t ht h1 h2 h3 h4 => ?_⟩
      have ⟨h5, h6⟩ := hsep t ht
      have := hf t ht
      have : x ∈ V t → c ≠ g t := fun hxt e => hc <| e ▸ mem_image_of_mem g
        (by simp [E, ht, h1, h2, h3, h4, hxt])
      simp only [V, g, mem_insert, mem_singleton] at this
      grind [Function.update_apply]
  simpa using key univ
