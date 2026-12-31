import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1

-- Credit: @sashaMSU

open Module Finset in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro T _ r g hg V _ N
  let K (u : ℕ → T) (S : Finset ℕ) : Submodule ℂ V :=
    { carrier := {p | ∀ j ∈ S, g p.val (u j) = 0}
      zero_mem' := by simp
      add_mem' := by
        intro p q hp hq j hj
        simp [hp j hj, hq j hj]
      smul_mem' := by
        intro c p hp j hj
        simp [hp j hj] }
  have build (n : ℕ) : ∃ u : ℕ → T, ∀ S ⊆ range n, K u S ≠ ⊥ →
      finrank ℂ (K u S) + S.card ≤ finrank ℂ V := by
    induction n with
    | zero =>
      refine ⟨fun _ => Classical.arbitrary T, ?_⟩
      intro S h _
      have : S = ∅ := by simpa using h
      simpa [this] using (K (fun _ => Classical.arbitrary T) S).finrank_le
    | succ n ih =>
      obtain ⟨u,hu⟩ := ih
      let F := (range n).powerset.filter fun S => K u S ≠ ⊥
      have ex (S : F) : ∃ p ∈ K u S.val, p ≠ 0 :=
        Submodule.exists_mem_ne_zero_of_ne_bot (mem_filter.mp S.property).2
      choose p hp hn using ex
      have hz : g (∏ S : F, (p S).val) ≠ 0 := by
        rw [← map_zero g]
        apply hg.ne
        exact prod_ne_zero_iff.mpr fun S _ h => hn S (Subtype.ext h)
      obtain ⟨t,ht⟩ := Function.ne_iff.mp hz
      rw [map_prod, Finset.prod_apply, Pi.zero_apply, prod_ne_zero_iff] at ht
      let v := Function.update u n t
      refine ⟨v, ?_⟩
      intro S hS hne
      let R := S.erase n
      have hR : R ⊆ range n := by
        intro j hj
        obtain ⟨hjn,hj⟩ := mem_erase.mp hj
        have := mem_range.mp (hS hj)
        exact mem_range.mpr (by omega)
      have le : K v S ≤ K u R := by
        intro q hq j hj
        obtain ⟨hjn,hj⟩ := mem_erase.mp hj
        simpa [v, Function.update_of_ne hjn] using hq j hj
      have nr : K u R ≠ ⊥ := fun h => hne (bot_unique (le.trans_eq h))
      have bound := hu R hR nr
      by_cases h : n ∈ S
      · let a : F := ⟨R,mem_filter.mpr ⟨mem_powerset.mpr hR,nr⟩⟩
        have lt : K v S < K u R := by
          refine lt_of_le_not_ge le fun he => ht a (mem_univ _) ?_
          simpa [v] using he (hp a) n h
        have := Submodule.finrank_lt_finrank_of_lt lt
        have hc : R.card + 1 = S.card := card_erase_add_one h
        omega
      · have hc : R = S := erase_eq_of_notMem h
        have := Submodule.finrank_mono le
        rw [show R.card = S.card from congrArg Finset.card hc] at bound
        omega
  obtain ⟨u,hu⟩ := build N
  refine ⟨u, ?_⟩
  intro S hs hc p hp
  by_contra! h
  have hn : K u S ≠ ⊥ := by
    intro he
    have hm : p ∈ K u S := h
    exact hp (Submodule.mem_bot ℂ |>.mp (he ▸ hm))
  have hl := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hn)
  have := hu S hs hn
  omega
