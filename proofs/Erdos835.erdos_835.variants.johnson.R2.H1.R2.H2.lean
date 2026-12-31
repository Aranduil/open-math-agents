import OMAReductions.R_Erdos835_erdos_835_variants_johnson_R2_H1_R2

-- Step Erdos835.erdos_835.variants.johnson.R2.H1.R2.H2: hypothesis H2 of reduction Erdos835.erdos_835.variants.johnson.R2.H1.R2
-- Credit: @Stewasev

open Finset

theorem OMA.solution : OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R2.H2 := by
  intro n V hodd R hsym hirr hfun
  induction hcard : V.card using Nat.strong_induction_on generalizing V with
  | h m ih =>
    by_contra hno
    push Not at hno
    have hne : V.Nonempty := by
      rcases V.eq_empty_or_nonempty with rfl | hne
      · simp at hodd
      · exact hne
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, hxy⟩ := hno x hx
    have hne_xy : x ≠ y := fun h => hirr x hx (h ▸ hxy)
    let V' : Finset (Fin n) := (V.erase x).erase y
    have hy_ex : y ∈ V.erase x := mem_erase.mpr ⟨hne_xy.symm, hy⟩
    have hV'sub : V' ⊆ V := (erase_subset y (V.erase x)).trans (erase_subset x V)
    have hV'card : V'.card + 2 = V.card := by
      have h1 : V'.card + 1 = (V.erase x).card := card_erase_add_one hy_ex
      have h2 : (V.erase x).card + 1 = V.card := card_erase_add_one hx
      omega
    have hodd' : Odd V'.card := by
      rcases hodd with ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      omega
    have hlt : V'.card < m := by omega
    obtain ⟨u, hu, hu_none⟩ := ih V'.card hlt V' hodd'
      (fun a ha b hb => hsym a (hV'sub ha) b (hV'sub hb))
      (fun a ha => hirr a (hV'sub ha))
      (fun a ha b hb c hc => hfun a (hV'sub ha) b (hV'sub hb) c (hV'sub hc)) rfl
    obtain ⟨v, hv, huv⟩ := hno u (hV'sub hu)
    have hv_ne_x : v ≠ x := by
      intro hvx
      rw [hvx] at huv
      have hxu : R x u := hsym u (hV'sub hu) x hx huv
      have huy : u = y := hfun x hx u (hV'sub hu) y hy hxu hxy
      exact (mem_erase.mp hu).1 huy
    have hv_ne_y : v ≠ y := by
      intro hvy
      rw [hvy] at huv
      have hyu : R y u := hsym u (hV'sub hu) y hy huv
      have hyx : R y x := hsym x hx y hy hxy
      have hux : u = x := hfun y hy u (hV'sub hu) x hx hyu hyx
      exact (mem_erase.mp (mem_erase.mp hu).2).1 hux
    have hv' : v ∈ V' := mem_erase.mpr ⟨hv_ne_y, mem_erase.mpr ⟨hv_ne_x, hv⟩⟩
    exact hu_none v hv' huv
