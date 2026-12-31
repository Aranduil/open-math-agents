import OMAStatements.S_mo_507653

namespace OMA.P_mo_507653

open Cardinal Ordinal Set OMA.S_mo_507653

universe u

variable {κ : Cardinal.{u}} {P : Type u} [Preorder P]

private lemma pick (hκ : κ.IsRegular) (hP : IsKappaKnaster κ P) {α : Type u} (hα : #α = κ)
    (f : α → P) : ∃ I : Set α, #I = κ ∧ I.Pairwise fun x y => Compat (f x) (f y) := by
  obtain ⟨Y, hc, hY⟩ : ∃ Y : Set P, Y.Pairwise Compat ∧ κ ≤ #(f ⁻¹' Y) := by
    rcases (mk_range_le.trans_eq hα).lt_or_eq with h | h
    · by_contra! hn
      have := (card_iUnion_lt_iff_forall_of_isRegular hκ h).2 fun p : range f =>
        hn {p.1} (pairwise_singleton _ _)
      rw [iUnion_eq_univ_iff.2 fun x => ⟨rangeFactorization f x, rfl⟩, mk_univ, hα] at this
      exact this.false
    · obtain ⟨Y, hY, hY', hc⟩ := hP _ h
      exact ⟨Y, hc, hY'.symm.trans_le (mk_preimage_of_subset_range f Y hY)⟩
  refine ⟨_, ((mk_set_le _).trans_eq hα).antisymm hY, fun x hx y hy _ => ?_⟩
  rcases eq_or_ne (f x) (f y) with e | e
  · exact ⟨_, le_rfl, e.le⟩
  · exact hc hx hy e

private lemma unb (hκ : κ.IsRegular) {B : Type u} [CompleteBooleanAlgebra B]
    (hB : IsKappaKnaster κ (Pos B)) (b : κ.ord.ToType → B) (hb : ∀ α, b α ≠ ⊥) :
    unboundedVal κ b ≠ ⊥ := by
  intro h0
  let d γ := ⨆ α : {α // γ ≤ α}, b α.1
  have hd : Antitone d := fun x y h => iSup_le fun α => le_iSup_of_le ⟨α.1, h.trans α.2⟩ le_rfl
  have step : ∀ γ, ∃ δ, d γ \ d δ ≠ ⊥ := fun γ => by
    by_contra! h
    refine hb γ (le_bot_iff.1 ((le_iSup_of_le ⟨γ, le_rfl⟩ le_rfl : b γ ≤ d γ).trans ?_))
    exact (le_iInf fun δ => sdiff_eq_bot_iff.1 (h δ)).trans_eq h0
  choose n hn using step
  have bd : ∀ α (f : Iio α → κ.ord.ToType), ∃ u, ∀ x, f x ≤ u := fun α f => by
    have : ¬IsCofinal (range f) := fun h => (Order.cof_le h).not_gt <| mk_range_le.trans_lt <|
      (mk_Iio_lt α (by rw [mk_ord_toType, type_toType])).trans_eq <| by
        rw [mk_ord_toType, cof_toType, hκ.cof_ord]
    obtain ⟨u, hu⟩ := not_isCofinal_iff.1 this
    exact ⟨u, fun x => (hu _ ⟨x, rfl⟩).le⟩
  choose m hm using bd
  let g : κ.ord.ToType → κ.ord.ToType := wellFounded_lt.fix fun α g => m α fun x => n (g x x.2)
  have hg : ∀ α β, β < α → n (g β) ≤ g α := fun α β h => by
    rw [show g α = m α fun x => n (g x) from wellFounded_lt.fix_eq _ α]
    exact hm α (fun x => n (g x)) ⟨β, h⟩
  let w α := d (g α) \ d (n (g α))
  have hw := (pairwise_disjoint_on w).2 fun x y h =>
    disjoint_sdiff_self_left.mono_right (sdiff_le.trans (hd (hg _ _ h)))
  obtain ⟨I, hI, hc⟩ := pick hκ hB (mk_ord_toType κ) fun α => ⟨w α, hn (g α)⟩
  obtain ⟨i, hi, j, hj, hij⟩ :=
    (infinite_coe_iff.1 (infinite_iff.2 (hI ▸ hκ.aleph0_le))).nontrivial
  obtain ⟨r, hri, hrj⟩ := hc hi hj hij
  exact r.2 (le_bot_iff.1 (hw hij hri hrj))

private lemma tr (hκ : κ.IsRegular) (hP : IsKappaKnaster κ P) {Q : Type u} [Preorder Q] (f : Q → P)
    (h : ∀ x y, Compat (f x) (f y) → Compat x y) : IsKappaKnaster κ Q := fun X hX => by
  obtain ⟨I, hI, hc⟩ := pick hκ hP hX fun x => f x.1
  exact ⟨_, Subtype.coe_image_subset _ I, (mk_image_eq Subtype.val_injective).trans hI,
    Set.Pairwise.image (hc.mono' fun x y => h _ _)⟩

end OMA.P_mo_507653

open Cardinal Ordinal Set OMA.S_mo_507653 OMA.P_mo_507653 in
theorem OMA.solution : type_of% @OMA.S_mo_507653.main := by
  intro κ hκ
  refine ⟨fun B _ Q hB hQ X hX => ?_, fun P _ => ?_⟩
  · obtain ⟨e⟩ := Cardinal.eq.1 ((mk_ord_toType κ).trans hX.symm)
    obtain ⟨a, ha, hu, hc⟩ := hQ (fun α => (e α).1.2) fun α => (e α).1.1.1
    have hS : #{α | a α ≠ ⊥} = κ := by
      refine ((mk_set_le _).trans_eq (mk_ord_toType κ)).antisymm
        (((cof_toType _).trans hκ.cof_ord).symm.trans_le (Order.cof_le fun γ => ?_))
      by_contra! h
      exact unb hκ hB _ (fun α => (e α).1.1.2) (le_bot_iff.1 (hu.trans (iInf_le_of_le γ
        (iSup_le fun α => le_bot_iff.2 (by_contra fun n => (h _ n).not_ge α.2)))))
    obtain ⟨I, hI, hI'⟩ := pick hκ hB hS fun s => ⟨a s.1, s.2⟩
    refine ⟨(fun s => (e s.1).1) '' I, image_subset_iff.2 fun s _ => (e s.1).2,
      (mk_image_eq fun s t h => Subtype.ext (e.injective (Subtype.ext h))).trans hI,
      Set.Pairwise.image fun s hs t ht st => ?_⟩
    obtain ⟨r, hr, hr'⟩ := hI' hs ht st
    have : a s.1 ⊓ a t.1 ≠ ⊥ := fun h => r.2 (le_bot_iff.1 ((le_inf hr hr').trans_eq h))
    rw [← inf_eq_left.2 (hc s.1 t.1), compatVal, inf_iSup_eq, Ne, iSup_eq_bot, not_forall] at this
    obtain ⟨z, hz⟩ := this
    exact ⟨⟨⟨_, hz⟩, z⟩, ⟨inf_le_left.trans (inf_le_left.trans (ha _)), inf_le_right.trans inf_le_left⟩,
      inf_le_left.trans (inf_le_right.trans (ha _)), inf_le_right.trans inf_le_right⟩
  · let up (p : P) : {U : RegOpen P // U.1.Nonempty} :=
      ⟨⟨{x | ∀ y ≤ x, ∃ z ≤ y, z ≤ p}, fun x => ⟨fun hx y hy =>
        let ⟨z, hz, h⟩ := hx y hy; ⟨z, hz, fun w hw => ⟨w, le_rfl, hw.trans h⟩⟩, fun h y hy =>
        let ⟨r, hr, h'⟩ := h y hy; let ⟨z, hz, h''⟩ := h' r le_rfl; ⟨z, hz.trans hr, h''⟩⟩⟩,
        p, fun y hy => ⟨y, le_rfl, hy⟩⟩
    have le : ∀ (U : {U : RegOpen P // U.1.Nonempty}) (p r : P), p ∈ U.1.1 → r ≤ p → up r ≤ U :=
      fun U p r hp hr x hx => (U.1.2 x).2 fun y hy =>
        let ⟨z, hz, h⟩ := hx y hy
        ⟨z, hz, (U.1.2 z).2 fun w hw => (U.1.2 p).1 hp w (hw.trans (h.trans hr))⟩
    exact ⟨fun hP => tr hκ hP (fun U => U.2.some) fun U V ⟨r, hr, hr'⟩ =>
        ⟨up r, le _ _ _ U.2.some_mem hr, le _ _ _ V.2.some_mem hr'⟩,
      fun hP => tr hκ hP up fun p q ⟨W, hp, hq⟩ =>
        let ⟨x, hx⟩ := W.2
        let ⟨z, hz, hzp⟩ := hp hx x le_rfl
        let ⟨w, hw, hwq⟩ := hq hx z hz
        ⟨w, hw.trans hzp, hwq⟩⟩
