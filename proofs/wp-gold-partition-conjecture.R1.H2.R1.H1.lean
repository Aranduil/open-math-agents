import OMAReductions.R_wp_gold_partition_conjecture_R1_H2_R1

-- Credit: @bigdegenenergy

namespace OMA.P_wp_gold_partition_conjecture_R1_H2_R1_H1

open Classical OMA.S_wp_gold_partition_conjecture OMA.R_wp_gold_partition_conjecture_R1_H2_R1

variable {α : Type} [Fintype α] [PartialOrder α]

-- Exchanging `u` and `v` maps the extensions with `u` before `v` injectively into those counted by `t`.
theorem swap_count (u v : α) {s t : List (α × α)}
    (h : ∀ σ : α ≃ Fin (Fintype.card α), (∀ a b, a < b → σ a < σ b) → σ u < σ v →
      (∀ c ∈ s, σ c.1 < σ c.2) → (∀ a < v, σ a < σ u) ∧ (∀ b, u < b → σ v < σ b) ∧
        ∀ c ∈ t, σ (Equiv.swap u v c.1) < σ (Equiv.swap u v c.2)) :
    numExt α ((u, v) :: s) ≤ numExt α t := by
  have H (e : {σ : α ≃ Fin (Fintype.card α) //
      (∀ a b, a < b → σ a < σ b) ∧ ∀ c ∈ (u, v) :: s, σ c.1 < σ c.2}) :=
    h e.1 e.2.1 (e.2.2 _ List.mem_cons_self) fun c hc => e.2.2 c (List.mem_cons_of_mem _ hc)
  refine Nat.card_le_card_of_injective
    (fun e => ⟨(Equiv.swap u v).trans e.1, fun a b hab => ?_, (H e).2.2⟩)
    fun e f hef => Subtype.ext (Equiv.ext ((Equiv.surjective _).forall.2
      (Equiv.ext_iff.1 (congrArg Subtype.val hef))))
  have := e.2.2 _ List.mem_cons_self
  have := e.2.1 a b hab
  have := (H e).1 a
  have := (H e).2.1 b
  grind

theorem close : H1 := by
  intro α _ _ hl h
  rcases h with ⟨x, y, hxy, -, hm, hu⟩ | ⟨x, y, z, hxy, hyz, hp, hq, hj⟩
  · have hne := ne_of_not_le hxy
    have A (a) (ha : a < y) (h : ¬ a < x) : a < y ∧ ¬ a ≤ x ∧ ¬ x ≤ a := ⟨ha, by order, by order⟩
    have B (b) (hb : x < b) (h : ¬ y < b) : x < b ∧ ¬ b ≤ y ∧ ¬ y ≤ b := ⟨hb, by order, by order⟩
    by_cases hp : ∀ a < y, a < x
    · by_cases hs : ∀ b, x < b → y < b
      · have : numExt α [(x, y)] ≤ numExt α [(y, x)] := swap_count x y fun σ hσ h _ =>
          ⟨fun a ha => hσ a x (hp a ha), fun b hb => hσ y b (hs b hb), by simpa using h⟩
        have : numExt α [] = numExt α [(x, y)] + numExt α [(y, x)] := by
          have e (σ : α ≃ Fin (Fintype.card α)) : σ y ≤ σ x ↔ σ y < σ x :=
            (σ.injective.ne hne.symm).le_iff_lt
          simpa [numExt, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter, e] using
            (Finset.card_filter_add_card_filter_not
              (s := {σ : α ≃ Fin (Fintype.card α) | ∀ a b, a < b → σ a < σ b}) fun σ => σ x < σ y).symm
        have := hl x y hne
        omega
      · push Not at hs
        obtain ⟨z, hxz, h⟩ := hs
        have hz := B z hxz h
        have hs (b) (hb : x < b) : b = z ∨ y < b :=
          or_iff_not_imp_right.2 fun h => hu b z (.inl (B b hb h)) (.inl hz)
        have hj : numExt α [(x, y), (y, z)] ≤ numExt α [(y, x)] := swap_count x y fun σ hσ h hc =>
          ⟨fun a ha => hσ a x (hp a ha),
            fun b hb => (hs b hb).elim (fun e => e ▸ hc (y, z) (by simp)) (hσ y b), by simpa using h⟩
        refine ⟨x, y, y, z, hne, fun e => hz.2.1 e.ge, hm, (swap_count z y fun σ hσ h _ => ?_).trans hj, hj⟩
        exact ⟨fun a ha => hσ a z ((hp a ha).trans hxz),
          fun b hb => hσ y b ((hs b (hxz.trans hb)).resolve_left hb.ne'),
          by simpa [Equiv.swap_apply_of_ne_of_ne hxz.ne hne] using ⟨hσ x z hxz, h⟩⟩
    · push Not at hp
      obtain ⟨z, hzy, h⟩ := hp
      have hz := A z hzy h
      have hp (a) (ha : a < y) : a = z ∨ a < x :=
        or_iff_not_imp_right.2 fun h => hu a z (.inr (A a ha h)) (.inr hz)
      have hs (b) (hb : x < b) : y < b := by
        by_contra h
        exact hz.2.2 (hu b z (.inl (B b hb h)) (.inr hz) ▸ hb.le)
      have hj : numExt α [(x, y), (z, x)] ≤ numExt α [(y, x)] := swap_count x y fun σ hσ h hc =>
        ⟨fun a ha => (hp a ha).elim (fun e => e ▸ hc (z, x) (by simp)) (hσ a x),
          fun b hb => hσ y b (hs b hb), by simpa using h⟩
      refine ⟨x, y, z, x, hne, fun e => hz.2.1 e.le, hm, (swap_count x z fun σ hσ h _ => ?_).trans hj, hj⟩
      exact ⟨fun a ha => hσ a x ((hp a (ha.trans hzy)).resolve_left ha.ne),
        fun b hb => hσ z b (hzy.trans (hs b hb)),
        by simpa [Equiv.swap_apply_of_ne_of_ne hne.symm hzy.ne'] using ⟨hσ z y hzy, h⟩⟩
  · rcases le_total (numExt α [(z, y)]) (numExt α [(y, x)]) with hm | hm
    · exact ⟨x, y, y, z, hxy, hyz, hp, hm, hj.trans (max_le le_rfl hm)⟩
    · exact ⟨y, z, x, y, hyz, hxy, hq, hm, by simpa [numExt, and_comm] using hj.trans (max_le hm le_rfl)⟩

end OMA.P_wp_gold_partition_conjecture_R1_H2_R1_H1

theorem OMA.solution : OMA.R_wp_gold_partition_conjecture_R1_H2_R1.H1 :=
  OMA.P_wp_gold_partition_conjecture_R1_H2_R1_H1.close
