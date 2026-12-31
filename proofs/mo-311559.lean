import OMAStatements.S_mo_311559

universe u

namespace ZetaAux

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- A maximal chain, in a usable form. -/
def Full (D : Set B) : Prop :=
  (∀ x ∈ D, ∀ y ∈ D, x ≤ y ∨ y ≤ x) ∧ ∀ x, (∀ c ∈ D, c ≤ x ∨ x ≤ c) → x ∈ D

def Dc (D : Set B) : Set B := {x | xᶜ ∈ D}

theorem Dc_Dc (D : Set B) : Dc (Dc D) = D := by
  ext x; simp [Dc]

theorem full_Dc {D : Set B} (h : Full D) : Full (Dc D) := by
  refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
  · rcases h.1 _ hx _ hy with h1 | h1
    · right; exact compl_le_compl_iff_le.mp h1
    · left; exact compl_le_compl_iff_le.mp h1
  · show xᶜ ∈ D
    apply h.2
    intro c hc
    have : cᶜ ∈ Dc D := by simp [Dc, hc]
    rcases hx _ this with h1 | h1
    · right; exact compl_le_iff_compl_le.mp h1
    · left; exact le_compl_comm.mp h1

theorem full_maxChain : Full (maxChain (· ≤ ·) : Set B) := by
  have hm := maxChain_spec (r := (· ≤ · : B → B → Prop))
  refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
  · exact hm.1.total hx hy
  · have hc : IsChain (· ≤ ·) (insert x (maxChain (· ≤ ·) : Set B)) :=
      hm.1.insert fun c hc _ => (hx c hc).symm
    have := hm.2 hc (Set.subset_insert _ _)
    rw [this]; exact Set.mem_insert _ _

def P (D : Set B) (b : B) : B := sSup {c | c ∈ D ∧ c ≤ b}

theorem P_le (D : Set B) (b : B) : P D b ≤ b := sSup_le fun _ hc => hc.2

theorem P_mono (D : Set B) {b b' : B} (h : b ≤ b') : P D b ≤ P D b' :=
  sSup_le_sSup fun _ hc => ⟨hc.1, hc.2.trans h⟩

theorem disj {D : Set B} (h : Full D) {b : B} (hb : b ≠ ⊤) :
    Disjoint (P D b) (P (Dc D) b) := by
  refine Disjoint.symm (disjoint_sSup_iff.mpr fun c hc => Disjoint.symm (disjoint_sSup_iff.mpr fun x hx => ?_))
  rcases h.1 _ hc.1 _ hx.1 with h1|h1
  · exact le_compl_iff_disjoint_right.mp h1
  · exact (hb (top_le_iff.mp (by
      rw [← sup_compl_eq_top (x := c)]
      exact sup_le hc.2 ((compl_le_iff_compl_le.mp h1).trans hx.2)))).elim

theorem supcond {D : Set B} (h : Full D) (hat : ∀ a : B, ¬ IsAtom a) {b : B} (hb : b ≠ ⊤) :
    (⨆ (b' : {b : B // b ≠ ⊤}) (_ : b ≤ b'), P D b') = (P (Dc D) b)ᶜ := by
  set l := ⨆ (b' : {b : B // b ≠ ⊤}) (_ : b ≤ b'), P D b'
  set m := (P (Dc D) b)ᶜ
  have hl : l ≤ m := iSup₂_le fun b' hbb' =>
    le_compl_iff_disjoint_right.mpr ((disj h b'.2).mono_right (P_mono _ hbb'))
  -- Every member of the chain lies on one side of this cut.
  have cut (c) (hc : c ∈ D) : c ≤ l ∨ m ≤ c := by
    by_cases hcb : cᶜ ≤ b
    · exact .inr (compl_le_iff_compl_le.mpr (le_sSup ⟨by simp [Dc,hc],hcb⟩))
    · have hn : b ⊔ c ≠ ⊤ := fun he => hcb (codisjoint_iff_compl_le_left.mp (codisjoint_iff.mpr he))
      exact .inl (le_iSup₂_of_le (f := fun (b' : {b : B // b ≠ ⊤}) (_ : b ≤ b') => P D b')
        ⟨b ⊔ c, hn⟩ le_sup_left (le_sSup ⟨hc, le_sup_right⟩))
  refine le_antisymm hl ?_
  by_contra hn
  have := hat (m \ l)
  simp only [IsAtom, not_and, not_forall] at this
  obtain ⟨e,he,hne⟩ := this (mt sdiff_eq_bot_iff.mp hn)
  have hx : l ⊔ e ∈ D := h.2 _ fun c hc =>
    (cut c hc).imp (·.trans le_sup_left) ((sup_le hl (he.le.trans sdiff_le)).trans ·)
  rcases cut _ hx with h1|h1
  · exact hne (disjoint_self.mp ((disjoint_sdiff_self_left.mono_left he.le).mono_right
      (le_sup_right.trans h1)))
  · exact he.not_ge (sdiff_le_iff.mpr h1)

end ZetaAux

open ZetaAux in
theorem OMA.solution : type_of% @OMA.S_mo_311559.main := by
  intro B _ hat
  set D : Set B := maxChain (· ≤ ·)
  have hD : Full D := full_maxChain
  refine ⟨fun b => (P D b, P (Dc D) b), ⟨fun b => ⟨P_le _ _, P_le _ _⟩, fun b => (disj hD b.2).eq_bot⟩,
    fun b b' h => ⟨P_mono _ h, P_mono _ h⟩, fun b => ⟨?_, ?_⟩⟩
  · exact supcond hD hat b.2
  · have := supcond (full_Dc hD) hat b.2
    rw [Dc_Dc] at this
    exact this
