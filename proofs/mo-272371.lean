import OMAStatements.S_mo_272371

open OMA.S_mo_272371

theorem OMA.solution : type_of% @OMA.S_mo_272371.main := by
  classical
  intro X _ _ _ C hC hne
  let U : Set X := Cᶜ
  have hU : IsOpen U := hC.isOpen_compl
  let _ : LocallyCompactSpace U := hU.locallyCompactSpace
  let f : X → OnePoint U := fun x =>
    if h : x ∈ C then OnePoint.infty else OnePoint.some ⟨x, h⟩
  have outside (x : U) : f x = OnePoint.some x := by
    exact dif_neg x.property
  have pre (s : Set (OnePoint U)) (hs : OnePoint.infty ∉ s) :
      f ⁻¹' s = Subtype.val '' (OnePoint.some ⁻¹' s) := by
    ext x
    constructor
    · intro hx
      change f x ∈ s at hx
      by_cases h : x ∈ C
      · rw [show f x = OnePoint.infty from dif_pos h] at hx
        exact (hs hx).elim
      · refine ⟨⟨x, h⟩, ?_, rfl⟩
        change OnePoint.some (⟨x, h⟩ : U) ∈ s
        rw [← outside]
        exact hx
    · rintro ⟨y, hy, rfl⟩
      change f y ∈ s
      rwa [outside]
  have cont : Continuous f := by
    apply continuous_def.mpr
    intro s hs
    by_cases h : OnePoint.infty ∈ s
    · apply isClosed_compl_iff.mp
      rw [← Set.preimage_compl, pre sᶜ (by simpa using h), Set.preimage_compl]
      exact (((OnePoint.isOpen_iff_of_mem' h).mp hs).1.image continuous_subtype_val).isClosed
    · rw [pre s h]
      exact hU.isOpenMap_subtype_val _ ((OnePoint.isOpen_iff_of_notMem h).mp hs)
  have rel (x y : X) : (collapseSetoid C).r x y ↔ f x = f y := by
    change x = y ∨ (x ∈ C ∧ y ∈ C) ↔ _
    constructor
    · rintro (rfl | ⟨hx, hy⟩)
      · rfl
      · simp [f, hx, hy]
    · intro h
      by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
      · exact Or.inr ⟨hx, hy⟩
      · simp [f, hx, hy] at h
      · simp [f, hx, hy] at h
      · rw [show f x = OnePoint.some (⟨x, hx⟩ : U) from dif_neg hx,
            show f y = OnePoint.some (⟨y, hy⟩ : U) from dif_neg hy] at h
        exact Or.inl (congrArg Subtype.val (OnePoint.coe_injective h))
  let g : Quotient (collapseSetoid C) → OnePoint U :=
    Quotient.lift f (fun x y => (rel x y).mp)
  have bij : Function.Bijective g := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro x y h
      exact Quotient.sound ((rel x y).mpr h)
    · intro z
      induction z using OnePoint.rec with
      | infty =>
        obtain ⟨x, hx⟩ := hne
        exact ⟨Quotient.mk _ x, show f x = OnePoint.infty from dif_pos hx⟩
      | coe x => exact ⟨Quotient.mk _ x.val, outside x⟩
  have hg : Continuous g := cont.quotient_lift _
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g bij) hg).symm⟩
