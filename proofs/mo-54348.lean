import OMAStatements.S_mo_54348

open Set Topology

namespace OMA.P_mo_54348

/-- The setoid collapsing a set `F` to a single point. -/
def collapse {X : Type} (F : Set X) : Setoid X where
  r x y := x = y ∨ (x ∈ F ∧ y ∈ F)
  iseqv := by
    refine ⟨fun x => Or.inl rfl, fun h => ?_, fun h1 h2 => ?_⟩
    · rcases h with rfl | ⟨a, b⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨b, a⟩
    · rcases h1 with rfl | ⟨a, b⟩ <;> rcases h2 with rfl | ⟨c, d⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨c, d⟩
      · exact Or.inr ⟨a, b⟩
      · exact Or.inr ⟨a, d⟩

theorem collapse_eq {X : Type} (F : Set X) (x y : X) :
    Quotient.mk (collapse F) x = Quotient.mk (collapse F) y ↔ x = y ∨ (x ∈ F ∧ y ∈ F) :=
  Quotient.eq

theorem t4_of_closedMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T4Space X]
    (f : X → Y) (hc : Continuous f) (hcl : IsClosedMap f) (hs : Function.Surjective f) :
    T4Space Y := by
  have : T1Space Y := ⟨fun y => by
    obtain ⟨x, rfl⟩ := hs y
    rw [← Set.image_singleton]
    exact hcl _ isClosed_singleton⟩
  have : NormalSpace Y := by
    refine ⟨fun A B hA hB hAB => ?_⟩
    obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
      normal_separation (hA.preimage hc) (hB.preimage hc) (hAB.preimage f)
    refine ⟨(f '' Uᶜ)ᶜ, (f '' Vᶜ)ᶜ, (hcl _ hU.isClosed_compl).isOpen_compl,
      (hcl _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
    · rintro a ha ⟨x, hx, rfl⟩
      exact hx (hAU ha)
    · rintro a ha ⟨x, hx, rfl⟩
      exact hx (hBV ha)
    · rw [Set.disjoint_left]
      intro y h1 h2
      obtain ⟨x, rfl⟩ := hs y
      by_cases hxU : x ∈ U
      · exact h2 ⟨x, fun hxV => Set.disjoint_left.mp hUV hxU hxV, rfl⟩
      · exact h1 ⟨x, hxU, rfl⟩
  infer_instance

theorem collapse_closedMap {X : Type} [TopologicalSpace X] (F : Set X) (hF : IsClosed F) :
    IsClosedMap (Quotient.mk (collapse F)) := by
  intro C hC
  rw [← (isQuotientMap_quotient_mk' (s := collapse F)).isCoinducing.isClosed_preimage]
  by_cases h : ∃ x ∈ C, x ∈ F
  · have : Quotient.mk (collapse F) ⁻¹' (Quotient.mk (collapse F) '' C) = C ∪ F := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        rcases (collapse_eq F x y).mp hxy with rfl | ⟨_, hy⟩
        · exact Or.inl hx
        · exact Or.inr hy
      · rintro (hy | hy)
        · exact ⟨y, hy, rfl⟩
        · obtain ⟨x, hx, hxF⟩ := h
          exact ⟨x, hx, (collapse_eq F x y).mpr (Or.inr ⟨hxF, hy⟩)⟩
    show IsClosed (Quotient.mk (collapse F) ⁻¹' (Quotient.mk (collapse F) '' C))
    rw [this]
    exact hC.union hF
  · push_neg at h
    have : Quotient.mk (collapse F) ⁻¹' (Quotient.mk (collapse F) '' C) = C := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        rcases (collapse_eq F x y).mp hxy with rfl | ⟨hxF, _⟩
        · exact hx
        · exact absurd hxF (h x hx)
      · intro hy
        exact ⟨y, hy, rfl⟩
    show IsClosed (Quotient.mk (collapse F) ⁻¹' (Quotient.mk (collapse F) '' C))
    rw [this]
    exact hC

end OMA.P_mo_54348

open OMA.P_mo_54348 in
theorem OMA.solution : type_of% @OMA.S_mo_54348.main := by
  classical
  intro X _ _ hnc
  rw [isCompact_iff_finite_subcover] at hnc
  push_neg at hnc
  obtain ⟨ι, U, hUo, hcov, hfin⟩ := hnc
  have hcov' : ∀ x, ∃ i, x ∈ U i := fun x => mem_iUnion.mp (hcov (mem_univ x))
  have hfin' : ∀ t : Finset ι, ∃ p, ∀ i ∈ t, p ∉ U i := by
    intro t
    obtain ⟨p, -, hp⟩ := not_subset.mp (hfin t)
    refine ⟨p, fun i hi hpi => hp ?_⟩
    exact mem_iUnion₂.mpr ⟨i, hi, hpi⟩
  refine ⟨ι, fun i => Quotient (collapse (U i)ᶜ), fun i => inferInstance,
    fun i => t4_of_closedMap _ continuous_quotient_mk'
      (collapse_closedMap _ (hUo i).isClosed_compl) Quotient.mk_surjective,
    fun i => Quotient.mk (collapse (U i)ᶜ), fun i => isQuotientMap_quotient_mk', ?_, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨i, hi⟩ := hcov' x
    have := congrFun hxy i
    rcases (collapse_eq _ x y).mp this with h | ⟨h, _⟩
    · exact h
    · exact absurd hi h
  · intro x
    obtain ⟨i, hi⟩ := hcov' x
    refine ⟨i, U i, hUo i, hi, fun a ha b _ hab => ?_⟩
    rcases (collapse_eq _ a b).mp hab with h | ⟨h, _⟩
    · exact h
    · exact absurd ha h
  · intro s hinj
    obtain ⟨p, hp⟩ := hfin' s
    obtain ⟨j, hj⟩ := hcov' p
    obtain ⟨p', hp'⟩ := hfin' (insert j s)
    have hne : p ≠ p' := by
      rintro rfl
      exact hp' j (Finset.mem_insert_self j s) hj
    apply hne
    apply hinj
    funext i
    exact (collapse_eq _ p p').mpr
      (Or.inr ⟨hp i i.2, hp' i (Finset.mem_insert_of_mem i.2)⟩)
