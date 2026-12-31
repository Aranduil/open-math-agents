import OMAStatements.S_mo_127256
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_127256.main := by
  intro V _ _ σ _ _ s A c K Kc
  have h1 : ∀ x t, (x, t) ∈ Kc ↔ ∀ i, s i (x - c) ≤ t - A c := by
    intro x t
    constructor
    · grind
    · intro h
      refine ⟨(x - c, t - A c), ?_, ?_⟩
      · exact h
      · simp
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(-s i, 1), ⟨rfl, ?_⟩, ?_⟩
    · intro x t
      simp only [LinearMap.neg_apply]
      ring
    · rintro ⟨n1, n2⟩ ⟨h2, h⟩
      simp only at h2 h
      subst h2
      have : n1 = -s i := by
        ext x
        have := h x 0
        simp only [LinearMap.neg_apply]
        linarith
      rw [this]
  · intro i
    refine ⟨rfl, ?_⟩
    intro x t
    simp only [LinearMap.neg_apply]
    grind
  · intro x
    obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => s i (x - c)) Finset.univ_nonempty
    refine ⟨s i0 (x - c), ⟨⟨i0, rfl⟩, ?_⟩, ?_⟩
    · rintro _ ⟨j, rfl⟩
      grind
    · grind
