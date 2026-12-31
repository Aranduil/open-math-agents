import OMAStatements.S_mo_470893
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_470893.main := by
  intro G A _ _ α f
  constructor
  · intro hf
    have h1 : f 1 = 0 := by
      have := hf 1 1
      simp at this
      simpa using this
    refine ⟨{ toFun := fun g => ⟨Multiplicative.ofAdd (f g), g⟩
              map_one' := ?_
              map_mul' := ?_ }, ⟨?_, ?_⟩, ?_⟩
    · ext <;> simp [h1]
    · intro g h
      ext
      · simp [hf g h]
      · simp
    · ext g; simp
    · intro g; simp
    · rintro s' ⟨hs1, hs2⟩
      ext g
      · simp [hs2 g]
      · have := congrArg (fun φ => φ g) hs1
        simpa using this
  · rintro ⟨s, ⟨hs1, hs2⟩, _⟩ g h
    have hr : ∀ g, (s g).right = g := fun g => by
      have := congrArg (fun φ => φ g) hs1
      simpa using this
    have := hs2 (g * h)
    rw [map_mul] at this
    rw [← hs2 g, ← hs2 h, ← this]
    simp [hr]
