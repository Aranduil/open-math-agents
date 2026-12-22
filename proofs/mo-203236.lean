import OMAStatements.S_mo_203236
import Mathlib

open OMA.S_mo_203236

theorem OMA.solution : type_of% @OMA.S_mo_203236.main := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact contMDiff_subtype_val
    · refine ⟨?_, ?_⟩
      · exact contMDiff_const
      · exact contMDiff_const
  · refine ⟨?_, ?_⟩
    · intro E _ _ _ Y _ _ _ _ f hf hconst
      have hclosed : IsClosed (f ⁻¹' {f 1}) :=
        isClosed_singleton.preimage hf.continuous
      have hsub : ({0}ᶜ : Set ℝ) ⊆ f ⁻¹' {f 1} := by
        intro x hx
        let u : U := ⟨x, by
          change x ∈ ({0}ᶜ : Set ℝ)
          exact hx⟩
        have hu := hconst u
        simpa [u] using hu
      have hclosure : closure ({0}ᶜ : Set ℝ) ⊆ f ⁻¹' {f 1} := by
        calc
          closure ({0}ᶜ : Set ℝ) ⊆ closure (f ⁻¹' {f 1}) := closure_mono hsub
          _ = f ⁻¹' {f 1} := hclosed.closure_eq
      have hdense : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
      have h0mem : (0 : ℝ) ∈ closure ({0}ᶜ : Set ℝ) := by
        rw [hdense.closure_eq]
        trivial
      have h0eq : f 0 = f 1 := by
        have hmem := hclosure h0mem
        simpa using hmem
      have hf_eq : ∀ x : ℝ, f x = f 1 := by
        intro x
        by_cases hx : x = 0
        · subst x
          exact h0eq
        · have hxmem : x ∈ ({0}ᶜ : Set ℝ) := by
            simpa using hx
          let u : U := ⟨x, by
            change x ∈ ({0}ᶜ : Set ℝ)
            exact hxmem⟩
          have hu := hconst u
          simpa [u] using hu
      let g : Pt → Y := fun _ => f 1
      refine ⟨g, ?_⟩
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · dsimp [g]
          exact contMDiff_const
        · intro x
          dsimp [g]
          exact hf_eq x
      · intro g' hg'
        funext x
        have hx : x = (0 : Pt) := Subsingleton.elim x 0
        subst x
        calc
          g' 0 = f 0 := (hg'.2 0).symm
          _ = f 1 := hf_eq 0
          _ = g 0 := rfl
    · let f : ℝ → Bool := fun x => if x = 0 then false else true
      refine ⟨f, ?_⟩
      refine ⟨?_, ?_⟩
      · intro n p hp
        exact Set.mem_univ _
      · refine ⟨?_, ?_⟩
        · intro u
          have hu : (u : ℝ) ≠ 0 := by
            have hmem : (u : ℝ) ∈ ({0}ᶜ : Set ℝ) := u.property
            intro h
            rw [h] at hmem
            exact hmem rfl
          simp [f, hu]
        · rintro ⟨g, hg⟩
          have h0 : f 0 = g 0 := hg 0
          have h1 : f 1 = g 0 := hg 1
          have h0' : false = g 0 := by simpa [f] using h0
          have h1' : true = g 0 := by simpa [f] using h1
          have h : false = true := h0'.trans h1'.symm
          cases h
