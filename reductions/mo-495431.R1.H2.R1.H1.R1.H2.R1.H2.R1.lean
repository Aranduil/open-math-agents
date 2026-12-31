import OMAReductions.R_mo_495431_R1_H2_R1_H1_R1_H2_R1

-- Reduction mo-495431.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step mo-495431.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_mo_495431_R1_H2_R1_H1_R1_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ) (k : Type) [Field k] [NumberField k], p % 2 = 0 → p % 2 ≠ 0 → p.Prime →
    Module.finrank ℚ k = 3 →
    IsGalois ℚ k →
    NumberField.discr k = (p : ℤ) ^ 2 →
    Even (NumberField.classNumber k) →
    p ≠ 3 →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L),
      Module.finrank ℚ L = 12 ∧ IsGalois ℚ L ∧
      (∃ f : k →ₐ[ℚ] L, Function.Injective f) ∧
      NumberField.discr L = (p : ℤ) ^ 8 ∧
      Nonempty ((L ≃ₐ[ℚ] L) ≃* alternatingGroup (Fin 4))

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ) (k : Type) [Field k] [NumberField k], p % 2 ≠ 0 → p % 2 ≠ 0 → p.Prime →
    Module.finrank ℚ k = 3 →
    IsGalois ℚ k →
    NumberField.discr k = (p : ℤ) ^ 2 →
    Even (NumberField.classNumber k) →
    p ≠ 3 →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L),
      Module.finrank ℚ L = 12 ∧ IsGalois ℚ L ∧
      (∃ f : k →ₐ[ℚ] L, Function.Injective f) ∧
      NumberField.discr L = (p : ℤ) ^ 8 ∧
      Nonempty ((L ≃ₐ[ℚ] L) ≃* alternatingGroup (Fin 4))

theorem main : H1 → H2 →
    OMA.R_mo_495431_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p k _inst2 _inst3
  by_cases hc : p % 2 = 0
  · exact @h1 p k _inst2 _inst3 hc
  · exact @h2 p k _inst2 _inst3 hc

end OMA.R_mo_495431_R1_H2_R1_H1_R1_H2_R1_H2_R1
