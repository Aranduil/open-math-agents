import OMAStatements.S_mo_469657

-- Reduction mo-469657.R1 of Local units in a family of $S_4$-extensions
-- Credit: @adavidzh

namespace OMA.R_mo_469657_R1
open OMA.S_mo_469657
open scoped NumberField

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℤ), a < 0 → (Irreducible (quartic a) →
      ∀ p : ℕ, (p.Prime → (discriminant a = -(p : ℤ) →
        let L := (quartic a).SplittingField
        letI : NumberField L := NumberField.mk
        Function.Injective (localUnitMap L p))))

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℤ), ¬ (a < 0) → (Irreducible (quartic a) →
      ∀ p : ℕ, (p.Prime → (discriminant a = -(p : ℤ) →
        let L := (quartic a).SplittingField
        letI : NumberField L := NumberField.mk
        Function.Injective (localUnitMap L p))))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_469657.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : a < 0
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_mo_469657_R1
