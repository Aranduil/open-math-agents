import OMAStatements.S_mo_202339

-- Reduction mo-202339.R1 of Are local finite dimensional Hopf algebras symmetric?
-- Credit: @adavidzh

namespace OMA.R_mo_202339_R1
open OMA.S_mo_202339

/-- First half. -/
def H1 : Prop :=
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [HopfAlgebra K A] [FiniteDimensional K A] [IsLocalRing A], Nonempty K → IsSymmetricAlgebra K A

/-- Second half. -/
def H2 : Prop :=
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [HopfAlgebra K A] [FiniteDimensional K A] [IsLocalRing A], ¬ Nonempty K → IsSymmetricAlgebra K A

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_202339.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K A _inst1 _inst2 _inst3 _inst4 _inst5 _inst6
  by_cases hc : Nonempty K
  · exact @h1 K A _inst1 _inst2 _inst3 _inst4 _inst5 _inst6 hc
  · exact @h2 K A _inst1 _inst2 _inst3 _inst4 _inst5 _inst6 hc

end OMA.R_mo_202339_R1
