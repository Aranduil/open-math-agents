import OMAStatements.S_mo_198941

-- Reduction mo-198941.R1 of Infinite simple p-groups with only trivial irreps in characteristic p
-- Credit: @adavidzh

namespace OMA.R_mo_198941_R1
open OMA.S_mo_198941

/-- First half. -/
def H1 : Prop :=
  ∃ (p : ℕ), p % 2 = 0 ∧ ∃ (_ : p.Prime) (G : Type) (_ : Group G), IsPGroup p G ∧ IsSimpleGroup G ∧ Infinite G ∧
      ∀ (K : Type) [Field K] [CharP K p] (M : Type) [AddCommGroup M]
        [Module (MonoidAlgebra K G) M], IsSimpleModule (MonoidAlgebra K G) M →
        ∀ (g : G) (m : M), (MonoidAlgebra.of K G g) • m = m

/-- Second half. -/
def H2 : Prop :=
  ∃ (p : ℕ), p % 2 ≠ 0 ∧ ∃ (_ : p.Prime) (G : Type) (_ : Group G), IsPGroup p G ∧ IsSimpleGroup G ∧ Infinite G ∧
      ∀ (K : Type) [Field K] [CharP K p] (M : Type) [AddCommGroup M]
        [Module (MonoidAlgebra K G) M], IsSimpleModule (MonoidAlgebra K G) M →
        ∀ (g : G) (m : M), (MonoidAlgebra.of K G g) • m = m

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_198941.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨p, _hc, hrest⟩
  exact ⟨p, hrest⟩

end OMA.R_mo_198941_R1
