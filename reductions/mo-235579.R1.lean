import OMAStatements.S_mo_235579

-- Reduction mo-235579.R1 of How bad can $SK_1$ of a commutative ring be?
-- Credit: @adavidzh

namespace OMA.R_mo_235579_R1
open OMA.S_mo_235579

/-- First half. -/
def H1 : Prop :=
  ∃ (n : ℕ), n % 2 = 0 ∧ ∃ (R G : Type) (_ : CommRing R) (_ : Group G), 3 ≤ n ∧ Nontrivial G ∧ Group.IsPerfect G ∧
      ∃ q : Matrix.SpecialLinearGroup (Fin n) R →* G,
        Function.Surjective q ∧ q.ker = elementarySubgroup R n

/-- Second half. -/
def H2 : Prop :=
  ∃ (n : ℕ), n % 2 ≠ 0 ∧ ∃ (R G : Type) (_ : CommRing R) (_ : Group G), 3 ≤ n ∧ Nontrivial G ∧ Group.IsPerfect G ∧
      ∃ q : Matrix.SpecialLinearGroup (Fin n) R →* G,
        Function.Surjective q ∧ q.ker = elementarySubgroup R n

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_235579.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨n, _hc, hrest⟩
  exact ⟨n, hrest⟩

end OMA.R_mo_235579_R1
