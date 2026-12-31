import OMAStatements.S_mo_209438

-- Reduction mo-209438.R1 of Minimal number of defining relators of a finite $p$-group on a minimal generating set
-- Credit: @adavidzh

namespace OMA.R_mo_209438_R1
open OMA.S_mo_209438

/-- First half. -/
def H1 : Prop :=
  ∃ (p : ℕ), p % 2 = 0 ∧ ∃ (prime : Fact p.Prime) (G : Type) (group : Group G) (_ : Finite G), letI := prime
      letI := group
      IsPGroup p G ∧ ∃ d : ℕ,
        GeneratedBy (G := G) d ∧
        (∀ e : ℕ, GeneratedBy (G := G) e → d ≤ e) ∧
        (∃ r : ℕ, HasPresentation G d r) ∧
        (∀ r : ℕ, HasPresentation G d r → cohomologyDimension p G < r)

/-- Second half. -/
def H2 : Prop :=
  ∃ (p : ℕ), p % 2 ≠ 0 ∧ ∃ (prime : Fact p.Prime) (G : Type) (group : Group G) (_ : Finite G), letI := prime
      letI := group
      IsPGroup p G ∧ ∃ d : ℕ,
        GeneratedBy (G := G) d ∧
        (∀ e : ℕ, GeneratedBy (G := G) e → d ≤ e) ∧
        (∃ r : ℕ, HasPresentation G d r) ∧
        (∀ r : ℕ, HasPresentation G d r → cohomologyDimension p G < r)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_209438.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨p, _hc, hrest⟩
  exact ⟨p, hrest⟩

end OMA.R_mo_209438_R1
