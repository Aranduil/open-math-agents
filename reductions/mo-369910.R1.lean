import OMAStatements.S_mo_369910

-- Reduction mo-369910.R1 of Integer surgeries along links yielding lens spaces
-- Credit: @adavidzh

namespace OMA.R_mo_369910_R1
open OMA.S_mo_369910

/-- First half. -/
def H1 : Prop :=
  ∃ (bound : ℕ), bound % 2 = 0 ∧ ∀ (p : ℕ) (q : ℤ), 0 < p → p.Coprime q.natAbs →
    ∃ n ≤ bound, IntegralSurgery n (LensSpace p q)

/-- Second half. -/
def H2 : Prop :=
  ∃ (bound : ℕ), bound % 2 ≠ 0 ∧ ∀ (p : ℕ) (q : ℤ), 0 < p → p.Coprime q.natAbs →
    ∃ n ≤ bound, IntegralSurgery n (LensSpace p q)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_369910.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨bound, _hc, hrest⟩
  exact ⟨bound, hrest⟩

end OMA.R_mo_369910_R1
