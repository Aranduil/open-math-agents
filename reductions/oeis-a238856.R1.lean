import OMAStatements.S_oeis_a238856

-- Reduction oeis-a238856.R1 of A238856: Number of digits of the largest right-truncatable reversible prime in base n.
-- Credit: @adavidzh

namespace OMA.R_oeis_a238856_R1
open OMA.S_oeis_a238856

/-- First half. -/
def H1 : Prop :=
  ∃ (B : ℕ), B % 2 = 0 ∧ ∀ b : ℕ, 2 ≤ b → ∀ n : ℕ, IsRTR b n → (Nat.digits b n).length ≤ B

/-- Second half. -/
def H2 : Prop :=
  ∃ (B : ℕ), B % 2 ≠ 0 ∧ ∀ b : ℕ, 2 ≤ b → ∀ n : ℕ, IsRTR b n → (Nat.digits b n).length ≤ B

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a238856.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨B, _hc, hrest⟩
  exact ⟨B, hrest⟩

end OMA.R_oeis_a238856_R1
