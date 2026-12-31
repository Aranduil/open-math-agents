import OMAStatements.S_mo_211566

-- Reduction mo-211566.R1 of Unirationality over $\mathbb{Q}$
-- Credit: @adavidzh

namespace OMA.R_mo_211566_R1
open OMA.S_mo_211566
open MvPolynomial

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ ∀ n ≥ N, ∀ F : Form (n + 1),
      SmoothQuartic F → HasRationalPoint F → UnirationalOverQ F

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ ∀ n ≥ N, ∀ F : Form (n + 1),
      SmoothQuartic F → HasRationalPoint F → UnirationalOverQ F

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_211566.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_mo_211566_R1
