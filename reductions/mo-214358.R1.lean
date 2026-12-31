import OMAStatements.S_mo_214358

-- Reduction mo-214358.R1 of How distributive are the bad Laver tables?
-- Credit: @adavidzh

namespace OMA.R_mo_214358_R1
open OMA.S_mo_214358

/-- First half. -/
def H1 : Prop :=
  ∀ (op : ℕ → ℕ → ℕ → ℕ), Function.Injective op → (∀ n : ℕ, 1 ≤ n → IsBadLaver n (op n)) →
      Filter.liminf (fun n : ℕ => distribFraction n (op n)) Filter.atTop = 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (op : ℕ → ℕ → ℕ → ℕ), ¬ Function.Injective op → (∀ n : ℕ, 1 ≤ n → IsBadLaver n (op n)) →
      Filter.liminf (fun n : ℕ => distribFraction n (op n)) Filter.atTop = 0

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_214358.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro op
  by_cases hc : Function.Injective op
  · exact @h1 op hc
  · exact @h2 op hc

end OMA.R_mo_214358_R1
