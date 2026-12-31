import OMAStatements.S_oeis_a072611

-- Reduction oeis-a072611.R1 of A072611: Numbers k such that phi(k) divides sigma(k+1) - sigma(k).
-- Credit: @adavidzh

namespace OMA.R_oeis_a072611_R1
open OMA.S_oeis_a072611
open Filter Topology ArithmeticFunction

/-- First half. -/
def H1 : Prop :=
  ∃ (L : ℝ), L ≤ 1 ∧ 2.6 ≤ L ∧ L < 2.7 ∧
    Tendsto (fun n : ℕ => Real.log (Nat.nth P (n - 1)) / Real.log n) atTop (𝓝 L)

/-- Second half. -/
def H2 : Prop :=
  ∃ (L : ℝ), ¬ L ≤ 1 ∧ 2.6 ≤ L ∧ L < 2.7 ∧
    Tendsto (fun n : ℕ => Real.log (Nat.nth P (n - 1)) / Real.log n) atTop (𝓝 L)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a072611.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨L, _hc, hrest⟩
  exact ⟨L, hrest⟩

end OMA.R_oeis_a072611_R1
