import OMAStatements.S_oeis_a229597

-- Reduction oeis-a229597.R1 of A229597: Decimal expansion of L(e), the limit of iterations of continued fraction transforms of e.
-- Credit: @adavidzh

namespace OMA.R_oeis_a229597_R1
open OMA.S_oeis_a229597
open Filter

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ Tendsto (fun n => f^[n] (Real.exp 1)) atTop (nhds c) ∧
      ∀ x : ℝ, Irrational x → 2 < x → x < 3 →
        Tendsto (fun n => f^[n] x) atTop (nhds c)

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ Tendsto (fun n => f^[n] (Real.exp 1)) atTop (nhds c) ∧
      ∀ x : ℝ, Irrational x → 2 < x → x < 3 →
        Tendsto (fun n => f^[n] x) atTop (nhds c)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a229597.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_oeis_a229597_R1
