import OMAStatements.S_oeis_a001083

-- Reduction oeis-a001083.R1 of A001083: Length of one version of Kolakoski sequence {A000002(i)} at n-th growth stage.
-- Credit: @adavidzh

namespace OMA.R_oeis_a001083_R1
open OMA.S_oeis_a001083

/-- First half. -/
def H1 : Prop :=
  ∀ (K : ℕ → ℕ), Function.Injective K → IsKolakoski K →
    ∃ c : ℝ, 0.5819 ≤ c ∧ c ≤ 0.5820 ∧
      Filter.Tendsto (fun n : ℕ => (a K n : ℝ) / (3 / 2 : ℝ) ^ n) Filter.atTop (nhds c)

/-- Second half. -/
def H2 : Prop :=
  ∀ (K : ℕ → ℕ), ¬ Function.Injective K → IsKolakoski K →
    ∃ c : ℝ, 0.5819 ≤ c ∧ c ≤ 0.5820 ∧
      Filter.Tendsto (fun n : ℕ => (a K n : ℝ) / (3 / 2 : ℝ) ^ n) Filter.atTop (nhds c)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a001083.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K
  by_cases hc : Function.Injective K
  · exact @h1 K hc
  · exact @h2 K hc

end OMA.R_oeis_a001083_R1
