import OMAReductions.R_oeis_a307812_R2
import Mathlib

/-!
# Splitting the fourth-power case at `u = 200`

Source: https://oeis.org/A307812

Step `oeis-a307812.R2.H3` asks that for `n = 21 u^4` or `n = 9261 u^4` (with `n ≥ 6` odd and prime
to `5`), the product of the decimal digits of `n(n+1)/2` is not `n`. For `u < 200` this is a finite
kernel computation over both forms (the side conditions are not needed there). It is proved in
this file as `H1_holds`. The case `u ≥ 200` is the open part `H2`.
-/

namespace OMA.R_oeis_a307812_R2_H3_R1

/-- The finite range `u < 200`. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n → ¬ 2 ∣ n → ¬ 5 ∣ n →
  (∃ u : ℕ, u < 200 ∧ (n = 21 * u ^ 4 ∨ n = 9261 * u ^ 4)) →
  (Nat.digits 10 (n * (n + 1) / 2)).prod ≠ n

/-- The tail `u ≥ 200`. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → ¬ 2 ∣ n → ¬ 5 ∣ n →
  (∃ u : ℕ, 200 ≤ u ∧ (n = 21 * u ^ 4 ∨ n = 9261 * u ^ 4)) →
  (Nat.digits 10 (n * (n + 1) / 2)).prod ≠ n

/-- The kernel table over both forms. -/
lemma table : ∀ u < 200,
    (Nat.digits 10 (21 * u ^ 4 * (21 * u ^ 4 + 1) / 2)).prod ≠ 21 * u ^ 4 ∧
    (Nat.digits 10 (9261 * u ^ 4 * (9261 * u ^ 4 + 1) / 2)).prod ≠ 9261 * u ^ 4 := by
  set_option maxHeartbeats 1000000 in set_option maxRecDepth 100000 in decide +kernel

theorem H1_holds : H1 := by
  intro n _ _ _ ⟨u, hu, h⟩
  obtain ⟨a, b⟩ := table u hu
  rcases h with rfl | rfl
  · exact a
  · exact b

theorem main : H1 → H2 → OMA.R_oeis_a307812_R2.H3 := by
  intro h1 h2 n hn ho h5 ⟨u, hform⟩
  by_cases hlt : u < 200
  · exact h1 n hn ho h5 ⟨u, hlt, hform⟩
  · exact h2 n hn ho h5 ⟨u, by omega, hform⟩

end OMA.R_oeis_a307812_R2_H3_R1
