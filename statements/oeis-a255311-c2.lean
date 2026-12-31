-- corrects: oeis-a255311
import Mathlib

/-!
Source: https://oeis.org/A255311
Credit: @eltociear
Formalization: AI-generated

The entry questions normality. We choose the affirmative base-ten direction.
The conjecture about repetition of individual gap sizes is only motivation.
Count every starting position, including overlaps and blocks crossing gap
boundaries. Each positive gap contributes at least one decimal digit.
-/

namespace OMA.S_oeis_a255311_c2

open Filter
open scoped Classical

noncomputable def gapDigits (n : ℕ) : List ℕ :=
  (Nat.digits 10 (Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n)).reverse

/-- Zero-based digit i lies within the first i+1 gaps, so the default is unused. -/
noncomputable def digit (i : ℕ) : ℕ :=
  ((List.range (i + 1)).flatMap gapDigits).getD i 0

noncomputable def occurrences {k : ℕ} (w : Fin k → Fin 10) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun i => ∀ j : Fin k, digit (i + j.val) = (w j).val).card

theorem main :
    ∀ k : ℕ, 0 < k → ∀ w : Fin k → Fin 10,
      Tendsto (fun N : ℕ => (occurrences w N : ℝ) / (N : ℝ))
        atTop (nhds ((1 : ℝ) / 10 ^ k)) := by
  sorry

end OMA.S_oeis_a255311_c2
