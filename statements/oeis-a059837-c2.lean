-- corrects: oeis-a059837
import Mathlib.Data.Nat.Choose.Basic

/-!
# The recurrence for the diagonal of A059836 (corrected edition)

Source: https://oeis.org/A059837 (R. J. Mathar's conjecture, Nov 24, 2012).
Credit: @yhay81

Correction of `oeis-a059837` (originally submitted by @KoaOkano): the parent statement used
`let n : ℤ := (t : ℤ) + 3` (OEIS offset 1), under which R. J. Mathar's recurrence
`(n + 1) * a(n) - 2 * n * a(n - 1) - 4 * n * (n - 1)^2 * a(n - 2) = 0` fails at every index.
As noted in the entry's formula line ("With offset 0: e.g.f. is o.g.f. of A001405"),
indexing the sequence `1, 1, 4, 18, 144, ...` from 0 as `diagonal j = j! * C(j, ⌊j/2⌋)`
makes Mathar's recurrence hold for every `n = t + 2 ≥ 2`. This corrected edition changes
`n := (t : ℤ) + 3` to `n := (t : ℤ) + 2`.
-/

namespace OMA.S_oeis_a059837_c2

def diagonal (j : ℕ) : ℤ := (j.factorial : ℤ) * (j.choose (j / 2) : ℤ)

theorem main : ∀ t : ℕ, let n : ℤ := (t : ℤ) + 2;
    (n + 1) * diagonal (t + 2) - 2 * n * diagonal (t + 1) - 4 * n * (n - 1) ^ 2 * diagonal t = 0 := by
  sorry

end OMA.S_oeis_a059837_c2
