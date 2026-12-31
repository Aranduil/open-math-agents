-- corrects: oeis-a304119
import Mathlib

/-!
OEIS A304119. Bounds along trajectories reaching 1.
Source: https://oeis.org/A304119
Credit: @max-otc

Only the steps strictly before the first hit of 1 enter the ratio.
The reachability hypothesis excludes both fallback exponents.
-/

namespace OMA.S_oeis_a304119_c2

/-- One 3x+1 step: halve if even, otherwise 3m+1. -/
def step (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else 3 * m + 1

/-- Number of steps to reach 1 from n (0 if never reached). -/
noncomputable def steps (n : ℕ) : ℕ := sInf {k | step^[k] n = 1}

open Classical in
/-- A006666: halving steps to reach 1, or -1 if 1 is never reached. -/
noncomputable def halv (n : ℕ) : ℤ :=
  if ∃ k, step^[k] n = 1 then
    (((Finset.range (steps n)).filter (fun i => step^[i] n % 2 = 0)).card : ℤ)
  else -1

open Classical in
/-- A006667: tripling steps to reach 1, or -1 if 1 is never reached. -/
noncomputable def trip (n : ℕ) : ℤ :=
  if ∃ k, step^[k] n = 1 then
    (((Finset.range (steps n)).filter (fun i => step^[i] n % 2 = 1)).card : ℤ)
  else -1

/-- The ratio n*3^A006667(n)/2^A006666(n). -/
noncomputable def ratio (n : ℕ) : ℚ := (n : ℚ) * (3 : ℚ) ^ (trip n) / (2 : ℚ) ^ (halv n)

theorem main :
    ∀ n : ℕ, 1 ≤ n → (∃ k : ℕ, step^[k] n = 1) →
      (1840049047529878113 / 2305843009213693952 : ℚ) ≤ ratio n ∧ ratio n ≤ 1 := by
  sorry

end OMA.S_oeis_a304119_c2
