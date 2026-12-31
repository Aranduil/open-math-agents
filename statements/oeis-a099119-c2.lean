-- corrects: oeis-a099119
import Mathlib

/-!
Source: https://oeis.org/A099119
Credit: T. D. Noe
Formalization: AI-generated

Tutescu’s offset-one conjecture only. The factorial index is positive,
so the value at one is one. Other tabulated offsets are separate.
-/

namespace OMA.S_oeis_a099119_c2

/-- The least factorial index whose factorial is a multiple of `k`. -/
noncomputable def kempner (k : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ k ∣ m.factorial}

theorem main : ∀ k : ℕ, 1 ≤ k → kempner k ≠ kempner (k + 1) := by
  sorry

end OMA.S_oeis_a099119_c2
