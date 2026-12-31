import OMAReductions.R_oeis_a307368_R1_H2_R1
import Mathlib

/-!
Split tail 450 < a at a = 750.
-/

namespace OMA.R_oeis_a307368_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a : ℕ, 450 < a → a ≤ 750 → 0 < a → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * a * p = q + 1

def H2 : Prop :=
  ∀ a : ℕ, 750 < a → 0 < a → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * a * p = q + 1

theorem main : H1 → H2 → OMA.R_oeis_a307368_R1_H2_R1.H2 := by
  intro h1 h2 a ha h0
  by_cases hle : a ≤ 750
  · exact h1 a ha hle h0
  · exact h2 a (by omega) h0

end OMA.R_oeis_a307368_R1_H2_R1_H2_R1
