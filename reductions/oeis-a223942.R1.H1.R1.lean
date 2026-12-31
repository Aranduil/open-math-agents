import OMAReductions.R_oeis_a223942_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a223942_R1_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 29 ≤ p → p % 4 = 1 →
    ∃ q : ℕ, q.Prime ∧ orderOf (q : ZMod p) = p - 1 ∧ q ^ 2 ≤ 7 * p

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 29 ≤ p → p % 4 = 1 →
    ∃ q : ℕ, q.Prime ∧ orderOf (q : ZMod p) = p - 1 ∧ q ^ 2 ≤ 7 * p

theorem main : H1 → H2 → OMA.R_oeis_a223942_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a223942_R1_H1_R1
