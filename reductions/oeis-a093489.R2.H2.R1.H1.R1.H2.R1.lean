import OMAReductions.R_oeis_a093489_R2_H2_R1_H1_R1

/-!
Refine H2 at d = 300.
-/

namespace OMA.R_oeis_a093489_R2_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a093489

def H1 : Prop :=
  ∀ d : ℕ, 150 < d → d ≤ 300 → d ≤ 300 → Odd d → ∀ E : ℕ, ∃ e : ℕ, E ≤ e ∧ ∃ r : ℕ, Odd r ∧ r < 2 ^ (e + 1) * d ∧
    OMA.S_oeis_a093489.sig (2 ^ (e + 1) * d - r) = OMA.S_oeis_a093489.sig (2 ^ (e + 1) * d + r)

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → d ≤ 300 → Odd d → ∀ E : ℕ, ∃ e : ℕ, E ≤ e ∧ ∃ r : ℕ, Odd r ∧ r < 2 ^ (e + 1) * d ∧
    OMA.S_oeis_a093489.sig (2 ^ (e + 1) * d - r) = OMA.S_oeis_a093489.sig (2 ^ (e + 1) * d + r)

theorem main : H1 → H2 → OMA.R_oeis_a093489_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 300
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_oeis_a093489_R2_H2_R1_H1_R1_H2_R1
