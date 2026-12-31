import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2_H1_R1_H2_R1

/-!
Refine H2 at core = 1200.
-/

namespace OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2_H1_R1_H2_R1_H2_R1

open CarmichaelTotient Nat

def H1 : Prop :=
  ∀ core : ℕ, 600 < core → core ≤ 1200 → ¬ 2 ∣ core → 14243325497163 ∣ core → ¬ 81 ∣ core →
    (343 ∣ core ∨ 757 ∣ core) →
    (∃ oddPartner : ℕ, ¬ 2 ∣ oddPartner ∧ oddPartner.totient = 2 * core.totient) ∨
    (∃ third : ℕ, third ≠ core ∧ third ≠ 2 * core ∧ third.totient = core.totient)

def H2 : Prop :=
  ∀ core : ℕ, 1200 < core → ¬ 2 ∣ core → 14243325497163 ∣ core → ¬ 81 ∣ core →
    (343 ∣ core ∨ 757 ∣ core) →
    (∃ oddPartner : ℕ, ¬ 2 ∣ oddPartner ∧ oddPartner.totient = 2 * core.totient) ∨
    (∃ third : ℕ, third ≠ core ∧ third ≠ 2 * core ∧ third.totient = core.totient)

theorem main : H1 → H2 → OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 core hlo
  by_cases h : core ≤ 1200
  · exact h1 core hlo h
  · exact h2 core (Nat.lt_of_not_ge h)

end OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2_H1_R1_H2_R1_H2_R1
