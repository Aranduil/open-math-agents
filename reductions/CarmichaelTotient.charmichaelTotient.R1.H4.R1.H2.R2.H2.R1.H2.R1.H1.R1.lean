import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at core = 450.
-/

namespace OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2_H2_R1_H2_R1_H1_R1

open CarmichaelTotient Nat

def H1 : Prop :=
  ∀ core : ℕ, 300 < core → core ≤ 450 → ¬ 2 ∣ core → 14243325497163 ∣ core →
    (343 ∣ core ∨ 757 ∣ core) →
    (∀ preimage : ℕ, preimage.totient = core.totient → preimage = core ∨ preimage = 2 * core) →
    (∃ preimage : ℕ, ¬ 2 ∣ preimage ∧ preimage.totient = 2 * core.totient) →
    (∀ preimage : ℕ, ¬ 2 ∣ preimage → preimage.totient = 2 * core.totient → ¬ 3 ∣ preimage) →
    (∃ oddPartner : ℕ, ¬ 2 ∣ oddPartner ∧ oddPartner.totient = 6 * core.totient) ∨
    (∃ third : ℕ, third ≠ 3 * core ∧ third ≠ 6 * core ∧ third.totient = 3 * core.totient)

def H2 : Prop :=
  ∀ core : ℕ, 450 < core → core ≤ 600 → ¬ 2 ∣ core → 14243325497163 ∣ core →
    (343 ∣ core ∨ 757 ∣ core) →
    (∀ preimage : ℕ, preimage.totient = core.totient → preimage = core ∨ preimage = 2 * core) →
    (∃ preimage : ℕ, ¬ 2 ∣ preimage ∧ preimage.totient = 2 * core.totient) →
    (∀ preimage : ℕ, ¬ 2 ∣ preimage → preimage.totient = 2 * core.totient → ¬ 3 ∣ preimage) →
    (∃ oddPartner : ℕ, ¬ 2 ∣ oddPartner ∧ oddPartner.totient = 6 * core.totient) ∨
    (∃ third : ℕ, third ≠ 3 * core ∧ third ≠ 6 * core ∧ third.totient = 3 * core.totient)

theorem main : H1 → H2 → OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 core hlo hhi
  by_cases h : core ≤ 450
  · exact h1 core hlo h
  · exact h2 core (Nat.lt_of_not_ge h) hhi

end OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2_H2_R1_H2_R1_H1_R1
