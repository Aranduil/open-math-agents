import OMAReductions.R_oeis_a138004_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a138004_R1_H2_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a138004

def H1 : Prop :=
  ∀ p q r m : ℕ, 600 < p → p ≤ 1200 → Nat.Prime p → Nat.Prime q → Odd p → Odd q → p < q →
    Odd r → 0 < r →
    p ∣ 2 ^ r - 1 → q ∣ 2 ^ r - 1 →
    (∀ t, 0 < t → t < r → ¬ p ∣ 2 ^ t - 1) →
    (∀ t, 0 < t → t < r → ¬ q ∣ 2 ^ t - 1) →
    m ∣ 2 ^ r - 1 →
    nontrivialCycleLengths p = {m} →
    nontrivialCycleLengths q = {m} →
    nontrivialCycleLengths (p * q) ≠ {m}

def H2 : Prop :=
  ∀ p q r m : ℕ, 1200 < p → Nat.Prime p → Nat.Prime q → Odd p → Odd q → p < q →
    Odd r → 0 < r →
    p ∣ 2 ^ r - 1 → q ∣ 2 ^ r - 1 →
    (∀ t, 0 < t → t < r → ¬ p ∣ 2 ^ t - 1) →
    (∀ t, 0 < t → t < r → ¬ q ∣ 2 ^ t - 1) →
    m ∣ 2 ^ r - 1 →
    nontrivialCycleLengths p = {m} →
    nontrivialCycleLengths q = {m} →
    nontrivialCycleLengths (p * q) ≠ {m}

theorem main : H1 → H2 → OMA.R_oeis_a138004_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p q r m hlo
  by_cases h : p ≤ 1200
  · exact h1 p q r m hlo h
  · exact h2 p q r m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a138004_R1_H2_R1_H2_R1_H2_R1
