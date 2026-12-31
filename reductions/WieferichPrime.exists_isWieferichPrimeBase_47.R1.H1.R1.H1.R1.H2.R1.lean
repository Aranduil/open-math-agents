import OMAReductions.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1_H1_R1_H1_R1

/-!
Refine H2 at a = 300.
-/

namespace OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1_H1_R1_H1_R1_H2_R1

open WieferichPrime

def H1 : Prop :=
  ∀ a : ℕ, 150 < a → a ≤ 300 → a ≤ 300 → {p : ℕ | IsWieferichPrimeBase a p}.Infinite

def H2 : Prop :=
  ∀ a : ℕ, 300 < a → a ≤ 300 → {p : ℕ | IsWieferichPrimeBase a p}.Infinite

theorem main : H1 → H2 → OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 a hlo
  by_cases h : a ≤ 300
  · exact h1 a hlo h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1_H1_R1_H1_R1_H2_R1
