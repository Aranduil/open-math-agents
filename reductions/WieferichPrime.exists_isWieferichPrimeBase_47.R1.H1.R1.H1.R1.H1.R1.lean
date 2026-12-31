import OMAReductions.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1_H1_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1_H1_R1_H1_R1_H1_R1

open WieferichPrime

def H1 : Prop :=
  ∀ a : ℕ, a ≤ 75 → {p : ℕ | IsWieferichPrimeBase a p}.Infinite

def H2 : Prop :=
  ∀ a : ℕ, 75 < a → a ≤ 150 → {p : ℕ | IsWieferichPrimeBase a p}.Infinite

theorem main : H1 → H2 → OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 a hhi
  by_cases h : a ≤ 75
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h) hhi

end OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1_H1_R1_H1_R1_H1_R1
