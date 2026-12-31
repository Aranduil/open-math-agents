import OMAReductions.R_WieferichPrime_infinite_isWieferichPrimeBase_R1_H2_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a : ℕ, a ≤ 300 → a.Prime → ∀ m : ℕ, ∃ N : ℕ,
    m ≤ ({p : ℕ | IsWieferichPrimeBase a p} ∩ Set.Iio N).ncard

def H2 : Prop :=
  ∀ a : ℕ, 300 < a → a.Prime → ∀ m : ℕ, ∃ N : ℕ,
    m ≤ ({p : ℕ | IsWieferichPrimeBase a p} ∩ Set.Iio N).ncard

theorem main : H1 → H2 → OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R1_H2_R1.H1 := by
  intro h1 h2 a
  by_cases hle : a ≤ 300
  · exact h1 a hle
  · exact h2 a (by omega)

end OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R1_H2_R1_H1_R1
