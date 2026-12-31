import OMAReductions.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R1
import Mathlib
namespace OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R1_H2_R1
def H1 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → p = 7 → (EswarathasanLevineConjecture.harmonicNumDivisibleSet p).Finite
def H2 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → p ≠ 7 → (EswarathasanLevineConjecture.harmonicNumDivisibleSet p).Finite
theorem main : H1 → H2 → OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R1.H2 := by
  intro h1 h2 p hp h7
  by_cases h : p = 7
  · exact h1 p hp h7 h
  · exact h2 p hp h7 h
end OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R1_H2_R1
