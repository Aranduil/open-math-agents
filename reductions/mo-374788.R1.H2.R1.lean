import OMAReductions.R_mo_374788_R1
import Mathlib

open OMA.S_mo_374788

/-! Split at the least admissible value. -/

namespace OMA.R_mo_374788_R1_H2_R1

def H1 : Prop := ∀ p : ℕ, p.Prime → 4000 < p → p = 4001 → ¬ p ^ 3 ∣ (2 : ℕ) ^ (p - 1) - 1
def H2 : Prop := ∀ p : ℕ, p.Prime → 4000 < p → p ≠ 4001 → ¬ p ^ 3 ∣ (2 : ℕ) ^ (p - 1) - 1
theorem main : H1 → H2 → OMA.R_mo_374788_R1.H2 := by
  intro hA hB p
  intro h1
  intro h2
  by_cases h : p = 4001
  · exact hA p h1 h2 h
  · exact hB p h1 h2 h
end OMA.R_mo_374788_R1_H2_R1
