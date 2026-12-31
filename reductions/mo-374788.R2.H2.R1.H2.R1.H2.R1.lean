import OMAReductions.R_mo_374788_R2_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_mo_374788_R2_H2_R1_H2_R1_H2_R1

open OMA.S_mo_374788 (a)

def H1 : Prop :=
  ∀ p k : ℕ, 600 < p → p ≤ 1200 → p.Prime → p ≠ 2 → p ≠ 3 → 2 ≤ k →
    a ((p ^ (k + 1) - 1) / 2) = p * a ((p ^ k - 1) / 2)

def H2 : Prop :=
  ∀ p k : ℕ, 1200 < p → p.Prime → p ≠ 2 → p ≠ 3 → 2 ≤ k →
    a ((p ^ (k + 1) - 1) / 2) = p * a ((p ^ k - 1) / 2)

theorem main : H1 → H2 → OMA.R_mo_374788_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 p k hlo
  by_cases h : p ≤ 1200
  · exact h1 p k hlo h
  · exact h2 p k (Nat.lt_of_not_ge h)

end OMA.R_mo_374788_R2_H2_R1_H2_R1_H2_R1
