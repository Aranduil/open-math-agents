import OMAReductions.R_Kurepa_kurepa_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 204000.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Kurepa Finset

def H1 : Prop :=
  ∀ p : ℕ, 102000 < p → p ≤ 204000 → p.Prime → p % 4 = 3 →
    (∑ k ∈ Finset.Icc 1 (p - 2), (-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹) ≠ 0

def H2 : Prop :=
  ∀ p : ℕ, 204000 < p → p.Prime → p % 4 = 3 →
    (∑ k ∈ Finset.Icc 1 (p - 2), (-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹) ≠ 0

theorem main : H1 → H2 → OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 204000
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
