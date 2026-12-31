import OMAReductions.R_oeis_a095259_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_oeis_a095259_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a095259
open scoped Classical

def H1 : Prop :=
  ∀ p r : ℕ, 300 < p → p ≤ 450 → p.Prime → 2 < p → ∃ C : ℕ, ∀ X : ℕ,
    #{x ∈ range X | ∃ i, a095258 (i+1) = p^r * x} ≤
      C * (1 + #{x ∈ range X | ∃ i, a095258 (i+1) = p^r * x ∧
        (p ∣ (2 + (prefixA095258 i).sum) / a095258 (i+1) ∨
         p ∣ (2 + (prefixA095258 i).sum) / a095258 (i+1) + 1)})

def H2 : Prop :=
  ∀ p r : ℕ, 450 < p → p ≤ 600 → p.Prime → 2 < p → ∃ C : ℕ, ∀ X : ℕ,
    #{x ∈ range X | ∃ i, a095258 (i+1) = p^r * x} ≤
      C * (1 + #{x ∈ range X | ∃ i, a095258 (i+1) = p^r * x ∧
        (p ∣ (2 + (prefixA095258 i).sum) / a095258 (i+1) ∨
         p ∣ (2 + (prefixA095258 i).sum) / a095258 (i+1) + 1)})

theorem main : H1 → H2 → OMA.R_oeis_a095259_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p r hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p r hlo h
  · exact h2 p r (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a095259_R1_H1_R1_H2_R1_H2_R1_H1_R1
