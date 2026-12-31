import OMAReductions.R_oeis_a085910_R2_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at d = 450.
-/

namespace OMA.R_oeis_a085910_R2_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a085910

def H1 : Prop :=
  ∀ d : ℕ, 300 < d → d ≤ 450 → ∀ h : {i : ℕ | 1 ≤ i ∧ primeGap i = d}.Finite, h.toFinset.card ≠ 1

def H2 : Prop :=
  ∀ d : ℕ, 450 < d → d ≤ 600 → ∀ h : {i : ℕ | 1 ≤ i ∧ primeGap i = d}.Finite, h.toFinset.card ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a085910_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 450
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a085910_R2_H1_R1_H2_R1_H1_R1
