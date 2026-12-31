import OMAReductions.R_oeis_a081169_R2_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_oeis_a081169_R2_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a081169

def H1 : Prop :=
  ∀ m p : ℕ, 600 < m → m ≤ 1200 → 1 ≤ m → 0 < p → (tmap^[p]) m = m → m ∈ loopEntries

def H2 : Prop :=
  ∀ m p : ℕ, 1200 < m → 1 ≤ m → 0 < p → (tmap^[p]) m = m → m ∈ loopEntries

theorem main : H1 → H2 → OMA.R_oeis_a081169_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m p hlo
  by_cases h : m ≤ 1200
  · exact h1 m p hlo h
  · exact h2 m p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a081169_R2_H1_R1_H2_R1_H2_R1_H2_R1
