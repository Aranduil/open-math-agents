import OMAReductions.R_oeis_a081169_R2_H2_R1_H2_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_oeis_a081169_R2_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a081169

def H1 : Prop :=
  ∀ m p : ℕ, m ≤ 150 → 1 ≤ m → 0 < p → (tmap^[p]) m = m → m ∈ loopEntries

def H2 : Prop :=
  ∀ m p : ℕ, 150 < m → m ≤ 300 → 1 ≤ m → 0 < p → (tmap^[p]) m = m → m ∈ loopEntries

theorem main : H1 → H2 → OMA.R_oeis_a081169_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 m p hhi
  by_cases h : m ≤ 150
  · exact h1 m p h
  · exact h2 m p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a081169_R2_H2_R1_H2_R1_H1_R1
