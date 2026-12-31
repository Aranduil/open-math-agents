import OMAReductions.R_oeis_a390352_R1_H2_R1_H1_R1

/-!
Refine H2 at m = 302.
-/

namespace OMA.R_oeis_a390352_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a390352

def H1 : Prop :=
  ∀ m : ℕ, 151 < m → m ≤ 302 → m ≤ 301 → Even m → 2 < m →
    ∀ r : ℚ, 0 < r → ∃ p ∈ P m, ∃ q ∈ P m, r = (p : ℚ) / q

def H2 : Prop :=
  ∀ m : ℕ, 302 < m → m ≤ 301 → Even m → 2 < m →
    ∀ r : ℚ, 0 < r → ∃ p ∈ P m, ∃ q ∈ P m, r = (p : ℚ) / q

theorem main : H1 → H2 → OMA.R_oeis_a390352_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 302
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a390352_R1_H2_R1_H1_R1_H2_R1
