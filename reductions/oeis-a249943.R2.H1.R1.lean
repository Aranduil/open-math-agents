import OMAReductions.R_oeis_a249943_R2

-- Reduction oeis-a249943.R2.H1.R1 of step oeis-a249943.R2.H1
-- Credit: @Pampasgras
-- Split H1 at p = 300: H1 is the finite part 7 < p ≤ 300, H2 the tail p > 300.

namespace OMA.R_oeis_a249943_R2_H1_R1

open OMA.S_oeis_a249943

def H1 : Prop := ∀ p : ℕ, p.Prime → 7 < p → p ≤ 300 → ∃ j : ℕ, 19*(j+6) ≤ 43*p ∧
  ∃ r : ℕ, r.Prime ∧ p ≤ r ∧ ∃ z ∈ terms (j+1), r ∣ z

def H2 : Prop := ∀ p : ℕ, p.Prime → 300 < p → ∃ j : ℕ, 19*(j+6) ≤ 43*p ∧
  ∃ r : ℕ, r.Prime ∧ p ≤ r ∧ ∃ z ∈ terms (j+1), r ∣ z

theorem main : H1 → H2 → OMA.R_oeis_a249943_R2.H1 := by
  intro h1 h2 p hp hb
  by_cases h : p ≤ 300
  · exact h1 p hp hb h
  · exact h2 p hp (Nat.lt_of_not_ge h)

end OMA.R_oeis_a249943_R2_H1_R1
