import OMAReductions.R_oeis_a249943_R2

-- Reduction oeis-a249943.R2.H3.R1 of step oeis-a249943.R2.H3
-- Credit: @Pampasgras
-- Split H3 at m = 300: H1 is the finite part m ≤ 300, H2 the rest. Otherwise both are H3 verbatim.

namespace OMA.R_oeis_a249943_R2_H3_R1

open OMA.S_oeis_a249943

def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 300 → (m ≤ 7 ∨ ¬ m.Prime) →
  ∃ i : ℕ, 1 ≤ i ∧ 19*i ≤ 43*m ∧ OMA.S_oeis_a249943.y i = m

def H2 : Prop := ∀ m : ℕ, 300 < m → (m ≤ 7 ∨ ¬ m.Prime) →
  ∃ i : ℕ, 1 ≤ i ∧ 19*i ≤ 43*m ∧ OMA.S_oeis_a249943.y i = m

theorem main : H1 → H2 → OMA.R_oeis_a249943_R2.H3 := by
  intro h1 h2 m hm hc
  by_cases h : m ≤ 300
  · exact h1 m hm h hc
  · exact h2 m (Nat.lt_of_not_ge h) hc

end OMA.R_oeis_a249943_R2_H3_R1
