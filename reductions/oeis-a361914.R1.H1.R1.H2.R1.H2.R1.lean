import OMAReductions.R_oeis_a361914_R1_H1_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a361914_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p b c l : ℕ, 600 < p → p ≤ 1200 → p.Prime → 2 ≤ b → 2 ≤ c → l.Prime → 5 ≤ l →
    p = ∑ i ∈ Finset.range 3, b ^ i → p = ∑ i ∈ Finset.range l, c ^ i → p = 31 ∨ p = 8191

def H2 : Prop :=
  ∀ p b c l : ℕ, 1200 < p → p.Prime → 2 ≤ b → 2 ≤ c → l.Prime → 5 ≤ l →
    p = ∑ i ∈ Finset.range 3, b ^ i → p = ∑ i ∈ Finset.range l, c ^ i → p = 31 ∨ p = 8191

theorem main : H1 → H2 → OMA.R_oeis_a361914_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p b c l hlo
  by_cases h : p ≤ 1200
  · exact h1 p b c l hlo h
  · exact h2 p b c l (Nat.lt_of_not_ge h)

end OMA.R_oeis_a361914_R1_H1_R1_H2_R1_H2_R1
