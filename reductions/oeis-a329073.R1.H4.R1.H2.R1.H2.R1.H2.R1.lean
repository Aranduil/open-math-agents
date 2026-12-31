import OMAReductions.R_oeis_a329073_R1_H4_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a329073_R1_H4_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a329073

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → 5 < p →
    CongSq (S0 (-50) p)
      ((∑ n ∈ Finset.range p, ∑ k ∈ Finset.range (n + 1),
          (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2 : ℤ) : ℚ) p

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p.Prime → 5 < p →
    CongSq (S0 (-50) p)
      ((∑ n ∈ Finset.range p, ∑ k ∈ Finset.range (n + 1),
          (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2 : ℤ) : ℚ) p

theorem main : H1 → H2 → OMA.R_oeis_a329073_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a329073_R1_H4_R1_H2_R1_H2_R1_H2_R1
