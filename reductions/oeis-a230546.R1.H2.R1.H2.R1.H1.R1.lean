import OMAReductions.R_oeis_a230546_R1_H2_R1_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_oeis_a230546_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k p t : ℕ, k ≤ 150 → 2 ≤ k → p.Prime → p ^ 2 + 1 = 2 * k ^ 2 →
    1001 < k + t ^ 2 →
      ∃ l u : ℕ, k + t ^ 2 = l + u ^ 2 ∧ (2 * l ^ 2 - 1).Prime

def H2 : Prop :=
  ∀ k p t : ℕ, 150 < k → k ≤ 300 → 2 ≤ k → p.Prime → p ^ 2 + 1 = 2 * k ^ 2 →
    1001 < k + t ^ 2 →
      ∃ l u : ℕ, k + t ^ 2 = l + u ^ 2 ∧ (2 * l ^ 2 - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a230546_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k p t hhi
  by_cases h : k ≤ 150
  · exact h1 k p t h
  · exact h2 k p t (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a230546_R1_H2_R1_H2_R1_H1_R1
