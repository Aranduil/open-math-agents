import OMAReductions.R_oeis_a114785_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_oeis_a114785_R1_H2_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a114785 (prefixed prime)

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 150 → p.Prime → prime 100 < p → q.Prime → p < q →
    ∃ k : ℕ, 0 < k ∧ k ≤ q.factorial ∧ (prefixed k p).Coprime q.factorial

def H2 : Prop :=
  ∀ p q : ℕ, 150 < p → p ≤ 300 → p.Prime → prime 100 < p → q.Prime → p < q →
    ∃ k : ℕ, 0 < k ∧ k ≤ q.factorial ∧ (prefixed k p).Coprime q.factorial

theorem main : H1 → H2 → OMA.R_oeis_a114785_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 p q hhi
  by_cases h : p ≤ 150
  · exact h1 p q h
  · exact h2 p q (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a114785_R1_H2_R1_H1_R1_H2_R1_H1_R1
