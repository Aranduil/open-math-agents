import OMAReductions.R_oeis_a053403_R1_H2_R1_H1_R1

/-!
Refine H2 at c = 20.
-/

namespace OMA.R_oeis_a053403_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a053403

def H1 : Prop :=
  ∀ c : ℕ, 10 < c → c ≤ 20 → c ≤ 20 → ∀ p : ℕ, p.Prime → ∃ K : ℕ, ∀ k ≥ K, ∃ x, InP (x,c*p^k)

def H2 : Prop :=
  ∀ c : ℕ, 20 < c → c ≤ 20 → ∀ p : ℕ, p.Prime → ∃ K : ℕ, ∀ k ≥ K, ∃ x, InP (x,c*p^k)

theorem main : H1 → H2 → OMA.R_oeis_a053403_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 c hlo
  by_cases h : c ≤ 20
  · exact h1 c hlo h
  · exact h2 c (Nat.lt_of_not_ge h)

end OMA.R_oeis_a053403_R1_H2_R1_H1_R1_H2_R1
