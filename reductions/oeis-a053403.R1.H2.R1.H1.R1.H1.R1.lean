import OMAReductions.R_oeis_a053403_R1_H2_R1_H1_R1

/-!
Bisect H1 band (0, 10] at c = 5.
-/

namespace OMA.R_oeis_a053403_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a053403

def H1 : Prop :=
  ∀ c : ℕ, 0 < c → c ≤ 5 → ∀ p : ℕ, p.Prime → ∃ K : ℕ, ∀ k ≥ K, ∃ x, InP (x,c*p^k)

def H2 : Prop :=
  ∀ c : ℕ, 5 < c → c ≤ 10 → ∀ p : ℕ, p.Prime → ∃ K : ℕ, ∀ k ≥ K, ∃ x, InP (x,c*p^k)

theorem main : H1 → H2 → OMA.R_oeis_a053403_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 c hlo hhi
  by_cases h : c ≤ 5
  · exact h1 c hlo h
  · exact h2 c (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a053403_R1_H2_R1_H1_R1_H1_R1
