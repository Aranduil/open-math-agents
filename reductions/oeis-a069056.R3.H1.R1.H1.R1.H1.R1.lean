import OMAReductions.R_oeis_a069056_R3_H1_R1_H1_R1

/-!
Bisect H1 band (2, 152] at c = 77.
-/

namespace OMA.R_oeis_a069056_R3_H1_R1_H1_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ c : ℕ, 2 < c → c ≤ 77 → Even c → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P → 3 ≤ P.card →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ c - 1 → r ∈ P

def H2 : Prop :=
  ∀ c : ℕ, 77 < c → c ≤ 152 → Even c → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P → 3 ≤ P.card →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ c - 1 → r ∈ P

theorem main : H1 → H2 → OMA.R_oeis_a069056_R3_H1_R1_H1_R1.H1 := by
  intro h1 h2 c hlo hhi
  by_cases h : c ≤ 77
  · exact h1 c hlo h
  · exact h2 c (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a069056_R3_H1_R1_H1_R1_H1_R1
