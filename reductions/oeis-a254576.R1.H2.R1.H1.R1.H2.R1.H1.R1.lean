import OMAReductions.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p c : ℕ, p ≤ 150 → p.Prime → 4 ≤ c → Squarefree (p - 2) → 3 ∣ p - 2 →
    Nat.gcd (p - 2) (Nat.totient (p - 2)) = 1 →
    p - 1 ≠ Nat.totient (p - 2) * c

def H2 : Prop :=
  ∀ p c : ℕ, 150 < p → p ≤ 300 → p.Prime → 4 ≤ c → Squarefree (p - 2) → 3 ∣ p - 2 →
    Nat.gcd (p - 2) (Nat.totient (p - 2)) = 1 →
    p - 1 ≠ Nat.totient (p - 2) * c

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 p c hhi
  by_cases h : p ≤ 150
  · exact h1 p c h
  · exact h2 p c (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1_H1_R1
