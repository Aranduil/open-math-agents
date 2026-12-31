import OMAReductions.R_oeis_a191363_R1_H1_R2_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_oeis_a191363_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ m p : ℕ, 600 < m → m ≤ 1200 → 1 < m → Odd m → p.Prime → p%16 = 3 → p.Coprime m →
    IsSquare m → (2*m-sigma 1 m)%4 = 1 →
    (¬ ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ m = q^e) →
    (p+1)*sigma 1 m+2 ≠ 2*(p*m)

def H2 : Prop :=
  ∀ m p : ℕ, 1200 < m → 1 < m → Odd m → p.Prime → p%16 = 3 → p.Coprime m →
    IsSquare m → (2*m-sigma 1 m)%4 = 1 →
    (¬ ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ m = q^e) →
    (p+1)*sigma 1 m+2 ≠ 2*(p*m)

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H1_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m p hlo
  by_cases h : m ≤ 1200
  · exact h1 m p hlo h
  · exact h2 m p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a191363_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1
