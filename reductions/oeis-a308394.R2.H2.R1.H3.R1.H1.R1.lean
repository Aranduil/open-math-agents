import OMAReductions.R_oeis_a308394_R2_H2_R1_H3_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_oeis_a308394_R2_H2_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ p q k s : ℕ, p ≤ 150 → p.Prime → q.Prime → 2 < p → p < q → 2 ≤ k →
    5 ≤ s → 2 < Nat.gcd s (q-1) → ((p^k : ℕ) : ZMod q)^2 ≠ 1 →
    Nat.Coprime (s+1) (k*s+1) → p^(k*s+1)+q = q^(s+1)+p → False

def H2 : Prop :=
  ∀ p q k s : ℕ, 150 < p → p ≤ 300 → p.Prime → q.Prime → 2 < p → p < q → 2 ≤ k →
    5 ≤ s → 2 < Nat.gcd s (q-1) → ((p^k : ℕ) : ZMod q)^2 ≠ 1 →
    Nat.Coprime (s+1) (k*s+1) → p^(k*s+1)+q = q^(s+1)+p → False

theorem main : H1 → H2 → OMA.R_oeis_a308394_R2_H2_R1_H3_R1.H1 := by
  intro h1 h2 p q k s hhi
  by_cases h : p ≤ 150
  · exact h1 p q k s h
  · exact h2 p q k s (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a308394_R2_H2_R1_H3_R1_H1_R1
