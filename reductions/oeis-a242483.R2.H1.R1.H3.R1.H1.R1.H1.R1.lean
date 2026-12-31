import OMAReductions.R_oeis_a242483_R2_H1_R1_H3_R1_H1_R1

/-!
Bisect H1 at p = 75.
-/

namespace OMA.R_oeis_a242483_R2_H1_R1_H3_R1_H1_R1_H1_R1

open OMA.S_oeis_a242483

def H1 : Prop :=
  ∀ p e m : ℕ, p ≤ 75 → p.Prime → p % 4 = 1 → e % 4 = 1 → Odd m → 1 < m → ¬ p ∣ m →
    sigma (p ^ e * m ^ 2) ≠ 2 * (p ^ e * m ^ 2)

def H2 : Prop :=
  ∀ p e m : ℕ, 75 < p → p ≤ 150 → p.Prime → p % 4 = 1 → e % 4 = 1 → Odd m → 1 < m → ¬ p ∣ m →
    sigma (p ^ e * m ^ 2) ≠ 2 * (p ^ e * m ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a242483_R2_H1_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 p e m hhi
  by_cases h : p ≤ 75
  · exact h1 p e m h
  · exact h2 p e m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a242483_R2_H1_R1_H3_R1_H1_R1_H1_R1
