import OMAReductions.R_oeis_a321576_R2_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a321576_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p q : ℕ, 600 < p → p ≤ 1200 → p.Prime → q.Prime → p ≠ q →
    (2^p - 1 ≡ 1 [MOD p*q]) → (2^q - 1 ≡ 1 [MOD p*q]) →
    ∃ d : ℕ, d ∣ 2^(p*q) - 1 ∧ ¬ (d ≡ 1 [MOD p*q])

def H2 : Prop :=
  ∀ p q : ℕ, 1200 < p → p.Prime → q.Prime → p ≠ q →
    (2^p - 1 ≡ 1 [MOD p*q]) → (2^q - 1 ≡ 1 [MOD p*q]) →
    ∃ d : ℕ, d ∣ 2^(p*q) - 1 ∧ ¬ (d ≡ 1 [MOD p*q])

theorem main : H1 → H2 → OMA.R_oeis_a321576_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 p q hlo
  by_cases h : p ≤ 1200
  · exact h1 p q hlo h
  · exact h2 p q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a321576_R2_H2_R1_H2_R1_H2_R1
