import OMAReductions.R_oeis_a321576_R3_H2_R1_H1_R1

/-!
Bisect H1 at p = 75.
-/

namespace OMA.R_oeis_a321576_R3_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 75 → p.Prime → q.Prime → p ≠ q →
    (2 ^ p - 1 ≡ 1 [MOD p * q]) → (2 ^ q - 1 ≡ 1 [MOD p * q]) →
    ∃ r : ℕ, r.Prime ∧ (r ∣ 2 ^ p - 1 ∨ r ∣ 2 ^ q - 1) ∧ ¬ (r ≡ 1 [MOD p * q])

def H2 : Prop :=
  ∀ p q : ℕ, 75 < p → p ≤ 150 → p.Prime → q.Prime → p ≠ q →
    (2 ^ p - 1 ≡ 1 [MOD p * q]) → (2 ^ q - 1 ≡ 1 [MOD p * q]) →
    ∃ r : ℕ, r.Prime ∧ (r ∣ 2 ^ p - 1 ∨ r ∣ 2 ^ q - 1) ∧ ¬ (r ≡ 1 [MOD p * q])

theorem main : H1 → H2 → OMA.R_oeis_a321576_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 p q hhi
  by_cases h : p ≤ 75
  · exact h1 p q h
  · exact h2 p q (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a321576_R3_H2_R1_H1_R1_H1_R1
