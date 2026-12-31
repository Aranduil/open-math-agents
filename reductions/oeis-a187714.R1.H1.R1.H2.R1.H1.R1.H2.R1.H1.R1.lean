import OMAReductions.R_oeis_a187714_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (297862298738092161, 595724597476184322] at t = 446793448107138241.
-/

namespace OMA.R_oeis_a187714_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ t : ℕ, 297862298738092161 < t → t ≤ 446793448107138241 → t < 595724597476184067 → Even t →
    (∀ a : ℕ, 12 * t + 9 ≠ a ^ 2) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Nat.Prime ((12 * t + 9) * 2 ^ k - 1)) →
    ∃ k : ℕ, 4 ≤ k ∧ Nat.Prime ((12 * t + 9) * 2 ^ k - 1)

def H2 : Prop :=
  ∀ t : ℕ, 446793448107138241 < t → t ≤ 595724597476184322 → t < 595724597476184067 → Even t →
    (∀ a : ℕ, 12 * t + 9 ≠ a ^ 2) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Nat.Prime ((12 * t + 9) * 2 ^ k - 1)) →
    ∃ k : ℕ, 4 ≤ k ∧ Nat.Prime ((12 * t + 9) * 2 ^ k - 1)

theorem main : H1 → H2 → OMA.R_oeis_a187714_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 t hlo hhi
  by_cases h : t ≤ 446793448107138241
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a187714_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
