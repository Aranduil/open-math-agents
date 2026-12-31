import OMAReductions.R_oeis_a019442_R1_H2_R1

/-!
Split tail 1 < q at q = 301.
-/

namespace OMA.R_oeis_a019442_R1_H2_R1_H2_R1

open OMA.S_oeis_a019442

def H1 : Prop :=
  ∀ q : ℕ, 1 < q → q ≤ 301 → Odd q → ¬ (4 * q - 1).Prime →
    (¬ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e = 4 * q - 1) →
    (¬ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e = 2 * q - 1) →
    HasHadamard (4 * q)

def H2 : Prop :=
  ∀ q : ℕ, 301 < q → Odd q → ¬ (4 * q - 1).Prime →
    (¬ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e = 4 * q - 1) →
    (¬ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e = 2 * q - 1) →
    HasHadamard (4 * q)

theorem main : H1 → H2 → OMA.R_oeis_a019442_R1_H2_R1.H2 := by
  intro h1 h2 q hlo
  by_cases hle : q ≤ 301
  · exact h1 q hlo hle
  · exact h2 q (by omega)

end OMA.R_oeis_a019442_R1_H2_R1_H2_R1
