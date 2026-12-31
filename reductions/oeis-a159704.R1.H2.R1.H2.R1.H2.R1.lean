import OMAReductions.R_oeis_a159704_R1_H2_R1_H2_R1

/-!
Split tail 20200 < m at m = 21200.
-/

namespace OMA.R_oeis_a159704_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 20200 < m → m ≤ 21200 → m % 3 = 1 → (2 * m) % 5 < 3 → ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime

def H2 : Prop :=
  ∀ m : ℕ, 21200 < m → m % 3 = 1 → (2 * m) % 5 < 3 → ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime

theorem main : H1 → H2 → OMA.R_oeis_a159704_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 21200
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a159704_R1_H2_R1_H2_R1_H2_R1
