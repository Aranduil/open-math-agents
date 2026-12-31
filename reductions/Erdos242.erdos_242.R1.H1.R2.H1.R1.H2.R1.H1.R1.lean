import OMAReductions.R_Erdos242_erdos_242_R1_H1_R2_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_Erdos242_erdos_242_R1_H1_R2_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 450 → p.Prime → p % 24 = 1 → p % 5 = 1 →
    (∀ q : ℕ, q % 4 = 3 → ¬ q ∣ p + 1 ∧ ¬ q ∣ p + 4) →
    (∃ a c d : ℕ, 0 < a ∧ 0 < c ∧ 0 < d ∧ 4 * a * c * d - 1 ∣ c * p + a) ∨
    (∃ c d k s : ℕ, 0 < c ∧ 0 < d ∧ k * s = 4 * c * c * d + 1 ∧ 4 * c * d ∣ p + s)

def H2 : Prop :=
  ∀ p : ℕ, 450 < p → p ≤ 600 → p.Prime → p % 24 = 1 → p % 5 = 1 →
    (∀ q : ℕ, q % 4 = 3 → ¬ q ∣ p + 1 ∧ ¬ q ∣ p + 4) →
    (∃ a c d : ℕ, 0 < a ∧ 0 < c ∧ 0 < d ∧ 4 * a * c * d - 1 ∣ c * p + a) ∨
    (∃ c d k s : ℕ, 0 < c ∧ 0 < d ∧ k * s = 4 * c * c * d + 1 ∧ 4 * c * d ∣ p + s)

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 p hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos242_erdos_242_R1_H1_R2_H1_R1_H2_R1_H1_R1
