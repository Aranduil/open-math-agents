import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 at e = 75.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ e b t : ℕ, e ≤ 75 → Even e → ¬ 3 ∣ e → Odd b → ¬ 3 ∣ b → ¬ 11 ∣ b →
    (∀ p : ℕ, p.Prime → p ∣ t → 67 ≤ p) →
    5 * t = sigma 1 (11 ^ (e + 2)) * b →
    sigma 1 t ≠ 27 * 11 ^ e * b

def H2 : Prop :=
  ∀ e b t : ℕ, 75 < e → e ≤ 150 → Even e → ¬ 3 ∣ e → Odd b → ¬ 3 ∣ b → ¬ 11 ∣ b →
    (∀ p : ℕ, p.Prime → p ∣ t → 67 ≤ p) →
    5 * t = sigma 1 (11 ^ (e + 2)) * b →
    sigma 1 t ≠ 27 * 11 ^ e * b

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 e b t hhi
  by_cases h : e ≤ 75
  · exact h1 e b t h
  · exact h2 e b t (Nat.lt_of_not_ge h) hhi

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1
