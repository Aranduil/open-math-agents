import OMAReductions.R_mse_1861380_R1

/-!
Split step `mse-1861380.R1.H2` at `n = 26`.
H1 is the finite range `4 ≤ n ≤ 26`, checked by kernel computation with a witness table.
H2 is the remaining tail `26 < n`.
-/

namespace OMA.R_mse_1861380_R1_H2_R1

/-- The finite range `4 ≤ n ≤ 26`. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n ≤ 26 → n % 2 = 0 →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ p - q = 2 ^ n

/-- The tail `26 < n`. -/
def H2 : Prop := ∀ n : ℕ, 26 < n → n % 2 = 0 →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ p - q = 2 ^ n

theorem main : H1 → H2 → OMA.R_mse_1861380_R1.H2 := by
  intro h1 h2 n hn hpar
  by_cases hle : n ≤ 26
  · exact h1 n hn hle hpar
  · exact h2 n (by omega) hpar

end OMA.R_mse_1861380_R1_H2_R1
