import OMAReductions.R_oeis_a376336_R1

namespace OMA.R_oeis_a376336_R1_H2_R1

open OMA.S_oeis_a376336

/-- Divisibility witnesses for 401 through 1000. -/
def H1 : Prop := ∀ n : ℕ, 400 < n → n ≤ 1000 → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m

/-- Divisibility witnesses above 1000. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m

theorem main : H1 → H2 → OMA.R_oeis_a376336_R1.H2 := by
  intro finite tail n hn
  by_cases hb : n ≤ 1000
  · exact finite n hn hb
  · exact tail n (by omega)

end OMA.R_oeis_a376336_R1_H2_R1
