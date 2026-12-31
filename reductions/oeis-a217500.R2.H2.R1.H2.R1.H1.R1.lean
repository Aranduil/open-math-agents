import OMAReductions.R_oeis_a217500_R2_H2_R1_H2_R1

/-!
Bisect H1 band (351, 702] at n = 526.
-/

namespace OMA.R_oeis_a217500_R2_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a217500

def H1 : Prop :=
  ∀ n : ℕ, 351 < n → n ≤ 526 → (f n).Prime → f n % 3 = 2 → ¬ (2 * f n + 1).Prime → f n % 8 = 7 →
    ¬ (2 ^ f n - 1).Prime

/-! ### Lemmas copied from the merged reduction `oeis-a217500.R1` (credit @loopstudioapp) -/

def H2 : Prop :=
  ∀ n : ℕ, 526 < n → n ≤ 702 → (f n).Prime → f n % 3 = 2 → ¬ (2 * f n + 1).Prime → f n % 8 = 7 →
    ¬ (2 ^ f n - 1).Prime

/-! ### Lemmas copied from the merged reduction `oeis-a217500.R1` (credit @loopstudioapp) -/

theorem main : H1 → H2 → OMA.R_oeis_a217500_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 526
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a217500_R2_H2_R1_H2_R1_H1_R1
