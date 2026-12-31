import OMAReductions.R_mo_224254_R1_H2_R1

/-!
Refine H2 at n = 800.
-/

namespace OMA.R_mo_224254_R1_H2_R1_H2_R1

open OMA.S_mo_224254

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 800 → -(Real.log (n + 2) ^ 2 * Real.sqrt (n + 2)) <
      (pi2 n : ℝ) - 2 * twinConst * ∫ x in (2 : ℝ)..n, 1 / Real.log x ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 800 < n → -(Real.log (n + 2) ^ 2 * Real.sqrt (n + 2)) <
      (pi2 n : ℝ) - 2 * twinConst * ∫ x in (2 : ℝ)..n, 1 / Real.log x ^ 2

theorem main : H1 → H2 → OMA.R_mo_224254_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 800
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_224254_R1_H2_R1_H2_R1
