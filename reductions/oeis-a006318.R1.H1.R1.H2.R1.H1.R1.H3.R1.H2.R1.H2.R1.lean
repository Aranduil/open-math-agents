import OMAReductions.R_oeis_a006318_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1348.
-/

namespace OMA.R_oeis_a006318_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

open Finset Polynomial OMA.S_oeis_a006318

def H1 : Prop :=
  ∀ n : ℕ, 674 < n → n ≤ 1348 → n.Prime → ∀ p : ℕ, p.Prime → 2 * n + 1 ≤ p → p < n * (n + 1) →
    p % 4 = 3 → (schroder n : ZMod p) = 0 → (schroder (n - 1) : ZMod p) ≠ 0 →
    ¬ schroderPoly p (n - 1) ∣ (X ^ (p - 1) - 1 : (ZMod p)[X])

def H2 : Prop :=
  ∀ n : ℕ, 1348 < n → n.Prime → ∀ p : ℕ, p.Prime → 2 * n + 1 ≤ p → p < n * (n + 1) →
    p % 4 = 3 → (schroder n : ZMod p) = 0 → (schroder (n - 1) : ZMod p) ≠ 0 →
    ¬ schroderPoly p (n - 1) ∣ (X ^ (p - 1) - 1 : (ZMod p)[X])

theorem main : H1 → H2 → OMA.R_oeis_a006318_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1348
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a006318_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
