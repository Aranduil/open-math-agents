import OMAReductions.R_oeis_a006318_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (313, 626] at n = 469.
-/

namespace OMA.R_oeis_a006318_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset Polynomial OMA.S_oeis_a006318

def H1 : Prop :=
  ∀ n : ℕ, 313 < n → n ≤ 469 → n.Prime → ∀ p : ℕ, p.Prime → 2 * n + 3 ≤ p → p < n * (n + 1) →
    p % 4 = 1 → (schroder n : ZMod p) ≠ 0 →
    ¬ schroderPoly p n ∣ (X ^ (p - 1) - 1 : (ZMod p)[X])

def H2 : Prop :=
  ∀ n : ℕ, 469 < n → n ≤ 626 → n.Prime → ∀ p : ℕ, p.Prime → 2 * n + 3 ≤ p → p < n * (n + 1) →
    p % 4 = 1 → (schroder n : ZMod p) ≠ 0 →
    ¬ schroderPoly p n ∣ (X ^ (p - 1) - 1 : (ZMod p)[X])

theorem main : H1 → H2 → OMA.R_oeis_a006318_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 469
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a006318_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
