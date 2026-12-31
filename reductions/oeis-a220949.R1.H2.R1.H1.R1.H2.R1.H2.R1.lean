import OMAReductions.R_oeis_a220949_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1600.
-/

namespace OMA.R_oeis_a220949_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Polynomial Finset OMA.S_oeis_a220949 OMA.R_oeis_a220949_R1

def H1 : Prop :=
  ∀ n : ℕ, 800 < n → n ≤ 1600 → ¬ (Nat.Prime (n + 1) ∧ orderOf (2 : ZMod (n + 1)) = n) →
    2 * (2 * n + 1) * (Nat.log 2 (2 * n + 1) + 1) ^ 2 ≤
      (∏ p ∈ (n + 1).primeFactors.filter (fun p => 2 < p ∧ ¬ p ^ 2 ∣ n + 1), p) ^ 2 →
    Irreducible (P n) →
    Irreducible ((P n).map (Int.castRingHom ℚ)) →
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ n ^ 2 + 22 ∧ ¬ p ∣ (n + 1) ∧ ¬ p ∣ (2 * n + 1) ∧
      Irreducible ((P n).map (Int.castRingHom (ZMod p)))

def H2 : Prop :=
  ∀ n : ℕ, 1600 < n → ¬ (Nat.Prime (n + 1) ∧ orderOf (2 : ZMod (n + 1)) = n) →
    2 * (2 * n + 1) * (Nat.log 2 (2 * n + 1) + 1) ^ 2 ≤
      (∏ p ∈ (n + 1).primeFactors.filter (fun p => 2 < p ∧ ¬ p ^ 2 ∣ n + 1), p) ^ 2 →
    Irreducible (P n) →
    Irreducible ((P n).map (Int.castRingHom ℚ)) →
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ n ^ 2 + 22 ∧ ¬ p ∣ (n + 1) ∧ ¬ p ∣ (2 * n + 1) ∧
      Irreducible ((P n).map (Int.castRingHom (ZMod p)))

theorem main : H1 → H2 → OMA.R_oeis_a220949_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a220949_R1_H2_R1_H1_R1_H2_R1_H2_R1
