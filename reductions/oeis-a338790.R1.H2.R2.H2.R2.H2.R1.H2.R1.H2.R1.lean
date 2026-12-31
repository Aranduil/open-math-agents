import OMAReductions.R_oeis_a338790_R1_H2_R2_H2_R2_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a338790_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a338790 (rad)
open OMA.R_oeis_a338790_R1 (sigma_prod rad_sq sig_one sig_ge fact_pos)
open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → 4 ∣ n → 5 ≤ n.primeFactors.card →
    ∀ x y : ℕ, x ∈ n.primeFactors → y ∈ n.primeFactors →
    n.factorization x = 1 → n.factorization y = 1 → x ≠ y → x % 4 = 1 → y % 4 = 1 →
    y % 3 = 1 → ∀ a ∈ n.primeFactors, n.factorization a = 2 →
    a ∣ x + 1 → y ∣ a^2 + a + 1 →
    rad n ^ 2 ≠ sigma 1 n

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → 4 ∣ n → 5 ≤ n.primeFactors.card →
    ∀ x y : ℕ, x ∈ n.primeFactors → y ∈ n.primeFactors →
    n.factorization x = 1 → n.factorization y = 1 → x ≠ y → x % 4 = 1 → y % 4 = 1 →
    y % 3 = 1 → ∀ a ∈ n.primeFactors, n.factorization a = 2 →
    a ∣ x + 1 → y ∣ a^2 + a + 1 →
    rad n ^ 2 ≠ sigma 1 n

theorem main : H1 → H2 → OMA.R_oeis_a338790_R1_H2_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a338790_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1
