import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R2_H2_R1_H2_R1

/-!
Refine H2 at x = 1200.
-/

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R2_H2_R1_H2_R1_H2_R1

open Goormaghtigh

def H1 : Prop :=
  ∀ x g c m n : ℕ, 600 < x → x ≤ 1200 → 2 ≤ x → 4 ≤ n → n < m → 1 < g → 0 < c →
    x.gcd (x + g ^ n * c) = g → c.Coprime x → c ∣ repunit x (m - n) →
    x.primeFactors ≠ (x + g ^ n * c).primeFactors →
    repunit x m = repunit (x + g ^ n * c) n →
      repunit x m = 31 ∨ repunit x m = 8191

def H2 : Prop :=
  ∀ x g c m n : ℕ, 1200 < x → 2 ≤ x → 4 ≤ n → n < m → 1 < g → 0 < c →
    x.gcd (x + g ^ n * c) = g → c.Coprime x → c ∣ repunit x (m - n) →
    x.primeFactors ≠ (x + g ^ n * c).primeFactors →
    repunit x m = repunit (x + g ^ n * c) n →
      repunit x m = 31 ∨ repunit x m = 8191

theorem main : H1 → H2 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 x g c m n hlo
  by_cases h : x ≤ 1200
  · exact h1 x g c m n hlo h
  · exact h2 x g c m n (Nat.lt_of_not_ge h)

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R2_H2_R1_H2_R1_H2_R1
