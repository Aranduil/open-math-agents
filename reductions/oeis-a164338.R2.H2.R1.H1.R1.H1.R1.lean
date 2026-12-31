import OMAReductions.R_oeis_a164338_R2_H2_R1_H1_R1

/-!
Refine H1 at n = 10.
-/

namespace OMA.R_oeis_a164338_R2_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a164338
open OMA.R_oeis_a164338_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 10 → (Nat.digits 10 n).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 n, 0 < d) →
    n % 9 = 0 → ¬ Function.Injective (fun j : ℕ => (rats^[j]) n)

def H2 : Prop :=
  ∀ n : ℕ, 10 < n → (Nat.digits 10 n).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 n, 0 < d) →
    n % 9 = 0 → ¬ Function.Injective (fun j : ℕ => (rats^[j]) n)

theorem main : H1 → H2 → OMA.R_oeis_a164338_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 10
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a164338_R2_H2_R1_H1_R1_H1_R1
