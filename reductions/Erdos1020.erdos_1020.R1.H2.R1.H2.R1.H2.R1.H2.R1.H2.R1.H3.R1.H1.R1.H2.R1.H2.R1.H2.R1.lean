import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at r = 2440.
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Finset
open OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.BucketChebyshev

def H1 : Prop :=
  ∀ r : ℕ, 1220 < r → r ≤ 2440 → ∀ n k : ℕ, 5 ≤ k → k ≤ 40 → r * k < n →
    2 * n < 2 * (k - 1) + 3 * (r - 1) * (k - 1) + 4 * (r - 1) →
    Erdos1020.f n r k ≤ max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r)

def H2 : Prop :=
  ∀ r : ℕ, 2440 < r → ∀ n k : ℕ, 5 ≤ k → k ≤ 40 → r * k < n →
    2 * n < 2 * (k - 1) + 3 * (r - 1) * (k - 1) + 4 * (r - 1) →
    Erdos1020.f n r k ≤ max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r)

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 2440
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
