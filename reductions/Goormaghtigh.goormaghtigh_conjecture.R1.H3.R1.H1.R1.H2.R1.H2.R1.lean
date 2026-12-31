import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R1_H1_R1_H2_R1

/-!
Refine H2 at x = 1200.
-/

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R1_H1_R1_H2_R1_H2_R1

open Goormaghtigh Finset

def H1 : Prop :=
  ∀ x y m n : ℕ, 600 < x → x ≤ 1200 → 3 ≤ x → x < y → Odd x → Odd y →
    4 ≤ n → n < m → 6 ≤ m → Even m → Even n →
    (x + 1) ∣ repunit x m → (y + 1) ∣ repunit y n →
    (y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1) →
    repunit x m = repunit y n →
    False

def H2 : Prop :=
  ∀ x y m n : ℕ, 1200 < x → 3 ≤ x → x < y → Odd x → Odd y →
    4 ≤ n → n < m → 6 ≤ m → Even m → Even n →
    (x + 1) ∣ repunit x m → (y + 1) ∣ repunit y n →
    (y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1) →
    repunit x m = repunit y n →
    False

theorem main : H1 → H2 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 x y m n hlo
  by_cases h : x ≤ 1200
  · exact h1 x y m n hlo h
  · exact h2 x y m n (Nat.lt_of_not_ge h)

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R1_H1_R1_H2_R1_H2_R1
