import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4_H3_R1

/-!
Bisect H1 at x = 150.
-/

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4_H3_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ x y m n : ℕ, x ≤ 150 → 3 ≤ x → x < y → 4 ≤ n → n < m →
    (Odd x → Odd m) → (Odd y → Odd n) →
    (Goormaghtigh.repunit x m).Coprime (x * y) →
    x ^ (m - 1) < y ^ n → y ^ (n - 1) < x ^ m →
    (y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1) →
    Goormaghtigh.repunit x m = Goormaghtigh.repunit y n →
    m ≠ 2 * n - 1 →
    ¬ (y = x + 2 ∧ Even m ∧ Even n ∧ Odd x) →
    False

def H2 : Prop :=
  ∀ x y m n : ℕ, 150 < x → x ≤ 300 → 3 ≤ x → x < y → 4 ≤ n → n < m →
    (Odd x → Odd m) → (Odd y → Odd n) →
    (Goormaghtigh.repunit x m).Coprime (x * y) →
    x ^ (m - 1) < y ^ n → y ^ (n - 1) < x ^ m →
    (y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1) →
    Goormaghtigh.repunit x m = Goormaghtigh.repunit y n →
    m ≠ 2 * n - 1 →
    ¬ (y = x + 2 ∧ Even m ∧ Even n ∧ Odd x) →
    False

theorem main : H1 → H2 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4_H3_R1.H1 := by
  intro h1 h2 x y m n hhi
  by_cases h : x ≤ 150
  · exact h1 x y m n h
  · exact h2 x y m n (Nat.lt_of_not_ge h) hhi

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4_H3_R1_H1_R1
