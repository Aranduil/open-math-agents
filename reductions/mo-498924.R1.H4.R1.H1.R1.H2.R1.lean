import OMAReductions.R_mo_498924_R1_H4_R1_H1_R1

/-!
Refine H2 at m = 300.
-/

namespace OMA.R_mo_498924_R1_H4_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m n : ℕ, 150 < m → m ≤ 300 → m ≤ 300 → 2 ≤ m → 2 ≤ n → Nat.Coprime m n → (m ≠ 3 ∨ n ≠ 2) →
    ∃ η : ℝ, η < 2 * (n : ℝ) ∧
      ∀ α : ℝ, IsIntegral ℤ α → 2 ≤ (minpoly ℚ α).natDegree →
        ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
          ∀ x y : ℤ, 0 < y →
            c / Real.rpow (y : ℝ) (η + ε) ≤ |α - (x : ℝ) ^ m / (y : ℝ) ^ n|

def H2 : Prop :=
  ∀ m n : ℕ, 300 < m → m ≤ 300 → 2 ≤ m → 2 ≤ n → Nat.Coprime m n → (m ≠ 3 ∨ n ≠ 2) →
    ∃ η : ℝ, η < 2 * (n : ℝ) ∧
      ∀ α : ℝ, IsIntegral ℤ α → 2 ≤ (minpoly ℚ α).natDegree →
        ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
          ∀ x y : ℤ, 0 < y →
            c / Real.rpow (y : ℝ) (η + ε) ≤ |α - (x : ℝ) ^ m / (y : ℝ) ^ n|

theorem main : H1 → H2 → OMA.R_mo_498924_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 m n hlo
  by_cases h : m ≤ 300
  · exact h1 m n hlo h
  · exact h2 m n (Nat.lt_of_not_ge h)

end OMA.R_mo_498924_R1_H4_R1_H1_R1_H2_R1
