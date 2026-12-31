import OMAReductions.R_mo_498924_R1_H4_R1_H1_R1

/-!
Bisect H1 at m = 75.
-/

namespace OMA.R_mo_498924_R1_H4_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 75 → 2 ≤ m → 2 ≤ n → Nat.Coprime m n → (m ≠ 3 ∨ n ≠ 2) →
    ∃ η : ℝ, η < 2 * (n : ℝ) ∧
      ∀ α : ℝ, IsIntegral ℤ α → 2 ≤ (minpoly ℚ α).natDegree →
        ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
          ∀ x y : ℤ, 0 < y →
            c / Real.rpow (y : ℝ) (η + ε) ≤ |α - (x : ℝ) ^ m / (y : ℝ) ^ n|

def H2 : Prop :=
  ∀ m n : ℕ, 75 < m → m ≤ 150 → 2 ≤ m → 2 ≤ n → Nat.Coprime m n → (m ≠ 3 ∨ n ≠ 2) →
    ∃ η : ℝ, η < 2 * (n : ℝ) ∧
      ∀ α : ℝ, IsIntegral ℤ α → 2 ≤ (minpoly ℚ α).natDegree →
        ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
          ∀ x y : ℤ, 0 < y →
            c / Real.rpow (y : ℝ) (η + ε) ≤ |α - (x : ℝ) ^ m / (y : ℝ) ^ n|

theorem main : H1 → H2 → OMA.R_mo_498924_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 m n hhi
  by_cases h : m ≤ 75
  · exact h1 m n h
  · exact h2 m n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_498924_R1_H4_R1_H1_R1_H1_R1
