import OMAReductions.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at c = 450.
-/

namespace OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open SimpleGraph Matrix Finset

def H1 : Prop :=
  ∀ c K : ℕ, 300 < c → c ≤ 450 → ∃ k : ℕ, K ≤ k ∧ k % 2 = 0 ∧ ∃ N : ℕ,
    (k + c + 1) ^ 2 ≤ N ∧ N < (k + c + 3) ^ 2 ∧
    ∀ D P Q : Matrix (Fin N) (Fin N) ℝ,
      D.IsSymm → (∀ i, D i i = 0) → (∀ i j, D i j = 0 ∨ D i j = 1) →
      (∀ i, ∑ j, D i j = (N : ℝ) - 1 - k * ((k : ℝ) - 1)) →
      P.PosSemidef → Q.PosSemidef → P * Q = 0 →
      (∀ i j, (P * P + Q * Q) i j + D i j = if i = j then (k : ℝ) else 1) →
      P.trace = Q.trace → (∑ i, ∑ j, (P - Q) i j) = (N : ℝ) * k →
      ¬ (∀ i j, ∃ z : ℤ, (P - Q) i j = (z : ℝ))

variable {N k : ℕ}

def H2 : Prop :=
  ∀ c K : ℕ, 450 < c → c ≤ 600 → ∃ k : ℕ, K ≤ k ∧ k % 2 = 0 ∧ ∃ N : ℕ,
    (k + c + 1) ^ 2 ≤ N ∧ N < (k + c + 3) ^ 2 ∧
    ∀ D P Q : Matrix (Fin N) (Fin N) ℝ,
      D.IsSymm → (∀ i, D i i = 0) → (∀ i j, D i j = 0 ∨ D i j = 1) →
      (∀ i, ∑ j, D i j = (N : ℝ) - 1 - k * ((k : ℝ) - 1)) →
      P.PosSemidef → Q.PosSemidef → P * Q = 0 →
      (∀ i j, (P * P + Q * Q) i j + D i j = if i = j then (k : ℝ) else 1) →
      P.trace = Q.trace → (∑ i, ∑ j, (P - Q) i j) = (N : ℝ) * k →
      ¬ (∀ i j, ∃ z : ℤ, (P - Q) i j = (z : ℝ))

variable {N k : ℕ}

theorem main : H1 → H2 → OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 c K hlo hhi
  by_cases h : c ≤ 450
  · exact h1 c K hlo h
  · exact h2 c K (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
