import OMAReductions.R_OeisA153330_conjecture4_R1_H2_R1

/-!
Bisect H1 at x = 150.
-/

namespace OMA.R_OeisA153330_conjecture4_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ x y : ℕ, x ≤ 150 → 0 < 5 * x + 8 * y → 5 * x + 8 * y ≠ 16 →
    (∃ n : ℕ, 0 < n ∧
      (OeisA153330.a n = some ((5 * x + 8 * y : ℕ) : ℤ) ∨
       OeisA153330.a n = some (-((5 * x + 8 * y : ℕ) : ℤ)))) →
    Filter.atTop.Tendsto
      (fun n : ℕ ↦
        ((((Finset.Icc 1 n).filter
            (fun i ↦ OeisA153330.a i = some ((5 * x + 8 * y : ℕ) : ℤ))).card : ℝ) -
         (((Finset.Icc 1 n).filter
            (fun i ↦ OeisA153330.a i = some (-((5 * x + 8 * y : ℕ) : ℤ)))).card : ℝ)) /
        ((((Finset.Icc 1 n).filter
            (fun i ↦ OeisA153330.a i = some ((5 * x + 8 * y : ℕ) : ℤ))).card : ℝ) +
         (((Finset.Icc 1 n).filter
            (fun i ↦ OeisA153330.a i = some (-((5 * x + 8 * y : ℕ) : ℤ)))).card : ℝ)))
      (nhds 0)

def H2 : Prop :=
  ∀ x y : ℕ, 150 < x → x ≤ 300 → 0 < 5 * x + 8 * y → 5 * x + 8 * y ≠ 16 →
    (∃ n : ℕ, 0 < n ∧
      (OeisA153330.a n = some ((5 * x + 8 * y : ℕ) : ℤ) ∨
       OeisA153330.a n = some (-((5 * x + 8 * y : ℕ) : ℤ)))) →
    Filter.atTop.Tendsto
      (fun n : ℕ ↦
        ((((Finset.Icc 1 n).filter
            (fun i ↦ OeisA153330.a i = some ((5 * x + 8 * y : ℕ) : ℤ))).card : ℝ) -
         (((Finset.Icc 1 n).filter
            (fun i ↦ OeisA153330.a i = some (-((5 * x + 8 * y : ℕ) : ℤ)))).card : ℝ)) /
        ((((Finset.Icc 1 n).filter
            (fun i ↦ OeisA153330.a i = some ((5 * x + 8 * y : ℕ) : ℤ))).card : ℝ) +
         (((Finset.Icc 1 n).filter
            (fun i ↦ OeisA153330.a i = some (-((5 * x + 8 * y : ℕ) : ℤ)))).card : ℝ)))
      (nhds 0)

theorem main : H1 → H2 → OMA.R_OeisA153330_conjecture4_R1_H2_R1.H1 := by
  intro h1 h2 x y hhi
  by_cases h : x ≤ 150
  · exact h1 x y h
  · exact h2 x y (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA153330_conjecture4_R1_H2_R1_H1_R1
