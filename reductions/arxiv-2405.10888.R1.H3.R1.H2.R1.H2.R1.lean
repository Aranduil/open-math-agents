import OMAReductions.R_arxiv_2405_10888_R1_H3_R1_H2_R1

/-!
Refine H2 at k = 1212.
-/

namespace OMA.R_arxiv_2405_10888_R1_H3_R1_H2_R1_H2_R1

open OMA.S_arxiv_2405_10888 Filter MeasureTheory
open scoped Topology

def H1 : Prop :=
  ∀ k : ℕ, 606 < k → k ≤ 1212 → ∀ α : ℝ, 0 < α → α ≤ 1 → Irrational α → ¬ IsAlgebraic ℚ α →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, 1 / (q : ℝ) ^ (2 + ε) ≤ |α - (p : ℝ) / q|) →
    Tendsto (fun T : ℝ =>
      (∫ t in T..(2 * T),
        ‖HurwitzZeta.hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ (2 * k)) /
        (T * (Real.log T) ^ k)) atTop (𝓝 (k.factorial : ℝ))

def H2 : Prop :=
  ∀ k : ℕ, 1212 < k → ∀ α : ℝ, 0 < α → α ≤ 1 → Irrational α → ¬ IsAlgebraic ℚ α →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, 1 / (q : ℝ) ^ (2 + ε) ≤ |α - (p : ℝ) / q|) →
    Tendsto (fun T : ℝ =>
      (∫ t in T..(2 * T),
        ‖HurwitzZeta.hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ (2 * k)) /
        (T * (Real.log T) ^ k)) atTop (𝓝 (k.factorial : ℝ))

theorem main : H1 → H2 → OMA.R_arxiv_2405_10888_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1212
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2405_10888_R1_H3_R1_H2_R1_H2_R1
