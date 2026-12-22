import OMAReductions.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1

namespace OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1_H2_R1

open Set Metric

def H1 : Prop :=
  ∀ δ : ℝ, 2 < δ → ∀ m : ℕ,
    ∃ (N : ℕ) (z : Fin N → ℂ) (r : Fin N → ℝ),
      (∀ i, 0 ≤ r i) ∧
      ((frontier Mandelbrot.mandelbrotSet ∩ {z | δ ≤ z.im}) ⊆ ⋃ i, closedBall (z i) (r i)) ∧
      (∑ i, (r i) ^ 2) ≤ (1 / ((m : ℝ) + 1))

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 2 → ∀ m : ℕ,
    ∃ (N : ℕ) (z : Fin N → ℂ) (r : Fin N → ℝ),
      (∀ i, 0 ≤ r i) ∧
      ((frontier Mandelbrot.mandelbrotSet ∩ {z | δ ≤ z.im}) ⊆ ⋃ i, closedBall (z i) (r i)) ∧
      (∑ i, (r i) ^ 2) ≤ (1 / ((m : ℝ) + 1))

theorem main :
    H1 → H2 →
      OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1.H2 := by
  intro h1 h2 δ hδ m
  by_cases hgt : 2 < δ
  · exact h1 δ hgt m
  · exact h2 δ hδ (by linarith) m

end OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1_H2_R1
