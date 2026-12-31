import OMAReductions.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R3_H2_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R3_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n m : ℕ, n ≤ 75 → ∃ (N : ℕ) (z : Fin N → ℂ) (r : Fin N → ℝ),
    (∀ i : Fin N, 0 ≤ r i) ∧
    (frontier (Mandelbrot.multibrotSet n) ∩ {c : ℂ | 0 ≤ c.im} ⊆
      ⋃ i : Fin N, Metric.closedBall (z i) (r i)) ∧
    (∑ i : Fin N, r i ^ 2 ≤ 1 / ((m : ℝ) + 1))

def H2 : Prop :=
  ∀ n m : ℕ, 75 < n → n ≤ 150 → ∃ (N : ℕ) (z : Fin N → ℂ) (r : Fin N → ℝ),
    (∀ i : Fin N, 0 ≤ r i) ∧
    (frontier (Mandelbrot.multibrotSet n) ∩ {c : ℂ | 0 ≤ c.im} ⊆
      ⋃ i : Fin N, Metric.closedBall (z i) (r i)) ∧
    (∑ i : Fin N, r i ^ 2 ≤ 1 / ((m : ℝ) + 1))

theorem main : H1 → H2 → OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 n m hhi
  by_cases h : n ≤ 75
  · exact h1 n m h
  · exact h2 n m (Nat.lt_of_not_ge h) hhi

end OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R3_H2_R1_H1_R1_H1_R1
