import OMAReductions.R_Mandelbrot_MLC_general_exponent_R2_H1_R1

/-!
Refine H2 at n = 604.
-/

namespace OMA.R_Mandelbrot_MLC_general_exponent_R2_H1_R1_H2_R1

open Mandelbrot Set Metric Topology Filter Bornology Function

def H1 : Prop :=
  ∀ n : ℕ, 302 < n → n ≤ 604 → ∀ x ∈ frontier (multibrotSet n), ∀ t : ℝ, 0 < t →
    ∃ (a : ℂ) (p : ℕ), 0 < p ∧ (fun z : ℂ => z ^ n + a)^[p] 0 = 0 ∧ dist a x < t

def H2 : Prop :=
  ∀ n : ℕ, 604 < n → ∀ x ∈ frontier (multibrotSet n), ∀ t : ℝ, 0 < t →
    ∃ (a : ℂ) (p : ℕ), 0 < p ∧ (fun z : ℂ => z ^ n + a)^[p] 0 = 0 ∧ dist a x < t

theorem main : H1 → H2 → OMA.R_Mandelbrot_MLC_general_exponent_R2_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 604
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Mandelbrot_MLC_general_exponent_R2_H1_R1_H2_R1
