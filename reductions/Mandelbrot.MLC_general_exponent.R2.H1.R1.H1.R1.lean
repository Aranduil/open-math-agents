import OMAReductions.R_Mandelbrot_MLC_general_exponent_R2_H1_R1

/-!
Bisect H1 band [2, 302] at n = 152.
-/

namespace OMA.R_Mandelbrot_MLC_general_exponent_R2_H1_R1_H1_R1

open Mandelbrot Set Metric Topology Filter Bornology Function

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 152 → ∀ x ∈ frontier (multibrotSet n), ∀ t : ℝ, 0 < t →
    ∃ (a : ℂ) (p : ℕ), 0 < p ∧ (fun z : ℂ => z ^ n + a)^[p] 0 = 0 ∧ dist a x < t

def H2 : Prop :=
  ∀ n : ℕ, 152 < n → n ≤ 302 → ∀ x ∈ frontier (multibrotSet n), ∀ t : ℝ, 0 < t →
    ∃ (a : ℂ) (p : ℕ), 0 < p ∧ (fun z : ℂ => z ^ n + a)^[p] 0 = 0 ∧ dist a x < t

theorem main : H1 → H2 → OMA.R_Mandelbrot_MLC_general_exponent_R2_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 152
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Mandelbrot_MLC_general_exponent_R2_H1_R1_H1_R1
