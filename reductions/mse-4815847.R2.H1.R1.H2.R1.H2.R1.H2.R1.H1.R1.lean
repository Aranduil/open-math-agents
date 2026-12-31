import OMAReductions.R_mse_4815847_R2_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (301, 602] at m = 451.
-/

namespace OMA.R_mse_4815847_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset
open OMA.S_mse_4815847
open OMA.R_mse_4815847_R2

def H1 : Prop :=
  ∀ m : ℕ, 301 < m → m ≤ 451 → ∀ a b c : ℝ, 0 < a → 0 < b →
    2 * a < (((2*m+1 : ℕ) : ℝ) - 5) * b →
    (2*b < a * ((m : ℝ) - 1) ∨ b < a * ((m : ℝ) - 2)) →
    (∀ p ∈ entries (2*m+1), side a b c p ≠ 0) →
    ∑ p ∈ (entries (2*m+1)).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries (2*m+1)).filter (fun p => side a b c p < 0), p.1.choose p.2

def H2 : Prop :=
  ∀ m : ℕ, 451 < m → m ≤ 602 → ∀ a b c : ℝ, 0 < a → 0 < b →
    2 * a < (((2*m+1 : ℕ) : ℝ) - 5) * b →
    (2*b < a * ((m : ℝ) - 1) ∨ b < a * ((m : ℝ) - 2)) →
    (∀ p ∈ entries (2*m+1), side a b c p ≠ 0) →
    ∑ p ∈ (entries (2*m+1)).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries (2*m+1)).filter (fun p => side a b c p < 0), p.1.choose p.2

theorem main : H1 → H2 → OMA.R_mse_4815847_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 451
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_mse_4815847_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
