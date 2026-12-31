import OMAReductions.R_mse_4815847_R2_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 band [1, 301] at m = 151.
-/

namespace OMA.R_mse_4815847_R2_H1_R1_H2_R1_H1_R1_H1_R1

open Finset
open OMA.S_mse_4815847
open OMA.R_mse_4815847_R2

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 151 → ∀ a b c : ℝ, 0 < a → 0 < b →
    2 * a < (((2*m : ℕ) : ℝ) - 5) * b → b < a * ((m : ℝ) - 1) →
    (∀ p ∈ entries (2*m), side a b c p ≠ 0) →
    ∑ p ∈ (entries (2*m)).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries (2*m)).filter (fun p => side a b c p < 0), p.1.choose p.2

def H2 : Prop :=
  ∀ m : ℕ, 151 < m → m ≤ 301 → ∀ a b c : ℝ, 0 < a → 0 < b →
    2 * a < (((2*m : ℕ) : ℝ) - 5) * b → b < a * ((m : ℝ) - 1) →
    (∀ p ∈ entries (2*m), side a b c p ≠ 0) →
    ∑ p ∈ (entries (2*m)).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries (2*m)).filter (fun p => side a b c p < 0), p.1.choose p.2

theorem main : H1 → H2 → OMA.R_mse_4815847_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 151
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_mse_4815847_R2_H1_R1_H2_R1_H1_R1_H1_R1
