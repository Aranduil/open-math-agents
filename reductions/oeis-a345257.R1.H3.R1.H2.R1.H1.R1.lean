import OMAReductions.R_oeis_a345257_R1_H3_R1_H2_R1

/-!
Bisect H1 at N = 150.
-/

namespace OMA.R_oeis_a345257_R1_H3_R1_H2_R1_H1_R1

open OMA.S_oeis_a345257 MeasureTheory
open scoped ENNReal

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 150 → ∀ (f g : (Fin N → Bool) → Fin N),
    ((Finset.univ.filter (fun p : (Fin N → Bool) × (Fin N → Bool) =>
      p.1 (f p.2) = true ∧ p.2 (g p.1) = true)).card : ℝ≥0∞) / 4 ^ N ≤
      winProbability tiefenbruck tiefenbruck

def H2 : Prop :=
  ∀ N : ℕ, 150 < N → N ≤ 300 → ∀ (f g : (Fin N → Bool) → Fin N),
    ((Finset.univ.filter (fun p : (Fin N → Bool) × (Fin N → Bool) =>
      p.1 (f p.2) = true ∧ p.2 (g p.1) = true)).card : ℝ≥0∞) / 4 ^ N ≤
      winProbability tiefenbruck tiefenbruck

theorem main : H1 → H2 → OMA.R_oeis_a345257_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 N hhi
  by_cases h : N ≤ 150
  · exact h1 N h
  · exact h2 N (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a345257_R1_H3_R1_H2_R1_H1_R1
