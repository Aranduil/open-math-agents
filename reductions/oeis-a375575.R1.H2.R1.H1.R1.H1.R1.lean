import OMAReductions.R_oeis_a375575_R1_H2_R1_H1_R1

/-!
Bisect H1 at d = 75.
-/

namespace OMA.R_oeis_a375575_R1_H2_R1_H1_R1_H1_R1

open Filter Asymptotics

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 75 → d < 10 →
    ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |10 * (((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n = (d : ℤ))).card) : ℕ) : ℤ) - 1 * (((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n ≠ -1)).card) : ℕ) : ℤ)| < 10 * (((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n ≠ -1)).card) : ℕ) : ℤ)

def H2 : Prop :=
  ∀ d : ℕ, 75 < d → d ≤ 150 → d < 10 →
    ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |10 * (((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n = (d : ℤ))).card) : ℕ) : ℤ) - 1 * (((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n ≠ -1)).card) : ℕ) : ℤ)| < 10 * (((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n ≠ -1)).card) : ℕ) : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a375575_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 d hhi
  by_cases h : d ≤ 75
  · exact h1 d h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a375575_R1_H2_R1_H1_R1_H1_R1
