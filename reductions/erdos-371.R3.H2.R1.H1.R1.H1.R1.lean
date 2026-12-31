import OMAReductions.R_erdos_371_R3_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_erdos_371_R3_H2_R1_H1_R1_H1_R1

open Filter Asymptotics

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 75 → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |2 * ((((Finset.Icc 1 N).filter (fun n => OMA.S_erdos_371.largestPrimeFactor n < OMA.S_erdos_371.largestPrimeFactor (n + 1))).card : ℕ) : ℤ) - 1 * N| < 2 * N

def H2 : Prop :=
  ∀ k : ℕ, 75 < k → k ≤ 150 → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |2 * ((((Finset.Icc 1 N).filter (fun n => OMA.S_erdos_371.largestPrimeFactor n < OMA.S_erdos_371.largestPrimeFactor (n + 1))).card : ℕ) : ℤ) - 1 * N| < 2 * N

theorem main : H1 → H2 → OMA.R_erdos_371_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 75
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_erdos_371_R3_H2_R1_H1_R1_H1_R1
