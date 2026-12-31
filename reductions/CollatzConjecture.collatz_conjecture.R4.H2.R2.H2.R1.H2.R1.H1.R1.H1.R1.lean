import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at d = 75.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1

open CollatzConjecture
open Classical

def H1 : Prop :=
  ∀ d M : ℕ, d ≤ 75 → 0 < d → ∃ K a : ℕ, M ≤ K ∧ 0 < a ∧
    (d : ℚ) * ∑ j ∈ Finset.range K,
      ((@Finset.filter ℕ (fun m => Odd m ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = a)
        (fun _ => Classical.propDecidable _)
        (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ))).card : ℚ) / (2 ^ j : ℚ) ≤ (K : ℚ)

def H2 : Prop :=
  ∀ d M : ℕ, 75 < d → d ≤ 150 → 0 < d → ∃ K a : ℕ, M ≤ K ∧ 0 < a ∧
    (d : ℚ) * ∑ j ∈ Finset.range K,
      ((@Finset.filter ℕ (fun m => Odd m ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = a)
        (fun _ => Classical.propDecidable _)
        (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ))).card : ℚ) / (2 ^ j : ℚ) ≤ (K : ℚ)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 d M hhi
  by_cases h : d ≤ 75
  · exact h1 d M h
  · exact h2 d M (Nat.lt_of_not_ge h) hhi

end OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1
