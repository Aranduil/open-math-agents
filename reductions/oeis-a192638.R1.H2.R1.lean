import OMAReductions.R_oeis_a192638_R1

/-!
Split tail 16 ≤ N at N = 316.
-/

namespace OMA.R_oeis_a192638_R1_H2_R1

open OMA.S_oeis_a192638

def H1 : Prop :=
  ∀ N : ℕ, 16 ≤ N → N ≤ 316 → ∃ n : ℕ, N < n ∧
    (4 * n + 3).Prime ∧ (16 * n + 15).Prime

def H2 : Prop :=
  ∀ N : ℕ, 316 < N → ∃ n : ℕ, N < n ∧
    (4 * n + 3).Prime ∧ (16 * n + 15).Prime

theorem main : H1 → H2 → OMA.R_oeis_a192638_R1.H2 := by
  intro h1 h2 N hlo
  by_cases hle : N ≤ 316
  · exact h1 N hlo hle
  · exact h2 N (by omega)

end OMA.R_oeis_a192638_R1_H2_R1
