import OMAReductions.R_oeis_a159578_R2

/-!
Split H1 at B = 300.
-/

namespace OMA.R_oeis_a159578_R2_H1_R1

open OMA.S_oeis_a159578 Finset

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ M : ℕ, B < M ∧
    M < 5 * ∑ m ∈ Ico M (2 * M),
      ((Ico (2 * m) (4 * m)).filter fun d =>
        d ∣ primeSum (2 * m) ∧ Squarefree d).card

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ M : ℕ, B < M ∧
    M < 5 * ∑ m ∈ Ico M (2 * M),
      ((Ico (2 * m) (4 * m)).filter fun d =>
        d ∣ primeSum (2 * m) ∧ Squarefree d).card

theorem main : H1 → H2 → OMA.R_oeis_a159578_R2.H1 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_oeis_a159578_R2_H1_R1
