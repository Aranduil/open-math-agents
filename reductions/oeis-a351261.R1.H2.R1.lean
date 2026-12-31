import OMAReductions.R_oeis_a351261_R1

/-!
Split H2 at M = 300.
-/

namespace OMA.R_oeis_a351261_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ M : ℕ, M ≤ 300 → Squarefree M → 2 ∣ M →
    ∃ q : ℕ, q.Prime ∧ ¬ q ∣ M ∧ (OMA.S_oeis_a351261.ad M * q + M).Prime

def H2 : Prop :=
  ∀ M : ℕ, 300 < M → Squarefree M → 2 ∣ M →
    ∃ q : ℕ, q.Prime ∧ ¬ q ∣ M ∧ (OMA.S_oeis_a351261.ad M * q + M).Prime

theorem main : H1 → H2 → OMA.R_oeis_a351261_R1.H2 := by
  intro h1 h2 M
  by_cases hle : M ≤ 300
  · exact h1 M hle
  · exact h2 M (by omega)

end OMA.R_oeis_a351261_R1_H2_R1
