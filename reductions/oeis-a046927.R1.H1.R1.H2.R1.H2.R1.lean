import OMAReductions.R_oeis_a046927_R1_H1_R1_H2_R1

/-!
# Lemoine's conjecture from 5151 through 200000

The new finite interval starts immediately after the previous witness
table. Only the odd integers beyond the new bound remain in the tail.
-/

namespace OMA.R_oeis_a046927_R1_H1_R1_H2_R1_H2_R1

/-- Every odd integer in the extended interval is a prime plus twice a prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 5150 < n → n ≤ 200000 → Odd n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+2*q

/-- Lemoine's conjecture beyond the new checked bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 200000 < n → Odd n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+2*q

theorem main : H1 → H2 → OMA.R_oeis_a046927_R1_H1_R1_H2_R1.H2 := by
  intro finite tail n hlo ho
  rcases le_or_gt n 200000 with hhi | hhi
  · exact finite n hlo hhi ho
  · exact tail n hhi ho

end OMA.R_oeis_a046927_R1_H1_R1_H2_R1_H2_R1
