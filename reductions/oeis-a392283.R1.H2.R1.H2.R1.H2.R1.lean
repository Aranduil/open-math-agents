import OMAReductions.R_oeis_a392283_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1236.
-/

namespace OMA.R_oeis_a392283_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a392283

def H1 : Prop :=
  ∀ m : ℕ, 618 < m → m ≤ 1236 → 3 ≤ m.primeFactors.card → Odd m →
    2 * m.totient ≤ m + 3 → m.totient ∣ m + 3 → satisfiesA039777 m

def H2 : Prop :=
  ∀ m : ℕ, 1236 < m → 3 ≤ m.primeFactors.card → Odd m →
    2 * m.totient ≤ m + 3 → m.totient ∣ m + 3 → satisfiesA039777 m

theorem main : H1 → H2 → OMA.R_oeis_a392283_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1236
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a392283_R1_H2_R1_H2_R1_H2_R1
