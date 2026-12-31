import OMAReductions.R_oeis_a098058_R1_H1_R1_H2_R1_H1_R1

/-!
Refine H2 at length = 300.
-/

namespace OMA.R_oeis_a098058_R1_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ length : ℕ, 150 < length → length ≤ 300 → length ≤ 300 → Odd length → 15 ≤ length → length % 4 = 3 →
    ∃ start : ℕ, ∀ i < length, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (start + i)

def H2 : Prop :=
  ∀ length : ℕ, 300 < length → length ≤ 300 → Odd length → 15 ≤ length → length % 4 = 3 →
    ∃ start : ℕ, ∀ i < length, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (start + i)

theorem main : H1 → H2 → OMA.R_oeis_a098058_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 length hlo
  by_cases h : length ≤ 300
  · exact h1 length hlo h
  · exact h2 length (Nat.lt_of_not_ge h)

end OMA.R_oeis_a098058_R1_H1_R1_H2_R1_H1_R1_H2_R1
