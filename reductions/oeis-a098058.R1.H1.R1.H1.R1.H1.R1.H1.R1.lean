import OMAReductions.R_oeis_a098058_R1_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 at length = 75.
-/

namespace OMA.R_oeis_a098058_R1_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ length : ℕ, length ≤ 75 → Odd length → 15 ≤ length → length % 4 = 1 →
    ∃ start : ℕ, ∀ i < length, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (start + i)

def H2 : Prop :=
  ∀ length : ℕ, 75 < length → length ≤ 150 → Odd length → 15 ≤ length → length % 4 = 1 →
    ∃ start : ℕ, ∀ i < length, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (start + i)

theorem main : H1 → H2 → OMA.R_oeis_a098058_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 length hhi
  by_cases h : length ≤ 75
  · exact h1 length h
  · exact h2 length (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a098058_R1_H1_R1_H1_R1_H1_R1_H1_R1
