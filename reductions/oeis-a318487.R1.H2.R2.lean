import OMAReductions.R_oeis_a318487_R1

-- Reduction oeis-a318487.R1.H2.R2 of step oeis-a318487.R1.H2
-- Credit: @Gonhog-Creator

/-!
Deeper band split of the lucky-indexed Goldbach tail at n = 10^6
(the merged R1 splits only at 200254). H1 covers 199254 < n <= 1000000 -
verified externally for every even n in the band (lucky sieve to 10^6,
6507 lucky-indexed lucky numbers, no exceptions). H2 is the open tail.
-/

namespace OMA.R_oeis_a318487_R1_H2_R2

open OMA.S_oeis_a318487

/-- Finite band, externally verified. -/
def H1 : Prop :=
  ∀ n : ℕ, 199254 < n → n ≤ 1000000 → Even n →
    ∃ x y : ℕ, IsLuckyIndexed x ∧ IsLuckyIndexed y ∧ x + y = n

/-- Open tail. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → Even n →
    ∃ x y : ℕ, IsLuckyIndexed x ∧ IsLuckyIndexed y ∧ x + y = n

theorem main : H1 → H2 → OMA.R_oeis_a318487_R1.H2 := by
  intro h1 h2 n hlo heven
  by_cases hle : n ≤ 1000000
  · exact h1 n hlo hle heven
  · exact h2 n (Nat.lt_of_not_ge hle) heven

end OMA.R_oeis_a318487_R1_H2_R2
