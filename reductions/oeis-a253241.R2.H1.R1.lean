import OMAReductions.R_oeis_a253241_R2

-- Reduction oeis-a253241.R2.H1.R1 of step oeis-a253241.R2.H1
-- Credit: @Gonhog-Creator

/-!
Band split at k = 10^4 of the forced-carry obstruction (every iterate
keeps a mirrored base-12 digit pair summing to at least 12, so adding
the reversal can never produce a palindrome). H1 covers the finite
band, verified externally by iterating the reverse-add map on digit
lists for all k <= 10000 - every iterate has a mirrored digit pair
with sum >= 12 (the orbit reaches 4031 digits). H2 is the open tail.
-/

namespace OMA.R_oeis_a253241_R2_H1_R1

open OMA.S_oeis_a253241

/-- Finite band, externally verified. -/
def H1 : Prop := ∀ k : ℕ, k ≤ 10000 →
  let d := Nat.digits 12 (step^[k] 237)
  ∃ a ∈ d.zipWith (· + ·) d.reverse, 12 ≤ a

/-- Open tail. -/
def H2 : Prop := ∀ k : ℕ, 10000 < k →
  let d := Nat.digits 12 (step^[k] 237)
  ∃ a ∈ d.zipWith (· + ·) d.reverse, 12 ≤ a

theorem main : H1 → H2 → OMA.R_oeis_a253241_R2.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 10000
  · exact h1 k hle
  · exact h2 k (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a253241_R2_H1_R1
