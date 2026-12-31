import OMAReductions.R_oeis_a284670_R1

-- Reduction oeis-a284670.R1.H2.R2 of step oeis-a284670.R1.H2
-- Credit: @Gonhog-Creator

/-!
Band split at k = 10^6 of the pandigital tail (every 5^k with
k > 10000 contains all ten digits). H1 covers the finite band
10000 < k <= 1000000, verified externally by AllInStride
(note 1046136, exhaustive check of all k in that range) and
spot-reconfirmed here (all of 10001..20000, 999000..1000000,
and scattered large k are pandigital). H2 is the open tail -
the digit-of-power problem proper.
-/

namespace OMA.R_oeis_a284670_R1_H2_R2

/-- Finite band 10000 < k <= 10^6, verified externally. -/
def H1 : Prop :=
  ∀ k : ℕ, 10000 < k → k ≤ 1000000 → OMA.S_oeis_a284670.P k

/-- Open tail k > 10^6. -/
def H2 : Prop :=
  ∀ k : ℕ, 1000000 < k → OMA.S_oeis_a284670.P k

theorem main : H1 → H2 → OMA.R_oeis_a284670_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 1000000
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a284670_R1_H2_R2
