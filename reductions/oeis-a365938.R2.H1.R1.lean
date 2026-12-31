import OMAReductions.R_oeis_a365938_R2

namespace OMA.R_oeis_a365938_R2_H1_R1

open OMA.S_oeis_a365938

/-- Bounded rows of the given parity. -/
def H1 : Prop := ∀ k ≤ 511, Even k → G k 2 ≤ 2

/-- The remaining rows of the same parity. -/
def H2 : Prop := ∀ k : ℕ, 511 < k → Even k → G k 2 ≤ 2

theorem main : H1 → H2 → OMA.R_oeis_a365938_R2.H1 := by
  intro finite tail k hk
  exact (le_or_gt k 511).elim (fun h => finite k h hk) (fun h => tail k h hk)

end OMA.R_oeis_a365938_R2_H1_R1
