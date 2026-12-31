import OMAStatements.S_self_orthogonal_mds_codes_length_q_plus_one

-- Reduction self-orthogonal-mds-codes-length-q-plus-one.R1 of Self-orthogonal MDS codes of length $q+1$ and dimension $(q-1)/2$ over non-prime odd fields
-- Credit: @adavidzh

namespace OMA.R_self_orthogonal_mds_codes_length_q_plus_one_R1
open OMA.S_self_orthogonal_mds_codes_length_q_plus_one

/-- First half. -/
def H1 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], p % 2 = 0 → p ≠ 2 → 2 ≤ m → 25 ≤ p ^ m →
    ¬ ∃ C : Submodule (GaloisField p m) (Fin (p ^ m + 1) → GaloisField p m),
      Module.finrank (GaloisField p m) C = (p ^ m - 1) / 2 ∧ IsMDS C ∧ IsSelfOrthogonal C

/-- Second half. -/
def H2 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], p % 2 ≠ 0 → p ≠ 2 → 2 ≤ m → 25 ≤ p ^ m →
    ¬ ∃ C : Submodule (GaloisField p m) (Fin (p ^ m + 1) → GaloisField p m),
      Module.finrank (GaloisField p m) C = (p ^ m - 1) / 2 ∧ IsMDS C ∧ IsSelfOrthogonal C

theorem main : H1 → H2 →
    type_of% @OMA.S_self_orthogonal_mds_codes_length_q_plus_one.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p m _inst1
  by_cases hc : p % 2 = 0
  · exact @h1 p m _inst1 hc
  · exact @h2 p m _inst1 hc

end OMA.R_self_orthogonal_mds_codes_length_q_plus_one_R1
