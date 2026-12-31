import OMAReductions.R_oeis_a241844_R1
import Mathlib

-- Sub-reduction oeis-a241844.R1.H2.R1 of H2 of reduction oeis-a241844.R1.
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving both halves closes H2.
--
-- H2 of R1 is the open tail `∀ n > 3000, 0 < a n`, where
-- `a n = #{k : 0 < k < n ∧ (L k + (n - k)).Prime}` and `L` is the Fibonacci-like sequence
-- `L 0 = 2, L 1 = 1, L (k+2) = L k + L (k+1)` (2, 1, 3, 4, 7, 11, 18, …).
--
-- The split is by the parity of `n`, and it is forced by the arithmetic rather than chosen for
-- convenience: `L k` is even exactly when `k ≡ 0 (mod 3)`, so the parity of the candidate
-- `L k + (n - k)` is determined by `k mod 3` together with the parity of `n`.  For one parity of `n` a
-- whole residue class of `k` can only ever produce the single even prime 2, so the two cases need different
-- witnesses and are genuinely separate problems.

namespace OMA.R_oeis_a241844_R1_H2_R1

open OMA.S_oeis_a241844

/-- The even tail: `a n` is positive for even `n > 3000`. -/
def H1 : Prop := ∀ n : ℕ, 3000 < n → Even n → 0 < a n

/-- The odd tail: `a n` is positive for odd `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → Odd n → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a241844_R1.H2 := by
  intro h1 h2 n hn
  by_cases he : Even n
  · exact h1 n hn he
  · exact h2 n hn (Nat.not_even_iff_odd.mp he)

end OMA.R_oeis_a241844_R1_H2_R1
