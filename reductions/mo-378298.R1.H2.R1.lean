import OMAReductions.R_mo_378298_R1
import Mathlib

/-!
# Step `mo-378298.R1.H2`: split by `p` modulo 3

`H2` of that reduction is the open tail: every prime `p > 36000` has a prime `q > p` with `(p + q)/2` prime —
i.e. a three-term arithmetic progression of primes `p < (p+q)/2 < q`.

The split is by **`p % 3`**, and primality forces it to be a two-way split: `p` is prime and `p > 36000 > 3`, so
`3 ∤ p` and hence `p % 3 ∈ {1, 2}`. The residue class matters because in a three-term prime AP
`(p, (p+q)/2, q)` with common difference `d = (q-p)/2` the three terms are `p`, `p + d`, `p + 2d`; if `3 ∣ d`
then `3` divides all three terms, and since the terms exceed `3` none of them could be prime. So any witness
must have `d ≢ 0 (mod 3)`, and the two classes of `p` admit different residue patterns for `d`:

* `p ≡ 1 (mod 3)`: `d ≡ 1` is the available non-degenerate class (`p + d ≡ 2`, `p + 2d ≡ 0` would fail, so in
  fact only `d ≡ 1 (mod 3)` keeps `p + 2d ≢ 0`), and
* `p ≡ 2 (mod 3)`: symmetrically `d ≡ 2 (mod 3)`.

Either way the two cases impose different congruences on the witness, so a construction for one says nothing
about the other, and `by_cases` on `p % 3 = 1` covers both.
-/

-- Reduction mo-378298.R1.H2.R1 of step mo-378298.R1.H2
-- Credit: @thread3d

namespace OMA.R_mo_378298_R1_H2_R1

/-- The class `p ≡ 1 (mod 3)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 36000 < p → p % 3 = 1 →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ ((p + q) / 2).Prime

/-- The class `p ≡ 2 (mod 3)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 36000 < p → p % 3 ≠ 1 →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ ((p + q) / 2).Prime

theorem main : H1 → H2 → OMA.R_mo_378298_R1.H2 := by
  intro h1 h2 p hp hpgt
  by_cases h : p % 3 = 1
  · exact h1 p hp hpgt h
  · exact h2 p hp hpgt h

end OMA.R_mo_378298_R1_H2_R1
