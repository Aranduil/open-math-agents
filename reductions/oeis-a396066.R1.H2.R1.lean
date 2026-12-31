import OMAReductions.R_oeis_a396066_R1

-- Credit: @PaulClark4AWC

/-!
# Reduction oeis-a396066.R1.H2.R1: no repeats = no repeated positive value + no zero value

Each term after the first is `next l`, the `sInf` of the admissible `k`, and every admissible
`k` avoids the earlier terms `l`. When `next l` is positive the admissible set was nonempty
(`sInf ∅ = 0`), so `next l` is admissible and is not an earlier term. Hence a positive value is
never repeated (`H1`, which holds unconditionally and can be proved from the definitions alone).

The only way two terms can coincide is the junk value `0`, which `sInf` returns if the
sequence ever gets stuck. `H2` says this never happens: every term is positive. Its text is
word for word the codomain step of the parent reduction. For this sequence a stuck term forces
the next one to be stuck as well (`0 ^ 4 + k ^ 4 = k ^ 4` is never prime), so distinctness is in
fact equivalent to `H2`: this split isolates the bookkeeping from the open existence question.
-/

namespace OMA.R_oeis_a396066_R1_H2_R1

open OMA.S_oeis_a396066

/-- Positive values never repeat. -/
def H1 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n ∧ 1 ≤ a n}

/-- Every term is positive (the sequence never gets stuck). -/
def H2 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → OMA.R_oeis_a396066_R1.H2 := by
  intro h1 h2 i hi j hj hij
  exact h1 ⟨hi, h2 hi⟩ ⟨hj, h2 hj⟩ hij

end OMA.R_oeis_a396066_R1_H2_R1
