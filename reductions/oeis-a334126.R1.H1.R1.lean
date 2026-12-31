import OMAReductions.R_oeis_a334126_R1

-- Reduction oeis-a334126.R1.H1.R1 of step oeis-a334126.R1.H1
-- Credit: @kkvirani

/-!
# A334126: separating the arithmetic from the bookkeeping

The parent reduction `oeis-a334126.R1` splits "every positive integer appears" by the parity of
`m`.  That split does not reduce anything: neither the greedy rule (take the least unused `m`) nor
the test (`m` plus each suffix sum avoids perfect powers) mentions `m mod 2`, so a proof of `H1`
becomes a proof of `H2` by swapping `m % 2 = 0` for `m % 2 ≠ 0` throughout.  Each half is the full
conjecture restricted to a residue class.

This file cuts where the difficulty actually divides.  Say `m` is *admissible at step `n`* when
every block sum `m + (suffix of terms n)` avoids perfect powers — exactly the condition the greedy
test applies, with no reference to whether `m` has already been used.

* `H1` is the arithmetic: every `m ≥ 1` is admissible at arbitrarily late steps.
* `H2` is the bookkeeping: an `m` that is admissible arbitrarily late, and all of whose positive
  predecessors already appear, appears itself.  This is the argument that the least
  never-appearing `m` is eventually the least unused candidate, so an admissible step forces the
  greedy to take it.  It is finite work, not an open problem.

The glue is a strong induction on `m`, which proves the full conjecture and then restricts it to
the even `m` that the step asks for.

## Why `H1` carries the weight

The heuristic is tight rather than comfortable.  At step `n` the block sums run over about `n`
values below `S_n ≈ n²/2`, while the perfect powers below `n²/2` number about `n/√2`.  So a
blocking collision has probability of order `1` at *every* step — the conjecture is not the usual
"sparse obstruction, so it never happens" situation, and that is exactly why `H1` deserves to be
the named hypothesis.

## Numerics

Implementing the statement file's definitions directly reproduces OEIS A334126 exactly: the first
fifteen terms are `1, 2, 3, 7, 5, 6, 17, 12, 8, 10, 4, 16, 13, 11, 15`, matching the entry's
`1, 2, 3, 7, 5, 6, 17, 12, 8, 10, 4, …`.  So the Lean encoding is faithful; in particular
`j < t.length` really does range over every nonempty suffix, and `a 1 = 1`.

Over 20000 terms:

* every value `v ≤ 2000` has appeared, the last of them (`1999`) at `n = 2007`;
* the largest delay `firstApp(v) - v` for `v ≤ 2000` is only `34`, at `v = 1273`;
* 920 of those 2000 values appear *earlier* than their own index;
* the greedy tries `3.77` candidates per step on average — the collision probability of order `1`
  above, measured;
* `a 20000 = 20004` and the first 20000 terms sum to `200010020`.

The sequence is a tight shuffle of the positive integers, not one that strands values.
-/

namespace OMA.R_oeis_a334126_R1_H1_R1

open OMA.S_oeis_a334126

/-- `m` is admissible at step `n`: every block sum `m + (suffix of terms n)` avoids perfect
powers.  This is the greedy test, without the "not already used" clause. -/
private def Adm (m n : ℕ) : Prop :=
  ∀ j, j < (terms n).length → ¬ IsPerfPow (m + ((terms n).drop j).sum)

/-- The arithmetic half: every positive `m` passes the perfect-power test at arbitrarily late
steps. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Adm m n

/-- The bookkeeping half: admissibility arbitrarily late, plus all positive predecessors
appearing, makes `m` appear. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Adm m n) →
    (∀ k : ℕ, 1 ≤ k → k < m → ∃ n : ℕ, 1 ≤ n ∧ a n = k) → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → OMA.R_oeis_a334126_R1.H1 := by
  intro h1 h2
  have key : ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      exact h2 k hk (h1 k hk) fun j hj1 hj2 => ih j hj2 hj1
  intro m _ hm
  exact key m hm

end OMA.R_oeis_a334126_R1_H1_R1
