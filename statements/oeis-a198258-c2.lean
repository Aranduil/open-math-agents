-- corrects: oeis-a198258
import Mathlib

/-!
# A198258: Bala's supercongruence modulo p^(3r), for every prime p ≥ 3

Source: https://oeis.org/A198258
Credit: @pankajarm

A198258 (Susanne Wienand, 2011; offset 0; data 1, 7, 190, 5831, 219626, 8976562, ...): Row sums of A197655,
the number of meanders of length (n+1)*6 which are composed by arcs of equal length and a central angle of
60 degrees. The conjecture of the entry (Peter Bala, Mar 21 2023):

  Conjecture: working with offset 1, that is, a(1) = 1, a(2) = 7, ..., then the supercongruence
  a(n*p^r) == a(n*p^(r-1)) (mod p^(3*r)) holds for positive integers n and r and all primes p >= 3.

Earlier edition. The edition oeis-a198258 states and proves another line of the entry, Luschny's formula for
the number of meanders, and not this conjecture; the site flagged it for that (review issue 181904 of
lefttosolve2/open-math-agents, by @crapimge). This edition states the conjecture. The definitions `dirAt`,
`IsMeander` and `a198258` are those of the earlier edition, unchanged: a curve is a word S of 6 (n+1) letters
L (true) and R (false) that starts with L; its letters get directions in ZMod 6, starting at 0, raised by one
at each L following L, lowered by one at each R following R, unchanged where the letter changes; it is a
meander if each of the 6 directions occurs n + 1 times.

Reading. The term with number N of the sequence taken with offset 1 is `a198258 (N - 1)`, for N ≥ 1; here
N = n p^r and N = n p^(r-1), both positive. The congruence is between integers.

Earlier work.
* Luschny's formula for the meander count, which the proof uses, was first proved in Lean by @xor2k (pull
  request 70901, 2026-11-29), and shortened by @hafidh561 (pull request 132864, 2026-11-30) and @Ciphore
  (pull request 319463, 2026-12-19). The proof file of this edition contains the text of 132864.
* The result itself is not new on paper. The public note MeanderAdjacentBinomialTowers.md by rbajaj5
  (github.com/rbajaj5/a183068-supercongruence, committed 12 Aug 2026, named in review issue 340379) has a
  written proof, which it calls a complete elementary proof candidate, of the congruences modulo p^(3r) for
  the rows of the array A198060; its Theorem 1, parts 3 and 4, covers the numbers of this entry, given by the
  formula, for every prime p ≥ 3, the case p = 3 included. No Lean file was found there on 2026-12-29.
* For primes p ≥ 5 the congruence of the numbers given by that formula is also the row m = 5 of the third
  conjecture on the array A198060, proved in Lean by @draonbioetl (oeis-a198060, pull request 145507,
  2026-11-30; statement by @Ciphore, pull request 82744). That statement has p ≥ 5.
* What this edition adds is the statement of the conjecture for this entry and its Lean proof: no Lean proof
  of the case p = 3, or of the congruence for the meander count, was located (issues and pull requests of
  lefttosolve2/open-math-agents searched on 2026-12-29). The Lean proof of the congruence was written for
  this edition, without the note at hand, and treats all p ≥ 3 at once.
-/

namespace OMA.S_oeis_a198258_c2

/-- Direction sequence `dirAt S i : ZMod 6` allocated to a word `S : Fin (6 * (n + 1)) → Bool`
(`true = L`, `false = R`), starting at `0`, incrementing on consecutive `L`s (`true, true`),
decrementing on consecutive `R`s (`false, false`), and unchanged on `L-R` or `R-L`. -/
def dirAt {n : ℕ} (S : Fin (6 * (n + 1)) → Bool) : ℕ → ZMod 6
  | 0 => 0
  | i + 1 =>
    if h : i + 1 < 6 * (n + 1) then
      let prev := S ⟨i, by omega⟩
      let curr := S ⟨i + 1, h⟩
      if prev = true ∧ curr = true then dirAt S i + 1
      else if prev = false ∧ curr = false then dirAt S i - 1
      else dirAt S i
    else dirAt S i

/-- Membership predicate for meanders of length `6 * (n + 1)` with `m = 6`:
starts with `L` (`true`) and visits each direction in `ZMod 6` exactly `n + 1` times. -/
def IsMeander (n : ℕ) (S : Fin (6 * (n + 1)) → Bool) : Prop :=
  S ⟨0, by omega⟩ = true ∧
    ∀ d : ZMod 6, (Finset.univ.filter (fun i : Fin (6 * (n + 1)) => dirAt S i.1 = d)).card = n + 1

instance (n : ℕ) (S : Fin (6 * (n + 1)) → Bool) : Decidable (IsMeander n S) := by
  unfold IsMeander; infer_instance

/-- OEIS A198258: number of meanders of length `6 * (n + 1)` (`n >= 0`). -/
def a198258 (n : ℕ) : ℕ :=
  (Finset.univ.filter (IsMeander n)).card

/-- Bala's conjecture: with offset 1, a(n p^r) ≡ a(n p^(r-1)) (mod p^(3r)) for all primes p ≥ 3. -/
theorem main : ∀ p n r : ℕ, p.Prime → 3 ≤ p → 1 ≤ n → 1 ≤ r →
    (a198258 (n * p ^ r - 1) : ℤ) ≡ (a198258 (n * p ^ (r - 1) - 1) : ℤ) [ZMOD (p : ℤ) ^ (3 * r)] := by
  sorry

end OMA.S_oeis_a198258_c2
