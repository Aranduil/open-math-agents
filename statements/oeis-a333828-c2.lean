-- corrects: oeis-a333828
import Mathlib

/-!
# A333828: nontrivial n-adic solutions of x^5 = x, counted

Source: https://oeis.org/A333828
Credit: @pankajarm

The source comment (Patrick A. Thomas, Apr 07 2020) reads, verbatim:
  Conjecture: There exists a nontrivial n-adic integer x satisfying x^5 = x, and x^2, x^3, and
  x^4 are not x, if and only if n has a prime factor of the form 4k+1. Further, there is one
  nontrivial pair (x and -x) for each different prime factor of the form 4k+1.

The site's problem text gives the second part as: "Moreover, the number of such nontrivial pairs
{x, -x} equals the number of distinct prime factors of n of the form 4k+1." That fixes the reading
as an exact count. (The other reading, that each such prime factor gives at least one pair, is
true and is why the merged statement left the sentence out as ambiguous.)

The merged statement `oeis-a333828` states only the first sentence and leaves the second out.
This edition settles the second sentence by counting the nontrivial solutions exactly.

Reading of the source (the same as in the merged statement):
* An n-adic integer is an element of the inverse limit of the rings `Z/n^k`: a family
  `x k : ZMod (n ^ k)` compatible with the reduction maps `Z/n^(k+1) → Z/n^k` (`IsNAdic`). Ring
  operations are levelwise, so `x^5 = x` means `∀ k, x k ^ 5 = x k`, `x^j` is not `x` means
  `¬ ∀ k, x k ^ j = x k`, and `-x` is `fun k => -x k`.
* Nontrivial means what the first sentence spells out: `x^2`, `x^3` and `x^4` are not `x`.
* The base ranges over `n ≥ 2`.

The theorem states:
1. For every `n ≥ 2` with `a` distinct prime factors of the form `4k+1` and `b` other distinct
   prime factors, the set of nontrivial n-adic `x` with `x^5 = x` has exactly `5^a 3^b - 3^(a+b)`
   elements.
2. These solutions come in pairs: with `x` also `-x` is one, and `-x ≠ x`. So there are
   `(5^a 3^b - 3^(a+b))/2` pairs, which equals `a` only when `a = 0`, or `a = 1` and `b = 0`.

So the exact number of pairs is settled for every base. In particular the second part, read as
the site states it, is false (for `n = 20` there are 6 such `x`, three pairs, for the single prime
factor 5). That falsity is not new and is not claimed here (see Earlier work); it is not restated
as a separate conjunct. The first sentence follows from part 1, since the count is positive
exactly when `a ≥ 1`.

Earlier work.
* timlantin's merged statement and proof `oeis-a333828` (2026-11-29) prove the first sentence, and
  that statement's docstring gives the count `5^a 3^b - 3^(a+b)` and the failure at `n = 20` as
  remarks, without proof.
* The same count conjecture is the site's problem `oeis-a331548`, and sobrien032's merged Lean
  disproof of it (pull request 61345 of the open-math-agents repository, 2026-11-29) refutes it at
  base 15. So the falsity of the second part is already proved in Lean.
* Orpheon (issue 183877, 2026-12-02) gave the number of pairs; Cameron-Lyons and doncan-orozco
  (comments on the community review issue 236524, 2026-12-25 and 2026-12-29, the latter with the
  argument by components) and CydeWeys (issue 236524, 2026-12-09) pointed out the failure at
  `n = 20`.
This edition claims only the Lean proof of the exact count for every base and of the pairing.
-/

namespace OMA.S_oeis_a333828_c2

/-- `x` is an n-adic integer: a family of residues `x k` modulo `n ^ k`, compatible with the
reduction maps from `ZMod (n ^ (k + 1))` to `ZMod (n ^ k)`. -/
def IsNAdic (n : ℕ) (x : (k : ℕ) → ZMod (n ^ k)) : Prop :=
  ∀ k : ℕ, ZMod.castHom (pow_dvd_pow n (Nat.le_succ k)) (ZMod (n ^ k)) (x (k + 1)) = x k

/-- The nontrivial n-adic solutions of `x^5 = x`: `x^2`, `x^3` and `x^4` are not `x`. -/
def nontrivialSols (n : ℕ) : Set ((k : ℕ) → ZMod (n ^ k)) :=
  {x | IsNAdic n x ∧ (∀ k : ℕ, x k ^ 5 = x k) ∧
    (¬ ∀ k : ℕ, x k ^ 2 = x k) ∧ (¬ ∀ k : ℕ, x k ^ 3 = x k) ∧ (¬ ∀ k : ℕ, x k ^ 4 = x k)}

theorem main :
    (∀ n : ℕ, 2 ≤ n →
      (nontrivialSols n).encard =
        ((5 ^ (n.primeFactors.filter (fun p => p % 4 = 1)).card *
            3 ^ (n.primeFactors.filter (fun p => p % 4 ≠ 1)).card -
          3 ^ n.primeFactors.card : ℕ) : ℕ∞)) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ x ∈ nontrivialSols n,
      (fun k => -x k) ∈ nontrivialSols n ∧ (fun k => -x k) ≠ x) := by
  sorry

end OMA.S_oeis_a333828_c2
