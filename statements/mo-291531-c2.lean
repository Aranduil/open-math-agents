-- corrects: mo-291531
import Mathlib

/-!
# Sum of reciprocals in finite fields

Source: https://mathoverflow.net/questions/291531
Credit: @pankajarm

The source (Zakariae.B, 2018) takes an odd prime `p`, large enough, and asks which primes satisfy

  sum of `1/j` over `1 ≤ j ≤ (p-1)/2`, `j ≡ 1 (mod 5)`   ≢
  sum of `1/j` over `1 ≤ j ≤ (p-1)/2`, `j ≡ 3 (mod 5)`   (mod `p`),

with `1/j` the inverse in `F_p`.

The answer stated here is the criterion given in the answer on the page. Write `D_p` for the
first sum minus the second, `Q_p = (5^(p-1) - 1)/p` for the Fermat quotient of 5, and
`Φ_p = F_(p-1)/p` if `p ≡ ±1 (mod 5)`, `Φ_p = F_(p+1)/p` if `p ≡ ±2 (mod 5)` for the Fibonacci
quotient (`F_n` the Fibonacci numbers; the divisions are exact, which is part of the statement).
Then for every prime `p > 5`, in `F_p`:

* `p ≡ 1 (mod 10)`:  `4 D_p = -(Q_p + Φ_p)`,
* `p ≡ 3 (mod 10)`:  `D_p = Φ_p`,
* `p ≡ 7 (mod 10)`:  `4 D_p = Q_p - 5 Φ_p`,
* `p ≡ 9 (mod 10)`:  `2 D_p = Φ_p`.

So the two sums differ exactly when
* `p ≡ 1 (mod 10)` and `p^2` does not divide `5^(p-1) - 1 + F_(p-1)`, or
* `p ≡ 3 (mod 10)` and `p^2` does not divide `F_(p+1)`, or
* `p ≡ 7 (mod 10)` and `p^2` does not divide `5^(p-1) - 1 - 5 F_(p+1)`, or
* `p ≡ 9 (mod 10)` and `p^2` does not divide `F_(p-1)`.

For `p ≡ 3, 9 (mod 10)` the sums are equal exactly when `p` is a Wall-Sun-Sun prime
(`p^2` divides `F_(p - (5/p))`). The primes 3 and 5 are stated too: there the sums differ.

What this does not settle: whether the sums are equal for finitely or infinitely many primes, and
whether they differ for infinitely many. Both are open as far as the page knows (comment by Julian
Rosen). The criterion turns the question into one about the two quotients; it does not list the
exceptional primes.

Earlier work, all on the page. The four congruences for `D_p` are the answer by Sergiu Alexandru
Bîsceanu (2026; not accepted), who reduces `5 D_p` to sums of `1/t` over tenth-intervals of
`(0, p)` and quotes the Lerch-type identities for these from Table 6 of J. B. Dobson, On Lerch's
formula for the Fermat quotient. Comments: მამუკა ჯიბლაძე reports that the two sums are congruent
for `p = 17` and `p = 1867`; Zakariae.B reports that the incongruence holds for almost all primes
up to `10^14`; Julian Rosen gives the heuristic that congruence should happen for about
`log log x` primes up to `x`. The proof here does not use Dobson's table; it computes
`(1 + ζ)^p` and `(1 - ζ)^p` modulo `p^2` for a fifth root of unity `ζ`.

The former edition (proof by @Genbox, pull request 79795) checked the primes below 200 only:
there the sums differ exactly for `p ≠ 17`. The question is about all (large) primes.
-/

namespace OMA.S_mo_291531_c2

/-- The sum in `F_p` of the inverses of the `j` with `1 ≤ j ≤ (p-1)/2` and `j ≡ r (mod 5)`. -/
def halfSum (p r : ℕ) : ZMod p :=
  ∑ j ∈ (Finset.Icc 1 ((p - 1) / 2)).filter (fun j => j % 5 = r), ((j : ℕ) : ZMod p)⁻¹

/-- The Fermat quotient of 5 at `p`. -/
def fermatQuot (p : ℕ) : ℕ := (5 ^ (p - 1) - 1) / p

theorem main :
    (halfSum 3 1 ≠ halfSum 3 3 ∧ halfSum 5 1 ≠ halfSum 5 3) ∧
    ∀ p : ℕ, p.Prime → 5 < p →
      p ∣ 5 ^ (p - 1) - 1 ∧
      (p % 10 = 1 → p ∣ Nat.fib (p - 1) ∧
        4 * (halfSum p 1 - halfSum p 3) =
          -(((fermatQuot p : ℕ) : ZMod p) + ((Nat.fib (p - 1) / p : ℕ) : ZMod p)) ∧
        (halfSum p 1 ≠ halfSum p 3 ↔
          ¬ (p : ℤ) ^ 2 ∣ 5 ^ (p - 1) - 1 + (Nat.fib (p - 1) : ℤ))) ∧
      (p % 10 = 3 → p ∣ Nat.fib (p + 1) ∧
        halfSum p 1 - halfSum p 3 = ((Nat.fib (p + 1) / p : ℕ) : ZMod p) ∧
        (halfSum p 1 ≠ halfSum p 3 ↔ ¬ (p : ℤ) ^ 2 ∣ (Nat.fib (p + 1) : ℤ))) ∧
      (p % 10 = 7 → p ∣ Nat.fib (p + 1) ∧
        4 * (halfSum p 1 - halfSum p 3) =
          ((fermatQuot p : ℕ) : ZMod p) - 5 * ((Nat.fib (p + 1) / p : ℕ) : ZMod p) ∧
        (halfSum p 1 ≠ halfSum p 3 ↔
          ¬ (p : ℤ) ^ 2 ∣ 5 ^ (p - 1) - 1 - 5 * (Nat.fib (p + 1) : ℤ))) ∧
      (p % 10 = 9 → p ∣ Nat.fib (p - 1) ∧
        2 * (halfSum p 1 - halfSum p 3) = ((Nat.fib (p - 1) / p : ℕ) : ZMod p) ∧
        (halfSum p 1 ≠ halfSum p 3 ↔ ¬ (p : ℤ) ^ 2 ∣ (Nat.fib (p - 1) : ℤ))) := by
  sorry

end OMA.S_mo_291531_c2
