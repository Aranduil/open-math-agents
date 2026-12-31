-- corrects: oeis-a335024
import Mathlib

/-!
# A335024: for which prime powers n + 1 does the ratio of consecutive terms of A056612 equal 1

Source: https://oeis.org/A335024
Credit: @pankajarm

A056612(n) = gcd(n!, n! (1 + 1/2 + ... + 1/n)) and a(n) = A056612(n+1) / A056612(n). The entry (Petros
Hadjicostas, May 19 2020) has: "Conjecture 1: a(n) = 1 if and only if n + 1 = p^k for some prime p and some
positive integer k < p." This is the question the site asks: prove or disprove this equivalence.

Stated here.

1. For every n ≥ 1, a(n) = 1 exactly when n + 1 is coprime to the denominator of H_n = 1 + 1/2 + ... + 1/n.
2. For prime powers with exponent k ≤ 3 the conjecture is right: a(p^k - 1) = 1 if and only if k < p.
3. For exponent 4: a(p^4 - 1) = 1 if and only if p^3 divides the numerator of H_(p-1), which is the
   definition of a Wolstenholme prime (16843 and 2124679 are the only ones known).
4. For every exponent k ≥ 4: a(p^k - 1) = 1 only if p is a Wolstenholme prime. So the conjecture fails at
   p^k for every k with 4 ≤ k < p unless p is a Wolstenholme prime.
5. Conjecture 1 is false. The first case of 4 is p = 5: n + 1 = 625, and 125 does not divide the numerator
   25 of H_4.

Not settled here: whether a(n) = 1 can happen when n + 1 is not a prime power, and which k ≥ 5 occur for the
Wolstenholme primes. The entry's Conjecture 2 (Alois P. Heinz: a(n) = 1 exactly when n + 1 is in A136327) is
refuted at n = 27172 in the merged proof of the earlier edition (jleguina).

Earlier edition. The merged statement oeis-a335024 is the conjunction of the two conjectures, and its proof
refutes only Conjecture 2; the site flagged it because Conjecture 1 was left untouched.

Earlier work. That Conjecture 1 fails at n = 624 was found first by romechenko (upstream pull request 16504,
2026-11-28, closed), by an exact computation in Lean of the harmonic number H_624. Blackdrome AI Labs also
disproved Conjecture 1 in Lean on 2026-12-03 (github.com/blackdromeai-labs/blackdrome-conjectures, commit
24d5e38, file Blackdrome/Proofs/OEIS_A335024_1_a_eq_one_iff.lean: a(624) = 5 by kernel computation). So the
falsity in part 5 is not claimed as new here. Both earlier proofs check the single value n = 624; what this
edition adds beyond them is parts 1 to 4, for all n, p and k: the criterion of part 1, the exponents k ≤ 3,
the exact exponent-4 condition through Wolstenholme primes, and the failure for every 4 ≤ k < p outside
the Wolstenholme primes. The divisibility of the numerator of H_(p-1) by p^2 is Wolstenholme's theorem (1862).
-/

namespace OMA.S_oeis_a335024_c2

/-- A056612(n) = gcd(n!, n! (1 + 1/2 + ... + 1/n)). -/
def g (n : ℕ) : ℕ := Nat.gcd n.factorial (∑ i ∈ Finset.Icc 1 n, n.factorial / i)

/-- A335024(n) = A056612(n+1) / A056612(n). -/
def a (n : ℕ) : ℕ := g (n + 1) / g n

theorem main :
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ Nat.Coprime (n + 1) (harmonic n).den)) ∧
    (∀ p k : ℕ, p.Prime → 1 ≤ k → k ≤ 3 → (a (p ^ k - 1) = 1 ↔ k < p)) ∧
    (∀ p : ℕ, p.Prime → (a (p ^ 4 - 1) = 1 ↔ (p : ℤ) ^ 3 ∣ (harmonic (p - 1)).num)) ∧
    (∀ p k : ℕ, p.Prime → 4 ≤ k → a (p ^ k - 1) = 1 → (p : ℤ) ^ 3 ∣ (harmonic (p - 1)).num) ∧
    ¬ (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ k < p ∧ n + 1 = p ^ k)) := by
  sorry

end OMA.S_oeis_a335024_c2
