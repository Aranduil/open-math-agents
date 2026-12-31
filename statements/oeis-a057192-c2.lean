-- corrects: oeis-a057192
import Mathlib

/-!
# A057192: Aguirre's parity rule, for the primes where some exponent exists

Source: https://oeis.org/A057192 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definition of `a` is the one of the
former edition by @divmxnd0x.

A057192 (offset 1): "Least m such that 1 + prime(n)*2^m is a prime, or -1 if no such m
exists." Data: 0, 1, 1, 2, 1, 2, 3, 6, 1, 1, 8, 2, 1, 2, 583, ...

Comment in the entry (Lorenzo Sauras Altuzarra, Feb 12 2021): "Aguirre conjectured that,
for every n > 1, a(n) is even if and only if prime(n) mod 3 = 1".

Formalization notes.
* `prime(n)` is the `n`-th prime with `prime(1) = 2`, that is `Nat.nth Nat.Prime (n - 1)`.
* `a(n)` is the least `m ≥ 0` with `1 + prime(n) * 2^m` prime (`a(1) = 0` since `1 + 2 = 3`),
  and `-1` if there is no such `m`, as in the definition of the sequence.

What changed. The former edition stated the comment for every `n > 1`, the value `-1`
included. The entry itself says that primes with no exponent exist: "The smallest confirmed
instance of a(n) = -1 is for n = 78557 [...]" with the correction to primepi(271129) = 23738,
since 271129 is a prime Sierpiński number. For that prime the placeholder `-1` is odd while
271129 mod 3 = 1, and the former edition was refuted there. The placeholder is not an
exponent and the comment is about the parity of the exponent, so this edition adds the
hypothesis `a(n) ≠ -1` (some exponent exists) and changes nothing else.
-/

namespace OMA.S_oeis_a057192_c2

open Classical in
/-- A057192(n): the least `m` with `1 + prime(n) * 2^m` prime, or `-1` if there is none. -/
noncomputable def a (n : ℕ) : ℤ :=
  if h : ∃ m : ℕ, (1 + Nat.nth Nat.Prime (n - 1) * 2 ^ m).Prime then (Nat.find h : ℤ) else -1

/-- Aguirre's rule: for `n > 1` with `a(n) ≠ -1`, `a(n)` is even iff `prime(n) ≡ 1 (mod 3)`. -/
theorem main : ∀ n : ℕ, 1 < n → a n ≠ -1 →
    (Even (a n) ↔ Nat.nth Nat.Prime (n - 1) % 3 = 1) := by
  sorry

end OMA.S_oeis_a057192_c2
