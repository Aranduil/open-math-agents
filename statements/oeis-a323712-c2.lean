-- corrects: oeis-a323712
import Mathlib

/-!
# A323712: all the definite conjectures on the two-pile shuffle

Source: https://oeis.org/A323712
Credit: @pankajarm

A323712: Number of the following described shuffles required to return a deck of n cards to its original state.
Create two piles by alternating a card from the top of the deck left-right-left-right until the deck is exhausted.
Then, placing the left pile on top of the right pile constitutes one shuffle.

The comments of the entry (read on 2026-12-29) say:

  The card shuffling procedure is the same for even n and odd n.
  Here are a few conjectures.
  a(n) <= n for all n.
  a(p)=a(p-1) and a(p)|p-1 when p is a prime >= 5.
  a(n)=a(n-1) and a(n)|n-1 for nonprimes 341=31*11 and 22369621=8191*2731 and probably other pseudoprimes of the
  form p*((p+2)/3) where p is a Mersenne prime and (p+2)/3 is prime.
  n cards are returned to their original state after n shuffles when n=1, 3, 4, 6, 9, 12, 22, 27, 28, 36, 46, 52,
  60, 70, 78, 81, ... (A373461) . These values of n are either of the form p-1 where p is an odd prime number or
  3^i, i >= 0.
  a(c) is relatively small (compared with nearby values) when c is a Catalan number.
  a(2n+1)=3*a(2n) or a(2n+1)=a(2n) for all n.

Earlier edition. The edition oeis-a323712 states and proves the first two of these conjectures only, and was
flagged for that. This edition keeps both, word for word as there, and adds every other conjecture of the list
that makes a definite claim:

  (C1) a(n) <= n for all n >= 1.
  (C2) a(p) = a(p-1) and a(p) | p-1 for every prime p >= 5.
  (C3) a(n) = a(n-1) and a(n) | n-1 for n = 341 and for n = 22369621.
  (C4) The same for every n = p*((p+2)/3) with p >= 31 a Mersenne prime. The entry says "probably other
       pseudoprimes of the form p*((p+2)/3) where p is a Mersenne prime and (p+2)/3 is prime"; the claim is
       proved here for all such n and does not need (p+2)/3 to be prime, so that hypothesis is not assumed
       (a statement without it is the stronger one). The bound p >= 31 cannot be dropped: for the Mersenne
       prime p = 7 the number (p+2)/3 = 3 is prime and n = 21, but a(21) = 6 does not divide 20; this is the
       last conjunct of (C4) below. (21 is not a pseudoprime to base 2, so the entry's sentence does not claim it.)
       A Mersenne prime is a prime of the form 2^q - 1.
  (C5) If a(n) = n, then n = p - 1 for an odd prime p or n = 3^i with i >= 0. (Not every p - 1 has a(n) = n,
       for example a(2) = 1 and a(10) = 5, and the entry does not claim that.) As an addition that is not in
       the entry's sentence, the statement also has the converse for the powers of three: a(3^i) = 3^i for all i.
  (C6) a(2n+1) = 3*a(2n) or a(2n+1) = a(2n) for all n >= 1.

Left out: the sentence that a(c) is relatively small when c is a Catalan number, which makes no definite claim.
The entry also has a formula line by Alois P. Heinz (Feb 15 2019), a(2^m) = m if m is odd and 2m if m is even;
it is given there as a formula, not among the conjectures, and is not stated here.
The entry's reference (A373461) for the list of n with a(n) = n is a misprint for A373416, the entry "Fixed points
of A323712", whose formula line is {k: A323712(k) = k}; this fixes the reading of "n cards are returned to their
original state after n shuffles" as a(n) = n (and n = 2, where the deck is back after one shuffle, hence also
after two, is not in the list). The entry's own cross-references name A373416 (fixed points).

Earlier work. The proof of oeis-a323712 on the main branch of lefttosolve2/open-math-agents (credited there to
@avivorly, pull requests 38108 and 38113 of 2026-11-28; another proof of the same statement is in pull request
65287 by jeanibarz, 2026-11-29) already shows in Lean that a(n) is the multiplicative order of -2 modulo n + 1 for
even n and modulo 3n for odd n, and derives (C1) and (C2) from it. For even n that formula is Proposition 2.2 of
C. A. Van Cott and K. Wang, Unshuffling a deck of cards, arXiv:2302.03579. The proof of this edition uses the
same two order formulas, so (C1), (C2) and the formulas are a known result formalised again; what this edition
adds is the statement and Lean proof of (C3) to (C6). I found no published proof of (C3) to (C6), and
another session of this project that read the comments of those pull requests and the public library
the-omega-institute/trureturing in full found none either; given the order formulas they are short exercises in
modular arithmetic, and I do not claim they are new mathematics.

Conventions:
- Positions in the deck are `0, 1, ..., n - 1` (as `Fin n`), position `0` being the top card. `shuf n` sends the
  position of a card before one shuffle to its position after that shuffle.
- Dealing from the top, the cards at positions `0, 2, 4, ...` go to the left pile and the cards at positions
  `1, 3, 5, ...` to the right pile, each new card on top of its pile; the left pile receives `(n + 1) / 2` cards and
  the right pile `n / 2` cards (division rounded down). The card at an even position `i` is card number `i / 2 + 1`
  dealt to the left pile, so `(n + 1) / 2 - 1 - i / 2` cards end above it; the card at an odd position `i` is card
  number `i / 2 + 1` dealt to the right pile, so `n / 2 - 1 - i / 2` cards of the right pile end above it, and the
  whole left pile (`(n + 1) / 2` cards) is placed on top of the right pile. This is `newPos`. `oldPos` gives, for a
  position after the shuffle, the position before it of the card that lands there; it is the inverse of `newPos`,
  so `shuf n` is a permutation of `Fin n`.
- This formula reproduces the examples of the entry (n = 4: a3, a1, a4, a2; n = 5: a5, a3, a1, a4, a2) and agrees
  with the Maple program `pileShuf` and the PARI program `perm` of the entry.
- After `k` shuffles the card that started at position `i` lies at position `(shuf n ^ k) i`, so the deck is in its
  original state exactly when `shuf n ^ k = 1`. Hence `a n`, the least `k ≥ 1` for which the deck is back in its
  original state, is `orderOf (shuf n)`; this order is `≥ 1` because `Equiv.Perm (Fin n)` is a finite group (so the
  value `0` that `orderOf` takes on elements of infinite order never occurs). Evaluating the least `k ≥ 1` with
  `shuf n ^ k = 1` from this definition reproduces the data of the entry for n = 1..40, and iterating `newPos`
  reproduces it for n = 1..72.
- The offset of the entry is 1, so the claims over all `n` are stated for `n ≥ 1`. Subtractions `p - 1` and
  `n - 1` are in `ℕ` and exact where they occur, and `|` is divisibility.
-/

namespace OMA.S_oeis_a323712_c2

/-- The position (`0`-based, top = `0`) after one shuffle of the card at position `i` of a deck of `n` cards. -/
def newPos (n i : ℕ) : ℕ :=
  if i % 2 = 0 then (n + 1) / 2 - 1 - i / 2 else (n + 1) / 2 + (n / 2 - 1 - i / 2)

/-- The position before one shuffle of the card that is at position `j` after it (the inverse of `newPos n`). -/
def oldPos (n j : ℕ) : ℕ :=
  if j < (n + 1) / 2 then 2 * ((n + 1) / 2 - 1 - j) else 2 * (n / 2 - 1 - (j - (n + 1) / 2)) + 1

/-- One shuffle of a deck of `n` cards, as the permutation of positions: old position to new position. -/
def shuf (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨newPos n i, by have := i.isLt; unfold newPos; split_ifs <;> omega⟩
  invFun j := ⟨oldPos n j, by have := j.isLt; unfold oldPos; split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext
    show oldPos n (newPos n i.val) = i.val
    have := i.isLt
    unfold oldPos newPos
    split_ifs <;> omega
  right_inv j := by
    apply Fin.ext
    show newPos n (oldPos n j.val) = j.val
    have := j.isLt
    unfold oldPos newPos
    split_ifs <;> omega

/-- `a n`: the number of shuffles needed to return a deck of `n` cards to its original state, the order of the
permutation `shuf n`. -/
noncomputable def a (n : ℕ) : ℕ := orderOf (shuf n)

theorem main :
    (∀ n : ℕ, 1 ≤ n → a n ≤ n) ∧
      (∀ p : ℕ, p.Prime → 5 ≤ p → a p = a (p - 1) ∧ a p ∣ p - 1) ∧
      ((a 341 = a 340 ∧ a 341 ∣ 340) ∧ (a 22369621 = a 22369620 ∧ a 22369621 ∣ 22369620)) ∧
      ((∀ p q : ℕ, p.Prime → p = 2 ^ q - 1 → 31 ≤ p →
          a (p * ((p + 2) / 3)) = a (p * ((p + 2) / 3) - 1) ∧ a (p * ((p + 2) / 3)) ∣ p * ((p + 2) / 3) - 1) ∧
        ¬ (a 21 ∣ 20)) ∧
      ((∀ n : ℕ, 1 ≤ n → a n = n → (∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ n = p - 1) ∨ ∃ i : ℕ, n = 3 ^ i) ∧
        (∀ i : ℕ, a (3 ^ i) = 3 ^ i)) ∧
      (∀ n : ℕ, 1 ≤ n → a (2 * n + 1) = 3 * a (2 * n) ∨ a (2 * n + 1) = a (2 * n)) := by
  sorry

end OMA.S_oeis_a323712_c2
