-- corrects: oeis-a002618
import Mathlib

/-!
# A002618: permutations of 1..n that are arithmetic progressions modulo n

Source: https://oeis.org/A002618 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition by
@rabdelaal, with the two coprimality hypotheses taken out of `IsAPPermutation`. The same
repair was proposed by @suii00 in November 2026 as a change to the file of the former edition.

A002618 (offset 1): "a(n) = n*phi(n)." Data: 1, 2, 6, 8, 20, 12, 42, 32, 54, 40, 110, ...

Comment in the entry (John W. Layman, Aug 27 2008): "It appears that this sequence gives
the number of permutations of 1, 2, 3, ..., n that are arithmetic progressions modulo n."
The next comment (Franklin T. Adams-Watters, Jun 09 2009) says that the conjecture is
correct: the increment of such a permutation must be prime to n, every such increment
works, and the starting value is arbitrary.

Formalization notes.
* Positions and values are taken modulo `n`: `Fin n` stands for `1, ..., n` with the value
  `n` read as the residue `0`, and position `i + 1` of the source is the element `i` here.
  A permutation `p` of `1, ..., n` is an arithmetic progression modulo `n` with increment
  `d` when `p(i + 1) ≡ p(i) + d (mod n)` for `1 ≤ i < n`, that is `p(i) ≡ p(1) + d * (i - 1)`,
  which in the residues reads `f i = (c + d * i) mod n` with `c = p(1) mod n`.
* The start `c` and the increment `d` range over all natural numbers; only their residues
  modulo `n` matter. Being a permutation is asked separately in `main`.
* The range is `n ≥ 1`, the offset of the entry.

What changed. The former edition wrote the definition as
`∃ c d : ℕ, Nat.Coprime c n → Nat.Coprime d n → ∀ i, f i = (c + d * i) mod n`.
With `c = d = 0` and `n ≥ 2` the two hypotheses are false, so every function had the
property, the count was `n!`, and the statement was refuted at `n = 4` (24 against 8).
Here the two hypotheses are gone. They are not turned into conditions either: a start
prime to `n` is not in the source (it would give `phi(n)^2` permutations), and an increment
prime to `n` is a consequence of being a permutation, as the second comment says.
-/

namespace OMA.S_oeis_a002618_c2

/-- The OEIS A002618 entry: `n * phi n`. -/
def a (n : ℕ) : ℕ := n * Nat.totient n

/-- The values of `f`, read in the natural order of the domain, form an arithmetic
progression modulo `n`: there are a start `c` and an increment `d` with
`f i = (c + d * i) mod n` for every `i`. -/
def IsAPPermutation {n : ℕ} (f : Fin n → Fin n) : Prop :=
  ∃ c d : ℕ,
    ∀ i : Fin n, f i = ⟨(c + d * i : ℕ) % n, Nat.lt_of_lt_of_le (Nat.mod_lt _
      (Nat.pos_of_ne_zero fun h => by have := i.isLt; omega)) (Nat.le_refl n)⟩

/-- Layman's conjecture, confirmed by Adams-Watters: the number of permutations of `Fin n`
that are arithmetic progressions modulo `n` equals `n * phi n`. -/
theorem main : ∀ n : ℕ, 0 < n →
    Nat.card { f : Fin n → Fin n | Function.Bijective f ∧ IsAPPermutation f } = a n := by
  sorry

end OMA.S_oeis_a002618_c2
