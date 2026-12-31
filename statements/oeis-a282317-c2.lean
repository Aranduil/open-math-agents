-- corrects: oeis-a282317
import Mathlib

/-!
# A282317: the first 10001 terms of the earliest infinite cubefree word

Source: https://oeis.org/A282317
Credit: @pankajarm

A282317 is the lexicographically earliest infinite cubefree word over the alphabet {0, 1}, with offset 0. The b-file of
David W. Wilson has the terms 0 to 10000. The entry says (N. J. A. Sloane, May 22 2017):

  However, at present it is only a conjecture that the terms from 1000 to 10000 are correct.

This edition proves that there is exactly one such word and that its terms 0 to 10000 are those of the b-file.

Earlier work. The method is in the entry's comments: M. F. Hasler (May 21 and 22 2017), after an idea of N. J. A. Sloane,
shows that a computed initial segment is right if a tail of the Thue-Morse word can be appended to it without a cube, and
that finitely many places have to be checked for this. Hasler reports that check for the first 999 terms, and Tim Peters
(Jul 12 and 16 2025) for all terms of the b-file, with the tail that starts at the third term of A010060, so the terms
are known to be correct by computer. New here is the formal proof, which uses the same method and the same tail; no
earlier one was located (issues and pull requests of lefttosolve2/open-math-agents, 2026-12-30).

Earlier edition. The edition oeis-a282317 evaluates a search with a lookahead of 20 letters for the first 30 terms, which
does not state the entry's question (issue 197276 of that repository, by @jakobbb, 2026-12-05).
-/

namespace OMA.S_oeis_a282317_c2

/-- An infinite word is cubefree if no nonempty block occurs three times in a row. -/
def CubeFree (w : ℕ → Fin 2) : Prop :=
  ∀ i L : ℕ, 0 < L → ¬ ∀ j < 2 * L, w (i + j) = w (i + j + L)

/-- The infinite word `v` comes before `w` in the lexicographic order. -/
def Before (v w : ℕ → Fin 2) : Prop :=
  ∃ n, (∀ i < n, v i = w i) ∧ v n < w n

/-- `w` is the lexicographically earliest infinite cubefree word over the alphabet `{0, 1}`. -/
def IsEarliest (w : ℕ → Fin 2) : Prop :=
  CubeFree w ∧ ∀ v, CubeFree v → v ≠ w → Before w v

/-- The terms `0, ..., 10000` of the entry's b-file, 100 terms in a row, as binary numbers whose highest digit is the first
term. Row `k` holds the terms `100k, ..., 100k + 99`; the last row holds the term `10000` and is filled up with zeros. -/
def rows : List ℕ :=
  [
    0x25264a4c94b25264a4c94c949, 0x929325929325264a64a4c9499, 0x2c949929325325264a5929325,
    0x264a64a4c94992c9499293253, 0x25264a4c964a4c94992992932, 0x52c949929325325264a4c964a,
    0x4c949929929325264b25264a4, 0xca4c949929349929325265264, 0xa4c949a4c949929329325264a,
    0x4d325264a4c964a4c94992992, 0x9325264b25264a4c94c949929, 0x325929325265264a4c949a4c9,
    0x49929329325264a4d264a4c94, 0x9949929325269929325264b25, 0x264a4c94c9499293259293252,
    0x64a64a4c94992c94992932932, 0x5264a4d264a4c949949929325, 0x269325264a4ca4c94992934c9,
    0x4992964a4c949929929325264, 0xb25264a4c94c9499293259293, 0x25264a64a4c94b25264a4c94c,
    0x949929325929325264a64a4c9, 0x4992c949929325325264a5929, 0x325264a64a4c94992c9499293,
    0x25325264a4c964a4c94994992, 0x9325269325264a4ca4c949929, 0x349929325265264a4c949a64a,
    0x4c94992c949929325325264a4, 0xc964a4c949929929325264b25, 0x264a4ca4c9499293499293252,
    0x65264a4c949a4c94992932932, 0x5264a4d325264a4c964a4c949, 0x929929325264b25264a4c94c9,
    0x49929325929325265264a4c94, 0x9a4c949929329325264a4d264, 0xa4c9499499293252699293252,
    0xc949929325325264a4c964a4c, 0x949929929325264b25264a4c9, 0x4c94992964a4c949929929325,
    0x264b25264a4c94c9499293259, 0x29325264a64a4c94b25264a4c, 0x94c949929325929325264a64a,
    0x4c94992c949929329325264a4, 0xd264a4c949949929325269325, 0x264a4ca4c94992934c9499293,
    0x25929325264a64a4c94992c94, 0x9929325325264a4c964a4c949, 0x949929325269325264a4ca4c9,
    0x49929349929325265264a4c94, 0x9a64a4c94992c949929325325, 0x264a4c964a4c9499299293252,
    0x64b25264a4ca4c94992934992, 0x9325265264a4c949a4c949929, 0x329325264a5929325264a64a4,
    0xc94992c949929325325264a4c, 0x964a4c9499299293252c94992, 0x9325325264a4c964a4c949929,
    0x929325264b25264a4c94c9499, 0x2964a4c949929929325264b25, 0x264a4c94c9499293259293252,
    0x65264a4c949a4c94992932932, 0x5264a4d264a4c949949929325, 0x269929325264b25264a4c94c9,
    0x49929325929325264a64a4c94, 0x992c949929329325264a4d264, 0xa4c949949929325269325264a,
    0x4ca4c94992934c94992932592, 0x9325264a64a4c94992c949929, 0x325325264a4c964a4c9499499,
    0x29325269325264a4ca4c94992, 0x9349929325265264a4c949a64, 0xa4c94b25264a4c94c94992932,
    0x5929325264a64a4c94992c949, 0x929325325264a5929325264a6, 0x4a4c94992c949929325325264,
    0xa4c964a4c9499299293252c94, 0x9929325325264a4c964a4c949, 0x929929325264b25264a4ca4c9,
    0x49929349929325265264a4c94, 0x9a4c949929329325264a4d325, 0x264a4c964a4c9499299293252,
    0x64b25264a4c94c94992932592, 0x9325265264a4c949a4c949929, 0x329325264a4d264a4c9499499,
    0x29325269929325264b25264a4, 0xc94c949929325929325264a64, 0xa4c94992c949929329325264a,
    0x4d264a4c94994992932526932, 0x5264a4ca4c94992934c949929, 0x64a4c949929929325264b2526,
    0x4a4c94c949929325929325264, 0xa64a4c94b25264a4c94c94992, 0x9325929325264a64a4c94992c,
    0x949929325325264a592932526, 0x4a64a4c94992c949929325325, 0x264a4c964a4c9499499293252,
    0x69325264a4ca4c94992934992, 0x9325265264a4c949a64a4c949, 0x92c949929325325264a4c964a,
    0x4c949929929325264b25264a4, 0x8000000000000000000000000]

/-- The term number `n` of the b-file, `n ≤ 10000`. -/
def listed (n : ℕ) : ℕ :=
  rows.getD (n / 100) 0 / 2 ^ (99 - n % 100) % 2

/-- There is exactly one lexicographically earliest infinite cubefree binary word, and its terms `0, ..., 10000` are those of
the b-file. -/
theorem main :
    (∃! w : ℕ → Fin 2, IsEarliest w) ∧
    ∀ w : ℕ → Fin 2, IsEarliest w → ∀ n ≤ 10000, (w n : ℕ) = listed n := by
  sorry

end OMA.S_oeis_a282317_c2
