-- corrects: oeis-a288731
import Mathlib

/-!
# A288731: positions of the letter 1 in a limit word of 00 -> 1000, 10 -> 01

Source: https://oeis.org/A288731
Credit: corrected version by @pankajarm (former edition by @jatin6).

**The entry.** Clark Kimberling (Jun 16 2017): positions of 1 in A288729, the 0-limiting word of the
mapping 00 -> 1000, 10 -> 01, starting with 00, that is the limit of the n-th iterates for
n = 0 mod 4. The mapping is applied by a scan from left to right that replaces disjoint blocks (the
StringReplace of the Mathematica program). Conjecture: a(n)/n -> 2, and 0 < 2 - a(n)/n < 1/4 for
n >= 1.

**The slip.** The bounds contradict the listed terms: a(3) = 6 gives 2 - a(3)/3 = 0 and
a(5) = 13 gives 2 - a(5)/5 < 0, while a(1) = 3 is 2 - a(1) = -1 and a(4) = 7 gives exactly 1/4.

**What is stated.** With the scan, the iterates `word n` and the occurrence relation of the former
edition (`occurrence n p`: the n-th 1 of some iterate with index 0 mod 4 stands at place p):
1. the iterates with index 0 mod 4 are prefixes of one another and there is one sequence a with
   a(n), n ≥ 1, the place of the n-th 1 in all of them;
2. a(n)/n -> 2, the first half of the conjecture;
3. the bounds that hold for every n ≥ 1: 2n - 1 ≤ a(n) ≤ 2n + 1 + 2 log2(n), the logarithm rounded
   down;
4. the printed upper bound 2 - a(n)/n < 1/4 holds for every n ≥ 5;
5. the printed lower bound 0 < 2 - a(n)/n holds exactly for the n with a(n) = 2n - 1; there are
   infinitely many such n, and infinitely many n for which it fails.

**What changed.** The former edition states the comment literally and is refuted by its merged
disproof (@Genbox, November 2026, shortened by @NathanNT), which checks one of the first terms.

**Earlier work.** Michel Dekking (comment of Mar 29 2018 in A288729) described the block structure of
the iterates. For the positions of 0, the complementary sequence A288730, @chalu72 published on
2026-12-14 a complete Lean proof (review report 293865; reports 293865 for A288730 and 295036 for
A288734) with the limit, non-strict bounds and logarithmic balance bounds. The limit in part 2, the
lower bound in part 3 and a version of the upper bound in part 3 with a slightly worse constant follow
from that work by complementation. What is added here is only the Lean proof for the positions of 1.
-/

namespace OMA.S_oeis_a288731_c2

open Filter Topology

/-- One pass of the mapping 00 -> 1000, 10 -> 01 from left to right (false is 0, true is 1). -/
def scan : List Bool → List Bool
  | [] => []
  | [b] => [b]
  | false :: false :: t => true :: false :: false :: false :: scan t
  | true :: false :: t => false :: true :: scan t
  | b :: true :: t => b :: scan (true :: t)

/-- The iterates, starting with 00. -/
def word : ℕ → List Bool
  | 0 => [false, false]
  | k + 1 => scan (word k)

/-- The n-th 1 of some iterate with index 0 mod 4 stands at place p (places counted from 1). -/
def occurrence (n p : ℕ) : Prop :=
  ∃ (k : ℕ) (u v : List Bool), word (4 * k + 0) = u ++ true :: v ∧
    n = u.count true + 1 ∧ p = u.length + 1

theorem main :
    (∀ k : ℕ, word (4 * k + 0) <+: word (4 * (k + 1) + 0)) ∧
    ∃ a : ℕ → ℕ,
      (∀ n p : ℕ, occurrence n p ↔ 1 ≤ n ∧ p = a n) ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 2) ∧
      (∀ n : ℕ, 1 ≤ n → 2 * n ≤ a n + 1 ∧ a n ≤ 2 * n + 1 + 2 * Nat.log 2 n) ∧
      (∀ n : ℕ, 5 ≤ n → 2 - (a n : ℝ) / n < 1/4) ∧
      (∀ n : ℕ, 1 ≤ n → (0 < 2 - (a n : ℝ) / n ↔ a n + 1 = 2 * n)) ∧
      {n : ℕ | 1 ≤ n ∧ 0 < 2 - (a n : ℝ) / n}.Infinite ∧
      {n : ℕ | 1 ≤ n ∧ ¬ 0 < 2 - (a n : ℝ) / n}.Infinite := by
  sorry

end OMA.S_oeis_a288731_c2
