-- corrects: oeis-a102379
import Mathlib

/-!
# A102379: Glaisher's map on the binary partitions

Source: https://oeis.org/A102379
Credit: @pankajarm

A102379 (0, 1, 2, 4, 6, 9, 12, 17, 22, 29, ..., offset 1) has the recurrence a(n) = a(n-1) + a(floor(n/2)) + 1, a(1) = 0. The
entry has this comment of George Beck (2022-07-23):

  Conjecture: Let b(n) be the number of fixed points of the set of binary partitions of n under Glaisher's function that proves
  Euler's odd-distinct theorem. Then b(1) = 1 and for n > 1, b(2*n) = b(2*n+1) = 2*a(n).

This edition states and proves the conjecture for every n.

Reading. A binary partition is a partition into powers of 2. Glaisher's function pairs the partitions of n into odd parts with
the partitions of n into distinct parts. If the odd part d occurs m times and m = 2^i + 2^j + ... with i < j < ..., the m copies
of d are merged into the parts 2^i*d, 2^j*d, .... In the other direction every part 2^i*d with d odd is split into 2^i copies
of d. The comment applies the function to all binary partitions. So here it acts in both directions, on the partitions into odd
parts and on those into distinct parts, and it leaves every other partition as it is (`glaisher`). The first part of the theorem
says that this is a well defined involution on the partitions of n that exchanges the two kinds, which is Glaisher's proof of
Euler's theorem.

The comment doesn't say what happens to a partition of neither kind, so to leave it fixed is a reading, not a quotation. It is the reading that agrees
with the numbers of the comment. If only the merging of equal parts was meant, the fixed points would be the partitions into
distinct parts, and b(n) = 1 for every n.

Correction. The edition oeis-a102379 takes for Glaisher's function the exchange of i and j in the parts 2^i, where j runs over
the binary digits of the multiplicity of 2^i. This is a different map: it has no fixed point for n = 6, where the comment asks
for 2*a(3) = 4, and the disproof of that edition uses this.

Earlier work. @kyleforrest-dot pointed out the wrong map, and that the numbers of the comment are the numbers of binary partitions
minus 2 for n up to 17 (issue 225259 of lefttosolve2/open-math-agents, 2026-12-07). In a comment there of 2026-12-08, @Andre-4949
gave a corrected Lean statement (branch statement-fix/oeis-a102379, commit a2abbeeaac0f) and a short sketch of the argument:
2*a(n) is the number of binary partitions of 2*n minus 2, and the claim holds for an extension of Glaisher's bijection exactly
when the extension fixes every binary partition that is neither odd nor distinct. That comment says that the Lean proof was not
written. Glaisher's bijection is classical and has been formalized before: Mathlib proves the equality of the two numbers in
Combinatorics/Enumerative/Partition/Glaisher.lean, which the proof here uses, and Google DeepMind has the bijection in
GlaisherBijection.lean (2026-12-04), which is not used here. This edition claims the Lean proof of the conjecture.
-/

namespace OMA.S_oeis_a102379_c2

/-- A102379, by the recurrence of the entry. -/
def a (n : ℕ) : ℕ := if h : n ≤ 1 then 0 else a (n - 1) + a (n / 2) + 1
termination_by n
decreasing_by all_goals omega

/-- Glaisher's map from odd parts to distinct parts: `m` copies of `d` become the parts `2 ^ i * d`, one for every binary digit
`1` of `m`, at the place `i`. -/
def merge (s : Multiset ℕ) : Multiset ℕ :=
  ∑ d ∈ s.toFinset, ((s.count d).bitIndices.map fun i => 2 ^ i * d : List ℕ)

/-- The map back: every part `2 ^ i * d` with `d` odd becomes `2 ^ i` copies of `d`. -/
def split (s : Multiset ℕ) : Multiset ℕ :=
  s.bind fun x => Multiset.replicate (2 ^ x.factorization 2) (x / 2 ^ x.factorization 2)

/-- Glaisher's function on the parts of any partition. -/
def glaisher (s : Multiset ℕ) : Multiset ℕ :=
  if ∀ x ∈ s, Odd x then merge s else if s.Nodup then split s else s

open Classical in
/-- The number of binary partitions of `n` that are fixed by Glaisher's function. -/
noncomputable def b (n : ℕ) : ℕ :=
  Fintype.card {p : n.Partition // (∀ x ∈ p.parts, ∃ k, x = 2 ^ k) ∧ glaisher p.parts = p.parts}

/-- Glaisher's function is an involution on the partitions of `n` that exchanges those into odd parts and those into distinct
parts, and Beck's conjecture on its fixed points among the binary partitions holds. -/
theorem main :
    (∀ (n : ℕ) (p : n.Partition),
      (∃ q : n.Partition, q.parts = glaisher p.parts) ∧ glaisher (glaisher p.parts) = p.parts ∧
      ((∀ x ∈ p.parts, Odd x) ↔ (glaisher p.parts).Nodup) ∧ (p.parts.Nodup ↔ ∀ x ∈ glaisher p.parts, Odd x)) ∧
    b 1 = 1 ∧
    (∀ n > 1, b (2 * n) = 2 * a n ∧ b (2 * n + 1) = 2 * a n) ∧
    (List.range 12).map (fun i => a (i + 1)) = [0, 1, 2, 4, 6, 9, 12, 17, 22, 29, 36, 46] := by
  sorry

end OMA.S_oeis_a102379_c2
