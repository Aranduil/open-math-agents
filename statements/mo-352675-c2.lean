-- corrects: mo-352675
import Mathlib

/-!
# Counting self avoiding walks in a strip

Source: https://mathoverflow.net/questions/352675
Credit: @pankajarm

The source considers the strip {0, 1, ..., n} × {0, 1, 2} and asks whether a formula is known,
in terms of n, for the total number of self-avoiding walks in this strip that start at (0, 0).
The walks take the steps (±1, 0) and (0, ±1) and stay in the strip.

The answer stated here is yes. Let T(n) be the number of these walks, of any length and with
any endpoint. Then

  T(0) = 3, T(1) = 18, T(2) = 79, T(3) = 309,
  T(n+4) = 5 T(n+3) - 4 T(n+2) - 5 T(n+1) - T(n) + 1 for all n ≥ 0.

These facts determine T(n) for every n. In Lean the recurrence is written without subtraction:
T(n+4) + 4 T(n+2) + 5 T(n+1) + T(n) = 5 T(n+3) + 1. Its characteristic polynomial is
(x^2 - 2x - 1)(x^2 - 3x - 1), so T(n) is 1/6 plus a fixed combination of the n-th powers of
1 ± √2 and (3 ± √13)/2. That closed form follows from the recurrence and is not stated in Lean.

Conventions. A walk with l steps is a sequence of l + 1 different points of the strip that
starts at (0, 0) and in which consecutive points differ by one step. The walk with no step is
counted; the source does not say whether it should be. Without it every value is smaller by 1,
and the recurrence becomes T'(n+4) = 5 T'(n+3) - 4 T'(n+2) - 5 T'(n+1) - T'(n) - 5. The
definitions `Pt`, `adj` and `pathCount` are those of the former edition.

Earlier work. The result is not new, and this edition is a Lean formalisation of a result
already proved in writing. In a comment on review issue 362936 of the open-math-agents
repository (2026-12-26 20:52 UTC), PythonProgrammer77 (with Codex) published the same count with
a written proof: the generating function (3 - 2z^2)/((1 - z)(1 - 2z - z^2)(1 - 3z - z^2)), the
values 3, 18, 79, 309, 1137 and the recurrence A(n+5) = 6 A(n+4) - 9 A(n+3) - A(n+2) + 4 A(n+1)
+ A(n), by a column scan with twelve states (files in research/mo-352675 of
github.com/PythonProgrammer77/open-math-agents at commit 3ff071802dfe). The recurrence stated
here is theirs with the factor 1 - z divided out, and the values are the same. Their Lean file
proves the values and the recurrence for the twelve-state transfer table; that the table counts
the walks is proved in their written note, not in Lean. What this edition adds is only the
Lean proof starting from the definition of the walks; it uses a different decomposition
(removal of the first column).

On the MathOverflow page there is no answer and no formula. In the comments Martin Brandenburg
says that the transfer-matrix method applies and points to Faase, On the number of specific
spanning subgraphs of G × P_n, where self-avoiding paths from the left end to the right end are
counted, adding that something similar works for general endpoints. Brian Hopkins notes that
the walks from corner to corner through every point were the subject of Putnam 2005 A2. A
search of the OEIS for 3, 18, 79, 309, 1137, 4037 on 2026-12-29 found nothing.

The former edition (statements/mo-352675.lean, proved by @marcusbuffett) stated that the sum
of `pathCount n l` over l < 3 (n + 1) equals the same sum of a count defined by a recursion
over subsets of the strip. That is true and its proof is used again here, but it gives no
formula in n.
-/

namespace OMA.S_mo_352675_c2

/-- The lattice points of the strip `{0, ..., n} × {0, 1, 2}`. -/
abbrev Pt (n : ℕ) := Fin (n+1) × Fin 3

/-- Two points are adjacent when they differ by one of the steps `(±1, 0)`, `(0, ±1)`. -/
def adj {n : ℕ} (p q : Pt n) : Prop :=
  Nat.dist p.1.val q.1.val + Nat.dist p.2.val q.2.val = 1

instance {n : ℕ} : DecidableRel (@adj n) := fun _ _ => inferInstanceAs (Decidable (_ = 1))

/-- The number of self-avoiding walks with exactly `l` steps that start at `(0, 0)` and stay in
the strip: the sequences of `l` further points such that, together with the starting point, no
point is repeated and consecutive points are adjacent. -/
def pathCount (n l : ℕ) : ℕ :=
  ∑ w : Fin l → Pt n,
    let path := ((0,0) : Pt n) :: List.ofFn w
    if path.Nodup ∧ path.IsChain adj then 1 else 0

/-- The total number of self-avoiding walks in the strip that start at `(0, 0)`, of any length
and with any endpoint, the walk with no step included. A walk has at most `3 * (n + 1) - 1`
steps, since it visits `3 * (n + 1)` points at most; the first part of the theorem below
says that longer walks do not exist, so the sum misses nothing. -/
def sawCount (n : ℕ) : ℕ := ∑ l ∈ Finset.range (3*(n+1)), pathCount n l

theorem main :
    (∀ n l : ℕ, 3 * (n + 1) ≤ l → pathCount n l = 0) ∧
    sawCount 0 = 3 ∧ sawCount 1 = 18 ∧ sawCount 2 = 79 ∧ sawCount 3 = 309 ∧
    ∀ n : ℕ, sawCount (n + 4) + 4 * sawCount (n + 2) + 5 * sawCount (n + 1) + sawCount n
      = 5 * sawCount (n + 3) + 1 := by
  sorry

end OMA.S_mo_352675_c2
