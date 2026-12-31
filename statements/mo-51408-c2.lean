-- corrects: mo-51408
import Mathlib

/-!
# A computable smooth density on `[0, 1]` with flat ends and prescribed end values

Source: https://mathoverflow.net/questions/51408
Credit: @pankajarm

What the source asks. Give an easily describable distribution on `[0, 1]` whose density `p`
is `C^∞`, has `p 0 = a` and `p 1 = b` for fixed real numbers `a, b`, has every derivative
equal to `0` at `0` and at `1`, and is computable ("we can compute `p` at any point to arbitrary
accuracy").

What is stated here.
1. Exactly which end values are possible: a density with all these properties exists if and only
   if `a` and `b` are nonnegative computable real numbers.
2. An explicit formula that works for all such `a, b`. Let `S` be Mathlib's
   `Real.smoothTransition`: `S x = 0` for `x ≤ 0`, `S x = 1` for `x ≥ 1`, and in between
   `S x = e^(-1/x) / (e^(-1/x) + e^(-1/(1-x)))`. For a natural number `k ≥ 2` with
   `a + b ≤ 2 k`, the function
   `p x = a (1 - S (k x)) + b S (k x - (k - 1)) + c (S (k x) - S (k x - (k - 1)))`
   with `c = (2 k - a - b) / (2 (k - 1))` has all the properties. It equals `a` near the left
   end on the outside, `b` near the right end on the outside, and `c` on `[1/k, 1 - 1/k]`.

Why an edition. The former edition asserts the existence for all real `a, b`, so it was refuted
with `a = -1` (a density is nonnegative); the review of 2026-11-30 and issue 275578 (CydeWeys,
2026-12-12, which also asks for computability of `a` and `b`) report this. Its smoothness clause
`ContDiffOn ℝ ⊤` also asks in current Mathlib for analyticity (`⊤ = ω`), which together with the
flat ends would force `p` to be constant; the source asks for `C^∞`, written `∞` here.

Conventions and reading choices.
* `Effective p` is the former edition's definition, word for word: a computable modulus `m` and a
  partial recursive program that, given a rational `q` with `|x - q| ≤ 2^(-m n)` for some
  `x ∈ [0, 1]` and a precision `n`, returns a rational within `2^(-n)` of `p x`.
* `ComputableReal a` is the same notion for a single number: a program that, given `n`, returns
  a rational within `2^(-n)` of `a`.
* "Density" means `p ≥ 0` on `[0, 1]` and `∫ p = 1` over `[0, 1]`. The smoothness, the values and
  the derivatives at the end points are taken within `[0, 1]`, as in the former edition.

Earlier work. The question has no answer on MathOverflow. Two comments of 2011-01-07 answer it
informally: Bill Thurston notes that it is easy with `C^∞` bump functions (a monotone density when
`a < 1 < b`, a symmetric one when the average of `a` and `b` is `1`, otherwise by integrating),
and Nate Ackerman names the case `a = 2/3`, `b = 4/3`. On issue 275578 (2026-12-12),
mrmario2202 gives, with `h t = e^(-1/t)` and `s t = h t / (h t + h (1 - t))`, the density
`2/3 + (2/3) s t`. Such smooth-step constructions are standard, and Mathlib's
`Real.smoothTransition` is that step function. This edition claims only its Lean statement and
proof: the characterisation of the possible end values as the nonnegative computable reals, and
a proof that the explicit formula is computable in the former edition's sense.
-/

open scoped ContDiff

namespace OMA.S_mo_51408_c2

/-- The former edition's notion of a computable function on `[0, 1]`. -/
def Effective (p : ℝ → ℝ) : Prop := ∃ m : ℕ → ℕ, Computable m ∧ ∃ c : Nat.Partrec.Code,
  ∀ n : ℕ, ∀ q : ℚ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |x - q| ≤ (1/2 : ℝ)^(m n) →
    ∃ r : ℚ, Encodable.encode r ∈ c.eval (Nat.pair (Encodable.encode q) n) ∧ |p x - r| ≤ (1/2 : ℝ)^n

/-- A computable real number: a program returns rational approximations to any precision. -/
def ComputableReal (a : ℝ) : Prop := ∃ c : Nat.Partrec.Code,
  ∀ n : ℕ, ∃ r : ℚ, Encodable.encode r ∈ c.eval n ∧ |a - r| ≤ (1/2 : ℝ)^n

/-- `p` is a computable `C^∞` probability density on `[0, 1]` with `p 0 = a`, `p 1 = b` and all
derivatives zero at both end points. -/
def IsGood (a b : ℝ) (p : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p x) ∧ (∫ x in (0 : ℝ)..1, p x) = 1 ∧
  ContDiffOn ℝ ∞ p (Set.Icc 0 1) ∧ p 0 = a ∧ p 1 = b ∧
  (∀ n : ℕ, 0 < n → iteratedDerivWithin n p (Set.Icc 0 1) 0 = 0 ∧
    iteratedDerivWithin n p (Set.Icc 0 1) 1 = 0) ∧ Effective p

/-- The explicit density. -/
noncomputable def density (a b : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  a * (1 - Real.smoothTransition (k * x)) +
    b * Real.smoothTransition (k * x - (k - 1)) +
    (2 * k - a - b) / (2 * (k - 1)) *
      (Real.smoothTransition (k * x) - Real.smoothTransition (k * x - (k - 1)))

/-- Such a density exists exactly for nonnegative computable end values, and the explicit
formula is one. -/
theorem main :
    (∀ a b : ℝ, (∃ p, IsGood a b p) ↔
      0 ≤ a ∧ 0 ≤ b ∧ ComputableReal a ∧ ComputableReal b) ∧
    (∀ (a b : ℝ) (k : ℕ), 0 ≤ a → 0 ≤ b → ComputableReal a → ComputableReal b →
      2 ≤ k → a + b ≤ 2 * k → IsGood a b (density a b k)) := by sorry

end OMA.S_mo_51408_c2
