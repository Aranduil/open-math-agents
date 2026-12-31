-- corrects: mo-65799
import Mathlib

/-!
# Exactly which Pythagorean quadruples the parametrization `(m² + n² - p² - q², 2(mq + np), 2(nq - mp), m² + n² + p² + q²)` produces

Source: https://mathoverflow.net/questions/65799
Credit: @pankajarm

The source asks how to prove that a polynomial parametrization of the integer solutions of a
Diophantine equation is surjective, and in particular asks for the correct surjectivity statement,
with proof, for the parametrization of Pythagorean quadruples `a² + b² + c² = d²`
`a = m² + n² - p² - q²`, `b = 2(mq + np)`, `c = 2(nq - mp)`, `d = m² + n² + p² + q²`
(`m, n, p, q ∈ ℤ`). As the source notes, the literal claim fails (`b`, `c` are even and `d ≥ 0`).

The theorem below states the precise answer for this example.

* Exact image. An integer quadruple `(a, b, c, d)` is produced by the parametrization if and only
  if `a² + b² + c² = d²`, `b` and `c` are even, `d ≥ 0`, and both `(d + a)/2` and `(d - a)/2` are
  sums of two integer squares (stated as `d + a = 2(x² + y²)` and `d - a = 2(u² + v²)`).
  (Remark, not part of the formal statement: when `d² ≠ a²` either of the last two conditions
  implies the other.) For example `(3, 0, 0, 3)` and `(-3, 0, 0, 3)` are solutions with `b`, `c`
  even and `d ≥ 0` that are not produced.
* Primitive solutions. If `gcd(a, b, c, d) = 1` (every common integer divisor is a unit) and
  `a² + b² + c² = d²`, then exactly one of `a, b, c` is odd. If moreover `a` is the odd one and
  `d > 0`, the quadruple is produced. So every primitive quadruple is produced after moving its
  odd entry to the first place and choosing `d > 0`. (Every nonzero solution is an integer multiple
  of a primitive one, by dividing by the gcd; this elementary remark is not restated formally.)

These are the classical facts behind the parametrization (Euler, Lebesgue; it is the quaternion
norm form, `d = N(m + n i + p j + q k)`). The proof route is the Gaussian-integer one: with
`β = b/2 + (c/2) i`, the conditions say `N(β) = AB` with `A = (d + a)/2`, `B = (d - a)/2`, and
`A` a norm; one splits `β = z · w̄` with `N(z) = A` by peeling off Gaussian prime factors.

Scope. The second half of the source's request, an explanation of how far such methods apply to
other Diophantine equations, is a discussion and has no formal counterpart; only the example is
stated.

The former edition stated only the two polynomial identities (that both parametrizations give
solutions), the asker's sample values `(2, 4, -1, 4) ↦ (3, 8, 36, 37)`, and that the first
parametrization misses `{3, 8, 36}` with `d = 37`; it said nothing about which quadruples the
second parametrization reaches.
-/

namespace OMA.S_mo_65799_c2

/-- The parametrization of the source: `(m, n, p, q) ↦ (a, b, c, d)`. -/
def param (m n p q : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (m ^ 2 + n ^ 2 - p ^ 2 - q ^ 2, 2 * (m * q + n * p), 2 * (n * q - m * p),
    m ^ 2 + n ^ 2 + p ^ 2 + q ^ 2)

/-- A primitive quadruple: every common integer divisor of the four entries is `±1`. -/
def Primitive (a b c d : ℤ) : Prop :=
  ∀ k : ℤ, k ∣ a → k ∣ b → k ∣ c → k ∣ d → IsUnit k

theorem main :
    (∀ a b c d : ℤ, (∃ m n p q : ℤ, param m n p q = (a, b, c, d)) ↔
      (a ^ 2 + b ^ 2 + c ^ 2 = d ^ 2 ∧ 2 ∣ b ∧ 2 ∣ c ∧ 0 ≤ d ∧
        (∃ x y : ℤ, d + a = 2 * (x ^ 2 + y ^ 2)) ∧ (∃ u v : ℤ, d - a = 2 * (u ^ 2 + v ^ 2)))) ∧
    (∀ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = d ^ 2 → Primitive a b c d →
      (Odd a ∧ Even b ∧ Even c) ∨ (Even a ∧ Odd b ∧ Even c) ∨ (Even a ∧ Even b ∧ Odd c)) ∧
    (∀ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = d ^ 2 → Primitive a b c d → Odd a → 0 < d →
      ∃ m n p q : ℤ, param m n p q = (a, b, c, d)) := by
  sorry

end OMA.S_mo_65799_c2
