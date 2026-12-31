-- corrects: mo-223803
import Mathlib

/-!
# Relations between Mirimanoff polynomials for all primes p >= 5

For a prime `p >= 5`, the `i`-th Mirimanoff polynomial over `ZMod p` is
`f_i(X) = sum_{k=1}^{p-1} k^(i-1) X^k`. MathOverflow question 223803 recalls:
1. Mirimanoff's three-way symmetry `f_{p-1}(X) = f_{p-1}(1 - X) = -X^p f_{p-1}(1 - 1/X)`,
2. Mirimanoff's quadratic congruence
   `f_{p-1}(X)^2 = -2 X^p f_{p-2}(X) - 2 (1 - X^p) f_{p-2}(1 - X)` in `(ZMod p)[X]`,
and presents the author's cubic congruence involving the Bernoulli number `B_{p-3}`:
3. `f_{p-1}(X)^3 = 6 X^p f_{p-3}(X) + 6 (1 - X^p) f_{p-3}(1 - X) + 6 X^p (1 - X^p) [X^p f_{p-3}(1 - 1/X)] - 2 B_{p-3} X^p (1 - X^p)`
   in `(ZMod p)[X]`, where `X^p f_i(1 - 1/X)` is written as the polynomial
   `mirRec p i = sum_{k=1}^{p-1} k^(i-1) X^(p-k) (X - 1)^k`.

The parent statement `mo-223803` (flagged on 2026-11-30 during evening patrol as a finite
check) only verified the quadratic congruence for `p ∈ {5, 7, 11, 13}`. This corrected
edition states all three relations (1), (2), and (3), together with `p`-integrality of
`bernoulli (p - 3)` (`¬ p ∣ (_root_.bernoulli (p - 3)).den`) and the parent's `MirRel` for every
prime `p >= 5`.

Not covered: the closing question of MathOverflow 223803 asking whether there exists an
analogous relation where `f_{p-4}(X)` and perhaps `f_{p-4}(1-X)` or `X^p f_{p-4}(1-1/X)`
appear.

Source: https://mathoverflow.net/questions/223803
Parent: statements/mo-223803.lean (submitted by @Genbox, Claude Code claude-sonnet-5-5).
Credit: @yhay81
-/

namespace OMA.S_mo_223803_c2

open Polynomial

/-- The `i`-th Mirimanoff polynomial `f_i(Y) = ∑_{k=1}^{p-1} k^(i-1) Y^k` over `ZMod p`,
evaluated at the polynomial `Y`. -/
noncomputable def mir (p i : ℕ) (Y : (ZMod p)[X]) : (ZMod p)[X] :=
  ∑ k ∈ Finset.Icc 1 (p - 1), C ((k : ZMod p) ^ (i - 1)) * Y ^ k

/-- The cleared-denominator polynomial `X^p * f_i(1 - 1/X) = ∑_{k=1}^{p-1} k^(i-1) X^(p-k) (X-1)^k`. -/
noncomputable def mirRec (p i : ℕ) : (ZMod p)[X] :=
  ∑ k ∈ Finset.Icc 1 (p - 1), C ((k : ZMod p) ^ (i - 1)) * X ^ (p - k) * (X - 1) ^ k

/-- The quadratic congruence `f_{p-1}(X)^2 = -2 X^p f_{p-2}(X) - 2 (1 - X^p) f_{p-2}(1 - X)` mod `p`. -/
abbrev MirRel (p : ℕ) : Prop :=
  mir p (p - 1) X ^ 2 =
    -2 * X ^ p * mir p (p - 2) X - 2 * (1 - X ^ p) * mir p (p - 2) (1 - X)

/-- The Bernoulli number `B_r` reduced modulo `p` (valid when `¬ p ∣ (_root_.bernoulli r).den`). -/
def bernoulliMod (p r : ℕ) : ZMod p :=
  ((_root_.bernoulli r).num : ZMod p) * ((_root_.bernoulli r).den : ZMod p)⁻¹

theorem main : ∀ p : ℕ, Nat.Prime p → 5 ≤ p →
    ¬ p ∣ (_root_.bernoulli (p - 3)).den ∧
    mir p (p - 1) (1 - X) = mir p (p - 1) X ∧
    -mirRec p (p - 1) = mir p (p - 1) X ∧
    MirRel p ∧
    mir p (p - 1) X ^ 3 =
      6 * X ^ p * mir p (p - 3) X +
      6 * (1 - X ^ p) * mir p (p - 3) (1 - X) +
      6 * X ^ p * (1 - X ^ p) * mirRec p (p - 3) -
      2 * C (bernoulliMod p (p - 3)) * X ^ p * (1 - X ^ p) := by
  sorry

end OMA.S_mo_223803_c2
