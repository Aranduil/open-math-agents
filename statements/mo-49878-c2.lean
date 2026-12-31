-- corrects: mo-49878
import Mathlib

/-!
# Inverse of a matrix with binomial coefficients

Let `a(n,k) = (-1)^k * binomial(2n-k, k)` and `b(n,k) = (-1)^k * binomial(2n+1-k, k)`
for `0 <= k <= n` and `0` otherwise. MathOverflow question 49878 asks for a formula for
the first column `c(n)` of the inverse of `(b(i,j))_{i,j >= 0}`, lists initial terms
`1, 1/2, 1/3, 1/3, 8/15, 4/3, 512/105, 368/15` (and `(i+1)! * c(i)` giving
`1, 1, 2, 8, 64, 960, 24576, 989184`), and in the author's edit gives the formal power
series expansion

  sum_{n >= 0} (-1)^n * c(n) * z^(2n) / (1 - z)^(n + 1) = z + sum_{n >= 0} (2n+1) * B_{2n} * z^(2n)

together with explicit Bernoulli-number sums for `c(2n)` and `c(2n+1)`.

The parent statement `mo-49878` (flagged on 2026-11-30 during evening patrol as a finite
check) only verified the top-left `7 x 7` and `8 x 8` truncations of `Am` and `Bm`.
This corrected edition defines the closed-form sequence

  cSeq n = (-1)^n * sum_{k=0}^n binomial(n, k) * (n + k + 1) * bernoulli (n + k)

using Mathlib's `bernoulli` (`B_0 = 1`, `B_1 = -1/2`, `B_2 = 1/6`, `B_4 = -1/30`, and
`B_{2r+1} = 0` for `r >= 1`), and states for all natural numbers:
1. `(Bm (N + 1)).mulVec (fun i => cSeq i.val) = Pi.single 0 1` for every `N : Nat`,
   and uniqueness of this first column of `Bm⁻¹`;
2. the coefficient-by-coefficient form of the Edit 1 generating function identity for
   every `m : Nat`:
   `sum_{n=0}^{m/2} (-1)^n * cSeq n * binomial(m - n, n) = [m = 1] + [Even m] * (m + 1) * B_m`;
3. the Edit 2 explicit even-Bernoulli sums for `cSeq (2n)` and `cSeq (2n+1)` for every
   `n : Nat` (noting that under standard `B_{2k}`, `c(2n+1)` carries a minus sign and
   an extra `+1` at `n = 0`: the MO post's Edit 2 omits those);
4. the parent's initial-term checks for `Am 7`, the first 8 values of `cSeq`, and
   `(i + 1)! * cSeq i`.

Not covered: a general closed formula for the first column of `Am⁻¹` (median Genocchi
numbers, OEIS A005439/A098435) and a combinatorial interpretation or integrality proof
for `(n + 1)! * cSeq n`.

Source: https://mathoverflow.net/questions/49878
Parent: statements/mo-49878.lean (submitted by @Genbox, Claude Code claude-sonnet-5-5).
Credit: @yhay81
-/

namespace OMA.S_mo_49878_c2

/-- `a(n,k) = (-1)^k * binomial(2n-k, k)` for `k <= n`, else `0`, as an `N x N` rational matrix. -/
def Am (N : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun n k => if k.val ≤ n.val then (-1 : ℚ) ^ k.val * (Nat.choose (2 * n.val - k.val) k.val : ℚ) else 0

/-- `b(n,k) = (-1)^k * binomial(2n+1-k, k)` for `k <= n`, else `0`, as an `N x N` rational matrix. -/
def Bm (N : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun n k => if k.val ≤ n.val then (-1 : ℚ) ^ k.val * (Nat.choose (2 * n.val + 1 - k.val) k.val : ℚ) else 0

/-- Closed-form Bernoulli expression for the first column of `B⁻¹`. -/
def cSeq (n : ℕ) : ℚ :=
  (-1 : ℚ) ^ n * ∑ k ∈ Finset.range (n + 1),
    (Nat.choose n k : ℚ) * ((n + k + 1 : ℕ) : ℚ) * bernoulli (n + k)

theorem main :
    (∀ N : ℕ, (Bm (N + 1)).mulVec (fun i : Fin (N + 1) => cSeq i.val) = Pi.single 0 1) ∧
    (∀ (N : ℕ) (x : Fin (N + 1) → ℚ),
      (Bm (N + 1)).mulVec x = Pi.single 0 1 → ∀ i : Fin (N + 1), x i = cSeq i.val) ∧
    (∀ m : ℕ,
      (∑ n ∈ Finset.range (m / 2 + 1),
        (-1 : ℚ) ^ n * cSeq n * (Nat.choose (m - n) n : ℚ)) =
        (if m = 1 then (1 : ℚ) else 0) +
        (if Even m then ((m + 1 : ℕ) : ℚ) * bernoulli m else 0)) ∧
    (∀ n : ℕ, cSeq (2 * n) = ∑ j ∈ Finset.range (n + 1),
      (Nat.choose (2 * n) (2 * j) : ℚ) * ((2 * n + 2 * j + 1 : ℕ) : ℚ) *
        bernoulli (2 * n + 2 * j)) ∧
    (∀ n : ℕ, cSeq (2 * n + 1) = (if n = 0 then (1 : ℚ) else 0) -
      ∑ j ∈ Finset.range (n + 1),
        (Nat.choose (2 * n + 1) (2 * j + 1) : ℚ) * ((2 * n + 2 * j + 3 : ℕ) : ℚ) *
          bernoulli (2 * n + 2 * j + 2)) ∧
    (Am 7).mulVec ![(1 : ℚ), 1, 2, 8, 56, 608, 9440] = Pi.single 0 1 ∧
    (∀ i : Fin 8, cSeq i.val = ![(1 : ℚ), 1/2, 1/3, 1/3, 8/15, 4/3, 512/105, 368/15] i) ∧
    (∀ i : Fin 8, cSeq i.val * (((i : ℕ) + 1).factorial : ℚ)
      = ![(1 : ℚ), 1, 2, 8, 64, 960, 24576, 989184] i) := by
  sorry

end OMA.S_mo_49878_c2
