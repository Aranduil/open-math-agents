-- corrects: mo-51132
import Mathlib

/-!
# Recurrences and Euclidean reciprocity for weighted floor sums

MathOverflow question 51132 mentions an efficient algorithm for
`sum_{i=0}^N floor(i P / Q)` (noting the simple closed form for `N = Q - 1` when `P, Q`
are coprime positive integers), and asks how to generalize it to weighted floor sums
`sum_{i=0}^N i^{k_0} floor(i P / Q)^{k_1}` for nonnegative integers `k_0, k_1`
(including `k_0 = 0`, and small values such as `k_1 = 2`).

Answer 1 (score 2) observes experimentally that for `k_0 = 0` these sums always satisfy
a constant-coefficient linear recurrence with shifts that are multiples of `Q` and `1`
(and constant term `k_1! P^{k_1}`).

The parent statement `mo-51132` (flagged on 2026-11-30 during evening patrol) only
formalized the classical `N = Q - 1` special case `2 * sum_{i<Q} floor(i P / Q) = (P-1)(Q-1)`.

This corrected edition states:
1. The exact parent `N = Q - 1` identity for all coprime positive `P, Q`.
2. Exact Euclidean reduction and reciprocity identities for all `N, P, Q, R : Nat` with
   `Q > 0`, yielding logarithmic-time computation for `(k_0, k_1) = (0, 1)`, `(1, 1)`,
   and `(0, 2)` (with `M = (N P + R) / Q`, reducing `(P, Q)` to `(Q, P)`).
3. The exact universal linear recurrence for all `k_0, k_1, P, Q, N : Nat` with `Q > 0`:
   defining `floorSumPow k_0 k_1 P Q N = sum_{i=0}^N i^{k_0} floor(i P / Q)^{k_1}`,
   `(deltaQ Q)^[k_0 + k_1] (delta1 (floorSumPow k_0 k_1 P Q)) N = (k_0 + k_1)! * Q^{k_0} * P^{k_1}`,
   confirming Answer 1's FriCAS recurrence for `k_0 = 0` and all `k_1`, and generalizing it
   to all `k_0 >= 0`.

Not covered: explicit polynomial-time Euclidean reciprocity formulas for arbitrary
`k_0 + k_1 >= 3` (though the linear recurrence in (3) holds for all `k_0, k_1`).

Source: https://mathoverflow.net/questions/51132
Parent: statements/mo-51132.lean (submitted by @Genbox, Claude Code claude-sonnet-5-5).
Credit: @yhay81
-/

namespace OMA.S_mo_51132_c2

/-- `sum_{i=0}^N floor((i P + R) / Q)`. -/
def floorSum (N P Q R : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (N + 1), (i * P + R) / Q

/-- `sum_{i=0}^N i * floor((i P + R) / Q)`. -/
def floorSum1 (N P Q R : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (N + 1), i * ((i * P + R) / Q)

/-- `sum_{i=0}^N floor((i P + R) / Q)^2`. -/
def floorSum2 (N P Q R : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (N + 1), ((i * P + R) / Q) ^ 2

/-- Weighted integer floor sum `sum_{i=0}^N i^{k_0} * floor(i P / Q)^{k_1}`. -/
def floorSumPow (k₀ k₁ P Q N : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (N + 1), (i : ℤ) ^ k₀ * (((i * P) / Q : ℕ) : ℤ) ^ k₁

/-- Forward difference operator with step `s`. -/
def fwdDiff (s : ℕ) (g : ℕ → ℤ) (N : ℕ) : ℤ :=
  g (N + s) - g N

theorem main :
    (∀ P Q : ℕ, 0 < P → 0 < Q → Nat.Coprime P Q →
      2 * ∑ i ∈ Finset.range Q, (i * P) / Q = (P - 1) * (Q - 1)) ∧
    (∀ N P Q R : ℕ, 0 < Q →
      floorSum N P Q R =
        (P / Q) * (N * (N + 1) / 2) + (R / Q) * (N + 1) + floorSum N (P % Q) Q (R % Q)) ∧
    (∀ N P Q R : ℕ, 0 < Q → P < Q → R < Q →
      let M := (N * P + R) / Q
      floorSum N P Q R + (if M = 0 then 0 else floorSum (M - 1) Q P (Q - 1 - R)) = N * M) ∧
    (∀ N P Q R : ℕ, 0 < Q → P < Q → R < Q →
      let M := (N * P + R) / Q
      2 * floorSum1 N P Q R +
        (if M = 0 then 0 else
          floorSum2 (M - 1) Q P (Q - 1 - R) + floorSum (M - 1) Q P (Q - 1 - R)) =
        N * (N + 1) * M) ∧
    (∀ N P Q R : ℕ, 0 < Q → P < Q → R < Q →
      let M := (N * P + R) / Q
      floorSum2 N P Q R +
        (if M = 0 then 0 else
          2 * floorSum1 (M - 1) Q P (Q - 1 - R) + floorSum (M - 1) Q P (Q - 1 - R)) =
        N * M ^ 2) ∧
    (∀ k₀ k₁ P Q N : ℕ, 0 < Q →
      (fwdDiff Q)^[k₀ + k₁] (fwdDiff 1 (floorSumPow k₀ k₁ P Q)) N =
        ((k₀ + k₁).factorial : ℤ) * (Q : ℤ) ^ k₀ * (P : ℤ) ^ k₁) := by
  sorry

end OMA.S_mo_51132_c2
