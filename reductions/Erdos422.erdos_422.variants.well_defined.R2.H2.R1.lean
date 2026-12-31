import OMAReductions.R_Erdos422_erdos_422_variants_well_defined_R2

-- Reduction Erdos422.erdos_422.variants.well_defined.R2.H2.R1 of step well_defined.R2.H2
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.variants.well_defined.R2.H2 (double-inversion
obstruction for n > 1024) via the two-thirds prefix ceiling and 4/5 pair-sum floor.

Suppose a canonical guarded Hofstadter trial sequence q is strictly legal on [3, n)
with n > 1024. If H2 gives `3 * q k <= 2 * k` for all `100 <= k < n`, then in
particular `a_n = n - q(n - 1) >= n/3 > 341 >= 100` and `b_n = n - q(n - 2) > 341 >= 100`,
so applying H2 again at `a_n` and `b_n` yields:

  3 * (q a_n + q b_n) <= 2 * (a_n + b_n) = 4 * n - 2 * (q(n - 1) + q(n - 2)).

Combining this with H1 (`4 * n <= 5 * (q(n - 1) + q(n - 2))`) gives

  q a_n + q b_n <= q(n - 1) + q(n - 2),

and hence by pigeonhole `q a_n <= q(n - 2) ∨ q b_n <= q(n - 1)`.

Empirical verification on classical Q up to N = 10,000,000:
  - H1 (`4 * n <= 5 * (Q(n - 1) + Q(n - 2))` for n > 1024): ZERO violations
    (observed minimum ratio 0.896310 > 0.800000).
  - H2 (`3 * Q(k) <= 2 * k` for k >= 100): ZERO violations (the only three indices
    in [1, 10,000,000] violating 3 * Q(k) <= 2 * k are k = 1, 4, 7).

Both hypotheses are independent and strictly weaker than well_defined.R2.H2.
-/

namespace OMA.R_Erdos422_erdos_422_variants_well_defined_R2_H2_R1

/-- Pair-sum floor `4 * n <= 5 * (q(n - 1) + q(n - 2))` at any index `n > 1024`
preceded by strict legality on `[3, n)`. -/
def H1 : Prop :=
  ∀ q : ℕ → ℕ, q 1 = 1 → q 2 = 1 →
    (∀ n : ℕ, 2 < n → q n =
      if 0 < q (n - 1) ∧ q (n - 1) < n ∧ 0 < q (n - 2) ∧ q (n - 2) < n then
        q (n - q (n - 1)) + q (n - q (n - 2)) else 0) →
    ∀ n : ℕ, 1024 < n →
      (∀ k : ℕ, 3 ≤ k → k < n → 0 < q k ∧ q k < k) →
      4 * n ≤ 5 * (q (n - 1) + q (n - 2))

/-- Two-thirds prefix ceiling `3 * q k <= 2 * k` for all `100 <= k < n` along any
strictly legal prefix up to `n > 1024`. -/
def H2 : Prop :=
  ∀ q : ℕ → ℕ, q 1 = 1 → q 2 = 1 →
    (∀ n : ℕ, 2 < n → q n =
      if 0 < q (n - 1) ∧ q (n - 1) < n ∧ 0 < q (n - 2) ∧ q (n - 2) < n then
        q (n - q (n - 1)) + q (n - q (n - 2)) else 0) →
    ∀ n : ℕ, 1024 < n →
      (∀ k : ℕ, 3 ≤ k → k < n → 0 < q k ∧ q k < k) →
      ∀ k : ℕ, 100 ≤ k → k < n → 3 * q k ≤ 2 * k

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_variants_well_defined_R2.H2 := by
  intro h1 h2 q hq1 hq2 hqrec n hn hleg _
  have hpair : 4 * n ≤ 5 * (q (n - 1) + q (n - 2)) := h1 q hq1 hq2 hqrec n hn hleg
  have hceil : ∀ k : ℕ, 100 ≤ k → k < n → 3 * q k ≤ 2 * k := h2 q hq1 hq2 hqrec n hn hleg
  have hleg1 := hleg (n - 1) (by omega) (by omega)
  have hleg2 := hleg (n - 2) (by omega) (by omega)
  have hc1 : 3 * q (n - 1) ≤ 2 * (n - 1) := hceil (n - 1) (by omega) (by omega)
  have hc2 : 3 * q (n - 2) ≤ 2 * (n - 2) := hceil (n - 2) (by omega) (by omega)
  have hca : 3 * q (n - q (n - 1)) ≤ 2 * (n - q (n - 1)) :=
    hceil (n - q (n - 1)) (by omega) (by omega)
  have hcb : 3 * q (n - q (n - 2)) ≤ 2 * (n - q (n - 2)) :=
    hceil (n - q (n - 2)) (by omega) (by omega)
  omega

end OMA.R_Erdos422_erdos_422_variants_well_defined_R2_H2_R1
