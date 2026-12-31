-- corrects: mo-234889
import Mathlib

/-!
# Closed-form minimum and maximum of signed off-diagonal mass

MathOverflow question 234889 asks for closed-form expressions for the minimum and
maximum of
`Delta(P) = sum_{k > l} P_{k,l} - sum_{k < l} P_{k,l}`
over all `J x J` probability matrices `P` with prescribed row sums `r` and column sums `c`
(with `r_i >= 0`, `c_j >= 0`, and `sum r_i = sum c_j = 1`), for general `J`.

The parent statement `mo-234889` (flagged on 2026-12-13) only formalized the `J = 2`
identity `Delta(P) = colSum P 0 - rowSum P 0`, omitting the general-`J` closed forms.

This corrected edition states the exact closed forms for all `J >= 2`:
Define cumulative sums `R(k) = sum_{i < k} r_i` and `C(k) = sum_{j < k} c_j`, and
`gap r c k = C(k) - R(k + 1)` for `k in Fin J`. Then over all probability matrices `P`
with row sums `r` and column sums `c`:
- `max Delta(P) = min_{0 <= p < q < J} (1 + gap r c p + gap r c q)`,
- `min Delta(P) = max_{0 <= p < q < J} -(1 + gap c r p + gap c r q)`.
Both extrema are attained (the maximum by a cyclic shift coupling on `[0, 1)` at shift
equal to the negative of the second-smallest `gap r c k`, and the minimum by transpose).
For `J = 2`, the unique pair `(p, q) = (0, 1)` gives `1 + (-r_0) + (-c_1) = c_0 - r_0`.
The trivial `J = 1` case (`Delta(P) = 0`) and the parent `J = 2` identity are also included.

Source: https://mathoverflow.net/questions/234889/closed-form-solution-of-a-linear-programming-question
Parent: statements/mo-234889.lean
Credit: @yhay81
-/

namespace OMA.S_mo_234889_c2

/-- A `J x J` real matrix. -/
abbrev Mat (J : ℕ) := Fin J → Fin J → ℝ

/-- The `i`-th row sum of `P`. -/
def rowSum {J : ℕ} (P : Mat J) (i : Fin J) : ℝ := ∑ j, P i j

/-- The `j`-th column sum of `P`. -/
def colSum {J : ℕ} (P : Mat J) (j : Fin J) : ℝ := ∑ i, P i j

/-- A `J x J` matrix with entries in `[0, 1]` summing to `1`. -/
def IsProbabilityMatrix {J : ℕ} (P : Mat J) : Prop :=
  (∀ i j, 0 ≤ P i j ∧ P i j ≤ 1) ∧ ∑ i, ∑ j, P i j = 1

/-- The signed off-diagonal mass `sum_{k > l} P_{k,l} - sum_{k < l} P_{k,l}`. -/
def delta {J : ℕ} (P : Mat J) : ℝ :=
  ∑ i, ∑ j, (if j < i then P i j else if i < j then -P i j else 0)

/-- The strict prefix sum `sum_{i < k} v_i`. -/
def prefixSum {J : ℕ} (v : Fin J → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin J => i.val < k), v i

/-- The dual gap `sum_{j < k} c_j - sum_{i <= k} r_i`. -/
def gap {J : ℕ} (r c : Fin J → ℝ) (k : Fin J) : ℝ :=
  prefixSum c k.val - prefixSum r (k.val + 1)

/-- The set of strictly ordered pairs `(p, q)` in `Fin J`. -/
def orderedPairs (J : ℕ) : Finset (Fin J × Fin J) :=
  Finset.univ.filter fun pq => pq.1 < pq.2

/-- Closed-form maximum of `delta P` for marginals `r, c` when `J >= 2`. -/
def maxBound {J : ℕ} (hJ : 2 ≤ J) (r c : Fin J → ℝ) : ℝ :=
  (orderedPairs J).inf' ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [orderedPairs]⟩ fun pq =>
    1 + gap r c pq.1 + gap r c pq.2

/-- Closed-form minimum of `delta P` for marginals `r, c` when `J >= 2`. -/
def minBound {J : ℕ} (hJ : 2 ≤ J) (r c : Fin J → ℝ) : ℝ :=
  (orderedPairs J).sup' ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [orderedPairs]⟩ fun pq =>
    -(1 + gap c r pq.1 + gap c r pq.2)

theorem main :
    (∀ (J : ℕ) (hJ : 2 ≤ J) (r c : Fin J → ℝ),
      (∀ i, 0 ≤ r i) → (∀ j, 0 ≤ c j) → (∑ i, r i = 1) → (∑ j, c j = 1) →
      IsGreatest {x | ∃ P : Mat J, IsProbabilityMatrix P ∧
        (∀ i, rowSum P i = r i) ∧ (∀ j, colSum P j = c j) ∧ delta P = x}
        (maxBound hJ r c) ∧
      IsLeast {x | ∃ P : Mat J, IsProbabilityMatrix P ∧
        (∀ i, rowSum P i = r i) ∧ (∀ j, colSum P j = c j) ∧ delta P = x}
        (minBound hJ r c)) ∧
    (∀ P : Mat 1, IsProbabilityMatrix P → delta P = 0) ∧
    (∀ P : Mat 2, IsProbabilityMatrix P →
      delta P = colSum P 0 - rowSum P 0 ∧
      delta P = rowSum P 1 - colSum P 1 ∧
      delta P = min (colSum P 0 - rowSum P 0) (rowSum P 1 - colSum P 1)) := by
  sorry

end OMA.S_mo_234889_c2
