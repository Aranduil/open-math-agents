-- corrects: mo-285782
import Mathlib

/-!
# General bounds on the number of sparse union-closed families

The previous edition `mo-285782` only verified three small hardcoded counts (`f 1 = 1`,
`f 2 = 3`, `f 3 = 28`), omitting any general bounds on the number `f n` of sparse
union-closed families of subsets of `[n]`.

Here we formalize the general double-exponential lower and upper bounds and structural
properties for all `n` from the MathOverflow question and its answer:
1. Double-exponential lower bound on sparse union-closed families: for every `n ≥ 4`,
   `2 ^ ((n / 2).choose (n / 4)) ≤ f n`.
2. Double-exponential lower bound on all union-closed families `u n`: for every `n`,
   `2 ^ (n.choose (n / 2)) ≤ u n`.
3. Strict sandwich and upper bound: for every `n ≥ 1`, `1 ≤ f n`, `f n < u n`, and
   `u n ≤ 2 ^ (2 ^ n)`.
4. Monotonicity: for every `n`, `f n ≤ f (n + 1)`.

Source: https://mathoverflow.net/questions/285782
-/

namespace OMA.S_mo_285782_c2

/-- `u n`: the number of union-closed families of subsets of `Fin n`. -/
def u (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Finset (Fin n)))).filter (fun F =>
    ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)).card

/-- `f n`: the number of sparse union-closed families of subsets of `Fin n`
(average member size strictly less than `n / 2`, written `2 * ∑ A ∈ F, |A| < n * |F|`). -/
def f (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Finset (Fin n)))).filter (fun F =>
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) ∧
    2 * (∑ A ∈ F, A.card) < n * F.card)).card

theorem main :
    (∀ n : ℕ, 4 ≤ n → 2 ^ ((n / 2).choose (n / 4)) ≤ f n) ∧
    (∀ n : ℕ, 2 ^ (n.choose (n / 2)) ≤ u n) ∧
    (∀ n : ℕ, 1 ≤ n → 1 ≤ f n ∧ f n < u n ∧ u n ≤ 2 ^ (2 ^ n)) ∧
    (∀ n : ℕ, f n ≤ f (n + 1)) := by
  sorry

end OMA.S_mo_285782_c2
