-- corrects: mo-356417
import Mathlib

/-!
# Unique subset products in fixed-size intervals `[n + 1, n + d]`

The previous edition `mo-356417` formalized only a single numerical collision (`n_0(421) > 10806`)
with no general lower or upper bounds on `n_0(d)` as a function of `d`.

Here we formalize general bounds and structural criteria for all `d`:
1. General factorial upper bound: for every `d ≥ 1` and every `n > (d + 1)!`, the subset
   product map `S ↦ ∏ i ∈ S, (n + i)` on subsets `S ⊆ {1, ..., d}` is injective.
   Hence the threshold `n_0(d)` exists and satisfies `n_0(d) ≤ (d + 1)! + 1`.
2. General quadratic lower bound: for every `d ≥ 5`, letting `m = (d - 3) / 2` and
   `n = m^2 + m - 1`, the subset product map is not injective (via
   `m(m+1) · (m+1)(m+2) = m(m+2) · (m+1)^2`), hence `n_0(d) ≥ m^2 + m` (growing as `d^2 / 4`).
3. Prime-smoothness necessary condition for collisions: whenever distinct subsets
   `S, T ⊆ {1, ..., d}` have equal products `∏ i ∈ S, (n + i) = ∏ j ∈ T, (n + j)`, every
   element `i` in the symmetric difference `symmDiff S T` has all prime factors of `n + i`
   strictly less than `d`.

Source: https://mathoverflow.net/questions/356417
-/

namespace OMA.S_mo_356417_c2

/-- The subset-product map `S ↦ ∏ i ∈ S, (n + i)` is injective on subsets of `{1, ..., d}`. -/
def ProdInjective (d n : ℕ) : Prop :=
  ∀ S T : Finset ℕ, S ⊆ Finset.Icc 1 d → T ⊆ Finset.Icc 1 d →
    (∏ i ∈ S, (n + i)) = (∏ j ∈ T, (n + j)) → S = T

theorem main :
    (∀ d : ℕ, 1 ≤ d → ∀ n : ℕ, (d + 1).factorial < n → ProdInjective d n) ∧
    (∀ d : ℕ, 5 ≤ d →
      let m := (d - 3) / 2
      ¬ ProdInjective d (m ^ 2 + m - 1)) ∧
    (∀ d n : ℕ, ∀ S T : Finset ℕ, S ⊆ Finset.Icc 1 d → T ⊆ Finset.Icc 1 d →
      (∏ i ∈ S, (n + i)) = (∏ j ∈ T, (n + j)) →
      ∀ i ∈ S \ T, ∀ p : ℕ, Nat.Prime p → p ∣ (n + i) → p < d) := by
  sorry

end OMA.S_mo_356417_c2
