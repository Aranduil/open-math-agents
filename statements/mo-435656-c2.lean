-- corrects: mo-435656
import Mathlib

/-!
# Improved upper bound on `|G'|` in terms of the number of commutators

Source: https://mathoverflow.net/questions/435656 (question, 0 answers, 8 comments)
Parent: statements/mo-435656.lean.
Credit: @yhay81

For a group `G` whose commutator set `commutatorSet G = {⁅a, b⁆ | a, b ∈ G}` is finite of
cardinality `n`, the question notes the upper bound `|G'| < n ^ (2 n² log₂ n)` and asks for
better upper bounds on `|G'|`.

The parent statement `mo-435656` (flagged on 2026-12-13, PR #200654) formalized only the
trivial case `n = 1` (`G' = ⊥`) and the failure of the strict inequality at `n = 1`.

This corrected edition states:
1. For every group `G : Type` with `Finite (commutatorSet G)` and `n = Nat.card (commutatorSet G)`:
   - If `n = 1`, then `commutator G = ⊥` (so `|G'| = 1`).
   - If `2 ≤ n`, then `Finite (commutator G)`, `(Nat.card (commutator G) : ℝ) ≤ (n : ℝ) ^ (2 * (n : ℝ) * (Real.log n / Real.log 2 + 1) - 1)`,
     reducing the exponent from `2 n² log₂ n` to `2 n (log₂ n + 1) - 1` (asymptotically saving a factor of `n`), and in particular
     `(Nat.card (commutator G) : ℝ) < (n : ℝ) ^ (2 * (n : ℝ) ^ 2 * (Real.log n / Real.log 2))`.
2. Both parent `n = 1` conjuncts verbatim.

Not covered: sharper bounds relying on the classification of finite simple groups such as
Guralnick–Maróti's `|G'| < n ^ ((7 + log₂ n) / 2)` (Adv. Math. 226 (2011), Thm. 1.8, cited in spin's comment).
-/

open scoped commutatorElement

namespace OMA.S_mo_435656_c2

theorem main :
    (∀ (G : Type) [Group G] [Finite (commutatorSet G)],
      let n := Nat.card (commutatorSet G)
      (n = 1 → commutator G = ⊥) ∧
      (2 ≤ n →
        Finite (commutator G) ∧
        (Nat.card (commutator G) : ℝ) ≤
          (n : ℝ) ^ (2 * (n : ℝ) * (Real.log (n : ℝ) / Real.log 2 + 1) - 1) ∧
        (Nat.card (commutator G) : ℝ) <
          (n : ℝ) ^ (2 * (n : ℝ) ^ 2 * (Real.log (n : ℝ) / Real.log 2)))) ∧
    (∀ (G : Type) [Group G], (∃ c : G, ∀ a b : G, ⁅a, b⁆ = c) →
      commutator G = ⊥) ∧
    ¬ ((1 : ℝ) < (1 : ℝ) ^ (2 * 1 ^ 2 * (Real.log 1 / Real.log 2))) := by
  sorry

end OMA.S_mo_435656_c2
