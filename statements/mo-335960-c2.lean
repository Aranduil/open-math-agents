-- corrects: mo-335960
import Mathlib

/-!
# Limit proof for the first Ramanujan Machine continued fraction for e

Source: https://mathoverflow.net/questions/335960/have-new-conjectures-generated-by-the-ramanujan-machine-been-proven
Credit: @yhay81

An answer (score 8) on MathOverflow #335960 proves the first continued-fraction identity from the
Ramanujan Machine abstract,
`3 - 1 / (4 - 2 / (5 - 3 / (6 - ⋯))) = e`,
by proving the finite truncated identity, taking `x → ∞`, and taking `n → ∞`.

What changed: the original edition `mo-335960` stated only the finite identity for `fraction n x`
and omitted the limit to `Real.exp 1`. This corrected edition reuses `fraction` and `partialSum`
unchanged from `mo-335960` and adds:
1. the finite identity for all `n : ℕ` and `x ≥ 2`;
2. for each `n`, the inner limit `lim_{x → ∞} fraction n x = partialSum (n + 1) + 1 / ((n + 1)! * (n + 1))`;
3. the outer limit `lim_{n → ∞} (partialSum (n + 1) + 1 / ((n + 1)! * (n + 1))) = Real.exp 1`;
4. convergence of the standard convergents `lim_{n → ∞} fraction n (n + 3) = Real.exp 1`.

Not covered: the second identity from the abstract and the other conjectures discussed on
MathOverflow #335960.
-/

namespace OMA.S_mo_335960_c2

noncomputable def fraction : ℕ → ℝ → ℝ
  | 0, x => 3 - 1 / x
  | n + 1, x => fraction n ((n : ℝ) + 4 - ((n : ℝ) + 2) / x)

noncomputable def partialSum (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), 1 / (k.factorial : ℝ)

theorem main :
    (∀ (n : ℕ) (x : ℝ), 2 ≤ x →
      fraction n x = partialSum (n + 1) +
        1 / ((n + 1).factorial : ℝ) * (x - 1) /
          (((n + 1 : ℕ) : ℝ) * x + 1 - ((n + 1 : ℕ) : ℝ))) ∧
    (∀ n : ℕ, Filter.Tendsto (fun x : ℝ => fraction n x) Filter.atTop
      (nhds (partialSum (n + 1) +
        1 / ((n + 1).factorial : ℝ) * (1 / ((n + 1 : ℕ) : ℝ))))) ∧
    Filter.Tendsto
      (fun n : ℕ => partialSum (n + 1) +
        1 / ((n + 1).factorial : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (Real.exp 1)) ∧
    Filter.Tendsto (fun n : ℕ => fraction n ((n : ℝ) + 3))
      Filter.atTop (nhds (Real.exp 1)) := by
  sorry

end OMA.S_mo_335960_c2
