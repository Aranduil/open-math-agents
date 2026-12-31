-- corrects: mo-217567
import Mathlib

/-!
# Gap bounds for crossing-symmetric positive-coefficient power series

Source: https://mathoverflow.net/questions/217567 (question, 0 answers, score 6)
Formalization: corrected edition of mo-217567 (original parent statement verifying only the
rational example at `δ = 1` AI-generated with Codex (model gpt-6.2), submitted by @Genbox).
Credit: @yhay81

The question considers functions `f(x) = x^(-δ) (1 + ∑_{i=1}^∞ c_i x^(Δ_i))` with real
`δ > 0`, real exponents `0 < Δ_1 < Δ_2 < ...`, and positive coefficients `c_i > 0`, satisfying
the crossing symmetry `f(x) = f(1 - x)`. It notes that expanding around `x = 1/2` to third order
gives `Δ_1 ≤ 2δ + 3`, observes that higher-order expansions improve this bound, and asks how
large `Δ_1` can be as a function of `δ` (and notes the `δ = 1` rational example with `Δ_1 = 3`).

The parent statement `mo-217567` (flagged on 2026-11-30) formalized only the symmetry and
rational expansion of the `δ = 1`, `Δ_1 = 3` example `g`.

This corrected edition states (using zero-based indexing, so `Δ 0` is `Δ_1`):
1. A uniform seventh-order derivative bound strictly improving `2δ + 3` for every real `δ > 0`:
   `Δ 0 < 2 * δ + 29 / 10`.
2. A sharper seventh-order bound at `δ = 1`: `Δ 0 < 47 / 10`.
3. Non-vacuity via the parent example `g`, which satisfies `IsCrossingSeries` with `δ = 1` and
   `Δ i = i + 3` (`Δ 0 = 3`).
4. The parent statement for `g` preserved verbatim (on `0 < x < 1`).

Not covered: the exact optimal bound `Δ_1(δ)` and saturating functions, the impossibility of
`Δ_1 = 4` for `δ = 1` with integer exponents, and the subleading asymptotics of `c_i`.
-/

namespace OMA.S_mo_217567_c2

/-- Parent rational example from MO 217567 for `δ = 1`. -/
noncomputable def g (x : ℝ) : ℝ :=
  let P : ℝ → ℝ := fun t => 3 * t ^ 2 - t ^ 4
  (P x + P (1 - x)) / (2 * x * (1 - x))

/-- A crossing-symmetric positive-coefficient real-exponent series on `(0, 1)` of the form
`f(x) = x^(-δ) (1 + ∑_{i=0}^∞ c_i x^(Δ_i))` with `δ > 0`, `0 < Δ_0 < Δ_1 < ...`, and `c_i > 0`. -/
def IsCrossingSeries (δ : ℝ) (Δ c : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  0 < δ ∧
  StrictMono Δ ∧
  (∀ i, 0 < Δ i) ∧
  (∀ i, 0 < c i) ∧
  (∀ x : ℝ, 0 < x → x < 1 → HasSum (fun i => c i * x ^ Δ i) (x ^ δ * f x - 1)) ∧
  (∀ x : ℝ, 0 < x → x < 1 → f x = f (1 - x))

theorem main :
    (∀ (δ : ℝ) (Δ c : ℕ → ℝ) (f : ℝ → ℝ),
      IsCrossingSeries δ Δ c f → Δ 0 < 2 * δ + 29 / 10) ∧
    (∀ (Δ c : ℕ → ℝ) (f : ℝ → ℝ),
      IsCrossingSeries 1 Δ c f → Δ 0 < 47 / 10) ∧
    IsCrossingSeries 1 (fun i => (i : ℝ) + 3) (fun i => if i = 0 then 2 else 1) g ∧
    (∀ (x : ℝ), 0 < x → x < 1 →
      g x = g (1 - x) ∧ x * g x = 1 + 2 * x ^ 3 + x ^ 4 / (1 - x)) := by
  sorry

end OMA.S_mo_217567_c2
