-- corrects: mo-453827
import Mathlib

/-!
# Derivative formula and explicit `L^∞` and `L^1` bounds for the standard mollifier

Source: https://mathoverflow.net/questions/453827 (question and comments)
Formalization: original parent statement (`n = 1` case) AI-generated with Codex
(model gpt-6.1-terra), submitted by @Genbox.
Credit: @yhay81

For the standard bump/mollifier function `f(x) = exp(-1/(1-x²))` on `(-1, 1)` and `0` elsewhere,
the question states the inductive derivative formula `f^{(n)}(x) = P_n(x)/(1-x²)^{2n} · f(x)`
and asks for a good upper bound on the `L^1` norm `‖f^{(n)}‖_1`. A comment observes that Cauchy's
integral formula applied to `exp(-1/z)` on balls of radius `t/2` centered at `t > 0`, combined
with the Leibniz rule, yields Gevrey-2 bounds of the form `C^n (n!)²`, and notes that `‖f^{(n)}‖_1`
gains a decay factor over `2 ‖f^{(n)}‖_∞`.

The parent statement formalized only the first derivative on `(-1, 1)`.
This corrected edition states:
1. The parent first-derivative statement verbatim.
2. The exact inductive formula `iteratedDeriv n mollifier x = (mollifierPoly n).eval x /
   (1 - x²)^{2n} * mollifier x` for all `n : ℕ` and `|x| < 1`, together with
   `iteratedDeriv n mollifier x = 0` for all `n : ℕ` and `|x| ≥ 1`.
3. The uniform `L^∞` Gevrey-2 bound `|iteratedDeriv n mollifier x| ≤ 3 · 18^n · (n!)²` for all
   `n : ℕ` and `x : ℝ`.
4. Integrability and the explicit `L^1` bound
   `∫ x : ℝ, |iteratedDeriv n mollifier x| ≤ 36^n · n! · (n - 2)!` for all `n : ℕ` (with `0! = 1`
   when `n ≤ 2`), saving a factor of `n (n - 1)` over the corresponding `(n!)²` bound.

Not covered: the exact leading asymptotic constant of `‖f^{(n)}‖_1` as `n → ∞`.
-/

namespace OMA.S_mo_453827_c2

/-- The standard smooth bump / mollifier function on `ℝ`, preserved verbatim from `mo-453827`. -/
noncomputable def mollifier (x : ℝ) : ℝ :=
  if |x| < 1 then Real.exp (-1 / (1 - x ^ 2)) else 0

/-- The polynomial sequence `P_n` with `f^{(n)}(x) = P_n(x) / (1 - x²)^{2n} · f(x)` on `(-1, 1)`. -/
noncomputable def mollifierPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 =>
    (mollifierPoly n).derivative * (1 - Polynomial.X ^ 2) ^ 2 +
      Polynomial.C (4 * (n : ℝ)) * Polynomial.X * (1 - Polynomial.X ^ 2) * mollifierPoly n -
      Polynomial.C 2 * Polynomial.X * mollifierPoly n

theorem main :
    (∀ x : ℝ, |x| < 1 →
      HasDerivAt mollifier ((-2 * x) / (1 - x ^ 2) ^ 2 * mollifier x) x) ∧
    (∀ (n : ℕ) (x : ℝ), |x| < 1 →
      iteratedDeriv n mollifier x =
        (mollifierPoly n).eval x / (1 - x ^ 2) ^ (2 * n) * mollifier x) ∧
    (∀ (n : ℕ) (x : ℝ), 1 ≤ |x| → iteratedDeriv n mollifier x = 0) ∧
    (∀ (n : ℕ) (x : ℝ),
      |iteratedDeriv n mollifier x| ≤ 3 * (18 : ℝ) ^ n * (n.factorial : ℝ) ^ 2) ∧
    (∀ n : ℕ,
      MeasureTheory.Integrable (fun x : ℝ => |iteratedDeriv n mollifier x|) ∧
      ∫ x : ℝ, |iteratedDeriv n mollifier x| ≤
        (36 : ℝ) ^ n * ((n.factorial : ℝ) * ((n - 2).factorial : ℝ))) := by
  sorry

end OMA.S_mo_453827_c2
