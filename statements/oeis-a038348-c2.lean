-- corrects: oeis-a038348
import Mathlib

/-!
# OEIS A038348: the number of terms in the derivatives of the Gamma function at 1

Source: https://oeis.org/A038348, "Expansion of (1/(1-x^2))*Product_{m>=0} 1/(1-x^(2m+1))", with the
conjecture of David Ulgenes (Dec 05 2023): "The n-th derivative of Gamma(x+1) at x = 0 has a(n+1) terms.
For example, d^4/dx^4_(x = 0) Gamma(x+1) = 8*eulergamma*zeta(3) + eulergamma^4 + eulergamma^2*Pi^2 +
3*Pi^4/20 which has a(5) = 4 terms."

What the parent statement does: `oeis-a038348` counts formal monomials; the Gamma function and its
derivatives do not occur there. Reported by CydeWeys in issue 191164.

What is stated here: `expanded n` is a polynomial with rational coefficients in symbols for Euler's
constant, π², ζ(3), ζ(5), ... It comes from Leibniz's rule for Γ' = (Γ'/Γ) Γ, the series of log Γ(1+x),
and Euler's formula for ζ(2j). The theorem says, in this order:
1. its value is the n-th derivative of Γ(x+1) at x = 0, for every n;
2. after like terms are collected it has exactly a(n) terms, where a is A038348 with the entry's offset 0;
3. for n = 4 it is the expression printed in the entry;
4. with a(n+1) in place of a(n) the count is wrong.

About the index: the entry's list 1, 1, 2, 3, 4, 6, 8, ... has offset 0, so a(4) = 4 and a(5) = 6. The
comment calls the 4 terms of its example a(5), so it counts the list from 1; its "a(n+1)" is a(n) here.

About "terms": it is not known whether these constants are algebraically independent, so the number of
terms can only be asked of the collected expression, not of the real number. That is what is counted.

Earlier work: the count of the formal monomials, without the Gamma function, is in the parent's proof and
in NOELOO6/lean-conjecture-proofs, Conjectures/A038348.lean (Nov 29 2026). The series of the digamma
function at 1 with the values ζ(k) is classical (https://dlmf.nist.gov/5.7.E4) and has Lean proofs in
mhogrefe/azurite, Section7.lean, theorem dlmf_5_7_4 (Nov 30 2026) and in Google DeepMind's PaperLib,
Polygamma.lean (Dec 4 2026). Part 1 follows from that series by Leibniz's rule; the proof here derives the
series again from Euler's limit formula in Mathlib. Claimed here is the statement about the derivatives
of the Gamma function.

Credit: @pankajarm
-/

namespace OMA.S_oeis_a038348_c2

/-- The constants that occur: Euler's constant, `π²`, and `ζ(3), ζ(5), ζ(7), ...`. -/
inductive Constant where
  /-- Euler's constant -/
  | gamma
  /-- the square of `π` -/
  | piSq
  /-- the value of the zeta function at the odd number `2 * j + 3` -/
  | oddZeta (j : ℕ)
  deriving DecidableEq

/-- The real number that a symbol stands for. -/
noncomputable def value : Constant → ℝ
  | .gamma => Real.eulerMascheroniConstant
  | .piSq => Real.pi ^ 2
  | .oddZeta j => ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (2 * j + 3)

/-- `ζ(k)` for `k ≥ 2` in these symbols: a symbol of its own for odd `k`, and Euler's rational multiple of
a power of `π²` for even `k`. -/
noncomputable def zetaSymbol (k : ℕ) : MvPolynomial Constant ℚ :=
  if Even k then
    MvPolynomial.C ((-1) ^ (k / 2 + 1) * 2 ^ (k - 1) * bernoulli k / k.factorial) *
      MvPolynomial.X .piSq ^ (k / 2)
  else MvPolynomial.X (.oddZeta ((k - 3) / 2))

/-- The `k`-th derivative at `x = 0` of the logarithmic derivative of `Γ(x+1)`: it is `-γ` for `k = 0` and
`(-1)^(k+1) k! ζ(k+1)` for `k ≥ 1`. -/
noncomputable def logDerivative : ℕ → MvPolynomial Constant ℚ
  | 0 => -MvPolynomial.X .gamma
  | k + 1 => MvPolynomial.C ((-1) ^ k * ((k + 1).factorial : ℚ)) * zetaSymbol (k + 2)

/-- The `n`-th derivative of `Γ(x+1)` at `x = 0`, multiplied out and with like terms collected, as a
polynomial in the symbols. It comes from Leibniz's rule for `Γ' = (Γ'/Γ) * Γ`. -/
noncomputable def expanded : ℕ → MvPolynomial Constant ℚ
  | 0 => 1
  | n + 1 => ∑ k : Fin (n + 1),
      MvPolynomial.C (n.choose k : ℚ) * logDerivative k * expanded (n - k)

open scoped PowerSeries.WithPiTopology in
/-- A038348, with its offset 0: expansion of `(1/(1-x^2)) * Product_{m>=0} 1/(1-x^(2m+1))`. -/
noncomputable def a (n : ℕ) : ℚ :=
  PowerSeries.coeff n ((1 - PowerSeries.X ^ 2)⁻¹ * ∏' m : ℕ, (1 - PowerSeries.X ^ (2 * m + 1))⁻¹)

theorem main :
    (∀ n : ℕ, iteratedDeriv n (fun x : ℝ => Real.Gamma (x + 1)) 0 =
      MvPolynomial.aeval value (expanded n)) ∧
    (∀ n : ℕ, ((expanded n).support.card : ℚ) = a n) ∧
    expanded 4 = 8 * MvPolynomial.X .gamma * MvPolynomial.X (.oddZeta 0) + MvPolynomial.X .gamma ^ 4 +
      MvPolynomial.X .gamma ^ 2 * MvPolynomial.X .piSq +
      MvPolynomial.C (3 / 20) * MvPolynomial.X .piSq ^ 2 ∧
    ¬ ∀ n : ℕ, ((expanded n).support.card : ℚ) = a (n + 1) := by
  sorry

end OMA.S_oeis_a038348_c2
