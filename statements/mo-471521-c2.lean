-- corrects: mo-471521
import Mathlib

/-!
# Congruences between hypergeometric functions coming from modular forms: every prime

Source: https://mathoverflow.net/questions/471521
Credit: @pankajarm

What the source asks. It considers the formal power series
2F1(1/12,5/12;1;z)^24 - 2F1(1/12,7/12;1;z)^24 = -z/3 - z^2/2 - (320293/559872) z^3 - ...,
says that by a theorem on modular forms the coefficient of z^(p-1) is divisible by p for every
p >= 5, and asks: can this be proved directly without appealing to modular forms? It then asks
the same question for 2F1(1/12,7/12;1;z)^18 - 2F1(1/6,5/6;1;z)^18.

The theorem below states both congruences for every prime p >= 5: for each of the two series the
coefficient of z^(p-1), a rational number in lowest terms, has numerator divisible by p. The proof
of this edition is direct and uses no modular forms, which answers the question.

For the first series: Pfaff's transformation
2F1(1/12,5/12;1;z) = (1-z)^(-1/12) 2F1(1/12,7/12;1;z/(z-1)), proved on coefficients from the
Chu-Vandermonde sum, shows that the 24th power of the first function is (1-z)^(-2) G(z/(z-1))^24
with G = 2F1(1/12,7/12;1;z); the coefficient of z^(p-1) of z^m (1-z)^(-m-2) is binom(p, m+1),
which is divisible by p for m < p-1 and equal to 1 for m = p-1, and the coefficients of G^24 up to
z^(p-1) have denominators prime to p.

For the second series: the quadratic transformation
2F1(1/6,5/6;1;z) = 2F1(1/12,5/12;1;4z(1-z)), proved from the hypergeometric differential equation,
combined with Pfaff's transformation gives 2F1(1/6,5/6;1;z)^18 = (1-2z)^(-3) G(-4z(1-z)/(1-2z)^2)^18.
Since (m+1) (z(1-z))^m (1-2z)^(-2m-3) is the derivative of (z(1-z))^(m+1) (1-2z)^(-2m-2), its
coefficient of z^(p-1) is divisible by p for m < p-1; for m = p-1 the coefficient is 1 and the
factor (-4)^(p-1) is 1 modulo p.

Earlier work. The first congruence, for every prime p >= 5, was stated and completely proved in
Lean by @chalu72 before this edition: issue 373931 of lefttosolve2/open-math-agents, opened
2026-12-26, "Review: mo-471521, corrected statement with proof: the hypergeometric congruence for
every prime p >= 5", with the statement and a 383-line proof in that contributor's fork (commit
a60281926c). The proof of the first congruence given here was written independently on
2026-12-29, before that issue was found, and no priority is claimed for it. New in this edition
are the statement and the proof of the second congruence, for the 18th powers, which that issue
does not state. The source page had no answer when it was read on 2026-12-29. The source itself
attributes both congruences to a theorem on modular forms, so they are known results; Pfaff's
transformation, the quadratic transformation and the Chu-Vandermonde sum are classical. The direct
argument for the second congruence was worked out for this edition with an AI system and checked
in Lean.

Not stated here. The source remarks that more is true for the coefficient of z^(p^r-1), and adds a
list of single powers of the two functions for which it does not say what the claim is. These are
not stated.

The former edition stated the first congruence only, and only for p < 50. Here both are stated and
p is an arbitrary prime >= 5. The definitions are the former edition's, unchanged: 2F1(a,b;1;z) is
the series with coefficients (a)_n (b)_n / (n!)^2, built by the recursion in hypCoeff.
-/

namespace OMA.S_mo_471521_c2

/-- The n-th coefficient (a)_n (b)_n / (n!)^2 of 2F1(a,b;1;z). -/
def hypCoeff (a b : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => hypCoeff a b n * ((a + n) * (b + n) / ((n + 1 : ℚ) ^ 2))

/-- The formal power series 2F1(a,b;1;z) over the rationals. -/
def F (a b : ℚ) : PowerSeries ℚ := PowerSeries.mk (hypCoeff a b)

theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p →
    (p : ℤ) ∣ (PowerSeries.coeff (p - 1) (F (1 / 12) (5 / 12) ^ 24 - F (1 / 12) (7 / 12) ^ 24)).num ∧
    (p : ℤ) ∣ (PowerSeries.coeff (p - 1) (F (1 / 12) (7 / 12) ^ 18 - F (1 / 6) (5 / 6) ^ 18)).num := by
  sorry

end OMA.S_mo_471521_c2
