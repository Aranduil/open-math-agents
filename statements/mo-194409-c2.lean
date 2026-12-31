-- corrects: mo-194409
import Mathlib

/-!
# Magical polynomials at roots of unity: full examples, Paley family, and Galois constancy

Source: https://mathoverflow.net/questions/194409
Credit: @yhay81

A nonconstant polynomial `p(z) = a_{k-1} z^{k-1} + ⋯ + a_1 z + 1` with coefficients in `{0, 1}` is called
`k`-magical if no root of `p` is a root of unity and `|p(w)|^2 ∈ ℕ` for every `k`-th root of
unity `w`. The question states two examples (`z^3 + z + 1` is `7`-magical and
`z^6 + z^5 + z^2 + 1` is `13`-magical) and asks for which `k` a `k`-magical polynomial exists.

What changed: the original edition `mo-194409` checked only the norm-integrality clause for the
two examples `k = 7, 13`, omitting the condition that no root of `p` is a root of unity as well as
all general results from the answers. This corrected edition:
1. defines `IsMagical k p` with all conditions (`coeff 0 = 1`, coefficients in `{0, 1}`,
   `0 < natDegree`, `natDegree < k`, no root is a root of unity, and `‖p(w)‖^2 ∈ ℕ` for all `w^k = 1`) and
   states that `X^3 + X + 1` is `7`-magical and `X^6 + X^5 + X^2 + 1` is `13`-magical;
2. states the infinite Paley family from the score-1 answer on MathOverflow #194409: for every
   prime `p ≡ 3 (mod 4)`, there exists a `{0, 1}`-polynomial `P` with constant term `1` and
   `0 < natDegree < p` such that `‖P(w)‖^2 ∈ ℕ` for every `p`-th root of unity `w`;
3. states the Galois-constancy lemma from the score-2 answer on MathOverflow #194409: if
   `‖P(ω)‖^2 = m ∈ ℕ` for some primitive `k`-th root of unity `ω` (`P ∈ ℤ[X]`), then
   `‖P(α)‖^2 = m` for every primitive `k`-th root of unity `α`.

Not covered: a complete classification of all `k` admitting a `k`-magical polynomial, and
proving that the Paley polynomials for general primes `p ≡ 3 (mod 4)` (`p ≥ 11`) have no root
that is a root of unity.
-/

namespace OMA.S_mo_194409_c2

/-- `p` is `k`-magical: constant term `1`, coefficients in `{0, 1}`, degree `< k`, no root of `p`
is a root of unity, and `‖p(w)‖^2 ∈ ℕ` for every `k`-th root of unity `w`. -/
def IsMagical (k : ℕ) (p : Polynomial ℤ) : Prop :=
  p.coeff 0 = 1 ∧
  (∀ i : ℕ, p.coeff i = 0 ∨ p.coeff i = 1) ∧
  0 < p.natDegree ∧
  p.natDegree < k ∧
  (∀ (z : ℂ) (m : ℕ), 0 < m → z ^ m = 1 → p.eval₂ (Int.castRingHom ℂ) z ≠ 0) ∧
  (∀ w : ℂ, w ^ k = 1 → ∃ n : ℕ, ‖p.eval₂ (Int.castRingHom ℂ) w‖ ^ 2 = (n : ℝ))

theorem main :
    IsMagical 7 (Polynomial.X ^ 3 + Polynomial.X + 1) ∧
    IsMagical 13 (Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1) ∧
    (∀ p : ℕ, p.Prime → p % 4 = 3 →
      ∃ P : Polynomial ℤ,
        P.coeff 0 = 1 ∧
        (∀ i : ℕ, P.coeff i = 0 ∨ P.coeff i = 1) ∧
        0 < P.natDegree ∧
        P.natDegree < p ∧
        (∀ w : ℂ, w ^ p = 1 → ∃ n : ℕ, ‖P.eval₂ (Int.castRingHom ℂ) w‖ ^ 2 = (n : ℝ))) ∧
    (∀ (k : ℕ) (P : Polynomial ℤ) (ω α : ℂ) (m : ℕ),
      0 < k → IsPrimitiveRoot ω k → IsPrimitiveRoot α k →
      ‖P.eval₂ (Int.castRingHom ℂ) ω‖ ^ 2 = (m : ℝ) →
      ‖P.eval₂ (Int.castRingHom ℂ) α‖ ^ 2 = (m : ℝ)) := by
  sorry

end OMA.S_mo_194409_c2
