-- corrects: mo-441860
import Mathlib

/-!
# Function on `ℤ/p^kℤ` with small Fourier transform

Source: https://mathoverflow.net/questions/441860 (H A Helfgott, February 2023).
Credit: corrected version by @pankajarm (former edition by @yhay81).

The question. For `f : ℤ/p^kℤ → ℂ` put `f̂(ξ) = ∑_x f(x) e(-ξ x / p^k)`, `e(t) = e^(2πit)`.
It asks for an example of an `f : ℤ/p^kℤ → {-1, 1}` with `|f̂(ξ)| ≪ p^(k/2)` for all `ξ`:
for `k = 1` the Legendre symbol works, and what it wants is an explicit construction, as clean
as possible, for `k > 1`.

What is stated. The Rudin-Shapiro signs answer it. Let `rs n = (-1)^(number of positions where
two consecutive binary digits of n are both 1)`, the count of overlapping blocks 11, and let
`f(x) = rs x` for the representative `0 ≤ x < p^k`. Then `f` takes only the values 1 and -1,
and for every prime `p`, every `k` and every `ξ`,
`|f̂(ξ)| ≤ (2 + 2√2) p^(k/2)`. The construction does not use the prime: the same bound holds for
every modulus, and in fact for the sum over `x < N` against any point of the unit circle, as
Ben Green remarks under the question. Here `e(j / p^k)` is `ZMod.stdAddChar j`.

What changed. The former edition states the `k = 1` Legendre example that the question itself
gives (flagged in upstream review issue 196585 by @CydeWeys); this edition states the asked case
`k > 1` (together with all `k`).

Earlier work. The signs are the coefficients of the Rudin-Shapiro polynomials (H. S. Shapiro,
1951; W. Rudin, Proc. Amer. Math. Soc. 10 (1959)), with `|P_j|^2 + |Q_j|^2 = 2^(j+1)` on the
unit circle. Ben Green (2023-03-01) and kodlu (2023-03-02) pointed to the Rudin-Shapiro
construction in comments under the question; Ben Green also cites P. Balister, Bounds on
Rudin-Shapiro polynomials of arbitrary degree, arXiv 1909.08777, for sharp constants.
@Cameron-Lyons wrote out the block argument in upstream issue 196585 (2026-12-17).
@PythonProgrammer77 published this answer with a written proof and the same constant
`2 + 2√2` (notes/mo-441860.md in their repository open-math-agents, folder
research/LTS-2026-12-27-Thousand, commit bbe0f808a5a9, 2026-12-28). DeepMind's PaperLib
(file PaperLib/Analysis/Polynomial/RudinShapiro/Basic.lean, 2026-12-04) proves
`|P_k|^2 + |Q_k|^2 = 2^(k+1)` in Lean, and its file
PaperLib/Computability/AutomaticSequence/RudinShapiro.lean (2026-12-04) proves
rudinShapiroSum_sq_le and rudinShapiroAltSum_sq_le: the plain and the alternating partial sums
are at most `4 sqrt n` for every length `n`. That is a bound of this kind at the two points `1`
and `-1` (frequencies `0` and `N/2`), for every length; the bound at the other frequencies
modulo `p^k` is not there. Shapiro (1951) already proved `|P_(<n)(z)| <= (2 + sqrt 2) sqrt n`
for every length `n`, and Balister proves `sqrt(6n - 2) - 1`, so the constant here is not the
best known. Only the Lean proof is claimed here.
-/

namespace OMA.S_mo_441860_c2

/-- The number of positions where two consecutive binary digits of `n` are both 1
(overlapping blocks 11); `Nat.digits 2 n` lists the binary digits, lowest first. -/
def rsCount (n : ℕ) : ℕ :=
  ((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (1, 1)

/-- The Rudin-Shapiro sign of `n`. -/
def rs (n : ℕ) : ℤ := (-1) ^ rsCount n

/-- The function on `ℤ/Nℤ`: the Rudin-Shapiro sign of the representative in `[0, N)`. -/
def fRS (N : ℕ) (x : ZMod N) : ℤ := rs x.val

theorem main :
    (∀ (N : ℕ) (x : ZMod N), fRS N x = 1 ∨ fRS N x = -1) ∧
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ) (ξ : ZMod (p ^ k)),
      ‖∑ x : ZMod (p ^ k), (fRS (p ^ k) x : ℂ) * ZMod.stdAddChar (-(ξ * x))‖ ≤
        (2 + 2 * Real.sqrt 2) * Real.sqrt ((p ^ k : ℕ) : ℝ) := by
  sorry

end OMA.S_mo_441860_c2
