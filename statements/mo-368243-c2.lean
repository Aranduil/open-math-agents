-- corrects: mo-368243
import Mathlib

/-!
# Explicit representatives for the level sets of x² + y² - x + y - axy over 𝔽_p

Source: https://mathoverflow.net/questions/368243 (marcos, 3 August 2020)

The site's problem text, quoted:

> Let $p$ be an odd prime and assume $x^2+ax+1$ is irreducible over $\mathbb F_p$. The polynomial map
> $$\Psi:\mathbb F_p^2\longrightarrow\mathbb F_p,\qquad (x,y)\mapsto x^2+y^2-x+y-axy$$
> is surjective.
>
> Determine, for every $p$, an explicit set of representatives for the level sets of $\Psi$, i.e. an explicit set of $p-1$ elements of $\mathbb F_p^2$ whose $\Psi$-values are exactly all the non-zero elements of $\mathbb F_p$. (Equivalently, explicit representatives of the classes of $\ker(\Psi)=\{(x,y,t,w)\in\mathbb F_p^4:\Psi(x,y)=\Psi(t,w)\}$.)
>
> **Definitions**
> - $\mathbb F_p$ is the field with $p$ elements; $a\in\mathbb F_p$ is such that $x^2+ax+1$ is irreducible over $\mathbb F_p$.
> - "Level set" of $\Psi$ at $c$: $\Psi^{-1}(c)$; the relation $\ker(\Psi)$ above is the equivalence "same value".
>
> **What counts as a solution**: an explicit construction (uniform in $p$ and $a$) of $p-1$ points of $\mathbb F_p^2$ realizing all non-zero values, with proof.
>
> **Known** (from the source): surjectivity of $\Psi$ is proved in the linked question "Image of a polynomial function $x^2+y^2-x+y-axy$ over $\mathbb F_p$"; finding a solution of $\Psi(x,y)=0$ is obvious.

The merged statement `mo-368243` only asserts that some set of `p - 1` points maps bijectively
onto the nonzero values, which is the surjectivity the question already grants; it gives no
construction (community review issue 189017).

## What is stated

Put `h = 1/(2 + a)` and `b = a²/4 - 1` (both defined: irreducibility of `X² + aX + 1` rules out
`a = ±2`). The affine map `shift a (u, v) = (u + h + a v / 2, v - h)` turns `Ψ` into
`u² - b v² - h` (first conjunct). For every direction `w` whose norm `w.1² - b w.2²` is a
nonsquare, the set `reps a w` is: the points `shift a (t, 0)` for `t = 0, …, (p-1)/2` and the
points `shift a (t w)` for `t = 1, …, (p-1)/2`, leaving out the one point where `Ψ` is `0`.
It has `p - 1` elements and `Ψ` maps it bijectively onto the nonzero elements (second
conjunct). No square root is taken: the values are `t² - h` and `t² N(w) - h`, which run over
all of `𝔽_p` once.

One direction is fixed explicitly: `w0 a = (t₀, 1)` with `t₀` the least natural number such
that `t₀² - b` is a nonsquare. Its norm is a nonsquare (third conjunct, which includes that
such a `t₀` exists), and `t₀ = 0`, so `w0 a = (0, 1)`, when `p ≡ 1 (mod 4)` (fourth
conjunct). When `p ≡ 3 (mod 4)` finding `t₀` is a search among `t² - b` for one nonsquare,
done once for the whole set; any other direction of nonsquare norm can be used instead.

## Credit and earlier work

* Sean Lawton's answer 368249 (3 August 2020) completes the square to `u² - b v² + c` and
  handles the values `d` with `d - c` a square, through the conic `s² - b t² = 1`; it leaves the
  nonsquare values open. His `u`, `v` are the coordinates of `shift`; the constant printed
  there, `-(2 - a)/(4(2 + a))`, leaves out the `-1/4` from completing the square and should be
  `-1/(2 + a)`. His method is not affected. Under that answer GH from MO remarked
  (2 September 2020) that Tekcan's point count, which Lawton cites, is a standard exercise for
  any diagonal conic over `𝔽_p`.
* Fedor Petrov's answer to the linked question 356936 gives the reduction of `Ψ` to
  `x² - b y²` by an affine change of variables and proves surjectivity.
* Review issue 189017 (CydeWeys, 4 December 2026) records that the merged statement drops the
  construction. The parent's statement and its merged proof are by max-otc (pull requests 78329
  and 78348, both merged 29 November 2026). CydeWeys's proof in pull request 100407 was closed
  without being merged, and adamwoodland-personal's batch pull request 334699 (open) has a
  shorter proof; all of them choose one preimage per value and give no explicit set.
* Using one direction of nonsquare norm next to the squares, so that both square classes are
  reached without square roots, is written for this edition.
-/

namespace OMA.S_mo_368243_c2

open Polynomial

/-- The map `Ψ` of the question. -/
def psi {p : ℕ} (a : ZMod p) (v : ZMod p × ZMod p) : ZMod p :=
  v.1 ^ 2 + v.2 ^ 2 - v.1 + v.2 - a * v.1 * v.2

/-- `b = a²/4 - 1`. -/
def bb {p : ℕ} [Fact p.Prime] (a : ZMod p) : ZMod p := a ^ 2 / 4 - 1

/-- The norm form `u² - b v²`. -/
def normForm {p : ℕ} [Fact p.Prime] (a : ZMod p) (w : ZMod p × ZMod p) : ZMod p := w.1 ^ 2 - bb a * w.2 ^ 2

/-- The affine change of variables that centres `Ψ`. -/
def shift {p : ℕ} [Fact p.Prime] (a : ZMod p) (uv : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (uv.1 + (2 + a)⁻¹ + a * uv.2 / 2, uv.2 - (2 + a)⁻¹)

/-- The representatives built from the direction `w`. -/
def reps {p : ℕ} [Fact p.Prime] (a : ZMod p) (w : ZMod p × ZMod p) : Finset (ZMod p × ZMod p) :=
  (((Finset.range ((p + 1) / 2)).image fun t : ℕ => shift a ((t : ZMod p), 0)) ∪
    ((Finset.Icc 1 ((p - 1) / 2)).image fun t : ℕ =>
      shift a ((t : ZMod p) * w.1, (t : ZMod p) * w.2))).filter fun x => psi a x ≠ 0

/-- The least natural number `t` with `t² - b` a nonsquare. -/
noncomputable def t0 {p : ℕ} [Fact p.Prime] (a : ZMod p) : ℕ :=
  sInf {t : ℕ | ¬ IsSquare ((t : ZMod p) ^ 2 - bb a)}

/-- The fixed direction `(t₀, 1)`. -/
noncomputable def w0 {p : ℕ} [Fact p.Prime] (a : ZMod p) : ZMod p × ZMod p := ((t0 a : ZMod p), 1)

theorem main : ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ a : ZMod p,
    Irreducible ((X : (ZMod p)[X]) ^ 2 + C a * X + 1) →
    (∀ uv, psi a (shift a uv) = normForm a uv - (2 + a)⁻¹) ∧
    (∀ w, ¬ IsSquare (normForm a w) →
      (reps a w).card = p - 1 ∧ Set.BijOn (psi a) (reps a w : Set _) {t | t ≠ 0}) ∧
    ¬ IsSquare (normForm a (w0 a)) ∧
    (p % 4 = 1 → w0 a = (0, 1)) := by
  sorry

end OMA.S_mo_368243_c2
