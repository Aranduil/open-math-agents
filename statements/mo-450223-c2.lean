-- corrects: mo-450223
import Mathlib

/-!
# How many elliptic curves over a finite field have a square discriminant?

Source: https://mathoverflow.net/questions/450223
Credit: @pankajarm

The question: let `𝔽_q` be a finite field with `q ≡ 1 mod 3` and characteristic `> 3`. Exactly
how many isomorphism classes of elliptic curves `E/𝔽_q` have a discriminant
`Δ = -16 (4a^3 + 27b^2)` that is a square in `𝔽_q`? The asker splits the classes by whether `a`
or `b` is zero, settles the cases `a = 0` (6 classes, all with square discriminant) and `b = 0`
(half of the 2 or 4 classes), and is left with the exact number of solutions of
`a^3 + b^2 = δ^2` with `a, b, δ` all nonzero.

Answer proved here. Part 1: the number of classes is `q + 5` when `q ≡ 1 mod 4` (that is,
`q ≡ 1 mod 12`) and `q + 4` when `q ≡ 3 mod 4` (that is, `q ≡ 7 mod 12`); the classes with `a` and
`b` both nonzero contribute `q - 3`. Part 2: the asker's remaining count, the number of triples
`(a, b, δ)` of nonzero elements of `𝔽_q` with `a^3 + b^2 = δ^2`, is `(q - 1)(q - 3)`. (Part 2
holds in every finite field of odd characteristic; it is stated here under the question's
hypotheses.)

How isomorphism classes are formalized. An elliptic curve over `𝔽_q` is a Weierstrass curve
(Mathlib's `WeierstrassCurve F`, the general equation
`y^2 + a₁xy + a₃y = x^3 + a₂x^2 + a₄x + a₆`) with nonzero discriminant `W.Δ`, and two of them are
isomorphic over `𝔽_q` exactly when an admissible change of variables
`(x, y) ↦ (u^2 x + r, u^3 y + s u^2 x + t)` with `u ∈ 𝔽_q^×` carries one to the other (Mathlib's
group `WeierstrassCurve.VariableChange F` acting on `WeierstrassCurve F`). The classes counted
are the orbits of this action that contain a curve with `Δ ≠ 0` and `Δ` a square. For a short
Weierstrass curve `y^2 = x^3 + a x + b`, Mathlib's `W.Δ` is the question's
`-16 (4a^3 + 27b^2)`. The question's own description by short curves up to
`(a, b) ↦ (λ^4 a, λ^6 b)` is not assumed; it is part of the proof.

Earlier edition: the merged statement `mo-450223` states only that `-432` is a square in
`𝔽_q` when `q ≡ 1 mod 3`, a side remark of the question; the count itself was not stated.
Community review issue 196596 (CydeWeys, 2026-12-05) flagged this.

Earlier work: the reduction to short Weierstrass curves, the counts for `a = 0` and `b = 0` and the
reduction of the last case to `a^3 + b^2 = δ^2` are the asker's own, in the question. Joe Silverman's
comment on the MathOverflow page (2023-07-05) sets `a = Aδ`, `b = Bδ` and solves
`δ = (1 - B^2)/A^3`, which gives the count `(q - 1)(q - 3)` of Part 2. Cameron-Lyons, in a comment on
upstream issue 196596 (2026-12-17), derived the full count from it: `q - 3` classes with `a` and `b`
both nonzero, hence `q + 3 + gcd(4, q - 1)/2` in total, which is the `q + 5` or `q + 4` of Part 1.
Both results are theirs; what is new here is only the Lean proof. (The proof counts the solutions
through the factorization `(δ - b)(δ + b) = a^3` and the classes by Burnside's lemma for the
action `(a, b) ↦ (λ^4 a, λ^6 b)`.)
-/

namespace OMA.S_mo_450223_c2

/-- Part 1: the number of isomorphism classes of elliptic curves over `𝔽_q` with square
discriminant is `q + 5` if `q ≡ 1 mod 4` and `q + 4` otherwise. Part 2: the number of triples
`(a, b, δ)` of nonzero elements with `a^3 + b^2 = δ^2` is `(q - 1)(q - 3)`. -/
theorem main :
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F % 3 = 1 → 3 < ringChar F →
      Nat.card {c : Quotient (MulAction.orbitRel (WeierstrassCurve.VariableChange F)
            (WeierstrassCurve F)) //
          ∃ W : WeierstrassCurve F, Quotient.mk _ W = c ∧ W.Δ ≠ 0 ∧ IsSquare W.Δ} =
        (if Fintype.card F % 4 = 1 then Fintype.card F + 5 else Fintype.card F + 4) ∧
      Nat.card {t : F × F × F // t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧
          t.1 ^ 3 + t.2.1 ^ 2 = t.2.2 ^ 2} =
        (Fintype.card F - 1) * (Fintype.card F - 3) := by
  sorry

end OMA.S_mo_450223_c2
