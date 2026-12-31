-- corrects: mo-406597
import Mathlib

/-!
# Runs of three equal quadratic characters in finite fields

Source: https://mathoverflow.net/questions/406597 (Ian Wanless)

The question: for the quadratic character `χ` of a finite field `F` of odd characteristic, find a
result of the form "if `|F| > N` (explicit small `N`) then there is `x ∈ F` with
`χ(x - 1) = χ(x) = χ(x + 1)`"; the asker needs it for all finite fields, not only prime fields.

What was corrected (review issue #390274, supplementing report #122105): the previous `main` was a
finite check over the primes `3 ≤ p ≤ 150`. This edition keeps the previous `main` with the bound
`p ≤ 150` deleted (so it covers every odd prime field, with the same file-local `chi`), and adds
the claim for every finite field of odd characteristic with Mathlib's `quadraticChar`, with the
explicit value `N = 9` (the value given in review #390274).

`chi p a` is the quadratic character of `ℤ/p` computed directly from the definition (`0` if
`p ∣ a`, `1` if `a` is a nonzero square mod `p`, `-1` otherwise).
-/

namespace OMA.S_mo_406597_c2

/-- The quadratic character of `ℤ/p` evaluated at the residue of `a`. -/
def chi (p a : ℕ) : ℤ :=
  if a % p = 0 then 0 else if ∃ x ∈ Finset.range p, x * x % p = a % p then 1 else -1

theorem main :
    (∀ p : ℕ, p.Prime → 3 ≤ p →
      ((∃ x : ℕ, x < p ∧ chi p (x + p - 1) = chi p x ∧ chi p x = chi p (x + 1)) ↔ 11 ≤ p)) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
      9 < Fintype.card F →
      ∃ x : F, quadraticChar F (x - 1) = quadraticChar F x ∧
        quadraticChar F x = quadraticChar F (x + 1)) := by
  sorry

end OMA.S_mo_406597_c2
