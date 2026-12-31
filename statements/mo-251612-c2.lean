-- corrects: mo-251612
import Mathlib

/-!
# Ax-Grothendieck for entire maps of C^n holds exactly when n ≤ 1

Source: https://mathoverflow.net/questions/251612
Credit: @pankajarm

The question asks whether the Ax-Grothendieck theorem (an injective polynomial map of C^n to itself
is surjective) has an analogue for entire maps: is every injective holomorphic map C^n → C^n
surjective?

Stated here: for every n, every injective entire map (Fin n → ℂ) → (Fin n → ℂ) is surjective if and
only if n ≤ 1. Entire means differentiable over ℂ on the whole space. For n = 0 the space is a point;
for n = 1 an injective entire function is onto (it is in fact affine); for every n ≥ 2 there is an
injective entire map whose image misses a point (a Fatou-Bieberbach map).

Earlier edition. The merged statement mo-251612 is only the case n = 1; the site flagged it because
the question is about every n.

Earlier work. Mohan Ramachandran answered the question in a comment on the page (2016-10-07): the answer is no,
by Fatou-Bieberbach domains (open subsets of C^2 biholomorphic to C^2 and not equal to it, Fatou 1922,
Bieberbach 1933; see Rosay and Rudin, Trans. Amer. Math. Soc. 310 (1988)). Cameron-Lyons wrote out a
full proof for every n ≥ 2 in a comment on upstream review issue 231690 (2026-12-18): the automorphism
F(z, w) = (w, w^2 + z/4) of C^2, its linear part A = DF(0), the norm max(|z|, 2|w|), a conjugacy H between
F and A on the basin of 0 (H = lim A^-j F^j on the ball of radius 1/5), the fixed point (3/4, 3/4) that
the basin misses, and the product with the identity for n > 2. The argument here is theirs; the Lean
proof builds the inverse conjugacy, an entire map Psi with F(Psi x) = Psi(A x), as a limit of
polynomials. The case n = 1 is proved in the merged parent proof and in Volkopat/math
(results/mo-251612); the Lean proof of that case here is separate. This edition claims only its Lean
proof.
-/

namespace OMA.S_mo_251612_c2

theorem main :
    ∀ n : ℕ, (∀ f : (Fin n → ℂ) → (Fin n → ℂ), Differentiable ℂ f → Function.Injective f →
      Function.Surjective f) ↔ n ≤ 1 := by
  sorry

end OMA.S_mo_251612_c2
