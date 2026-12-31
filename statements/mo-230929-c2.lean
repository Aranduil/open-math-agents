-- corrects: mo-230929
import Mathlib

/-!
# Factorisation of twisted polynomials

Source: https://mathoverflow.net/questions/230929
Credit: @pankajarm

Asked by Dr. Evil on 12 February 2016. The problem text on Left to Solve, word for word:

> Prove the following theorem by a method that avoids differential modules (any available proofs are of interest).
>
> **Theorem.** Let $K = \mathbb C((t))$, $K_m = \mathbb C((t^{1/m}))$, and let $K\{x\}$ be the ring of twisted polynomials over $K$: usual addition, with multiplication determined by
> $$x a = a x + t \frac{da}{dt}, \qquad a \in K$$
> (and likewise over $K_m$). For every monic $p(x) \in K\{x\}$ of degree $n$ there is $m \ge 1$ such that $p(x)$ factors into linear factors over $K_m$:
> $$p(x) = (x - a_1) \cdots (x - a_n), \qquad a_i \in K_m.$$
>
> **Context.** This can be seen as a twisted analogue of Puiseux's theorem. The asker knows the proof in van der Put–Singer's book, which uses differential modules and is long and complicated.

**What is stated.** `main` is this theorem for all `n` and all monic `p` (second part). Its first part certifies that
the objects defined below are the right ones: for every `m ≥ 1` the product `mul (delta m)` on polynomials with
coefficients in `K_m` is associative and distributive with unit `1`, satisfies `x a = a x + t da/dt`, has the
usual polynomial `∑ a_i x^i` as the twisted expression `∑ a_i x^i`, and `K{x} → K_m{x}` respects products.

**The model.**
* `Kroot m` is `K_m`, realised as Laurent series over `ℂ` in the variable `s = t^(1/m)`; `Kroot 1` is `K`.
* `delta m` is the derivation `t d/dt` of `K_m`. As `t = s^m`, it is `(1/m) s d/ds`.
* `emb m : K → K_m` is the inclusion, that is, the substitution `t = s^m`: the coefficient of `t^k` becomes the
  coefficient of `s^(m k)`.
* An element `∑ a_i x^i` of `K_m{x}`, with coefficients written on the left, is stored as the Mathlib polynomial with
  coefficients `a_i`. Mathlib's own product of polynomials is the commutative one and is NOT the product of `K_m{x}`.
  The twisted product is `mul`: left multiplication by `x` sends `∑ b_j x^j` to `∑ b_j x^(j+1) + ∑ (t db_j/dt) x^j`,
  and `(∑ a_i x^i) q = ∑ a_i (x (x (... (x q))))`.
* Degree, `Monic`, `X` and `C a` have the same meaning for twisted and for ordinary polynomials, since the coefficients
  are the same.

**The proof** (in the proof file) uses no differential modules: it is a Newton polygon argument with a Hensel lemma
for twisted polynomials over `ℂ[[s]]`, and induction on the degree.

**Earlier work.** The theorem is classical. The site names the proof in van der Put and Singer's
book, which uses differential modules. Factoring a differential operator over `ℂ((t))` by its
Newton polygon and a Hensel lemma, the route taken here, goes back to P. Robba, "Lemmes de Hensel
pour les opérateurs différentiels. Application à la réduction formelle des équations
différentielles", L'Enseignement Mathématique (2), 1980. Only the Lean formalization is claimed
here. The MathOverflow question has no answer; its one comment (Lior Bary-Soroker, 12 February
2016) asks why the theorem is a twisted analogue of the algebraic closedness of `ℂ` rather than of
Puiseux's theorem. Upstream, the parent statement `mo-230929` is Genbox's (batch pull request
174713, merged 3 December 2026); its first merged proof is faddat's (pull request 210237, merged
6 December 2026), and the proof now on main came with pankajarm's batch pull request 182093
(11 December 2026). Review issue 190472 (tomo3141592653, 4 December 2026) and the flag in
`content/open_review.json` (13 December 2026) record that the parent states one quadratic
identity instead of the theorem. No Lean proof of the theorem was found: TauCeti has twisted
polynomials (`TauCeti.TwistedPolynomial`) and Newton-Puiseux for ordinary polynomials, but no
factorization of differential operators into linear factors.

**What was wrong with the former edition.** It stated the single operator identity `(D - t)(D + t) = D² + t - t²` for
`D = t d/dt`, that is, one explicit factorisation of one quadratic polynomial. It did not mention `ℂ((t))`, its
extensions `K_m`, or general twisted polynomials, so it did not state the theorem asked for.
-/

namespace OMA.S_mo_230929_c2

open Polynomial

/-- `K_m = ℂ((t^(1/m)))`: Laurent series over `ℂ` in the variable `s = t^(1/m)`. -/
abbrev Kroot (_m : ℕ+) : Type := LaurentSeries ℂ

/-- The derivation `t d/dt` on `K_m`, which is `(1/m) s d/ds` in terms of `s = t^(1/m)`. -/
noncomputable def delta (m : ℕ+) (f : Kroot m) : Kroot m :=
  ((m : ℕ) : ℂ)⁻¹ • (HahnSeries.single (1 : ℤ) (1 : ℂ) * LaurentSeries.derivative ℂ f)

/-- The inclusion `K → K_m`, `t ↦ s^m`: the coefficient of `t^k` becomes the coefficient of `s^(m k)`. -/
noncomputable def emb (m : ℕ+) : Kroot 1 →+* Kroot m :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft ((m : ℕ) : ℤ))
    (mul_right_injective₀ (by exact_mod_cast m.ne_zero))
    (fun _ _ => mul_le_mul_iff_right₀ (by exact_mod_cast m.pos))

/-- Left multiplication by `x`: `x (∑ b_j x^j) = ∑ b_j x^(j+1) + ∑ δ(b_j) x^j`. -/
noncomputable def xMul {R : Type*} [CommRing R] (δ : R → R) (q : R[X]) : R[X] :=
  X * q + q.sum fun j b => monomial j (δ b)

/-- The twisted product: `(∑ a_i x^i) q = ∑ a_i (x (x (... (x q))))` with `i` factors `x`. -/
noncomputable def mul {R : Type*} [CommRing R] (δ : R → R) (p q : R[X]) : R[X] :=
  p.sum fun i a => C a * (xMul δ)^[i] q

/-- The twisted product of a list of twisted polynomials, in the given order. -/
noncomputable def prod {R : Type*} [CommRing R] (δ : R → R) (l : List R[X]) : R[X] :=
  l.foldr (mul δ) 1

/-- Every monic twisted polynomial of degree `n` over `ℂ((t))` is a product `(x - a_1) ... (x - a_n)` over
`ℂ((t^(1/m)))` for some `m ≥ 1`. The first part records that `mul (delta m)` is the twisted product. -/
theorem main :
    (∀ m : ℕ+,
      (∀ p q r : (Kroot m)[X], mul (delta m) (mul (delta m) p q) r = mul (delta m) p (mul (delta m) q r)) ∧
      (∀ p q r : (Kroot m)[X], mul (delta m) (p + q) r = mul (delta m) p r + mul (delta m) q r) ∧
      (∀ p q r : (Kroot m)[X], mul (delta m) p (q + r) = mul (delta m) p q + mul (delta m) p r) ∧
      (∀ p : (Kroot m)[X], mul (delta m) 1 p = p ∧ mul (delta m) p 1 = p) ∧
      (∀ a : Kroot m, mul (delta m) X (C a) = mul (delta m) (C a) X + C (delta m a)) ∧
      (∀ (a : Kroot m) (i : ℕ), mul (delta m) (C a) (prod (delta m) (List.replicate i X)) = C a * X ^ i) ∧
      (∀ p q : (Kroot 1)[X],
        (mul (delta 1) p q).map (emb m) = mul (delta m) (p.map (emb m)) (q.map (emb m)))) ∧
    ∀ (n : ℕ) (p : (Kroot 1)[X]), p.Monic → p.natDegree = n →
      ∃ (m : ℕ+) (a : Fin n → Kroot m),
        p.map (emb m) = prod (delta m) (List.ofFn fun i => X - C (a i)) := by
  sorry

end OMA.S_mo_230929_c2
