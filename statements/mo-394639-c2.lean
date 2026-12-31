-- corrects: mo-394639
import Mathlib

/-!
# A Wilson theorem for polynomials over `ℤ/pℤ`

Source: https://mathoverflow.net/questions/394639
Credit: @pankajarm

Wilson's theorem: an integer `n > 1` is prime iff `(n-1)! ≡ -1 (mod n)`, where `(n-1)!` is the product
of all nonzero residues `1, ..., n-1` of size below `n`. The source asks whether there is a version of
this theorem in `𝔽_p[t] = (ℤ/pℤ)[t]`, `p` prime, that characterizes the irreducible polynomials.

The answer (indicated in the comments of the source) is yes, with the same shape: the residues below `n`
become the polynomials of degree below `deg f`. The theorem below states, for every prime `p` and every
polynomial `f ∈ 𝔽_p[t]` of positive degree (the analogue of `n > 1`):

  `f` is irreducible  iff  `f` divides `(∏ g) + 1`,

where `g` runs over all nonzero polynomials of degree less than `deg f` (that is, over a complete set of
nonzero residues modulo `f`). The product is written as a `finprod` over the set of such `g`; this set is
finite (there are `p ^ deg f - 1` of them), so the `finprod` is the genuine product and not its junk value.
Both directions are stated, so this is a criterion for irreducibility, exactly as Wilson's theorem is a
criterion for primality. No monicity is assumed.

The former edition stated only one direction: for irreducible `f`, the product of all units of the finite
field `(ℤ/pℤ)[t]/(f)` is `-1`, that is, Wilson's theorem for finite fields. It gave no converse, hence no
characterization of irreducible polynomials, which is what the source asks for.

Not formalized: the motivation of the source (whether finding irreducible polynomials avoids
Cramér-type conjectures) and the request for "other non-trivial versions" are informal questions with no
definite mathematical claim, and the theorem says nothing about algorithms.

Earlier work. Mark Wildon's comment on the page (2021-06-06) gives the argument for the characterization.
The direction for irreducible `f` is Wilson's theorem for finite fields, which is Mathlib's
`FiniteField.prod_univ_units_id_eq_neg_one`. This edition claims only its formulation and the Lean proof.

PythonProgrammer77 (with Codex) posted a written answer to this question on 2026-12-27
(github.com/PythonProgrammer77/open-math-agents/blob/318e7a8b140c/research/LTS-2026-12-27-Thousand/notes/mo-394639.md).
The answer gives the following. The Wilson criterion over F_q[x]: the product of the nonzero
residues of degree below deg f is -1 modulo f exactly when f is irreducible, over every finite
field. It has no Lean proof; this edition claims only its Lean proof.
-/

namespace OMA.S_mo_394639_c2

open Polynomial

theorem main :
    ∀ (p : ℕ), p.Prime → ∀ f : Polynomial (ZMod p), 0 < f.natDegree →
      (Irreducible f ↔
        f ∣ (∏ᶠ (g : Polynomial (ZMod p)) (_ : g ≠ 0 ∧ g.degree < f.degree), g) + 1) := by
  sorry

end OMA.S_mo_394639_c2
