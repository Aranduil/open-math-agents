-- corrects: mo-103196
import Mathlib

/-!
A finite test for binary polynomial tuples and a GSM example
Source: https://mathoverflow.net/questions/103196 (Alexander Chervov)
Formalization: AI-generated

The question focuses on binary polynomials and also asks about tuples.
The formalizer adds the finite test in the first clause as a proposed
answer. The second clause tests the weight condition on a GSM example.

External reference for the generators G4, G7, G5 before puncturing:
ETSI TS 145 003 V13.2.0, p. 161. In the seven-bit expansions of the
octal labels 133, 171, 145, the leftmost bit represents the constant
term and the remaining bits give the coefficients of X through X^6.
-/

namespace OMA.S_mo_103196_c2

open Polynomial

def weight (q : (ZMod 2)[X]) : ℕ := q.support.card

def good {m : ℕ} (f : Fin m → (ZMod 2)[X]) : Prop :=
  ∀ p : (ZMod 2)[X], p ≠ 0 →
    (∑ i, weight (f i)) ≤ ∑ i, weight (f i * p)

/-- After removing initial zero coefficients, the input starts with 1.
Let d be the largest natural degree in the tuple, or zero for an empty tuple.
The preceding d input bits give at most 2^d states. -/
def passes {m : ℕ} (f : Fin m → (ZMod 2)[X]) : Prop :=
  ∀ p : (ZMod 2)[X], p.coeff 0 = 1 →
    p.natDegree < 2 ^ (Finset.univ.sup fun i => (f i).natDegree) →
    (∑ i, weight (f i)) ≤ ∑ i, weight (f i * p)

noncomputable def G4 : (ZMod 2)[X] := 1 + X^2 + X^3 + X^5 + X^6
noncomputable def G7 : (ZMod 2)[X] := 1 + X + X^2 + X^3 + X^6
noncomputable def G5 : (ZMod 2)[X] := 1 + X + X^4 + X^6

theorem main :
    (∀ (m : ℕ) (f : Fin m → (ZMod 2)[X]), good f ↔ passes f) ∧
    good ![G4, G7, G5] := by
  sorry

end OMA.S_mo_103196_c2
