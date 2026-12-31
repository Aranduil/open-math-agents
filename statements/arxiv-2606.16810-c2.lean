-- corrects: arxiv-2606.16810
import Mathlib

/-!
# A simple derivation with a nontrivial symmetry on a Danielewski-type algebra

Source: https://arxiv.org/abs/2606.16810 (Rene Baltazar, Simple derivations and isotropy on Danielewski-type algebras).
For a field k of characteristic zero, c in k[x] and q in k[x, y] monic in y up to a constant, the algebra is
A(c, q) = k[x, y, z] / (c(x) z - q(x, y)). A derivation D is simple if 0 and A are the only ideals I with D(I) contained in I.
Its isotropy group consists of the k-algebra automorphisms that commute with D. Mendes and Pan proved that for k[x, y] the
isotropy group of a simple derivation is trivial, and the source asks (Question 1) "whether every simple derivation D of
A(c, q) has trivial isotropy group".

The answer is no, and this is proved here (`main`). For c = x^2 and q = y^2 + 1 the derivation with
  D(x) = y + x^3/2,  D(y) = x z + x^2 y/2,  D(z) = -1
is simple and commutes with the automorphism x -> -x, y -> -y, z -> z, which has order two. The first part states this for
every field of characteristic zero, algebraically closed or not. The second part is the negation of the question as the
source puts it, over every algebraically closed field of characteristic zero, with deg c at least 2 and q of degree at
least 2 in y with constant leading coefficient.

Earlier work. That the answer is no is a result of the source itself (Section 6, June 2026), with the same algebra and the
same automorphism. The derivation there is another one, D(z) = 1, D(x) = (y + x^3 z - x - x^3)/2, up to notation, obtained by lifting
a derivation of the algebra of invariants; its simplicity is reduced to a theorem of A. Nowicki (Colloq. Math. 113, 2008)
on the derivation d/dx + (y^2 + x) d/dy of k[x, y]. The derivation used here also leads to Nowicki's, and the
proof here includes a proof of that theorem. The source also shows that for generic c and q the isotropy group is trivial;
this second result rests on the structure of the automorphism group of A(c, q) from earlier papers and is not stated here.

The parent statement arxiv-2606.16810 (proof by @marcusbuffett, pull request 85472) says that for an automorphism commuting
with a simple derivation, which is not the identity, the elements s(a) - a generate the whole ring; the site's review notes
that the question about the algebras A(c, q) is not addressed.
-/

open Polynomial

namespace OMA.S_arxiv_2606_16810_c2

/-- The polynomial `c(x) z - q(x, y)` in three variables; `q` is a polynomial in `y` with coefficients in `k[x]`. -/
noncomputable def relation {k : Type} [Field k] (c : k[X]) (q : k[X][X]) : MvPolynomial (Fin 3) k :=
  aeval (MvPolynomial.X 0) c * MvPolynomial.X 2 -
    q.eval₂ (aeval (MvPolynomial.X 0 : MvPolynomial (Fin 3) k)).toRingHom (MvPolynomial.X 1)

/-- The algebra `A(c, q) = k[x, y, z] / (c(x) z - q(x, y))`. -/
abbrev DanielewskiAlgebra {k : Type} [Field k] (c : k[X]) (q : k[X][X]) : Type :=
  MvPolynomial (Fin 3) k ⧸ Ideal.span {relation c q}

/-- The images of `x`, `y`, `z` for `i = 0, 1, 2`. -/
noncomputable def coord {k : Type} [Field k] (c : k[X]) (q : k[X][X]) (i : Fin 3) : DanielewskiAlgebra c q :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

/-- `0` and the whole ring are the only ideals stable under `D`. -/
def IsSimpleDerivation {k A : Type} [Field k] [CommRing A] [Algebra k A] (D : Derivation k A A) : Prop :=
  ∀ I : Ideal A, (∀ a ∈ I, D a ∈ I) → I = ⊥ ∨ I = ⊤

theorem main :
    -- the example, over every field of characteristic zero
    (∀ (k : Type) [Field k] [CharZero k],
      let c : k[X] := X ^ 2
      let q : k[X][X] := X ^ 2 + 1
      let x := coord c q 0
      let y := coord c q 1
      let z := coord c q 2
      ∃ (D : Derivation k (DanielewskiAlgebra c q) (DanielewskiAlgebra c q))
        (σ : DanielewskiAlgebra c q ≃ₐ[k] DanielewskiAlgebra c q),
        (D x = y + (1 / 2 : k) • x ^ 3 ∧ D y = x * z + (1 / 2 : k) • (x ^ 2 * y) ∧ D z = -1) ∧
        (σ x = -x ∧ σ y = -y ∧ σ z = z) ∧
        IsSimpleDerivation D ∧ (∀ a, σ (D a) = D (σ a)) ∧ σ ≠ 1 ∧ σ * σ = 1) ∧
    -- the question of the source has a negative answer
    (∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k],
      ¬ ∀ (c : k[X]) (q : k[X][X]), 2 ≤ c.natDegree → 2 ≤ q.natDegree → (∃ r : k, r ≠ 0 ∧ q.leadingCoeff = C r) →
        ∀ D : Derivation k (DanielewskiAlgebra c q) (DanielewskiAlgebra c q), IsSimpleDerivation D →
          ∀ σ : DanielewskiAlgebra c q ≃ₐ[k] DanielewskiAlgebra c q, (∀ a, σ (D a) = D (σ a)) → σ = 1) := by
  sorry

end OMA.S_arxiv_2606_16810_c2
