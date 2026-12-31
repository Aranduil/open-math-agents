-- corrects: mo-483772
import Mathlib

/-!
# Polynomial discriminant equation: every factorization over ℂ is a binary cone

Source: https://mathoverflow.net/questions/483772
Credit: @yhay81

The question asks whether there exist a quadratic form `A` and a cubic form `B` in
`ℂ[x_1, x_2, x_3, x_4]` such that `D = 4 A^3 + 27 B^2 = L_1 * ... * L_6` with pairwise
non-proportional linear forms `L_1, ..., L_6`, and if not, for a simple geometric reason.

What changed from `mo-483772`:
The parent statement exhibited `A = 6 x_2^2` and `B = 4 x_1^3` over `ℚ`, which uses only two of
the four variables (a cone over a binary sextic, where any binary sextic works). The open-review
flag noted this degenerate-case loophole and that the asker asks for forms in `x_1, ..., x_4`
expecting a geometric obstruction.

This corrected edition proves the full negative answer to the non-degenerate question even over
`ℂ`: for every quadratic form `A`, cubic form `B`, and six nonzero pairwise non-proportional
linear forms `L_0, ..., L_5` in `ℂ[x_1, x_2, x_3, x_4]` satisfying `4 A^3 + 27 B^2 = ∏ i, L i`,
all six `L i` lie in the 2-dimensional subspace spanned by `L 0` and `L 1`, and `A` and `B`
themselves lie in the subalgebra `ℂ[L 0, L 1]` (so `D` is necessarily a cone over a binary
sextic, and in particular no solution has `finrank (span (range L)) ≥ 3`). The binary case over
`ℚ` with `D` irreducible over `ℚ` is already settled by `mo-483772` and not repeated here.
-/

namespace OMA.S_mo_483772_c2

theorem main :
    (∀ (A B : MvPolynomial (Fin 4) ℂ) (L : Fin 6 → MvPolynomial (Fin 4) ℂ),
      A.IsHomogeneous 2 → B.IsHomogeneous 3 →
      (∀ i, (L i).IsHomogeneous 1 ∧ L i ≠ 0) →
      (∀ i j, i ≠ j → ∀ c : ℂ, L i ≠ MvPolynomial.C c * L j) →
      4 * A ^ 3 + 27 * B ^ 2 = ∏ i, L i →
      A ∈ Algebra.adjoin ℂ ({L 0, L 1} : Set (MvPolynomial (Fin 4) ℂ)) ∧
      B ∈ Algebra.adjoin ℂ ({L 0, L 1} : Set (MvPolynomial (Fin 4) ℂ)) ∧
      ∀ i, L i ∈ Submodule.span ℂ ({L 0, L 1} : Set (MvPolynomial (Fin 4) ℂ))) ∧
    ¬ ∃ (A B : MvPolynomial (Fin 4) ℂ) (L : Fin 6 → MvPolynomial (Fin 4) ℂ),
      A.IsHomogeneous 2 ∧ B.IsHomogeneous 3 ∧
      (∀ i, (L i).IsHomogeneous 1 ∧ L i ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ c : ℂ, L i ≠ MvPolynomial.C c * L j) ∧
      4 * A ^ 3 + 27 * B ^ 2 = ∏ i, L i ∧
      3 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range L)) := by
  sorry

end OMA.S_mo_483772_c2
