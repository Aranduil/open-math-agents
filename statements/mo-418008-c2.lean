-- corrects: mo-418008
import Mathlib

/-!
# Symmetric recurrence for the count of boxed plane partitions

Source: https://mathoverflow.net/questions/418008

This corrects `statements/mo-418008.lean`, which was flagged in `content/open_review.json`
(2026-12-01) for a degenerate encoding: it defined `boxed` as MacMahon's triple product
rather than as the number of `(r, s, t)`-boxed plane partitions.

Here `boxed r s t` is defined directly as the cardinality (cast to `ℚ`) of the type of
`(r, s, t)`-boxed plane partitions: arrays `f : Fin r × Fin s → Fin (t + 1)` that are
weakly decreasing along both rows and columns (`i₁ ≤ i₂ → j₁ ≤ j₂ → f (i₂, j₂) ≤ f (i₁, j₁)`).

We state:
1. the boundary values `boxed r s 0 = 1`, `boxed r 0 s = 1`, `boxed 0 r s = 1`, and
2. the symmetric recurrence determining each nonempty box from the seven boxes obtained by
   decreasing at least one dimension by one:
   `(r + s + t + 1) * ([r+1,s+1,t+1][r+1,s,t][r,s+1,t][r,s,t+1]) =
    (r + s + t + 2) * ([r+1,s+1,t][r+1,s,t+1][r,s+1,t+1][r,s,t])`.

Note: the answer's alternative symmetrized Dodgson-condensation recurrence (of higher
degree, for `r, s, t ≥ 1`) is not stated separately, though it also follows from the
MacMahon product formula.

The parent statement `statements/mo-418008.lean` carries no author credit line.
-/

namespace OMA.S_mo_418008_c2

/-- Number of `(r, s, t)`-boxed plane partitions, i.e. `r × s` arrays of entries in
`{0, 1, ..., t}` weakly decreasing in both coordinates, cast to `ℚ`. -/
noncomputable def boxed (r s t : ℕ) : ℚ :=
  ((Fintype.card {f : Fin r × Fin s → Fin (t + 1) //
    ∀ i₁ i₂ : Fin r, ∀ j₁ j₂ : Fin s, i₁ ≤ i₂ → j₁ ≤ j₂ → f (i₂, j₂) ≤ f (i₁, j₁)}) : ℚ)

theorem main :
    (∀ r s, boxed r s 0 = 1 ∧ boxed r 0 s = 1 ∧ boxed 0 r s = 1) ∧
    (∀ r s t : ℕ,
      ((r : ℚ) + s + t + 1) *
          (boxed (r + 1) (s + 1) (t + 1) *
            boxed (r + 1) s t * boxed r (s + 1) t * boxed r s (t + 1)) =
        ((r : ℚ) + s + t + 2) *
          (boxed (r + 1) (s + 1) t * boxed (r + 1) s (t + 1) *
            boxed r (s + 1) (t + 1) * boxed r s t)) := by sorry

end OMA.S_mo_418008_c2
