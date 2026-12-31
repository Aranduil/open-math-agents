import OMAStatements.S_mo_381382
import Mathlib

/-!
# Two conic sections joined by rays on the cone `u^2 + v^2 = w^2`

With `(u, v, w) = (2t, 1 - t^2, 1 + t^2)` one has `u^2 + v^2 = w^2`, and the three claims are
rational identities in `t` and `s` with nonvanishing denominators `1 + t^2` and `1 + t`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_381382.main := by
  intro t s ht
  dsimp only
  have h1 : (1 + t ^ 2) ≠ 0 := by positivity
  have h2 : (1 + t) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · first
      | (field_simp; ring)
      | field_simp
  · first
      | (field_simp; ring)
      | field_simp
  · first
      | (field_simp; ring)
      | field_simp
