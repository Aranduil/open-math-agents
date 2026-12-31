import OMAStatements.S_mo_470315
import Mathlib.Algebra.GroupWithZero.Action.Basic

open OMA.S_mo_470315

theorem OMA.solution : type_of% @OMA.S_mo_470315.main := by
  intro G k M _ _ _ _
  refine ⟨(AddMonoidAlgebra.domCongrAut (R := k) (A := k) (M := M)).toMultiplicative.comp
    (DistribMulAction.toAddAut G M), ?_⟩
  intro g m r
  change AddMonoidAlgebra.domCongr k k (DistribMulAction.toAddEquiv M g)
    (AddMonoidAlgebra.single m r) = _
  exact AddMonoidAlgebra.domCongr_single _ m r
