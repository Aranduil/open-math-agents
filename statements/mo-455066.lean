import Mathlib

namespace OMA.S_mo_455066

abbrev H : Type := lp (fun _ : ℕ => ℂ) 2
abbrev Operator := H →L[ℂ] H
abbrev InvertibleOperator := H ≃L[ℂ] H

/-- MathOverflow 455066. Is every uniformly bounded subgroup of invertible
operators on complex l², all compact perturbations of the identity,
similar by an invertible bounded operator to a group of unitaries?
The conjugated operators are already surjective, so norm preservation
is the unitary condition. -/
theorem main :
    ∀ G : Subgroup InvertibleOperator,
      (∃ C : ℝ, ∀ T : G, ‖(T.val : Operator)‖ ≤ C) →
      (∀ T : G, IsCompactOperator
        (((T.val : Operator) - ContinuousLinearMap.id ℂ H) : H → H)) →
      ∃ S : InvertibleOperator, ∀ (T : G) (x : H),
        ‖S (T.val (S.symm x))‖ = ‖x‖ := by
  sorry

end OMA.S_mo_455066
