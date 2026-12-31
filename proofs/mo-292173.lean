-- Credit: @zhibuzhibu
import OMAStatements.S_mo_292173

open scoped BigOperators

namespace OMA.Work


end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_292173.main := by
  intro F G X _ _ _ _ _ V _ _ _ g stalk T sectionAction
  classical
  have hsingle (x y : X) (h : y = x) (v : V x) :
      Pi.single x v y =
        (cast (congrArg (fun z => V x →ₗ[F] V z) h.symm)
          (LinearMap.id : V x →ₗ[F] V x)) v := by
    subst y
    simp
  have hT :
      T = ∑ x : X, (LinearMap.single F V x).comp
        ((LinearMap.proj x).comp T) := by
    ext s x
    simp
  rw [hT, map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [LinearMap.trace_comp_comm']
  by_cases hfix : g⁻¹ • x = x
  · rw [dif_pos hfix]
    congr 1
    ext v
    change T (Pi.single x v) x = _
    rw [sectionAction, hsingle x (g⁻¹ • x) hfix v]
    rfl
  · rw [dif_neg hfix]
    have hz :
        ((LinearMap.proj x).comp T).comp (LinearMap.single F V x) = 0 := by
      ext v
      change T (Pi.single x v) x = 0
      rw [sectionAction, Pi.single_eq_of_ne hfix]
      exact map_zero _
    rw [hz, map_zero]
