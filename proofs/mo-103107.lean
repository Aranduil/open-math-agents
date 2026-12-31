import OMAStatements.S_mo_103107
import Mathlib

namespace OMA.Aux_mo_103107
open OMA.S_mo_103107

lemma Tzero {k G : Type} [Field k] [Group G] (T : G → k) (hT : IsRightIntegral T) (g : G) (hg : g ≠ 1) :
    T g = 0 := by
  classical
  have := hT (fun a => if a = g then 1 else 0) g
  simpa [Ne.symm hg] using this

lemma Tlin_eq {k G : Type} [Field k] [Group G] [Fintype G] (T : G → k) (hT : IsRightIntegral T)
    (y : MonoidAlgebra k G) : Tlin T y = y.coeff 1 * T 1 := by
  unfold Tlin
  rw [Finset.sum_eq_single (1 : G)]
  · intro g _ hg
    rw [Tzero T hT g hg, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma coeff_conj {k G : Type} [Field k] [Group G] (g : G) (x : MonoidAlgebra k G) :
    (MonoidAlgebra.single g (1 : k) * x * MonoidAlgebra.single g⁻¹ 1).coeff 1 = x.coeff 1 := by
  simp [MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply]

end OMA.Aux_mo_103107

open OMA.Aux_mo_103107 OMA.S_mo_103107 in
theorem OMA.solution : type_of% @OMA.S_mo_103107.main := by
  intro k G _ _ _ T hT h x
  rw [Tlin_eq T hT, Tlin_eq T hT]
  unfold ad eps
  have hc : (∑ g : G, h.coeff g • (MonoidAlgebra.single g (1 : k) * x * MonoidAlgebra.single g⁻¹ 1)).coeff 1
      = ∑ g : G, h.coeff g * x.coeff 1 := by
    rw [MonoidAlgebra.coeff_sum]
    rw [Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl (fun (g : G) _ => ?_)
    simp [coeff_conj]
  rw [hc, ← Finset.sum_mul, mul_assoc]
