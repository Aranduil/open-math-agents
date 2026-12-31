import OMAStatements.S_mo_339195
import Mathlib

namespace OMA.P339195

open Matrix in
theorem jacobi {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℂ) (M' : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t) :
    HasDerivAt (fun s => (M s).det) (∑ i, ((M t).updateCol i (fun k => M' k i)).det) t := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun (σ : Equiv.Perm (Fin n)) _ =>
    (HasDerivAt.fun_finsetProd (u := Finset.univ)
      fun i _ => h (σ i) i).const_mul (((Equiv.Perm.sign σ : ℤ) : ℂ))
  simp_rw [det_apply']
  refine hd.congr_deriv ?_
  symm
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), smul_eq_mul, updateCol_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [updateCol_ne (Finset.ne_of_mem_erase hj)]

end OMA.P339195

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_339195.main := by
  intro n X A hX y₁ hy₁ y₂ hy₂
  apply Polynomial.funext
  intro lam
  rw [eval_charpoly, eval_charpoly]
  have hder : ∀ t > 0, HasDerivAt (fun s => (scalar (Fin n) lam - X s).det) 0 t := by
    intro t ht
    have hj := OMA.P339195.jacobi (fun s => scalar (Fin n) lam - X s)
      ((scalar (Fin n) lam - X t) * A t - A t * (scalar (Fin n) lam - X t)) t (by
        intro i j
        refine ((hX t ht i j).const_sub ((scalar (Fin n) lam) i j)).congr_deriv ?_
        have hc : A t * scalar (Fin n) lam = scalar (Fin n) lam * A t :=
          (scalar_commute lam (fun r => Commute.all _ _) (A t)).eq.symm
        rw [mul_sub, sub_mul, hc]
        simp only [Matrix.sub_apply]
        ring_nf)
    convert hj using 1
    set M := scalar (Fin n) lam - X t
    simp_rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    change 0 = trace (adjugate M * (M * A t - A t * M))
    rw [mul_sub, trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      trace_mul_comm (adjugate M * A t) M, ← Matrix.mul_assoc, mul_adjugate, adjugate_mul]
    simp
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t ht => (hder t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hder t ht).deriv) hy₁ hy₂
