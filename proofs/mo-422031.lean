import OMAStatements.S_mo_422031
import Mathlib.Tactic

-- Problem: centraliser of a maximal split torus (MathOverflow 422031)
-- Credit: @yhay81
-- S(𝔽₂) = {1}, so w = [[0,1],[1,0]] ∈ SL₂(𝔽₂) centralizes it; but w diag(t,t⁻¹) w⁻¹ = diag(t⁻¹,t),
-- and t⁻¹ ≠ t for any t ≠ 1 in the (infinite) algebraic closure of 𝔽₂, which has characteristic 2.

open OMA.S_mo_422031

theorem OMA.solution : type_of% @OMA.S_mo_422031.main := by
  classical
  intro h
  let w : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) := ⟨!![0, 1; 1, 0], by decide⟩
  have hu : ∀ u : (ZMod 2)ˣ, (u : ZMod 2) = 1 := by decide
  have hw : w ∈ {g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) | ∀ s ∈ Sk, g * s = s * g} := by
    intro s ⟨t, ht⟩
    have hs : s = 1 := by
      ext i j
      rw [ht]
      fin_cases i <;> fin_cases j <;> simp [diag, hu]
    rw [hs, mul_one, one_mul]
  rw [← h] at hw
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  have hw' := congrFun (congrFun (hw (Units.mk0 x hx.1)) 0) 1
  simp [w, diag, Matrix.mul_apply, Fin.sum_univ_two] at hw'
  have h2 : (2 : K) = 0 := by
    have := map_ofNat (algebraMap (ZMod 2) K) 2
    rw [show (2 : ZMod 2) = 0 by decide, map_zero] at this
    exact this.symm
  have hx2 : x * x = 1 := by
    have := mul_inv_cancel₀ hx.1
    rwa [hw'] at this
  have : (x - 1) * (x - 1) = 0 := by
    linear_combination hx2 - x * h2 + h2
  have := mul_self_eq_zero.1 this
  exact hx.2 (sub_eq_zero.1 this)
