import OMAStatements.S_mo_160154
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_160154.main := by
  intro n hn R _ _
  refine ⟨fun f => ?_⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by grind
  let E : Fin n → Fin n → Matrix (Fin n) (Fin n) ℂ := fun i j => Matrix.single i j 1
  have hEE : ∀ i j k, E i j * E j k = E i k := by
    intro i j k; simp [E]
  -- f (E i i) = f (E 0 0) for every i, by commutativity
  have hdiag : ∀ i, f (E i i) = f (E i0 i0) := by
    intro i
    rw [← hEE i i0 i, ← hEE i0 i i0, map_mul, map_mul, mul_comm]
  have hzero : f (E i0 i0) * f (E i1 i1) = 0 := by
    rw [← map_mul]
    have : E i0 i0 * E i1 i1 = 0 := by aesop
    rw [this, map_zero]
  have he : f (E i0 i0) = 0 := by grind
  have h1 : f 1 = 0 := by
    rw [← Matrix.sum_single_one, map_sum]
    aesop
  simp_all
