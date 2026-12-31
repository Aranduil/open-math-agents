import OMAStatements.S_mo_423923
import Mathlib
open OMA.S_mo_423923
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423923.main) := by
  intro h
  have b (c : ℝ) : BD fun _ => c := fun n => ⟨‖c‖, by cases n <;> simp [iteratedFDeriv_const_of_ne]⟩
  have := h (fun _ => 0) (fun _ => 1) (·.2) (fun p => p.2^2 + p.1) id (·^2)
    contDiff_const contDiff_const (b 0) (b 1) ⟨1, by simp⟩
    (by fun_prop) (by fun_prop) (by simp) (by simp) (by simp)
    (by simp [dt, dx]) (by simp [dt, dx]) 1 1 one_pos one_pos
  simp [dt, dx] at this
  ring_nf at this
  norm_num at this
