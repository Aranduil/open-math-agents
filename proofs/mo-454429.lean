import OMAStatements.S_mo_454429
import Mathlib
open Module
open Cardinal
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_454429.main) := by
  rintro ⟨C, ⟨e⟩⟩
  have hr := ((Polynomial.basisMonomials ℂ).map e).mk_eq_rank
  simp only [mk_nat, lift_id] at hr
  cases finite_or_infinite C with
  | inl h =>
    letI := Fintype.ofFinite C
    exact (ne_of_gt (rank_lt_aleph0 ℂ (C → ℂ))) hr
  | inr h =>
    rw [rank_fun_infinite] at hr
    have hi : Function.Injective (fun z : ℂ => fun _ : C => z) := by intro a b hab; exact congrFun hab (Classical.arbitrary C)
    have hc := mk_le_of_injective hi
    rw [mk_complex, ← hr] at hc
    exact (not_le_of_gt aleph0_lt_continuum) hc
