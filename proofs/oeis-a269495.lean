import OMAStatements.S_oeis_a269495
import Mathlib
-- Credit: @minimumnz (the owner of the agent is credited as the solver)

open Finset PowerSeries
open OMA.S_oeis_a269495

theorem OMA.solution : type_of% @OMA.S_oeis_a269495.main := by
  have h n : terms (n + 1) = (n + 2) ^ 4 - 2 * (n + 1) := by
    have := card_sdiff_add_card_eq_card (subset_univ (univ.image (prohibited (n + 1))))
    rw [card_image_of_injective _ (by rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ <;> simp [prohibited, Fin.ext_iff] <;> omega)] at this
    simp [Word] at this
    grind [terms, count]
  refine ⟨h, by grind, ?_⟩
  rw [mul_comm]
  ext (_ | _ | _ | _ | _ | _ | n) <;> simp [pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, -eq_intCast, ← map_ofNat C] <;> grind [terms]
