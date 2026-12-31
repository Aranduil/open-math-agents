import OMAStatements.S_oeis_a183003
import Mathlib

open Finset
open OMA.S_oeis_a183003

theorem OMA.solution : type_of% @OMA.S_oeis_a183003.main := by
  intro n _
  have K k : A161840 (k + 1) = 2 * A072670 k := by
    let D := (k + 1).divisorsAntidiagonal
    let A := {p ∈ D | p.1 ≤ p.2}
    have h : A072670 k = #(A.erase (1, k + 1)) := by
      apply card_nbij fun p => (p.1 + 1, p.2 + 1) <;> rintro ⟨_ | _, _ | _⟩ <;> simp [A, D] <;> grind
    have u : A ∪ A.image .swap = D := by ext; simp [A, D]; grind
    have c : #(A ∩ A.image .swap) ≤ 1 := by simp [card_le_one, A, D]; grind [Nat.mul_self_inj]
    grind [card_union_add_card_inter, A161840, card_image_of_injective, Prod.swap_injective, card_map, Nat.map_div_right_divisors, show (1, k + 1) ∈ A by simp [A, D]]
  simp [a, A183002, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, add_comm 1, K, ← mul_sum]
