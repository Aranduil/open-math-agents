import OMAStatements.S_oeis_a027424
import Mathlib

open Finset OMA.S_oeis_a027424

theorem OMA.solution : type_of% @OMA.S_oeis_a027424.main := by
  intro n r
  rw [sum_congr rfl (g := fun m => if m ∈ prods n then 1 else 0), sum_boole, filter_mem_eq_inter, inter_eq_right.mpr]
  · rfl
  · intro m w
    simp only [prods, mem_image, mem_product, mem_Icc] at w ⊢
    obtain ⟨⟨i, j⟩, ⟨⟨p, q⟩, s, t⟩, rfl⟩ := w
    constructor <;> nlinarith
  intro m v
  simp only [mem_Icc] at v
  split_ifs with h
  · simp only [prods, mem_image, mem_product, mem_Icc] at h
    obtain ⟨⟨i, j⟩, ⟨⟨p, q⟩, s, t⟩, rfl⟩ := h
    refine Int.sign_eq_one_of_pos (lt_of_lt_of_le ?_ (single_le_sum (fun k _ => ?_) (mem_Icc.2 ⟨p, by nlinarith⟩)))
    · simp [q, (by nlinarith : i * j ≤ n * i)]
    · dsimp only
      split_ifs <;> simp
  · rw [OMA.S_oeis_a027424.inner, sum_eq_zero]
    · rfl
    intro k u
    split_ifs with x y z <;> simp
    obtain ⟨j, rfl⟩ := x
    refine h (mem_image.2 ⟨⟨k, j⟩, ?_, rfl⟩)
    simp only [mem_product, mem_Icc] at u ⊢
    refine ⟨⟨u.1, z⟩, ?_, ?_⟩ <;> nlinarith
