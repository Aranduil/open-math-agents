import OMAStatements.S_mo_224341
import Mathlib

open OMA.S_mo_224341

theorem OMA.solution : type_of% @OMA.S_mo_224341.main := by
  intro a b
  have hf : ∀ v, form a b v = 2 * b * (sign v.1) * (sign v.2) := by
    rintro ⟨x, y⟩
    cases x <;> cases y <;> simp [form, sign] <;> ring
  unfold count
  simp only [hf]
  rw [Finset.card_filter]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, sign, if_true, Bool.false_eq_true, if_false]
  rcases lt_trichotomy b 0 with h | h | h
  · have h1 : ¬ (0 ≤ 2 * b * 1 * 1) := by linarith
    have h2 : 0 ≤ 2 * b * 1 * -1 := by linarith
    have h3 : 0 ≤ 2 * b * -1 * 1 := by linarith
    have h4 : ¬ (0 ≤ 2 * b * -1 * -1) := by linarith
    simp only [h1, h2, h3, h4, if_true, if_false]
    norm_num
  · subst h
    norm_num
  · have h1 : 0 ≤ 2 * b * 1 * 1 := by linarith
    have h2 : ¬ (0 ≤ 2 * b * 1 * -1) := by linarith
    have h3 : ¬ (0 ≤ 2 * b * -1 * 1) := by linarith
    have h4 : 0 ≤ 2 * b * -1 * -1 := by linarith
    simp only [h1, h2, h3, h4, if_true, if_false]
    norm_num
