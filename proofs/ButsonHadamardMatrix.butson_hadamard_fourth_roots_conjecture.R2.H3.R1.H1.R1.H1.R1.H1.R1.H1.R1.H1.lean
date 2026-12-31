import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- Summing over shifts and interchanging finite sums recovers one
-- unspecified off-diagonal entry of the combined correlation.

open Finset Complex OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
namespace MissingShift


private lemma unit4 (x : ℂ) (h : x^4 = 1) : x * star x = 1 := by
  have hh : (x^2)^2 = (1:ℂ)^2 := by rw [← pow_mul]; simpa using h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with a | a
  · rw [← one_pow (M:=ℂ) 2] at a
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with e|e <;> simp [e]
  rw [← I_sq] at a
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with e | e <;> simp [e,← pow_two]

private lemma total {l : ℕ} [NeZero l] (a : Fin l → ℂ) :
    (∑ s, ∑ j, a (j+s) * star (a j)) = (∑ j, a j) * star (∑ j, a j) := by
  rw [sum_comm]
  simp only [← sum_mul, star_def, map_sum]
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show (∑ s, a (j+s)) = ∑ s, a s from Fintype.sum_equiv (Equiv.addLeft j) _ _ (by intro i; rfl)]

end MissingShift

open MissingShift

theorem OMA.solution : OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro l _ a b t ht fourth ha hb P known
  have mass : (∑ s, P s) = 2 := by
    unfold P
    simp only [sum_add_distrib]
    rw [total, total, ha, hb]
    simp only [star_def,map_add,map_one,conj_I,zero_mul,zero_add]
    linear_combination -I_sq
  have diag : P 0 = 2*(l:ℂ) := by
    unfold P
    simp only [add_zero,fun j => unit4 _ (fourth j).1,fun j => unit4 _ (fourth j).2,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have bill : (∑ s, (P s + 2)) = (P 0+2) + (P t+2) := by
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin l)), sum_eq_single t]
    · intro s hs ne
      rw [known _ (mem_erase.mp hs).1 ne]
      ring
    simp [ht]
  rw [sum_add_distrib,mass,diag,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bill
  linear_combination -bill

