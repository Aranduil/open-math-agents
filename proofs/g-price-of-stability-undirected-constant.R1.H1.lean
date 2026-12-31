import OMAReductions.R_g_price_of_stability_undirected_constant_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- Credit: @mikkolaaks0
-- Source: https://doi.org/10.1137/070680096
-- Rosenthal potential identity for the game formalized in the statement.
-- This is the first step of @thatoneguy006, following the potential analysis
-- of @Allknowingroger, @tygyh and @isaiahadams7.

open OMA.S_g_price_of_stability_undirected_constant
open Finset

-- Remove one named user's share. The remaining potential at this edge
-- depends only on the other players' paths.
private lemma others {n k : ℕ} (G : Game n k) (P : Profile G) (i : Fin k)
    (e : Sym2 (Fin n)) :
    G.cost e * (∑ j ∈ range (users G P e), (1 : ℝ) / ((j : ℝ) + 1)) -
        (if e ∈ usedBy G P i then G.cost e / (users G P e : ℝ) else 0) =
      G.cost e * (∑ j ∈ range (((univ.erase i).filter fun l => e ∈ usedBy G P l).card),
        (1 : ℝ) / ((j : ℝ) + 1)) := by
  let S := univ.filter fun l => e ∈ usedBy G P l
  have eq : ((univ.erase i).filter fun l => e ∈ usedBy G P l) = S.erase i := by
    ext l
    simp [S]
  rw [eq]
  by_cases h : e ∈ usedBy G P i
  · have mem : i ∈ S := mem_filter.mpr ⟨mem_univ _, h⟩
    have cnt : users G P e = (S.erase i).card + 1 := (card_erase_add_one mem).symm
    rw [if_pos h, cnt, sum_range_succ, Nat.cast_add, Nat.cast_one, mul_add, mul_one_div]
    exact add_sub_cancel_right _ _
  · have absent : i ∉ S := by simp [S,h]
    rw [if_neg h, sub_zero, erase_eq_of_notMem absent]
    rfl

private theorem fixed {n k : ℕ} (G : Game n k) (P Q : Profile G) (i : Fin k)
    (rest : ∀ l, l ≠ i → Q l = P l) :
    (∑ e : Sym2 (Fin n), G.cost e *
      (∑ j ∈ range (users G Q e), (1 : ℝ) / ((j : ℝ) + 1))) - payment G Q i =
    (∑ e : Sym2 (Fin n), G.cost e *
      (∑ j ∈ range (users G P e), (1 : ℝ) / ((j : ℝ) + 1))) - payment G P i := by
  have pay (R : Profile G) : payment G R i = ∑ e : Sym2 (Fin n),
      if e ∈ usedBy G R i then G.cost e / (users G R e : ℝ) else 0 := by
    rw [← sum_filter]
    have eq : (univ.filter fun e => e ∈ usedBy G R i) = usedBy G R i := by ext; simp
    rw [eq]
    rfl
  rw [pay Q, pay P, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  rw [others G Q, others G P]
  have same : ((univ.erase i).filter fun l => e ∈ usedBy G Q l) =
      ((univ.erase i).filter fun l => e ∈ usedBy G P l) := by
    apply filter_congr
    intro l mem
    unfold usedBy
    rw [rest l (mem_erase.mp mem).1]
  rw [same]

theorem OMA.solution : OMA.R_g_price_of_stability_undirected_constant_R1.H1 := by
  intro n k G Φ P i q
  have aux (a b c d : ℝ) (h : a - b = c - d) : a - c = b - d := by linarith
  exact aux _ _ _ _ (fixed G P (Function.update P i q) i
    (fun l h => Function.update_of_ne h _ _))
