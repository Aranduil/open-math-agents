import OMAReductions.R_oeis_a055173_R1_H3_R2_H1_R1
import Mathlib

-- Step oeis-a055173.R1.H3.R2.H1.R1.H1
-- Credit: @neurofoo
-- Source: https://oeis.org/A055173
-- Strengthens the first-report balance and adapts the stage induction.
-- Credit: @Zihanbubu
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403005
-- The two list lemmas come from the parent via @Zihanbubu.
-- Credit: @TheBeems
-- Credit: @inflation
-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/391346 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/267315

namespace FirstReports055173
open OMA.S_oeis_a055173
open Finset

private lemma erase_nodup (L : List ℕ) : L.eraseDups.Nodup := by
  match L with
  | [] => simp
  | a :: l =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, erase_nodup _⟩
termination_by L.length
decreasing_by exact (List.length_filter_le _ _).trans_lt (Nat.lt_succ_self _)

private lemma count_step (t i : ℕ) :
    (stage (t+1)).count i = (stage t).count i + (if i ∈ stage t then 1 else 0) +
      #{j ∈ (stage t).toFinset | (stage t).count j = i} := by
  have aux (L : List ℕ) (hL : L.Nodup) :
      (L.flatMap fun j => [j, (stage t).count j]).count i =
        L.count i + #{j ∈ L.toFinset | (stage t).count j = i} := by
    induction L with
    | nil => simp
    | cons a L ih =>
      obtain ⟨ha,hl⟩ := List.nodup_cons.mp hL
      have hnot : a ∉ L.toFinset.filter (fun j => (stage t).count j = i) := by simp [ha]
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.count_cons,
        ih hl, List.toFinset_cons, filter_insert, beq_iff_eq]
      split_ifs
      all_goals try rw [card_insert_of_notMem hnot]
      all_goals omega
  have hd : (stage t).eraseDups.toFinset = (stage t).toFinset := by
    ext
    simp
  rw [stage, List.count_append, nextSegment, aux _ (erase_nodup _), hd,
    (erase_nodup _).count]
  simp only [List.mem_eraseDups, add_assoc]

/-- An old label receives both its old multiplicity and a new mention.
    Thus every singleton in the new list is a first report. -/
lemma singleton_new (t i : ℕ) (hi : (stage (t+1)).count i = 1) :
    i ∉ (stage t).toFinset := by
  intro h
  have mem := List.mem_toFinset.mp h
  have pos : 0 < (stage t).count i := List.count_pos_iff.mpr mem
  rw [count_step, if_pos mem] at hi
  omega

/-- In the first-report estimate the entire excess comes from multiplicities
    r ≥ 3. They contribute exactly r² − 4 each (natural subtraction). -/
theorem exact_balance (N : ℕ) :
    4 * (stage N).toFinset.card +
      (∑ t ∈ range N, ∑ i ∈ (stage (t+1)).toFinset \ (stage t).toFinset,
        ((#{j ∈ (stage t).toFinset | (stage t).count j = i})^2 - 4)) =
    4 +
      (∑ t ∈ range N, ∑ i ∈ (stage (t+1)).toFinset \ (stage t).toFinset,
        (#{j ∈ (stage t).toFinset | (stage t).count j = i})^2) +
      3 * ∑ t ∈ range N, #{i ∈ (stage (t+1)).toFinset | (stage (t+1)).count i = 1} := by
  induction N with
  | zero => simp [stage]
  | succ t ih =>
    let X := (stage t).toFinset
    let Y := (stage (t+1)).toFinset
    let R := fun i => #{j ∈ X | (stage t).count j = i}
    let S := Y.filter (fun i => (stage (t+1)).count i = 1)
    have sub : X ⊆ Y := by
      intro i hi
      simp only [Y,stage,List.mem_toFinset,List.mem_append]
      exact Or.inl (List.mem_toFinset.mp hi)
    have allS : ((Y \ X).filter fun i => i ∈ S) = S := by
      ext i
      constructor
      · intro hi
        exact (mem_filter.mp hi).2
      · intro hi
        obtain ⟨hy,hs⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,singleton_new t i hs⟩,hi⟩
    have each (i : ℕ) (hi : i ∈ Y \ X) :
        4 + (R i ^ 2 - 4) = R i ^ 2 + 3 * (if i ∈ S then 1 else 0) := by
      obtain ⟨hy,hx⟩ := mem_sdiff.mp hi
      have old : i ∉ stage t := fun h => hx (List.mem_toFinset.mpr h)
      have c : (stage (t+1)).count i = R i := by
        rw [count_step, List.count_eq_zero_of_not_mem old, if_neg old, zero_add, zero_add]
      have pos : 0 < (stage (t+1)).count i := List.count_pos_iff.mpr (List.mem_toFinset.mp hy)
      by_cases one : R i = 1
      · rw [if_pos (show i ∈ S from mem_filter.mpr ⟨hy,c.trans one⟩),one]
        decide
      · have h : 2 ≤ R i := by omega
        have large : 4 ≤ R i ^ 2 := Nat.pow_le_pow_left h 2
        have many : i ∉ S := fun hs => one (c.symm.trans (mem_filter.mp hs).2)
        rw [if_neg many]
        omega
    have tot := Finset.sum_congr (rfl : Y \ X = Y \ X) each
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_boole, allS,
      sum_const, smul_eq_mul, card_sdiff_of_subset sub] at tot
    simp only [Nat.cast_id] at tot
    have le := card_le_card sub
    rw [sum_range_succ, sum_range_succ, sum_range_succ, Nat.mul_add 3]
    unfold R S at tot
    unfold X Y at *
    omega

end FirstReports055173

theorem OMA.solution : OMA.R_oeis_a055173_R1_H3_R2_H1_R1.H1 := by
  intro N
  exact (Nat.le_add_right _ _).trans_eq (FirstReports055173.exact_balance N)
