import OMAReductions.R_oeis_a055173_R1_H3_R2
import Mathlib

/-!
# Counting first reports by their second moment
Credit: @Zihanbubu. Source: https://oeis.org/A055173.
Count ordered pairs of reports of each value at the stage when the
value first enters the history. A second moment bound, with slack linear
in the number of stages, and superlinear growth along a subsequence
would force arbitrarily large singleton cohorts. Both estimates are open.
The two list lemmas are from the parent by @TheBeems, credit also to
@inflation and @para1lel as there.
Source: https://github.com/lefttosolve2/open-math-agents/pull/391346
-/

namespace OMA.R_oeis_a055173_R1_H3_R2_H1_R1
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



/-- A deterministic bound involving the number of distinct labels, the
first-report energy and the total number of singleton labels. -/
def H1 : Prop := ∀ N : ℕ,
    4 * (stage N).toFinset.card ≤ 4 +
      (∑ t ∈ range N, ∑ i ∈ (stage (t+1)).toFinset \ (stage t).toFinset,
        (#{j ∈ (stage t).toFinset | (stage t).count j = i})^2) +
      3 * ∑ t ∈ range N, #{i ∈ (stage (t+1)).toFinset | (stage (t+1)).count i = 1}

/-- No linear upper bound for the number of distinct labels. -/
def H2 : Prop := ∀ B : ℕ, ∃ N : ℕ, B * (N+1) < (stage N).toFinset.card

/-- Cumulative ordered pairs of reports, including the diagonal, only
at previously absent outputs. -/
def H3 : Prop := ∃ C : ℕ, ∀ N : ℕ,
    (∑ t ∈ range N, ∑ i ∈ (stage (t+1)).toFinset \ (stage t).toFinset,
      (#{j ∈ (stage t).toFinset | (stage t).count j = i})^2) ≤
    3 * (stage N).toFinset.card + C*(N+1)

theorem balance : H1 := by
  intro N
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
    have each (i : ℕ) (hi : i ∈ Y \ X) :
        4 ≤ R i ^ 2 + 3 * (if i ∈ S then 1 else 0) := by
      obtain ⟨hy,hx⟩ := mem_sdiff.mp hi
      have old : i ∉ stage t := fun h => hx (List.mem_toFinset.mpr h)
      have c : (stage (t+1)).count i = R i := by
        rw [count_step, List.count_eq_zero_of_not_mem old, if_neg old, zero_add, zero_add]
      have pos : 0 < (stage (t+1)).count i := List.count_pos_iff.mpr (List.mem_toFinset.mp hy)
      by_cases one : R i = 1
      · rw [if_pos (show i ∈ S from mem_filter.mpr ⟨hy,c.trans one⟩),one]
        decide
      · have h : 2 ≤ R i := by omega
        exact (show 4 ≤ R i ^ 2 from Nat.pow_le_pow_left h 2).trans (Nat.le_add_right _ _)
    have part : ((Y \ X).filter (fun i => i ∈ S)).card ≤ S.card :=
      card_le_card (fun _ h => (mem_filter.mp h).2)
    have tot := sum_le_sum each
    rw [sum_add_distrib, ← mul_sum, sum_boole, sum_const, smul_eq_mul,
      card_sdiff_of_subset sub] at tot
    simp only [Nat.cast_id] at tot
    have le := card_le_card sub
    rw [sum_range_succ, sum_range_succ, Nat.mul_add 3]
    unfold R at tot
    unfold S at part tot
    unfold X Y at *
    omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a055173_R1_H3_R2.H1 := by
  intro mass growth pairs B
  obtain ⟨C,cap⟩ := pairs
  obtain ⟨N,large⟩ := growth (C+3*B+4)
  by_contra! small
  have few : (∑ t ∈ range N, #{i ∈ (stage (t+1)).toFinset |
      (stage (t+1)).count i = 1}) ≤ N*B := by
    simpa using (sum_le_sum (s := range N) (fun t _ => small (t+1)))
  have upper := cap N
  have lower := mass N
  nlinarith

end OMA.R_oeis_a055173_R1_H3_R2_H1_R1
