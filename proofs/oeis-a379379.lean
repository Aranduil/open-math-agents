import OMAStatements.S_oeis_a379379
import Mathlib.Data.List.SplitBy
import Mathlib.Algebra.BigOperators.Group.List.Basic

import Mathlib.Tactic.SplitIfs

open OMA.S_oeis_a379379
open scoped Classical

abbrev gap (b d : ℕ) := decide (2 * b < d)
abbrev small (b d : ℕ) := decide (d ≤ 2 * b)
abbrev starts (D : Finset ℕ) (d : ℕ) := ∀ j ∈ D, j < d → 2 * j < d

lemma adjacent_cons (f : ℕ → ℕ → Bool) (b d : ℕ) (xs : List ℕ) :
    adjacentSum f b (d :: xs) = (if f b d then d else 0) + adjacentSum f d xs := by
  cases h : f b d <;> simp [adjacentSum, h]

lemma loop_heads (xs : List ℕ) (b : ℕ) (run : List ℕ) (acc : List (List ℕ)) :
    ((List.splitBy.loop small xs b run acc).map (·.headD 0)).sum =
      (acc.map (·.headD 0)).sum + (b :: run).getLast?.getD 0 + adjacentSum gap b xs := by
  induction xs generalizing b run acc with
  | nil => simp [List.splitBy.loop, adjacentSum, List.map_reverse, Nat.add_comm, List.getLast?_cons]
  | cons d xs ih =>
    rw [List.splitBy.loop, adjacent_cons]
    have e : gap b d = !small b d := by
      by_cases h : d ≤ 2*b <;> simp [gap,small,←not_le,h]
    rw [e]
    cases t : small b d <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,
      if_true,if_false] <;> rw [ih] <;>
      simp [List.getLast?_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

lemma remaining_sum (D : Finset ℕ) (xs : List ℕ) (b : ℕ) (hb : b = 0 ∨ b ∈ D)
    (inside : ∀ j ∈ xs, j ∈ D) (cover : ∀ j ∈ D, j ≤ b ∨ j ∈ xs)
    (order : (b :: xs).Pairwise (· < ·)) :
    adjacentSum gap b xs = (xs.filter fun d => decide (starts D d)).sum := by
  induction xs generalizing b with
  | nil => rfl
  | cons d tail ih =>
    obtain ⟨hbefore, htail⟩ := List.pairwise_cons.mp order
    have hbd : b < d := hbefore d (by simp)
    have hd : d ∈ D := inside d (by simp)
    have hcover : ∀ j ∈ D, j ≤ d ∨ j ∈ tail := fun j hj =>
      (cover j hj).elim (fun h => Or.inl (by omega)) fun h =>
        (List.mem_cons.mp h).elim (fun e => Or.inl (by omega)) Or.inr
    have hcrit : starts D d ↔ 2 * b < d :=
      ⟨fun hs => hb.elim (fun h0 => by omega) (fun hbD => hs b hbD hbd),
       fun h j hj hjd => (cover j hj).elim (fun hle => by omega) fun hm =>
         (List.mem_cons.mp hm).elim (fun e => by omega) fun ht => by
           have := (List.pairwise_cons.mp htail).1 j ht; omega⟩
    rw [adjacent_cons, ih d (Or.inr hd) (fun j hj => inside j (by simp [hj])) hcover htail, List.filter_cons]
    simp only [gap,decide_eq_true_eq,hcrit]
    split <;> simp

theorem OMA.solution : type_of% @OMA.S_oeis_a379379.main := by
  intro n _
  have hpos : ∀ d ∈ n.divisors.sort (· ≤ ·), 0 < d := fun _ h => Nat.pos_of_mem_divisors ((Finset.mem_sort _).mp h)
  have hgap : a n = adjacentSum gap 0 (n.divisors.sort (· ≤ ·)) := by
    have hord : adjacentSum gap 0 (n.divisors.sort (· ≤ ·)) =
        ((n.divisors.sort (· ≤ ·)).filter fun d => decide (starts n.divisors d)).sum :=
      remaining_sum n.divisors _ 0 (Or.inl rfl) (fun _ h => (Finset.mem_sort _).mp h)
        (fun j hj => Or.inr ((Finset.mem_sort _).mpr hj))
        (List.pairwise_cons.mpr ⟨hpos, n.divisors.sortedLT_sort.pairwise⟩)
    rw [hord, a]
    refine congrArg List.sum (List.filter_congr fun d hd => ?_)
    have hdD := (Finset.mem_sort _).mp hd
    have hdp := Nat.pos_of_mem_divisors hdD
    simp only [decide_eq_decide]
    refine ⟨fun ⟨⟨t, ht⟩, hw⟩ j hj hlt => by have := hw j hj hlt; omega, fun hs =>
      ⟨Nat.not_even_iff_odd.mp fun ⟨u, hu⟩ => ?_, fun j hj hlt => (hs j hj hlt).le⟩⟩
    obtain ⟨hdn, hn0⟩ := Nat.mem_divisors.mp hdD
    have := hs u (Nat.mem_divisors.mpr ⟨dvd_trans ⟨2, by omega⟩ hdn, hn0⟩) (by omega)
    omega
  have hblocks : blockSum n = adjacentSum gap 0 (n.divisors.sort (· ≤ ·)) := by
    unfold blockSum
    cases hl : n.divisors.sort (· ≤ ·) with
    | nil => rfl
    | cons d xs =>
      have hd : 0 < d := hpos d (by rw [hl]; simp)
      rw [List.splitBy, loop_heads, adjacent_cons]; simp [gap, hd]
  have hodd : a n + excludedSum n = oddSum n := by
    unfold a excludedSum oddSum
    generalize n.divisors.sort (· ≤ ·) = xs
    induction xs with
    | nil => rfl
    | cons d xs ih =>
      have e : excluded n.divisors d ↔ Odd d ∧ ¬ eligible n.divisors d := by
        by_cases h : Odd d <;> simp [excluded,eligible,h,not_forall,not_le,and_assoc]
      by_cases h : eligible n.divisors d
      · simp [e,h,h.1]
        omega
      by_cases o : Odd d <;> simp [e,h,o] <;> omega
  have hadj (xs : List ℕ) (b : ℕ) : adjacentSum gap b xs + adjacentSum small b xs = xs.sum := by
    induction xs generalizing b with
    | nil => rfl
    | cons d xs ih =>
      rw [adjacent_cons,adjacent_cons,List.sum_cons]
      have := ih d
      simp only [small,gap,decide_eq_true_eq,← not_le]
      split_ifs <;> omega
  have hd := hadj (n.divisors.sort (· ≤ ·)) 0
  change adjacentSum gap 0 _ + adjacentSum (fun b d => decide (d ≤ 2*b)) 0 _ = _ at hd
  exact ⟨hgap.trans hblocks.symm,hgap,by omega,by rw [hgap]; omega⟩
