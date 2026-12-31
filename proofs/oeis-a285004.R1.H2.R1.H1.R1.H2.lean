import OMAReductions.R_oeis_a285004_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- A forward invariant interval for the even terms of the divisor-count iteration. -/

open OMA.S_oeis_a285004

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
private lemma evenBound (x : ℕ) (hx : x ≤ 311) : x + d x - d (x + d x) ≤ 311 := by
  have checked : (List.range 312).all
      (fun i => decide (i + d i - d (i + d i) ≤ 311)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked x (List.mem_range.mpr (by omega)))

private lemma repeats (n : ℕ) (hn : n ≤ 311) :
    ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s n (k + p) = s n k := by
  have bounded (i : ℕ) : s n (2*i) ≤ 311 := by
    induction i with
    | zero => simpa [s] using hn
    | succ j ih =>
      rw [Nat.mul_succ, s, if_neg (by omega), s, if_pos (by omega)]
      exact evenBound _ ih
  let f : ℕ → Fin 312 := fun i => ⟨s n (2*i), Nat.lt_succ_of_le (bounded i)⟩
  -- Equal even terms see the same sign at every subsequent step.
  have cycle (a b : ℕ) (hab : a < b) (h : f a = f b) :
      ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s n (k + p) = s n k := by
    refine ⟨2*a, 2*b - 2*a, by omega, ?_⟩
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [show 2*a + (2*b - 2*a) = 2*b by omega]
      exact congrArg Fin.val h.symm
    | succ k hk ih =>
      rw [Nat.succ_add, s, s, ih, show (k + (2*b - 2*a)) % 2 = k % 2 by omega]
  obtain ⟨a, b, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact cycle a b hlt h
  · exact cycle b a hgt h.symm

theorem OMA.solution : OMA.R_oeis_a285004_R1_H2_R1_H1_R1.H2 := by
  intro n _ hu _ _
  exact repeats n (by omega)
