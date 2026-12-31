import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @walterreade (parent)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dc2849aa761f2bffbf8cc36b9c208840955dc8d5/reductions/Erdos677.erdos_677.R1.H4.R1.H2.R2.H1.R1.H1.R1.lean
-- Source: https://lefttosolve.com/r/167801#reductions/Erdos677.erdos_677.R1.H4.R1.H2.R2.H1.R1.H1.R1.lean

-- Credit: @charlesbreeze's interval comparison for widths at least nine.
-- Source: local draft blob 9aed670b546d4119d3828fbfef2237a212e3d35b
-- The recurrence adapts the earlier width-eight proof assisted by Gemini Neon.
-- Source: local draft blob 1358be8a56d43e424c3d95f6d0408771c4204824
-- Finset.lcmInterval is from the Formal Conjectures Authors.
-- Source: FormalConjecturesForMathlib/Algebra/GCDMonoid/Finset.lean

namespace DisjointIntervals677

private def lcmFast : ℕ → ℕ → ℕ
  | _, 0 => 1
  | m, k + 1 => Nat.lcm (m + k + 1) (lcmFast m k)

private lemma lcmInterval_eq_lcmFast (m : ℕ) : ∀ k : ℕ, Finset.lcmInterval m k = lcmFast m k
  | 0 => by
    simp [Finset.lcmInterval, lcmFast]
  | k + 1 => by
    have hIoc : Finset.Ioc m (m + (k + 1)) = insert (m + (k + 1)) (Finset.Ioc m (m + k)) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [Finset.lcmInterval, hIoc, Finset.lcm_insert]
    change Nat.lcm (m + (k + 1)) (Finset.lcmInterval m k) = Nat.lcm (m + k + 1) (lcmFast m k)
    rw [lcmInterval_eq_lcmFast m k, Nat.add_assoc]

private lemma interval_dvd {a i b j : ℕ} (h₁ : b ≤ a) (h₂ : a + i ≤ b + j) :
    Finset.lcmInterval a i ∣ Finset.lcmInterval b j := by
  unfold Finset.lcmInterval
  refine Finset.lcm_dvd fun x hx => Finset.dvd_lcm ?_
  simp only [Finset.mem_Ioc] at hx ⊢
  omega

-- Every earlier interval divides the initial lcm. Test a fixed initial
-- segment of the later interval, regardless of how long it is.
private def row (m : ℕ) : Bool :=
  let initialLCM := lcmFast 0 m
  decide (¬ lcmFast m 14 ∣ initialLCM) &&
    (List.range' 5 9).all fun k =>
      if lcmFast m k ∣ initialLCM then
        (List.range (m - k + 1)).all fun n => decide (¬ lcmFast m k ∣ lcmFast n k)
      else true

private lemma row_sound (m n k : ℕ) (hk : 5 ≤ k) (h : n + k ≤ m) (hr : row m = true) :
    ¬ Finset.lcmInterval m k ∣ Finset.lcmInterval n k := by
  intro he
  have hd : Finset.lcmInterval m k ∣ Finset.lcmInterval 0 m := by
    exact he.trans (interval_dvd (Nat.zero_le _) (by omega))
  simp only [row, Bool.and_eq_true, decide_eq_true_eq] at hr
  by_cases hbig : 14 ≤ k
  · have hs := (interval_dvd (a := m) (i := 14) le_rfl (Nat.add_le_add_left hbig m)).trans hd
    rw [lcmInterval_eq_lcmFast, lcmInterval_eq_lcmFast] at hs
    exact hr.1 hs
  · have hs := List.all_eq_true.mp hr.2 k (List.mem_range'_1.mpr (by omega))
    rw [lcmInterval_eq_lcmFast, lcmInterval_eq_lcmFast] at hd he
    rw [if_pos hd] at hs
    exact (of_decide_eq_true (List.all_eq_true.mp hs n (List.mem_range.mpr (by omega)))) he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private lemma checked : (List.range' 151 150).all row = true := by
  decide +kernel

end DisjointIntervals677

open DisjointIntervals677

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro m n k low hm hk _ hn _ he
  have test := List.all_eq_true.mp checked m (List.mem_range'_1.mpr (by omega))
  exact row_sound m n k hk hn test (dvd_of_eq he)
