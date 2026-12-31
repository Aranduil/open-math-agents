import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H1_R1_H1_R1

-- Step Erdos409.erdos_409.variants.sigma_termination.R1.H2.R1.H1.R1.H1.R1.H1: for each odd non-square n in
-- (512, 812] the orbit of m ↦ σ(m) - 1 reaches a prime p (a fixed point, σ(p) - 1 = p) within 5 steps
-- (found offline); the cycle lemma with period 1 and a one-pass bound check give the bound.

private def allLe (f : ℕ → ℕ) (B : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, x => decide (x ≤ B) && allLe f B n (f x)

private theorem allLe_spec (f : ℕ → ℕ) (B : ℕ) :
    ∀ n x, allLe f B n x = true → ∀ i < n, f^[i] x ≤ B
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, x, h, i, hi => by
    simp only [allLe, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact allLe_spec f B n (f x) h.2 i (by omega)

private theorem bounded_of_cycle (f : ℕ → ℕ) (x a p B : ℕ) (hp : 0 < p)
    (hcyc : f^[a + p] x = f^[a] x) (hB : ∀ i < a + p, f^[i] x ≤ B) : ∀ k, f^[k] x ≤ B := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < a + p
    · exact hB k hk
    · have h1 : f^[k] x = f^[k - p] x := by
        have e : k = (k - (a + p)) + (a + p) := by omega
        have e2 : k - p = (k - (a + p)) + a := by omega
        rw [e2, Function.iterate_add_apply, ← hcyc, ← Function.iterate_add_apply, ← e]
      rw [h1]
      exact ih (k - p) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n h1 h2 h3 h4
  obtain ⟨s, rfl⟩ := h3
  have hs1 : 256 ≤ s := by omega
  have hs2 : s ≤ 405 := by omega
  interval_cases s
  · exact ⟨863, bounded_of_cycle _ _ 2 1 863 (by norm_num) (by decide +kernel) (allLe_spec _ 863 _ _ (by decide +kernel))⟩
  · exact ⟨719, bounded_of_cycle _ _ 2 1 719 (by norm_num) (by decide +kernel) (allLe_spec _ 719 _ _ (by decide +kernel))⟩
  · exact ⟨743, bounded_of_cycle _ _ 2 1 743 (by norm_num) (by decide +kernel) (allLe_spec _ 743 _ _ (by decide +kernel))⟩
  · exact ⟨839, bounded_of_cycle _ _ 2 1 839 (by norm_num) (by decide +kernel) (allLe_spec _ 839 _ _ (by decide +kernel))⟩
  · exact ⟨521, bounded_of_cycle _ _ 0 1 521 (by norm_num) (by decide +kernel) (allLe_spec _ 521 _ _ (by decide +kernel))⟩
  · exact ⟨523, bounded_of_cycle _ _ 0 1 523 (by norm_num) (by decide +kernel) (allLe_spec _ 523 _ _ (by decide +kernel))⟩
  · exact ⟨991, bounded_of_cycle _ _ 1 1 991 (by norm_num) (by decide +kernel) (allLe_spec _ 991 _ _ (by decide +kernel))⟩
  · exact ⟨743, bounded_of_cycle _ _ 2 1 743 (by norm_num) (by decide +kernel) (allLe_spec _ 743 _ _ (by decide +kernel))⟩
  · exact (h4 ⟨23, by norm_num⟩).elim
  · exact ⟨839, bounded_of_cycle _ _ 2 1 839 (by norm_num) (by decide +kernel) (allLe_spec _ 839 _ _ (by decide +kernel))⟩
  · exact ⟨587, bounded_of_cycle _ _ 1 1 587 (by norm_num) (by decide +kernel) (allLe_spec _ 587 _ _ (by decide +kernel))⟩
  · exact ⟨647, bounded_of_cycle _ _ 1 1 647 (by norm_num) (by decide +kernel) (allLe_spec _ 647 _ _ (by decide +kernel))⟩
  · exact ⟨719, bounded_of_cycle _ _ 1 1 719 (by norm_num) (by decide +kernel) (allLe_spec _ 719 _ _ (by decide +kernel))⟩
  · exact ⟨683, bounded_of_cycle _ _ 1 1 683 (by norm_num) (by decide +kernel) (allLe_spec _ 683 _ _ (by decide +kernel))⟩
  · exact ⟨541, bounded_of_cycle _ _ 0 1 541 (by norm_num) (by decide +kernel) (allLe_spec _ 541 _ _ (by decide +kernel))⟩
  · exact ⟨727, bounded_of_cycle _ _ 1 1 727 (by norm_num) (by decide +kernel) (allLe_spec _ 727 _ _ (by decide +kernel))⟩
  · exact ⟨659, bounded_of_cycle _ _ 1 1 659 (by norm_num) (by decide +kernel) (allLe_spec _ 659 _ _ (by decide +kernel))⟩
  · exact ⟨547, bounded_of_cycle _ _ 0 1 547 (by norm_num) (by decide +kernel) (allLe_spec _ 547 _ _ (by decide +kernel))⟩
  · exact ⟨1151, bounded_of_cycle _ _ 2 1 1151 (by norm_num) (by decide +kernel) (allLe_spec _ 1151 _ _ (by decide +kernel))⟩
  · exact ⟨599, bounded_of_cycle _ _ 1 1 599 (by norm_num) (by decide +kernel) (allLe_spec _ 599 _ _ (by decide +kernel))⟩
  · exact ⟨1823, bounded_of_cycle _ _ 4 1 1823 (by norm_num) (by decide +kernel) (allLe_spec _ 1823 _ _ (by decide +kernel))⟩
  · exact ⟨911, bounded_of_cycle _ _ 1 1 911 (by norm_num) (by decide +kernel) (allLe_spec _ 911 _ _ (by decide +kernel))⟩
  · exact ⟨557, bounded_of_cycle _ _ 0 1 557 (by norm_num) (by decide +kernel) (allLe_spec _ 557 _ _ (by decide +kernel))⟩
  · exact ⟨1487, bounded_of_cycle _ _ 5 1 1487 (by norm_num) (by decide +kernel) (allLe_spec _ 1487 _ _ (by decide +kernel))⟩
  · exact ⟨863, bounded_of_cycle _ _ 1 1 863 (by norm_num) (by decide +kernel) (allLe_spec _ 863 _ _ (by decide +kernel))⟩
  · exact ⟨563, bounded_of_cycle _ _ 0 1 563 (by norm_num) (by decide +kernel) (allLe_spec _ 563 _ _ (by decide +kernel))⟩
  · exact ⟨683, bounded_of_cycle _ _ 1 1 683 (by norm_num) (by decide +kernel) (allLe_spec _ 683 _ _ (by decide +kernel))⟩
  · exact ⟨967, bounded_of_cycle _ _ 1 1 967 (by norm_num) (by decide +kernel) (allLe_spec _ 967 _ _ (by decide +kernel))⟩
  · exact ⟨569, bounded_of_cycle _ _ 0 1 569 (by norm_num) (by decide +kernel) (allLe_spec _ 569 _ _ (by decide +kernel))⟩
  · exact ⟨571, bounded_of_cycle _ _ 0 1 571 (by norm_num) (by decide +kernel) (allLe_spec _ 571 _ _ (by decide +kernel))⟩
  · exact ⟨839, bounded_of_cycle _ _ 2 1 839 (by norm_num) (by decide +kernel) (allLe_spec _ 839 _ _ (by decide +kernel))⟩
  · exact ⟨743, bounded_of_cycle _ _ 1 1 743 (by norm_num) (by decide +kernel) (allLe_spec _ 743 _ _ (by decide +kernel))⟩
  · exact ⟨577, bounded_of_cycle _ _ 0 1 577 (by norm_num) (by decide +kernel) (allLe_spec _ 577 _ _ (by decide +kernel))⟩
  · exact ⟨991, bounded_of_cycle _ _ 2 1 991 (by norm_num) (by decide +kernel) (allLe_spec _ 991 _ _ (by decide +kernel))⟩
  · exact ⟨743, bounded_of_cycle _ _ 2 1 743 (by norm_num) (by decide +kernel) (allLe_spec _ 743 _ _ (by decide +kernel))⟩
  · exact ⟨647, bounded_of_cycle _ _ 1 1 647 (by norm_num) (by decide +kernel) (allLe_spec _ 647 _ _ (by decide +kernel))⟩
  · exact ⟨1091, bounded_of_cycle _ _ 1 1 1091 (by norm_num) (by decide +kernel) (allLe_spec _ 1091 _ _ (by decide +kernel))⟩
  · exact ⟨587, bounded_of_cycle _ _ 0 1 587 (by norm_num) (by decide +kernel) (allLe_spec _ 587 _ _ (by decide +kernel))⟩
  · exact ⟨1823, bounded_of_cycle _ _ 4 1 1823 (by norm_num) (by decide +kernel) (allLe_spec _ 1823 _ _ (by decide +kernel))⟩
  · exact ⟨911, bounded_of_cycle _ _ 2 1 911 (by norm_num) (by decide +kernel) (allLe_spec _ 911 _ _ (by decide +kernel))⟩
  · exact ⟨593, bounded_of_cycle _ _ 0 1 593 (by norm_num) (by decide +kernel) (allLe_spec _ 593 _ _ (by decide +kernel))⟩
  · exact ⟨863, bounded_of_cycle _ _ 1 1 863 (by norm_num) (by decide +kernel) (allLe_spec _ 863 _ _ (by decide +kernel))⟩
  · exact ⟨863, bounded_of_cycle _ _ 2 1 863 (by norm_num) (by decide +kernel) (allLe_spec _ 863 _ _ (by decide +kernel))⟩
  · exact ⟨599, bounded_of_cycle _ _ 0 1 599 (by norm_num) (by decide +kernel) (allLe_spec _ 599 _ _ (by decide +kernel))⟩
  · exact ⟨601, bounded_of_cycle _ _ 0 1 601 (by norm_num) (by decide +kernel) (allLe_spec _ 601 _ _ (by decide +kernel))⟩
  · exact ⟨883, bounded_of_cycle _ _ 1 1 883 (by norm_num) (by decide +kernel) (allLe_spec _ 883 _ _ (by decide +kernel))⟩
  · exact ⟨797, bounded_of_cycle _ _ 1 1 797 (by norm_num) (by decide +kernel) (allLe_spec _ 797 _ _ (by decide +kernel))⟩
  · exact ⟨607, bounded_of_cycle _ _ 0 1 607 (by norm_num) (by decide +kernel) (allLe_spec _ 607 _ _ (by decide +kernel))⟩
  · exact ⟨1103, bounded_of_cycle _ _ 2 1 1103 (by norm_num) (by decide +kernel) (allLe_spec _ 1103 _ _ (by decide +kernel))⟩
  · exact ⟨743, bounded_of_cycle _ _ 2 1 743 (by norm_num) (by decide +kernel) (allLe_spec _ 743 _ _ (by decide +kernel))⟩
  · exact ⟨613, bounded_of_cycle _ _ 0 1 613 (by norm_num) (by decide +kernel) (allLe_spec _ 613 _ _ (by decide +kernel))⟩
  · exact ⟨1487, bounded_of_cycle _ _ 4 1 1487 (by norm_num) (by decide +kernel) (allLe_spec _ 1487 _ _ (by decide +kernel))⟩
  · exact ⟨617, bounded_of_cycle _ _ 0 1 617 (by norm_num) (by decide +kernel) (allLe_spec _ 617 _ _ (by decide +kernel))⟩
  · exact ⟨619, bounded_of_cycle _ _ 0 1 619 (by norm_num) (by decide +kernel) (allLe_spec _ 619 _ _ (by decide +kernel))⟩
  · exact ⟨1103, bounded_of_cycle _ _ 2 1 1103 (by norm_num) (by decide +kernel) (allLe_spec _ 1103 _ _ (by decide +kernel))⟩
  · exact ⟨719, bounded_of_cycle _ _ 1 1 719 (by norm_num) (by decide +kernel) (allLe_spec _ 719 _ _ (by decide +kernel))⟩
  · exact (h4 ⟨25, by norm_num⟩).elim
  · exact ⟨1103, bounded_of_cycle _ _ 2 1 1103 (by norm_num) (by decide +kernel) (allLe_spec _ 1103 _ _ (by decide +kernel))⟩
  · exact ⟨683, bounded_of_cycle _ _ 1 1 683 (by norm_num) (by decide +kernel) (allLe_spec _ 683 _ _ (by decide +kernel))⟩
  · exact ⟨631, bounded_of_cycle _ _ 0 1 631 (by norm_num) (by decide +kernel) (allLe_spec _ 631 _ _ (by decide +kernel))⟩
  · exact ⟨1063, bounded_of_cycle _ _ 2 1 1063 (by norm_num) (by decide +kernel) (allLe_spec _ 1063 _ _ (by decide +kernel))⟩
  · exact ⟨839, bounded_of_cycle _ _ 2 1 839 (by norm_num) (by decide +kernel) (allLe_spec _ 839 _ _ (by decide +kernel))⟩
  · exact ⟨797, bounded_of_cycle _ _ 1 1 797 (by norm_num) (by decide +kernel) (allLe_spec _ 797 _ _ (by decide +kernel))⟩
  · exact ⟨1823, bounded_of_cycle _ _ 3 1 1823 (by norm_num) (by decide +kernel) (allLe_spec _ 1823 _ _ (by decide +kernel))⟩
  · exact ⟨641, bounded_of_cycle _ _ 0 1 641 (by norm_num) (by decide +kernel) (allLe_spec _ 641 _ _ (by decide +kernel))⟩
  · exact ⟨643, bounded_of_cycle _ _ 0 1 643 (by norm_num) (by decide +kernel) (allLe_spec _ 643 _ _ (by decide +kernel))⟩
  · exact ⟨1439, bounded_of_cycle _ _ 4 1 1439 (by norm_num) (by decide +kernel) (allLe_spec _ 1439 _ _ (by decide +kernel))⟩
  · exact ⟨647, bounded_of_cycle _ _ 0 1 647 (by norm_num) (by decide +kernel) (allLe_spec _ 647 _ _ (by decide +kernel))⟩
  · exact ⟨719, bounded_of_cycle _ _ 1 1 719 (by norm_num) (by decide +kernel) (allLe_spec _ 719 _ _ (by decide +kernel))⟩
  · exact ⟨1847, bounded_of_cycle _ _ 3 1 1847 (by norm_num) (by decide +kernel) (allLe_spec _ 1847 _ _ (by decide +kernel))⟩
  · exact ⟨653, bounded_of_cycle _ _ 0 1 653 (by norm_num) (by decide +kernel) (allLe_spec _ 653 _ _ (by decide +kernel))⟩
  · exact ⟨911, bounded_of_cycle _ _ 2 1 911 (by norm_num) (by decide +kernel) (allLe_spec _ 911 _ _ (by decide +kernel))⟩
  · exact ⟨2687, bounded_of_cycle _ _ 4 1 2687 (by norm_num) (by decide +kernel) (allLe_spec _ 2687 _ _ (by decide +kernel))⟩
  · exact ⟨659, bounded_of_cycle _ _ 0 1 659 (by norm_num) (by decide +kernel) (allLe_spec _ 659 _ _ (by decide +kernel))⟩
  · exact ⟨661, bounded_of_cycle _ _ 0 1 661 (by norm_num) (by decide +kernel) (allLe_spec _ 661 _ _ (by decide +kernel))⟩
  · exact ⟨1487, bounded_of_cycle _ _ 4 1 1487 (by norm_num) (by decide +kernel) (allLe_spec _ 1487 _ _ (by decide +kernel))⟩
  · exact ⟨1103, bounded_of_cycle _ _ 2 1 1103 (by norm_num) (by decide +kernel) (allLe_spec _ 1103 _ _ (by decide +kernel))⟩
  · exact ⟨719, bounded_of_cycle _ _ 1 1 719 (by norm_num) (by decide +kernel) (allLe_spec _ 719 _ _ (by decide +kernel))⟩
  · exact ⟨1487, bounded_of_cycle _ _ 4 1 1487 (by norm_num) (by decide +kernel) (allLe_spec _ 1487 _ _ (by decide +kernel))⟩
  · exact ⟨743, bounded_of_cycle _ _ 1 1 743 (by norm_num) (by decide +kernel) (allLe_spec _ 743 _ _ (by decide +kernel))⟩
  · exact ⟨673, bounded_of_cycle _ _ 0 1 673 (by norm_num) (by decide +kernel) (allLe_spec _ 673 _ _ (by decide +kernel))⟩
  · exact ⟨2039, bounded_of_cycle _ _ 3 1 2039 (by norm_num) (by decide +kernel) (allLe_spec _ 2039 _ _ (by decide +kernel))⟩
  · exact ⟨677, bounded_of_cycle _ _ 0 1 677 (by norm_num) (by decide +kernel) (allLe_spec _ 677 _ _ (by decide +kernel))⟩
  · exact ⟨1319, bounded_of_cycle _ _ 3 1 1319 (by norm_num) (by decide +kernel) (allLe_spec _ 1319 _ _ (by decide +kernel))⟩
  · exact ⟨911, bounded_of_cycle _ _ 1 1 911 (by norm_num) (by decide +kernel) (allLe_spec _ 911 _ _ (by decide +kernel))⟩
  · exact ⟨683, bounded_of_cycle _ _ 0 1 683 (by norm_num) (by decide +kernel) (allLe_spec _ 683 _ _ (by decide +kernel))⟩
  · exact ⟨827, bounded_of_cycle _ _ 1 1 827 (by norm_num) (by decide +kernel) (allLe_spec _ 827 _ _ (by decide +kernel))⟩
  · exact ⟨919, bounded_of_cycle _ _ 1 1 919 (by norm_num) (by decide +kernel) (allLe_spec _ 919 _ _ (by decide +kernel))⟩
  · exact ⟨911, bounded_of_cycle _ _ 2 1 911 (by norm_num) (by decide +kernel) (allLe_spec _ 911 _ _ (by decide +kernel))⟩
  · exact ⟨691, bounded_of_cycle _ _ 0 1 691 (by norm_num) (by decide +kernel) (allLe_spec _ 691 _ _ (by decide +kernel))⟩
  · exact ⟨1319, bounded_of_cycle _ _ 2 1 1319 (by norm_num) (by decide +kernel) (allLe_spec _ 1319 _ _ (by decide +kernel))⟩
  · exact ⟨839, bounded_of_cycle _ _ 1 1 839 (by norm_num) (by decide +kernel) (allLe_spec _ 839 _ _ (by decide +kernel))⟩
  · exact ⟨911, bounded_of_cycle _ _ 2 1 911 (by norm_num) (by decide +kernel) (allLe_spec _ 911 _ _ (by decide +kernel))⟩
  · exact ⟨1823, bounded_of_cycle _ _ 3 1 1823 (by norm_num) (by decide +kernel) (allLe_spec _ 1823 _ _ (by decide +kernel))⟩
  · exact ⟨701, bounded_of_cycle _ _ 0 1 701 (by norm_num) (by decide +kernel) (allLe_spec _ 701 _ _ (by decide +kernel))⟩
  · exact ⟨1151, bounded_of_cycle _ _ 2 1 1151 (by norm_num) (by decide +kernel) (allLe_spec _ 1151 _ _ (by decide +kernel))⟩
  · exact ⟨1151, bounded_of_cycle _ _ 1 1 1151 (by norm_num) (by decide +kernel) (allLe_spec _ 1151 _ _ (by decide +kernel))⟩
  · exact ⟨983, bounded_of_cycle _ _ 2 1 983 (by norm_num) (by decide +kernel) (allLe_spec _ 983 _ _ (by decide +kernel))⟩
  · exact ⟨709, bounded_of_cycle _ _ 0 1 709 (by norm_num) (by decide +kernel) (allLe_spec _ 709 _ _ (by decide +kernel))⟩
  · exact ⟨1039, bounded_of_cycle _ _ 1 1 1039 (by norm_num) (by decide +kernel) (allLe_spec _ 1039 _ _ (by decide +kernel))⟩
  · exact ⟨839, bounded_of_cycle _ _ 2 1 839 (by norm_num) (by decide +kernel) (allLe_spec _ 839 _ _ (by decide +kernel))⟩
  · exact ⟨1487, bounded_of_cycle _ _ 4 1 1487 (by norm_num) (by decide +kernel) (allLe_spec _ 1487 _ _ (by decide +kernel))⟩
  · exact ⟨1103, bounded_of_cycle _ _ 2 1 1103 (by norm_num) (by decide +kernel) (allLe_spec _ 1103 _ _ (by decide +kernel))⟩
  · exact ⟨719, bounded_of_cycle _ _ 0 1 719 (by norm_num) (by decide +kernel) (allLe_spec _ 719 _ _ (by decide +kernel))⟩
  · exact ⟨1223, bounded_of_cycle _ _ 3 1 1223 (by norm_num) (by decide +kernel) (allLe_spec _ 1223 _ _ (by decide +kernel))⟩
  · exact ⟨967, bounded_of_cycle _ _ 1 1 967 (by norm_num) (by decide +kernel) (allLe_spec _ 967 _ _ (by decide +kernel))⟩
  · exact ⟨929, bounded_of_cycle _ _ 1 1 929 (by norm_num) (by decide +kernel) (allLe_spec _ 929 _ _ (by decide +kernel))⟩
  · exact ⟨727, bounded_of_cycle _ _ 0 1 727 (by norm_num) (by decide +kernel) (allLe_spec _ 727 _ _ (by decide +kernel))⟩
  · exact (h4 ⟨27, by norm_num⟩).elim
  · exact ⟨911, bounded_of_cycle _ _ 2 1 911 (by norm_num) (by decide +kernel) (allLe_spec _ 911 _ _ (by decide +kernel))⟩
  · exact ⟨733, bounded_of_cycle _ _ 0 1 733 (by norm_num) (by decide +kernel) (allLe_spec _ 733 _ _ (by decide +kernel))⟩
  · exact ⟨1367, bounded_of_cycle _ _ 1 1 1367 (by norm_num) (by decide +kernel) (allLe_spec _ 1367 _ _ (by decide +kernel))⟩
  · exact ⟨983, bounded_of_cycle _ _ 2 1 983 (by norm_num) (by decide +kernel) (allLe_spec _ 983 _ _ (by decide +kernel))⟩
  · exact ⟨739, bounded_of_cycle _ _ 0 1 739 (by norm_num) (by decide +kernel) (allLe_spec _ 739 _ _ (by decide +kernel))⟩
  · exact ⟨2687, bounded_of_cycle _ _ 4 1 2687 (by norm_num) (by decide +kernel) (allLe_spec _ 2687 _ _ (by decide +kernel))⟩
  · exact ⟨743, bounded_of_cycle _ _ 0 1 743 (by norm_num) (by decide +kernel) (allLe_spec _ 743 _ _ (by decide +kernel))⟩
  · exact ⟨1103, bounded_of_cycle _ _ 3 1 1103 (by norm_num) (by decide +kernel) (allLe_spec _ 1103 _ _ (by decide +kernel))⟩
  · exact ⟨1091, bounded_of_cycle _ _ 1 1 1091 (by norm_num) (by decide +kernel) (allLe_spec _ 1091 _ _ (by decide +kernel))⟩
  · exact ⟨863, bounded_of_cycle _ _ 1 1 863 (by norm_num) (by decide +kernel) (allLe_spec _ 863 _ _ (by decide +kernel))⟩
  · exact ⟨751, bounded_of_cycle _ _ 0 1 751 (by norm_num) (by decide +kernel) (allLe_spec _ 751 _ _ (by decide +kernel))⟩
  · exact ⟨1487, bounded_of_cycle _ _ 4 1 1487 (by norm_num) (by decide +kernel) (allLe_spec _ 1487 _ _ (by decide +kernel))⟩
  · exact ⟨911, bounded_of_cycle _ _ 1 1 911 (by norm_num) (by decide +kernel) (allLe_spec _ 911 _ _ (by decide +kernel))⟩
  · exact ⟨757, bounded_of_cycle _ _ 0 1 757 (by norm_num) (by decide +kernel) (allLe_spec _ 757 _ _ (by decide +kernel))⟩
  · exact ⟨1151, bounded_of_cycle _ _ 1 1 1151 (by norm_num) (by decide +kernel) (allLe_spec _ 1151 _ _ (by decide +kernel))⟩
  · exact ⟨761, bounded_of_cycle _ _ 0 1 761 (by norm_num) (by decide +kernel) (allLe_spec _ 761 _ _ (by decide +kernel))⟩
  · exact ⟨1487, bounded_of_cycle _ _ 3 1 1487 (by norm_num) (by decide +kernel) (allLe_spec _ 1487 _ _ (by decide +kernel))⟩
  · exact ⟨1487, bounded_of_cycle _ _ 2 1 1487 (by norm_num) (by decide +kernel) (allLe_spec _ 1487 _ _ (by decide +kernel))⟩
  · exact ⟨839, bounded_of_cycle _ _ 1 1 839 (by norm_num) (by decide +kernel) (allLe_spec _ 839 _ _ (by decide +kernel))⟩
  · exact ⟨769, bounded_of_cycle _ _ 0 1 769 (by norm_num) (by decide +kernel) (allLe_spec _ 769 _ _ (by decide +kernel))⟩
  · exact ⟨1031, bounded_of_cycle _ _ 1 1 1031 (by norm_num) (by decide +kernel) (allLe_spec _ 1031 _ _ (by decide +kernel))⟩
  · exact ⟨773, bounded_of_cycle _ _ 0 1 773 (by norm_num) (by decide +kernel) (allLe_spec _ 773 _ _ (by decide +kernel))⟩
  · exact ⟨991, bounded_of_cycle _ _ 1 1 991 (by norm_num) (by decide +kernel) (allLe_spec _ 991 _ _ (by decide +kernel))⟩
  · exact ⟨3119, bounded_of_cycle _ _ 5 1 3119 (by norm_num) (by decide +kernel) (allLe_spec _ 3119 _ _ (by decide +kernel))⟩
  · exact ⟨839, bounded_of_cycle _ _ 1 1 839 (by norm_num) (by decide +kernel) (allLe_spec _ 839 _ _ (by decide +kernel))⟩
  · exact ⟨863, bounded_of_cycle _ _ 1 1 863 (by norm_num) (by decide +kernel) (allLe_spec _ 863 _ _ (by decide +kernel))⟩
  · exact ⟨1319, bounded_of_cycle _ _ 2 1 1319 (by norm_num) (by decide +kernel) (allLe_spec _ 1319 _ _ (by decide +kernel))⟩
  · exact ⟨947, bounded_of_cycle _ _ 1 1 947 (by norm_num) (by decide +kernel) (allLe_spec _ 947 _ _ (by decide +kernel))⟩
  · exact ⟨787, bounded_of_cycle _ _ 0 1 787 (by norm_num) (by decide +kernel) (allLe_spec _ 787 _ _ (by decide +kernel))⟩
  · exact ⟨1439, bounded_of_cycle _ _ 4 1 1439 (by norm_num) (by decide +kernel) (allLe_spec _ 1439 _ _ (by decide +kernel))⟩
  · exact ⟨911, bounded_of_cycle _ _ 1 1 911 (by norm_num) (by decide +kernel) (allLe_spec _ 911 _ _ (by decide +kernel))⟩
  · exact ⟨2063, bounded_of_cycle _ _ 5 1 2063 (by norm_num) (by decide +kernel) (allLe_spec _ 2063 _ _ (by decide +kernel))⟩
  · exact ⟨1823, bounded_of_cycle _ _ 2 1 1823 (by norm_num) (by decide +kernel) (allLe_spec _ 1823 _ _ (by decide +kernel))⟩
  · exact ⟨797, bounded_of_cycle _ _ 0 1 797 (by norm_num) (by decide +kernel) (allLe_spec _ 797 _ _ (by decide +kernel))⟩
  · exact ⟨863, bounded_of_cycle _ _ 1 1 863 (by norm_num) (by decide +kernel) (allLe_spec _ 863 _ _ (by decide +kernel))⟩
  · exact ⟨1439, bounded_of_cycle _ _ 3 1 1439 (by norm_num) (by decide +kernel) (allLe_spec _ 1439 _ _ (by decide +kernel))⟩
  · exact ⟨887, bounded_of_cycle _ _ 1 1 887 (by norm_num) (by decide +kernel) (allLe_spec _ 887 _ _ (by decide +kernel))⟩
  · exact ⟨1151, bounded_of_cycle _ _ 1 1 1151 (by norm_num) (by decide +kernel) (allLe_spec _ 1151 _ _ (by decide +kernel))⟩
  · exact ⟨1487, bounded_of_cycle _ _ 3 1 1487 (by norm_num) (by decide +kernel) (allLe_spec _ 1487 _ _ (by decide +kernel))⟩
  · exact ⟨809, bounded_of_cycle _ _ 0 1 809 (by norm_num) (by decide +kernel) (allLe_spec _ 809 _ _ (by decide +kernel))⟩
  · exact ⟨811, bounded_of_cycle _ _ 0 1 811 (by norm_num) (by decide +kernel) (allLe_spec _ 811 _ _ (by decide +kernel))⟩
