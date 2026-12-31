import OMAReductions.R_oeis_a323417_R1_H2_R1
import Mathlib

-- Step oeis-a323417.R1.H2.R1.H1
-- Credit: @neurofoo
-- Source: https://oeis.org/A323417
-- The parent proves H1 as synchronize and credits the prefix-sum and
-- adjacent-start ideas of @vick33 and @Loungeless. Its prefixBalance
-- proof is generalized below to an arbitrary terminal value.
-- Credit: @Zihanbubu
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402609

namespace PrimeShift323417

open OMA.S_oeis_a323417 Finset

/-- A displacement d persists over any interval on which the upper
trajectory avoids [0,d). A disagreement of branches would put it there. -/
lemma shift (u v d s : ℕ) (start : traj u s = traj v s + d)
    (t : ℕ) (hst : s ≤ t)
    (safe : ∀ i, s < i → i ≤ t → d ≤ traj u i) :
    traj u t = traj v t + d := by
  induction t, hst using Nat.le_induction with
  | base => exact start
  | succ t ht ih =>
    have e := ih (fun i hi hi' => safe i hi (by omega))
    have h := safe (t+1) (by omega) le_rfl
    rw [traj, e] at h
    rw [traj, traj, e]
    split_ifs at * <;> omega

/-- The running minimum of the upper trajectory is the exact width
of the interval of starts below it that move in parallel. -/
lemma interval_iff (n d k : ℕ) :
    (∀ i ≤ k, d ≤ traj (n+d) i) ↔
      ∀ b ≤ d, ∀ i ≤ k, traj (n+b) i = traj n i + b := by
  constructor
  · intro h b hb i hi
    have h₁ := shift (n+d) n d 0 rfl i (Nat.zero_le _)
      (fun j _ hj => h j (hj.trans hi))
    have h₂ := shift (n+d) (n+b) (d-b) 0
      (by simp only [traj]; omega) i (Nat.zero_le _)
      (fun j _ hj => le_trans (Nat.sub_le d b) (h j (hj.trans hi)))
    omega
  · intro h i hi
    rw [h d le_rfl i hi]
    omega

private lemma prefixBalance (d k j : ℕ) (hj : j ≤ k) :
    traj ((∑ i ∈ range k, Nat.nth Nat.Prime i) + d) j +
      (∑ i ∈ range j, Nat.nth Nat.Prime i) = (∑ i ∈ range k, Nat.nth Nat.Prime i) + d := by
  induction j with
  | zero => simp [traj]
  | succ j ih =>
    have h := ih (by omega)
    have le : ∑ i ∈ range (j+1), Nat.nth Nat.Prime i ≤
        ∑ i ∈ range k, Nat.nth Nat.Prime i :=
      sum_le_sum_of_subset (range_mono hj)
    rw [sum_range_succ] at le
    rw [sum_range_succ, traj, if_neg (by omega)]
    omega

lemma at_prefix (d k : ℕ) :
    traj ((∑ i ∈ range k, Nat.nth Nat.Prime i) + d) k = d := by
  have := prefixBalance d k k le_rfl
  omega

/-- When the lower start hits zero, the entire interval synchronizes
with the corresponding interval above the prime prefix sum. -/
lemma synchronize_interval (n d k : ℕ) (hk : traj n k = 0)
    (h : ∀ i ≤ k, d ≤ traj (n+d) i) :
    ∀ b ≤ d, ∀ j ≥ k,
      traj (n+b) j = traj ((∑ i ∈ range k, Nat.nth Nat.Prime i) + b) j := by
  intro b hb j hj
  have e := (interval_iff n d k).mp h b hb k le_rfl
  have p := at_prefix b k
  exact shift (n+b) ((∑ i ∈ range k, Nat.nth Nat.Prime i) + b) 0 k
    (by omega) j hj (fun _ _ _ => Nat.zero_le _)

/-- Even an eventual version of the sibling hitting condition suffices.
At a minimum of an arbitrary tail, translate the entire future down
until the minimum becomes one. A later zero would contradict minimality. -/
lemma eventual_suffices (K : ℕ)
    (hits : ∀ k > K, ∃ j > k, traj ((∑ i ∈ range k, Nat.nth Nat.Prime i) + 1) j = 0)
    (n : ℕ) : ∃ j > 0, traj n j = 0 := by
  classical
  have ex : ∃ m : ℕ, ∃ i > K, traj n i = m := ⟨_, K+1, by omega, rfl⟩
  obtain ⟨k, hk, he⟩ := Nat.find_spec ex
  have low (i : ℕ) (hi : K < i) : traj n k ≤ traj n i := by
    rw [he]
    exact Nat.find_min' ex ⟨i, hi, rfl⟩
  by_cases hz : traj n k = 0
  · exact ⟨k, by omega, hz⟩
  obtain ⟨j, hj, hj0⟩ := hits k hk
  have p := at_prefix 1 k
  have e := shift n ((∑ i ∈ range k, Nat.nth Nat.Prime i) + 1) (traj n k - 1) k
    (by omega) j hj.le (fun i hi _ => le_trans (Nat.sub_le _ _) (low i (hk.trans hi)))
  have := low j (hk.trans hj)
  omega

end PrimeShift323417

open OMA.S_oeis_a323417

theorem OMA.solution : OMA.R_oeis_a323417_R1_H2_R1.H1 := by
  intro n k hk
  by_cases hit : ∃ j, 0 < j ∧ j ≤ k ∧ traj (n+1) j = 0
  · exact Or.inl hit
  have h (i : ℕ) (hi : i ≤ k) : 1 ≤ traj (n+1) i := by
    by_cases h0 : i = 0
    · simp [h0, traj]
    have hn : traj (n+1) i ≠ 0 := fun e => hit ⟨i, by omega, hi, e⟩
    omega
  exact Or.inr (PrimeShift323417.synchronize_interval n 1 k hk h 1 le_rfl)
