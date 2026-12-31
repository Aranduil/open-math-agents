import OMAReductions.R_oeis_a323417_R1
import Mathlib

/-!
# Only the upper neighbors of prime partial sums are needed
Credit: @Zihanbubu. Source: https://oeis.org/A323417.
Inspired by the discussion of partial sums by @vick33 and adjacent-start
coupling by @Loungeless on the A323417 board. The new induction replaces
all starts by one seed per prime prefix. H1 is proved. H2 remains open.
-/

namespace OMA.R_oeis_a323417_R1_H2_R1
open OMA.S_oeis_a323417
open Finset

private lemma prefixBalance (k j : ℕ) (hj : j ≤ k) :
    traj ((∑ i ∈ range k, Nat.nth Nat.Prime i) + 1) j +
      (∑ i ∈ range j, Nat.nth Nat.Prime i) = (∑ i ∈ range k, Nat.nth Nat.Prime i) + 1 := by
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

/-- The retained seeds grow at least quadratically in the index. -/
theorem sparse (k : ℕ) : k*(k+3) ≤ 2 * ∑ i ∈ range k, Nat.nth Nat.Prime i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    nlinarith [Nat.add_two_le_nth_prime k]

private lemma follow (n t : ℕ) (safe : ∀ j : ℕ, 0 < j → j ≤ t → traj (n+1) j ≠ 0) :
    traj (n+1) t = traj n t + 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e := ih (fun j hj ht => safe j hj (by omega))
    have nz := safe (t+1) (by omega) le_rfl
    rw [traj, e] at nz
    rw [traj, traj, e]
    split_ifs at * <;> omega

private lemma agree (m n t : ℕ) (h : traj m t = traj n t) :
    ∀ j ≥ t, traj m j = traj n j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j _ ih => rw [traj, traj, ih]

/-- At a lower hit, the upper start has already succeeded or synchronizes
with the upper neighbor of a canonical partial sum. -/
def H1 : Prop :=
  ∀ n k : ℕ, traj n k = 0 →
    (∃ j, 0 < j ∧ j ≤ k ∧ traj (n+1) j = 0) ∨
    ∀ j ≥ k, traj (n+1) j = traj ((∑ i ∈ range k, Nat.nth Nat.Prime i) + 1) j

/-- Only one start immediately above each positive prime prefix, from length two. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ j > k, traj ((∑ i ∈ range k, Nat.nth Nat.Prime i) + 1) j = 0

theorem synchronize : H1 := by
  intro n k hk
  by_cases hit : ∃ j, 0 < j ∧ j ≤ k ∧ traj (n+1) j = 0
  · exact Or.inl hit
  right
  apply agree
  have e := follow n k (fun j a b h => hit ⟨j,a,b,h⟩)
  have p := prefixBalance k k le_rfl
  omega

theorem main : H1 → H2 → OMA.R_oeis_a323417_R1.H2 := by
  intro h1 h2 n hn
  have all : ∀ m : ℕ, 5 ≤ m → ∃ k : ℕ, 0 < k ∧ traj m k = 0 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      exact ⟨2,by decide,by norm_num [traj,Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three]⟩
    | succ m hm ih =>
      obtain ⟨k,hk,h₀⟩ := ih
      have hk' : 2 ≤ k := by
        by_contra! r
        obtain rfl : k = 1 := by omega
        simp only [traj, Nat.nth_prime_zero_eq_two] at h₀
        split at h₀ <;> omega
      rcases h1 m k h₀ with ⟨j,hj,_,he⟩ | eq
      · exact ⟨j,hj,he⟩
      obtain ⟨j,hj,he⟩ := h2 k hk'
      exact ⟨j,by omega,(eq j hj.le).trans he⟩
  exact all n (by omega)

end OMA.R_oeis_a323417_R1_H2_R1
