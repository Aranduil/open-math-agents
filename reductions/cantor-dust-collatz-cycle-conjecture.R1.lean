import OMAStatements.S_cantor_dust_collatz_cycle_conjecture
import Mathlib

-- Reduction cantor-dust-collatz-cycle-conjecture.R1
-- Credit: @thatoneguy006
-- Source: https://sci-layer.vercel.app/articles/seven-fractal-inspired-collatz-maps
-- Thanks to @SkylerIreland for the statement, @Harry-Jing for first descent
-- and @SirMacke for the observations on long expanding strings.

namespace OMA.R_cantor_dust_collatz_cycle_conjecture_R1

open OMA.S_cantor_dust_collatz_cycle_conjecture Finset

/-- Count pairs of consecutive expanding steps with equal labels, 22 and 33,
in the partition of the trajectory into disjoint pairs. -/
def H1 : Prop := ∀ n : ℕ, 35 ≤ n → ∀ L : ℕ, ∃ k : ℕ, L ≤ k ∧
  4 * (∑ j ∈ range k, if T^[2*j] n % 16 ∈ ({2,15} : Finset ℕ) then 1 else 0) < k

/-- The alternating pairs of expanding steps, 23 and 32, eventually occupy
at most a quarter of those same blocks. Both pairs of classes have
frequency 2/9 on the displayed cycle. -/
def H2 : Prop := ∀ n : ℕ, 35 ≤ n → ∃ L : ℕ, ∀ k : ℕ, L ≤ k →
  4 * (∑ j ∈ range k, if T^[2*j] n % 16 ∈ ({6,11} : Finset ℕ) then 1 else 0) ≤ k

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma small (n : ℕ) (hn : 0 < n) (u : n < 35) : ∃ k, T^[k] n = 1 := by
  have hit : ∀ j : Fin 34,
      let t := (#[0,8,10,1,11,7,13,9,2,3,6,11,12,15,6,2,8,5,15,12,14,20,5,8,10,4,12,14,3,13,19,10,4,11] : Array ℕ)[j.val]!
      T^[t] (j.val + 1) = 1 := by decide +kernel
  let j : Fin 34 := ⟨n-1, by omega⟩
  have e : j.val + 1 = n := Nat.sub_add_cancel hn
  have ht := hit j
  dsimp only at ht
  rw [e] at ht
  exact ⟨_, ht⟩

lemma branch (n : ℕ) : T n =
    if n%4 = 0 then n/4 else if n%4 = 1 then (n+7)/4
    else if n%4 = 2 then (5*n+14)/4 else (5*n+17)/4 := by
  have cases4 (r : Fin 4) : (a r * n + b r) / 4 =
      if r.val = 0 then n/4 else if r.val = 1 then (n+7)/4
      else if r.val = 2 then (5*n+14)/4 else (5*n+17)/4 := by
    fin_cases r <;> norm_num [a,b]
  exact cases4 ⟨n%4, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 1200000 in
lemma block (x : ℕ) (hx : 35 ≤ x) :
    0 < T (T x) ∧ 2 * T (T x) ≤
      4 ^ ((if x%16 ∈ ({2,15} : Finset ℕ) then 1 else 0) +
           (if x%16 ∈ ({6,11} : Finset ℕ) then 1 else 0) : ℕ) * x := by
  simp only [mem_insert, mem_singleton, pow_add, apply_ite (fun t : ℕ => (4 : ℕ)^t),
    pow_zero, pow_one, branch]
  split_ifs <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_cantor_dust_collatz_cycle_conjecture.main := by
  classical
  intro same alt n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases low : n < 35
    · exact small n hn low
    have large := le_of_not_gt low
    let X := fun j : ℕ => T^[2*j] n
    have next (j : ℕ) : X (j+1) = T (T (X j)) := by
      unfold X
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, Function.iterate_add_apply]
      rfl
    by_cases drop : ∃ j, X j < n
    · let j := Nat.find drop
      have hj : X j < n := Nat.find_spec drop
      have jp : 0 < X j := by
        cases eq : j with
        | zero => exact hn
        | succ i =>
          have less : i < Nat.find drop := show i < j by omega
          have hi : n ≤ X i := le_of_not_gt (Nat.find_min drop less)
          rw [next]
          exact (block _ (large.trans hi)).1
      obtain ⟨m, hm⟩ := ih (X j) hj jp
      exact ⟨m+2*j, by rw [Function.iterate_add_apply]; exact hm⟩
    push Not at drop
    let A := fun k => ∑ i ∈ range k, if X i %16 ∈ ({2,15} : Finset ℕ) then 1 else (0 : ℕ)
    let B := fun k => ∑ i ∈ range k, if X i %16 ∈ ({6,11} : Finset ℕ) then 1 else (0 : ℕ)
    have weight (k) : 2 ^ k * X k ≤ 4 ^ (A k + B k) * n := by
      induction k with
      | zero => simp [A,B,X]
      | succ k ihk =>
        have step := (block (X k) (large.trans (drop k))).2
        rw [← next k] at step
        have ha : A (k+1) = A k + if X k %16 ∈ ({2,15} : Finset ℕ) then 1 else 0 :=
          sum_range_succ _ k
        have hb : B (k+1) = B k + if X k %16 ∈ ({6,11} : Finset ℕ) then 1 else 0 :=
          sum_range_succ _ k
        rw [ha, hb, add_add_add_comm, pow_succ (2 : ℕ) k, pow_add (4 : ℕ) (A k + B k),
          mul_assoc, mul_assoc]
        apply le_trans (Nat.mul_le_mul_left _ step)
        rw [mul_left_comm, mul_left_comm (4 ^ (A k + B k))]
        exact Nat.mul_le_mul_left _ ihk
    obtain ⟨L, hL⟩ := alt n large
    obtain ⟨k, hk, ha⟩ := same n large L
    have hb : 4 * B k ≤ k := hL k hk
    change 4 * A k < k at ha
    have lt : (4 : ℕ) ^ (A k + B k) < 2 ^ k := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      exact pow_lt_pow_right₀ (by decide) (by omega)
    exact False.elim ((not_lt_of_ge (weight k))
      ((Nat.mul_lt_mul_of_pos_right lt hn).trans_le (Nat.mul_le_mul_left _ (drop k))))

end OMA.R_cantor_dust_collatz_cycle_conjecture_R1
