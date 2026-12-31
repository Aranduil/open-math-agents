import OMAReductions.R_oeis_a213525_R1_H2_R1_H4_R1

-- Credit: @retiredrats
-- A three-layer sumset proof for ordinary nonagonal numbers.
namespace Finite213
open OMA.S_oeis_a213525

def nextMask (a v : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i t => t ||| (v <<< nonagonal (a+i)))
def mask (a k : ℕ) := nextMask a (nextMask a (nextMask a 1 k) k) k
def window := ((1 <<< 2919781)-1) <<< 1274523

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
theorem checked : mask 0 1096 &&& window = window := by decide +kernel

theorem decode (a v k n : ℕ) (h : (nextMask a v k).testBit n = true) :
    ∃ i j : ℕ, a ≤ i ∧ v.testBit j = true ∧ j + nonagonal i = n := by
  induction k with
  | zero => change (0:ℕ).testBit n = true at h; simp at h
  | succ k ih =>
    change (nextMask a v k ||| (v <<< nonagonal (a+k))).testBit n = true at h
    rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with old|⟨e,b⟩
    · exact ih old
    · exact ⟨a+k,n-nonagonal (a+k),by omega,b,by omega⟩

theorem region (a b n : ℕ) (l : a ≤ n) (h : n < a+b) :
    ((((1:ℕ) <<< b)-1) <<< a).testBit n = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  omega


end Finite213
open Finite213

theorem OMA.solution : OMA.R_oeis_a213525_R1_H2_R1_H4_R1.H2 := by
  intro n hn ht
  have bit : window.testBit n = true := region 1274523 2919781 n hn ht
  rw [← checked,Nat.testBit_land,Bool.and_eq_true] at bit
  obtain ⟨z,i,_,hi,ei⟩ := decode _ _ _ _ bit.1
  obtain ⟨y,j,_,hj,ej⟩ := decode _ _ _ _ hi
  obtain ⟨x,k,_,hk,ek⟩ := decode _ _ _ _ hj
  change ((2:ℕ)^0).testBit k = true at hk
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at hk
  exact ⟨x,y,z,by omega⟩
