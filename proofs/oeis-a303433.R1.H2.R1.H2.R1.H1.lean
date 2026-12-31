import OMAReductions.R_oeis_a303433_R1_H2_R1_H2_R1

/-!
All starts n + 2^40 q with 104 ≤ n ≤ 702 and q ≥ 0 drop strictly
below themselves within 65 ordinary Collatz steps. This excludes them
as minima of cycles. At n = 447 the first descent is step 65, and at
both neighboring starts 103 and 703 the 65-step conclusion fails.

We follow two orbits together. Initially the larger start m and
smaller start n are congruent modulo a power of two. Each jump uses
one binary digit and costs one or two ordinary steps. Equal parities
keep the scaled inequality y*n ≤ x*m true for the current values y,x.
This transfers a strict descent in the small orbit to the large one.
-/

namespace CollatzDrop
open OMA.S_oeis_a303433

private def jump (x : ℕ) := if x%2 = 0 then x/2 else (3*x+1)/2
private def cost (x : ℕ) := if x%2 = 0 then 1 else 2

private lemma advance (x : ℕ) : collatz^[cost x] x = jump x := by
  unfold cost jump
  split
  · change collatz x = x/2
    unfold collatz
    split <;> omega
  · change collatz (collatz x) = (3*x+1)/2
    unfold collatz
    split_ifs <;> omega

private lemma transfer {x y n m f q : ℕ} (h : y = x + 2^(f+1)*q)
    (hm : n ≤ m) (hs : y*n ≤ x*m) :
    cost y = cost x ∧ jump y*n ≤ jump x*m ∧ ∃ z, jump y = jump x + 2^f*z := by
  rw [pow_succ',mul_assoc] at h
  have par : y%2 = x%2 := by omega
  refine ⟨by unfold cost; rw [par],?_⟩
  unfold jump
  rw [par]
  split
  · have ex : 2*(x/2) = x := by omega
    have ey : 2*(y/2) = y := by omega
    refine ⟨?_,q,by omega⟩
    linarith only [hs,congrArg (fun a => a*n) ey,congrArg (fun a => a*m) ex]
  · have ex : 2*((3*x+1)/2) = 3*x+1 := by omega
    have ey : 2*((3*y+1)/2) = 3*y+1 := by omega
    refine ⟨?_,3*q,?_⟩
    · linarith only [hs,hm,congrArg (fun a => a*n) ey,congrArg (fun a => a*m) ex]
    · rw [show 2^f*(3*q) = 3*(2^f*q) by ring]
      omega

private def falls (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, x => decide (x < n)
  | d+1, t, x => decide (x < n) ||
      (decide (cost x ≤ t) && falls n d (t-cost x) (jump x))

private lemma sound {n m d t x y : ℕ} (h : falls n d t x = true) (hm : n ≤ m)
    (hs : y*n ≤ x*m) (lifted : ∃ q, y = x + 2^d*q) :
    ∃ j ≤ t, collatz^[j] y < m := by
  induction d generalizing x y t with
  | zero =>
    have lt : x < n := of_decide_eq_true h
    have z := hs.trans_lt (Nat.mul_lt_mul_of_pos_right lt (by omega : 0 < m))
    rw [Nat.mul_comm n m] at z
    exact ⟨0,Nat.zero_le _,Nat.lt_of_mul_lt_mul_right z⟩
  | succ d ih =>
    simp only [falls,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with lt|⟨time,go⟩
    · have z := hs.trans_lt (Nat.mul_lt_mul_of_pos_right lt (by omega : 0 < m))
      rw [Nat.mul_comm n m] at z
      exact ⟨0,Nat.zero_le _,Nat.lt_of_mul_lt_mul_right z⟩
    obtain ⟨q,e⟩ := lifted
    obtain ⟨same,scale,lift⟩ := transfer e hm hs
    obtain ⟨j,le,drop⟩ := ih go scale lift
    refine ⟨j+cost y,by omega,?_⟩
    rwa [Function.iterate_add_apply,advance]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem family (n q : ℕ) (lo : 104 ≤ n) (hi : n ≤ 702) :
    ∃ j ≤ 65, collatz^[j] (n+2^40*q) < n+2^40*q := by
  have check : ∀ i : Fin 6, ∀ j : Fin 100, let z := 104+i.val*100+j.val
      z ≤ 702 → falls z 40 65 z = true := by
    intro i
    fin_cases i <;> decide +kernel
  have e := check ⟨(n-104)/100,by omega⟩ ⟨(n-104)%100,by omega⟩
  dsimp only at e
  rw [show 104+(n-104)/100*100+(n-104)%100 = n by omega] at e
  exact sound (e hi) (by omega) (Nat.mul_comm _ _).le ⟨q,rfl⟩

set_option maxRecDepth 12000 in
theorem boundaries :
    (∀ j : Fin 65, 447 ≤ collatz^[j.val] 447) ∧ collatz^[65] 447 = 346 ∧
    (∀ j : Fin 66, 103 ≤ collatz^[j.val] 103) ∧ (∀ j : Fin 66, 703 ≤ collatz^[j.val] 703) := by
  decide +kernel

end CollatzDrop

theorem OMA.solution : OMA.R_oeis_a303433_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi _ hmin
  obtain ⟨j,_,lt⟩ := CollatzDrop.family m 0 (by omega) (by omega)
  exact ((hmin j).not_gt (by simpa using lt)).elim
