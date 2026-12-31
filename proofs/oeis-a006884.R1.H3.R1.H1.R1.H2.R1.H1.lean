import OMAReductions.R_oeis_a006884_R1_H3_R1_H1_R1_H2_R1

/-!
The quotient filter in this step would already exclude the entire window.
Here we prove the stronger unfiltered result for every 1 <= n <= 133072.
Following @loopstudioapp's R1, induct on the starting value. It suffices
to verify a strict drop in at most 220 ordinary Collatz steps. There are
no stored trajectories and the proof needs no estimate on their peaks.
-/

namespace CollatzFirstDrop
open OMA.S_oeis_a006884

private def drops (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < n)
  | k+1, x => if x < n then true else drops n k (collatz x)

private theorem below (n k x : ℕ) (h : drops n k x = true) (hx : 0 < x) :
    ∃ j ≤ k, 0 < collatz^[j] x ∧ collatz^[j] x < n := by
  induction k generalizing x with
  | zero =>
    rw [drops,decide_eq_true_eq] at h
    exact ⟨0,le_rfl,hx,h⟩
  | succ k ih =>
    rw [drops] at h
    split at h
    · exact ⟨0,Nat.zero_le _,hx,by simpa using ‹x < n›⟩
    · have hy : 0 < collatz x := by unfold collatz; split <;> omega
      obtain ⟨j,hj,ha,hb⟩ := ih _ h hy
      exact ⟨j+1,by omega,by rw [Function.iterate_succ_apply]; exact ⟨ha,hb⟩⟩

private def checkAll (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | m+1 => p m && checkAll p m

private lemma checked {p : ℕ → Bool} {m : ℕ} (h : checkAll p m = true)
    {i : ℕ} (hi : i < m) : p i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [checkAll,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · exact h.1
    · exact ih h.2 hl

private def block (b : ℕ) : Bool :=
  checkAll (fun i => let n := b*2048+i+2
                     drops n 220 n) 2048

theorem from_blocks (hs : ∀ b : Fin 65, block b.val = true) (n : ℕ)
    (hp : 1 ≤ n) (hi : n ≤ 133072) : ∃ k : ℕ, collatz^[k] n = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n = 1
    · exact ⟨0,h⟩
    have ok : drops n 220 n = true := by
      have hb := hs ⟨(n-2)/2048,by omega⟩
      unfold block at hb
      have H := checked hb (Nat.mod_lt (n-2) (by decide : 0 < 2048))
      simp only [show (n-2)/2048*2048+(n-2)%2048+2 = n by omega] at H
      exact H
    obtain ⟨j,_,hj,hl⟩ := below n 220 n ok hp
    obtain ⟨k,hk⟩ := ih _ hl hj (by omega)
    exact ⟨k+j,by rw [Function.iterate_add_apply,hk]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 160000000 in
private theorem blocks (b : Fin 65) : block b.val = true := by
  fin_cases b <;> decide +kernel

theorem complete (n : ℕ) (hp : 1 ≤ n) (hi : n ≤ 133072) : ∃ k : ℕ, collatz^[k] n = 1 :=
  from_blocks blocks n hp hi

end CollatzFirstDrop

theorem OMA.solution : OMA.R_oeis_a006884_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi _ _ _
  exact CollatzFirstDrop.complete n (by omega) hi
