import OMAReductions.R_oeis_a303433_R1_H1_R1_H2_R1

/-!
The uniform peak for starts 1 through 638 is 39364, already attained
by 511. The next start, 639, exceeds that bound. All starts in the
block reach 1 within 143 ordinary steps. The bound also propagates to
each of the rays 2^j n, with the initial value included in the maximum.
-/

namespace CollatzPeak
open OMA.S_oeis_a303433

private lemma cycle (k : ℕ) :
    collatz^[k] 1 = 1 ∨ collatz^[k] 1 = 4 ∨ collatz^[k] 1 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h|h|h <;> rw [h] <;> decide

private def traceOk : ℕ → ℕ → Bool
  | 0, x => x == 1
  | t+1, x => x == 1 || (decide (x ≤ 39364) && traceOk t (collatz x))

private lemma from_one (t : ℕ) :
    (∃ j ≤ t, collatz^[j] 1 = 1) ∧ ∀ k, collatz^[k] 1 ≤ 39364 :=
  ⟨⟨0,Nat.zero_le _,rfl⟩, fun k => by have := cycle k; omega⟩

private lemma sound {t x : ℕ} (h : traceOk t x = true) :
    (∃ j ≤ t, collatz^[j] x = 1) ∧ ∀ k, collatz^[k] x ≤ 39364 := by
  induction t generalizing x with
  | zero =>
    simp only [traceOk,beq_iff_eq] at h
    exact h.symm ▸ from_one 0
  | succ t ih =>
    simp only [traceOk,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with rfl|⟨le,go⟩
    · exact from_one _
    obtain ⟨⟨j,hj,eq⟩,bound⟩ := ih go
    refine ⟨⟨j+1,by omega,?_⟩,?_⟩
    · rwa [Function.iterate_succ_apply]
    · rintro (_|k)
      · exact le
      · rw [Function.iterate_succ_apply]
        exact bound k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem block {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 638) :
    (∃ j ≤ 143, collatz^[j] n = 1) ∧ ∀ k, collatz^[k] n ≤ 39364 := by
  have check : ∀ i : Fin 11, ∀ j : Fin 58, traceOk 143 (1+i.val*58+j.val) = true := by
    intro i
    fin_cases i <;> decide +kernel
  have h := check ⟨(n-1)/58,by omega⟩ ⟨(n-1)%58,by omega⟩
  dsimp only at h
  rw [show 1+(n-1)/58*58+(n-1)%58 = n by omega] at h
  exact sound h

set_option maxRecDepth 8192 in
theorem boundary : collatz^[17] 511 = 39364 ∧ collatz^[25] 639 = 41524 := by
  decide +kernel

theorem rays {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 638) (j k : ℕ) :
    collatz^[k] (2^j*n) ≤ max (2^j*n) 39364 := by
  induction j generalizing k with
  | zero =>
    rw [pow_zero,one_mul]
    exact ((block lo hi).2 k).trans (le_max_right _ _)
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    cases k with
    | zero => exact le_max_left _ _
    | succ k =>
      have e (x : ℕ) : collatz (2*x) = x := by unfold collatz; split <;> omega
      rw [Function.iterate_succ_apply,e]
      exact (ih k).trans (max_le_max (by omega) (le_refl _))

end CollatzPeak

theorem OMA.solution : OMA.R_oeis_a303433_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi _
  exact ⟨39364, (CollatzPeak.block (by omega : 1 ≤ n) (by omega)).2⟩
