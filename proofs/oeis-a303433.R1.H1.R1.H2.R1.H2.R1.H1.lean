import OMAReductions.R_oeis_a303433_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a303433.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @huurou
-- Credit: @jdehorty
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/407540

namespace CollatzPeak1200
open OMA.S_oeis_a303433

private lemma cycle (k : ℕ) :
    collatz^[k] 1 = 1 ∨ collatz^[k] 1 = 4 ∨ collatz^[k] 1 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> decide

-- 1に達するまでの各項の上限を調べ、制限回数内に1に達したときだけ成功とする
private def traceOk : ℕ → ℕ → Bool
  | 0, x => x == 1
  | t+1, x => x == 1 || (decide (x ≤ 250504) && traceOk t (collatz x))

private lemma from_one (k : ℕ) : collatz^[k] 1 ≤ 250504 := by
  have := cycle k
  omega

private lemma sound {t x : ℕ} (h : traceOk t x = true) :
    ∀ k, collatz^[k] x ≤ 250504 := by
  induction t generalizing x with
  | zero =>
    simp only [traceOk, beq_iff_eq] at h
    exact h.symm ▸ from_one
  | succ t ih =>
    simp only [traceOk, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | ⟨le, go⟩
    · exact from_one
    rintro (_ | k)
    · exact le
    · rw [Function.iterate_succ_apply]
      exact ih go k

-- 剰余の制限を外し、601から1200までの初期値を60個ずつ検証する
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem block {n : ℕ} (lo : 600 < n) (hi : n ≤ 1200) :
    ∀ k, collatz^[k] n ≤ 250504 := by
  have check : ∀ i : Fin 10, ∀ j : Fin 60, traceOk 181 (601 + i.val * 60 + j.val) = true := by
    intro i
    fin_cases i <;> decide +kernel
  have h := check ⟨(n-601)/60, by omega⟩ ⟨(n-601)%60, by omega⟩
  dsimp only at h
  rw [show 601 + (n-601)/60 * 60 + (n-601)%60 = n by omega] at h
  exact sound h

end CollatzPeak1200

theorem OMA.solution : OMA.R_oeis_a303433_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  exact ⟨250504, CollatzPeak1200.block lo hi⟩
