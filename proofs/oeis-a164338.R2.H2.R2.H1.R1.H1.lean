import OMAReductions.R_oeis_a164338_R2_H2_R2_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- The finite orbit is an invariant set, so the length bound holds at every time. -/

open OMA.S_oeis_a164338

theorem OMA.solution : OMA.R_oeis_a164338_R2_H2_R2_H1_R1.H1 := by
  intro n hp hu hr
  have hn : n = 9 := by omega
  subst n
  let orbit : List ℕ := [9, 18, 99, 189, 117, 288]
  have step : ∀ a ∈ orbit, rats a ∈ orbit ∧ (Nat.digits 10 a).length ≤ 3 := by
    unfold orbit
    have sort (l : List ℕ) :
        l.mergeSort (fun a b => decide (b ≤ a)) = l.insertionSort (· ≥ ·) :=
      List.mergeSort_eq_insertionSort (· ≥ ·) l
    simp only [rats, sort]
    decide +kernel
  have stays (k : ℕ) : rats^[k] 9 ∈ orbit := by
    induction k with
    | zero => simp [orbit]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (step _ ih).1
  exact ⟨3, fun k => (step _ (stays k)).2⟩
