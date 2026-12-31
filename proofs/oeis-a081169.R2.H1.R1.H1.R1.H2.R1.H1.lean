import OMAReductions.R_oeis_a081169_R2_H1_R1_H1_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A081169
namespace OMA.Excursion42000
open OMA.S_oeis_a081169

/-- Stop at the first value in [0,42000]. Every preceding value must be
at most 390092456. The first argument bounds the remaining number of steps. -/
def returns : ℕ → ℕ → Bool
  | 0, x => decide (x ≤ 42000)
  | k + 1, x => if x ≤ 42000 then true else
    decide (x ≤ 390092456) && returns k (tmap x)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem restart (x : ℕ) (hx : x ≤ 42000) : returns 201 (tmap x) = true := by
  have table : (List.range 42001).all (fun n => returns 201 (tmap n)) = true := by
    decide +kernel
  exact List.all_eq_true.mp table x (List.mem_range.mpr (by omega))

def Safe (x : ℕ) := ∃ k, returns k x = true

theorem step {x : ℕ} (hx : Safe x) : x ≤ 390092456 ∧ Safe (tmap x) := by
  by_cases h : x ≤ 42000
  · exact ⟨by omega, 201, restart x h⟩
  obtain ⟨k, hk⟩ := hx
  cases k with
  | zero => simp [returns, h] at hk
  | succ k =>
    rw [returns, if_neg h, Bool.and_eq_true] at hk
    exact ⟨of_decide_eq_true hk.1, k, hk.2⟩

theorem bound (n : ℕ) (hn : n ≤ 42000) (k : ℕ) :
    tmap^[k] n ≤ 390092456 := by
  have hs : Safe (tmap^[k] n) := by
    induction k with
    | zero => exact ⟨0, by simp [returns, hn]⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (step ih).2
  exact (step hs).1

-- This start lies in the requested residue class 1 modulo 256.
theorem sharp : 28161 % 256 = 1 ∧ tmap^[131] 28161 = 390092456 ∧
    (∀ j : Fin 201, 42000 < tmap^[j.val + 1] 28161) ∧ tmap^[202] 28161 ≤ 42000 := by
  decide +kernel

end OMA.Excursion42000

theorem OMA.solution : OMA.R_oeis_a081169_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro n _ hi _
  exact ⟨390092456, OMA.Excursion42000.bound n hi⟩
