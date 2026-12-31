import OMAReductions.R_oeis_a081169_R2_H2_R1_H1_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A081169
-- Refine the excursion argument of my PR #402565 by removing one starting point.
namespace OMA.SecondPeak
open OMA.S_oeis_a081169

/-- An excursion must end at a value at most 42000 other than 28161. -/
def test : ℕ → ℕ → Bool
  | 0, x => decide (x ≤ 42000 ∧ x ≠ 28161)
  | k + 1, x => if x ≤ 42000 then decide (x ≠ 28161) else
    decide (x ≤ 88884056) && test k (tmap x)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem restart (x : ℕ) (hx : x ≤ 42000) (hne : x ≠ 28161) :
    test 196 (tmap x) = true := by
  have cert : (List.range 42001).all
      (fun n => if n = 28161 then true else test 196 (tmap n)) = true := by
    decide +kernel
  have h := List.all_eq_true.mp cert x (List.mem_range.mpr (by omega))
  rwa [if_neg hne] at h

def Safe (x : ℕ) := ∃ k, test k x = true

theorem step {x : ℕ} (hx : Safe x) :
    (x ≠ 28161 ∧ x ≤ 88884056) ∧ Safe (tmap x) := by
  obtain ⟨k, hk⟩ := hx
  by_cases h : x ≤ 42000
  · have he : x ≠ 28161 := by cases k <;> simpa [test, h] using hk
    exact ⟨⟨he, by omega⟩, 196, restart x h he⟩
  cases k with
  | zero => simp [test, h] at hk
  | succ k =>
    rw [test, if_neg h, Bool.and_eq_true] at hk
    exact ⟨⟨by omega, of_decide_eq_true hk.1⟩, k, hk.2⟩

theorem bound (n : ℕ) (hn : n ≤ 42000) (hne : n ≠ 28161) (k : ℕ) :
    tmap^[k] n ≠ 28161 ∧ tmap^[k] n ≤ 88884056 := by
  have hs : Safe (tmap^[k] n) := by
    induction k with
    | zero => exact ⟨0, by simp [test, hn, hne]⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (step ih).2
  exact (step hs).1

-- Residue 194 is in the requested complement. The exception really is needed.
theorem sharp : 36546 % 256 = 194 ∧ tmap^[118] 36546 = 88884056 ∧
    tmap^[131] 28161 = 390092456 := by
  decide +kernel

end OMA.SecondPeak

theorem OMA.solution : OMA.R_oeis_a081169_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro n _ hi hn
  have he : n ≠ 28161 := by
    intro h
    subst n
    exact hn (by decide)
  exact ⟨88884056, fun k => (OMA.SecondPeak.bound n hi he k).2⟩
