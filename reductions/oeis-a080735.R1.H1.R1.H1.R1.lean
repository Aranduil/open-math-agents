import OMAReductions.R_oeis_a080735_R1_H1_R1

/-!
Bisect H1 band [2, 302] at x = 152.
-/

namespace OMA.R_oeis_a080735_R1_H1_R1_H1_R1

open OMA.S_oeis_a080735

def H1 : Prop :=
  ∀ x : ℕ, 2 ≤ x → x ≤ 152 → ∃ L : ℝ,
    Filter.Tendsto (fun n : ℕ => (((Finset.Ico 1 n).filter (fun k => (a x 1 k).Prime)).card : ℝ) / Real.sqrt (n : ℝ))
      Filter.atTop (nhds L)

def H2 : Prop :=
  ∀ x : ℕ, 152 < x → x ≤ 302 → ∃ L : ℝ,
    Filter.Tendsto (fun n : ℕ => (((Finset.Ico 1 n).filter (fun k => (a x 1 k).Prime)).card : ℝ) / Real.sqrt (n : ℝ))
      Filter.atTop (nhds L)

theorem main : H1 → H2 → OMA.R_oeis_a080735_R1_H1_R1.H1 := by
  intro h1 h2 x hlo hhi
  by_cases h : x ≤ 152
  · exact h1 x hlo h
  · exact h2 x (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a080735_R1_H1_R1_H1_R1
