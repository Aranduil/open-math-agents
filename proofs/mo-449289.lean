import OMAStatements.S_mo_449289
import Mathlib

open OMA.S_mo_449289 in
theorem OMA.solution : type_of% @OMA.S_mo_449289.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n h1 h7
    interval_cases n <;> decide
  · intro n h1 h8
    interval_cases n <;> decide
  · intro n h1 h8
    have hn : n ≤ 3 := by
      by_contra hc
      have h4 : 4 ≤ n := by omega
      have h24 : 24 ≤ n ^ 2 + n + 4 := by nlinarith
      have h12 : 24 / 2 ≤ (n ^ 2 + n + 4) / 2 := Nat.div_le_div_right h24
      unfold f at h8
      omega
    interval_cases n <;> decide
