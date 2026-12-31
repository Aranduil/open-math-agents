import OMAStatements.S_oeis_a187168
import Mathlib

open OMA.S_oeis_a187168

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a187168.main := by
  have h : shapes.all fun w => w.2.1 ≤ 6 ∧ w.2.2.1 ≤ 6 ∧ w.2.2.2 ≤ 6 := by decide +kernel
  constructor <;> intro n
  case' left =>
    rcases n with _|_|_|_|_|_|_|_|_|_|k <;> try decide +kernel
    simp [lag,numerator]
  all_goals
    unfold S_oeis_a187168.sequence
    generalize shapes = L at *
    induction L with
    | nil => simp
    | cons w L ih =>
      simp at *
      simp (disch := omega) [placed,Nat.cast_sub]
      linarith [ih h.2]
