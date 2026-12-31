import OMAStatements.S_oeis_a187165
import Mathlib

open OMA.S_oeis_a187165

theorem OMA.solution : type_of% @OMA.S_oeis_a187165.main := by
  have h : shapes.all fun w => w.2.1 ≤ 3 ∧ w.2.2.1 ≤ 3 ∧ w.2.2.2 ≤ 3 := by decide +kernel
  constructor <;> intro n
  case' left =>
    rcases n with _|_|_|_|_|_|_|k <;> try decide +kernel
    simp [lag,numerator]
  all_goals
    unfold S_oeis_a187165.sequence
    generalize shapes = L at *
    induction L with
    | nil => simp
    | cons w L ih =>
      simp at *
      simp (disch := omega) [placed,Nat.cast_sub]
      linarith [ih h.2]
