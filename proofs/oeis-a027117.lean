import OMAStatements.S_oeis_a027117

open OMA.S_oeis_a027117

lemma S (h : k + 2 ≤ 2 * n) :
    T (n + 1) (k + 3) = T n k + T n (k + 1) + T n (k + 2) := by
  rw [T, if_pos]; omega

lemma L (n) : ∀ k, k ≤ n + 2 → T (n + 2) k = T (n + 1) k := by
  induction n <;> rintro (_|_|_|j) h <;> first|rfl|omega|simp (disch:=omega) [S, *]

theorem OMA.solution : type_of% @OMA.S_oeis_a027117.main := by
  rintro (_|_|_|_|_|_|_|_|_|_|m) _ <;> try omega
  simp (disch := omega) [a, S, L]
  ring
