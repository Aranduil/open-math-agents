import OMAReductions.R_oeis_a164338_R2_H2_R2_H2_R1

open OMA.S_oeis_a164338

private def S3 : List ℕ := [3, 6, 12, 33, 66, 123, 444, 888, 1677, 3489, 12333, 44556, 111, 222]

private theorem closedS3 : ∀ x ∈ S3, rats x ∈ S3 := by
  intro x hx
  simp only [S3, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  · simp only [rats]
    norm_num [Nat.ofDigits_cons]
    try rw [List.mergeSort_eq_insertionSort (fun a b : ℕ => b ≤ a)]
    decide

theorem OMA.solution : OMA.R_oeis_a164338_R2_H2_R2_H2_R1.H1 := by
  intro n h1 h2 h3
  have hn : n = 3 := by omega
  subst hn
  refine ⟨5, fun k => ?_⟩
  have hm : ∀ k, rats^[k] 3 ∈ S3 := by
    intro k
    induction k with
    | zero => simp [S3]
    | succ k ih => rw [Function.iterate_succ_apply']; exact closedS3 _ ih
  rw [Nat.digits_length_le_iff (by norm_num)]
  have : ∀ x ∈ S3, x < 10 ^ 5 := by decide
  exact this _ (hm k)
