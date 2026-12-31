import OMAStatements.S_oeis_a265161
open OMA.S_oeis_a265161
lemma A005836_one : A005836 1 = 0 :=
  Nat.nth_zero_of_zero (p := fun m => 2 ∉ Nat.digits 3 m) (by simp)
lemma A_one_one : A 1 1 = 8 := by
  unfold A A265159
  rw [show 2 ^ (1 - 1) * (2 * 1 - 1) = 1 by norm_num, A005836_one]
  norm_num
lemma pos_of_mem {x : ℕ} (h : InA191107 x) : 1 ≤ x := by
  induction h with
  | base => exact le_rfl
  | step1 _ ih => omega
  | step2 _ ih => omega
lemma A191107_one : A191107 1 = 1 := by
  unfold A191107
  rw [show 1 - 1 = 0 from rfl, Nat.nth_zero]
  exact le_antisymm (Nat.sInf_le InA191107.base)
    (le_csInf ⟨1, InA191107.base⟩ fun x hx => pos_of_mem hx)
theorem OMA.solution : type_of% @OMA.S_oeis_a265161.main := by
  intro h
  have := h 1 le_rfl 1 le_rfl
  rw [A_one_one, A191107_one] at this
  norm_num at this
