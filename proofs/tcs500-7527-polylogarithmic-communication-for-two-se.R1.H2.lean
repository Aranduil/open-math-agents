import OMAReductions.R_tcs500_7527_polylogarithmic_communication_for_two_se_R1

-- Credit: @damred
-- Credit: @drdedge
-- Source: https://vaclavrozhon.github.io/TCS500/catalog.csv (TCS-7527)
-- The size reduction is the padding argument proposed in the parent reduction.

theorem OMA.solution : OMA.R_tcs500_7527_polylogarithmic_communication_for_two_se_R1.H2 := by
  intro n N B _ hsize h
  obtain ⟨seeds, hs, q₁, q₂, a₁, a₂, decode, hp₁, hp₂, hrun⟩ := h
  let index : Fin n → Fin N := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hsize⟩
  let pad (x : Fin n → Bool) (j : Fin N) : Bool :=
    if hj : j.val < n then x ⟨j.val, hj⟩ else false
  have agrees (x : Fin n → Bool) (i : Fin n) : pad x (index i) = x i := by
    simp [pad, index, i.isLt]
  refine ⟨seeds, hs, fun i => q₁ (index i), fun i => q₂ (index i),
    fun x => a₁ (pad x), fun x => a₂ (pad x), fun i => decode (index i), ?_, ?_, ?_⟩
  · exact fun i j w => hp₁ (index i) (index j) w
  · exact fun i j w => hp₂ (index i) (index j) w
  · intro x i r
    obtain ⟨hcorrect, hcost⟩ := hrun (pad x) (index i) r
    exact ⟨hcorrect.trans (agrees x i), hcost⟩
