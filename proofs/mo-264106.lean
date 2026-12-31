import OMAStatements.S_mo_264106

theorem OMA.solution : type_of% @OMA.S_mo_264106.main :=
  ⟨by intros; rw [← mul_assoc],
    fun _ _ h ⟨x, u⟩ f => u (f (by ext b; simp [h]))⟩
