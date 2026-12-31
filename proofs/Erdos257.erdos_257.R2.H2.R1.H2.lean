import OMAReductions.R_Erdos257_erdos_257_R2_H2_R1

/-!
Proof of `Erdos257.erdos_257.R2.H2.R1.H2` from the contradiction between `¬ A.Nonempty`
and `(A ∩ {n : ℕ | Odd n}).Infinite`.
-/

theorem OMA.solution : OMA.R_Erdos257_erdos_257_R2_H2_R1.H2 := by
  intro A hne _ hinf
  rcases hinf.nonempty with ⟨x, hxA, _⟩
  exact (hne ⟨x, hxA⟩).elim
