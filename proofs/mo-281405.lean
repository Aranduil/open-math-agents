import OMAStatements.S_mo_281405

open OMA.S_mo_281405

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_281405.main := λ n v ↦ by
  have hinc (u : type_of% v) (i : Fin n) (h : u⁻¹ i.castSucc < u⁻¹ i.succ) :
      length (s i * u) = length u + 1 := by
    unfold length
    rw [← Finset.card_insert_of_notMem (a := (u⁻¹ i.castSucc, u⁻¹ i.succ)) (by simp [Fin.le_def])]
    congr 1
    ext ⟨x, y⟩
    simp [s, Equiv.swap_apply_def] at *
    grind [u.injective.eq_iff]
  have hiff i : length (s i * v) = length v + 1 ↔ v⁻¹ i.castSucc < v⁻¹ i.succ := by
    refine ⟨λ h ↦ ?_, hinc v i⟩
    have := hinc (s i * v) i
    simp [s, ← mul_assoc] at *
    grind [v.symm.injective.eq_iff]
  simp [hiff, Finset.card_le_one]
  constructor
  · intro ⟨w, hw⟩ i hi j hj
    have := congr($(mul_right_cancel ((hw i hi).symm.trans (hw j hj))) i.castSucc)
    simp [s, Equiv.swap_apply_def] at this
    grind
  · intro h
    by_contra! H
    have ⟨i, hi, _⟩ := H 1
    specialize H (s i * v)
    grind
