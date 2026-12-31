import OMAStatements.S_mo_316142_c2

-- Credit: @bigdegenenergy and Claude Opus 5.5
-- Source: https://mathoverflow.net/questions/316142
private def vals : Fin 4 → ZMod 11 := ![0, 1, 2, 5]

private theorem nonzero :
    ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      vals i + 2 * vals j + 3 * vals k + 4 * vals l ≠ 0 := by
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316142_c2.main) := by
  intro h
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let A : Finset (ZMod 11) := {0, 1, 2, 5}
  have hcard : A.card = 4 := by decide
  have hc : ringChar (ZMod 11) = 11 := ZMod.ringChar_zmod_n 11
  have hb := h 4 (by decide) (ZMod 11) (Or.inr (by rw [hc]; decide)) A
    (by rw [hcard]; decide)
  rw [hc, hcard] at hb
  change 11 ≤ _ at hb
  have hu : (Set.univ : Set (ZMod 11)).ncard = 11 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
  have hall := Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (hu.le.trans hb)
  obtain ⟨a, ha, ham, he⟩ := hall.symm.subset (Set.mem_univ (0 : ZMod 11))
  have hv : ∀ x ∈ A, ∃ i, vals i = x := by decide
  choose f hf using fun k => hv (a k) (ham k)
  have hi : Function.Injective f := by
    intro i j hij
    apply ha
    rw [← hf i, ← hf j, hij]
  rw [Fin.sum_univ_four] at he
  change 0 = 1 * a 0 + 2 * a 1 + 3 * a 2 + 4 * a 3 at he
  rw [one_mul, ← hf 0, ← hf 1, ← hf 2, ← hf 3] at he
  refine nonzero (f 0) (f 1) (f 2) (f 3) (hi.ne ?_) (hi.ne ?_) (hi.ne ?_)
    (hi.ne ?_) (hi.ne ?_) (hi.ne ?_) he.symm <;> decide
