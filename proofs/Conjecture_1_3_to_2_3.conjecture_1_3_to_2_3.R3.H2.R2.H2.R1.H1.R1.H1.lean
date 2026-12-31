import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R2_H2_R1_H1_R1

-- Credit: @sashaMSU
-- In this eight-point case the seven points other than x form a module.
-- Reversing that chain gives a duality fixing both x and its midpoint.
theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R2_H2_R1_H1_R1.H1 := by
  classical
  intro P _ _ hsize _ hmodule hex _ _ _ hdual
  obtain ⟨x, hx⟩ := hex
  let S : Set P := ({x} : Set P)ᶜ
  have hc : S.ncard = 7 := by
    rw [Set.ncard_compl, hsize, Set.ncard_singleton]
  have hS : {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} = S := by
    refine Set.eq_of_subset_of_ncard_le ?_ (hc.le.trans hx)
    intro y hy
    exact fun e => hy.1 (le_of_eq (show y = x from e).symm)
  have hi {y : P} (hy : y ∈ S) : ¬ x ≤ y ∧ ¬ y ≤ x := by
    rwa [← hS] at hy
  have ht := hmodule S (by
    intro z hz a ha b hb
    have hz' : z = x := by simpa [S] using hz
    subst z
    exact ⟨iff_of_false (fun h => (hi ha).1 h.le) (fun h => (hi hb).1 h.le),
      iff_of_false (fun h => (hi ha).2 h.le) (fun h => (hi hb).2 h.le)⟩)
    (fun h => (show x ∉ S from fun e => e rfl) (h.symm ▸ Set.mem_univ x))
  let : LinearOrder S := { (inferInstance : PartialOrder S) with
    le_total := fun a b => ht a a.property b b.property
    toDecidableLE := Classical.decRel _ }
  let : Fintype S := Fintype.ofFinite S
  let e : Fin 7 ≃o S := Fintype.orderIsoFinOfCardEq S (by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hc])
  let f : P → P := fun y => if h : y ∈ S then (e (e.symm ⟨y,h⟩).rev).val else x
  have fx : f x = x := by simp [f,S]
  have fe (i : Fin 7) : f (e i).val = (e i.rev).val := by
    simp [f, (e i).property]
  have casesP (y : P) : y = x ∨ ∃ i : Fin 7, y = (e i).val := by
    by_cases h : y = x
    · exact Or.inl h
    · exact Or.inr ⟨e.symm ⟨y,h⟩, by simp⟩
  have inv : Function.Involutive f := by
    intro y
    rcases casesP y with rfl | ⟨i,rfl⟩
    · rw [fx,fx]
    · rw [fe,fe,Fin.rev_rev]
  have rev (a b : P) : f b ≤ f a ↔ a ≤ b := by
    rcases casesP a with rfl | ⟨i,rfl⟩ <;> rcases casesP b with rfl | ⟨j,rfl⟩
    · simp
    · rw [fx, fe]
      exact iff_of_false (hi (e j.rev).property).2 (hi (e j).property).1
    · rw [fx, fe]
      exact iff_of_false (hi (e i.rev).property).1 (hi (e i).property).2
    · rw [fe, fe]
      change e j.rev ≤ e i.rev ↔ e i ≤ e j
      rw [e.le_iff_le, e.le_iff_le, Fin.rev_le_rev]
  let ψ : P ≃o Pᵒᵈ := {
    toEquiv := ⟨f, f, inv, inv⟩
    map_rel_iff' := fun {a b} => rev a b }
  exact (hdual ⟨ψ, x, (e 3).val, (show (e 3).val ≠ x from (e 3).property).symm,
    fx, fe 3⟩).elim
