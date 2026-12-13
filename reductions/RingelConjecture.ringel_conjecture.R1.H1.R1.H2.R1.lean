import OMAReductions.R_RingelConjecture_ringel_conjecture_R1_H1_R1

/-!
# Explicit Graceful Labeling of All Star Trees and Maximum-Degree Split (`Δ ≤ 3` vs. `Δ ≥ 4`) for the Graceful Tree Conjecture (`R1.H1.R1.H2`)

Unconditionally proves that every star tree (`∃ c : V, ∀ u v, T.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)`)
admits a graceful labeling (`f c = 0` and `f v = (e ⟨v, hv⟩).val + 1` for a bijection
`e : {v // v ≠ c} ≃ Fin (|V| - 1)`), discharging all stars directly from
`RingelConjecture.ringel_conjecture.R1.H1.R1.H2`.

Splits the remaining non-path, non-star trees into:
- `H1`: trees of maximum degree at most `3` (`∀ v, T.degree v ≤ 3`);
- `H2`: trees having a vertex of degree at least `4` (`∃ v, 4 ≤ T.degree v`).
-/

namespace OMA.R_RingelConjecture_ringel_conjecture_R1_H1_R1_H2_R1

open SimpleGraph

private lemma star_edgeFinset_card {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (c : V)
    (hstar : ∀ u v : V, T.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)) :
    T.edgeFinset.card = Fintype.card {v : V // v ≠ c} := by
  let g : {v : V // v ≠ c} → Sym2 V := fun v => s(c, v.1)
  have hg_inj : Function.Injective g := by
    intro u v huv
    change s(c, u.1) = s(c, v.1) at huv
    have hmem : u.1 ∈ s(c, v.1) := by
      rw [← huv]
      exact Sym2.mem_mk_right c u.1
    rw [Sym2.mem_iff] at hmem
    rcases hmem with huc | huv'
    · exact absurd huc u.2
    · exact Subtype.ext huv'
  have himg : Finset.univ.image g = T.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_edgeFinset, mem_edgeSet, hstar]
      constructor
      · rintro ⟨w, hw⟩
        have h1 : w.1 ∈ s(u, v) := hw ▸ Sym2.mem_mk_right c w.1
        have h2 : c ∈ s(u, v) := hw ▸ Sym2.mem_mk_left c w.1
        rw [Sym2.mem_iff] at h1 h2
        rcases h2 with rfl | rfl
        · rcases h1 with hwc | rfl
          · exact absurd hwc w.2
          · exact Or.inl ⟨rfl, w.2⟩
        · rcases h1 with rfl | hwc
          · exact Or.inr ⟨rfl, w.2⟩
          · exact absurd hwc w.2
      · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
        · exact ⟨⟨v, hv⟩, rfl⟩
        · exact ⟨⟨u, hu⟩, Sym2.eq_swap⟩
  rw [← himg, Finset.card_image_of_injective _ hg_inj, Finset.card_univ]

private lemma star_graceful {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (c : V)
    (hstar : ∀ u v : V, T.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)) :
    ∃ f : V → ℕ,
      Function.Injective f ∧
      (∀ v, f v ≤ T.edgeFinset.card) ∧
      T.edgeFinset.image (fun e =>
        e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - (f v : ℤ)),
                fun u v => by
                  show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
                  rw [← Int.natAbs_neg, neg_sub]⟩) = Finset.Icc 1 T.edgeFinset.card := by
  let m := Fintype.card {v : V // v ≠ c}
  have hm : T.edgeFinset.card = m := star_edgeFinset_card T c hstar
  let e : {v : V // v ≠ c} ≃ Fin m := Fintype.equivFin {v : V // v ≠ c}
  let f : V → ℕ := fun v => if hv : v = c then 0 else (e ⟨v, hv⟩).val + 1
  refine ⟨f, ?_, ?_, ?_⟩
  · intro u v huv
    by_cases hu : u = c <;> by_cases hv : v = c
    · exact hu.trans hv.symm
    · simp only [f, dif_pos hu, dif_neg hv] at huv
      omega
    · simp only [f, dif_neg hu, dif_pos hv] at huv
      omega
    · simp only [f, dif_neg hu, dif_neg hv] at huv
      have hval : (e ⟨u, hu⟩).val = (e ⟨v, hv⟩).val := by omega
      have hsub : (⟨u, hu⟩ : {w : V // w ≠ c}) = ⟨v, hv⟩ := e.injective (Fin.ext hval)
      exact congrArg Subtype.val hsub
  · intro v
    rw [hm]
    by_cases hv : v = c
    · simp [f, dif_pos hv]
    · simp only [f, dif_neg hv]
      exact (e ⟨v, hv⟩).isLt
  · rw [hm]
    ext k
    simp only [Finset.mem_image, mem_edgeFinset, Finset.mem_Icc]
    constructor
    · rintro ⟨ed, hed, rfl⟩
      induction ed using Sym2.ind with
      | _ u v =>
        simp only [Sym2.lift_mk]
        rw [mem_edgeSet, hstar] at hed
        rcases hed with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
        · simp only [f, dif_pos rfl, dif_neg hv]
          have hlt := (e ⟨v, hv⟩).isLt
          omega
        · simp only [f, dif_pos rfl, dif_neg hu]
          have hlt := (e ⟨u, hu⟩).isLt
          omega
    · rintro ⟨hk1, hkm⟩
      let idx : Fin m := ⟨k - 1, by omega⟩
      let w := e.symm idx
      refine ⟨s(c, w.1), T.mem_edgeSet.mpr ((hstar c w.1).mpr (Or.inl ⟨rfl, w.2⟩)), ?_⟩
      have hfc : f c = 0 := dif_pos rfl
      have hfw : f w.1 = k := by
        have h1 : f w.1 = (e ⟨w.1, w.2⟩).val + 1 := dif_neg w.2
        have h2 : e ⟨w.1, w.2⟩ = idx := by
          change e w = idx
          exact e.apply_symm_apply idx
        rw [h1, h2]
        dsimp only [idx]
        omega
      simp only [Sym2.lift_mk, hfc, hfw]
      omega

/-- Non-path, non-star trees with maximum degree at most `3`. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →
    ¬ (∃ e : V ≃ Fin (Fintype.card V), ∀ u v, T.Adj u v ↔ (e u : ℕ) + 1 = e v ∨ (e v : ℕ) + 1 = e u) →
    ¬ (∃ c : V, ∀ u v, T.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)) →
    (∀ v : V, T.degree v ≤ 3) →
    (∃ f : V → ℕ,
      Function.Injective f ∧
      (∀ v, f v ≤ T.edgeFinset.card) ∧
      T.edgeFinset.image (fun e =>
        e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - (f v : ℤ)),
                fun u v => by
                  show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
                  rw [← Int.natAbs_neg, neg_sub]⟩) = Finset.Icc 1 T.edgeFinset.card)

/-- Non-path, non-star trees having a vertex of degree at least `4`. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →
    ¬ (∃ e : V ≃ Fin (Fintype.card V), ∀ u v, T.Adj u v ↔ (e u : ℕ) + 1 = e v ∨ (e v : ℕ) + 1 = e u) →
    ¬ (∃ c : V, ∀ u v, T.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)) →
    (∃ v : V, 4 ≤ T.degree v) →
    (∃ f : V → ℕ,
      Function.Injective f ∧
      (∀ v, f v ≤ T.edgeFinset.card) ∧
      T.edgeFinset.image (fun e =>
        e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - (f v : ℤ)),
                fun u v => by
                  show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
                  rw [← Int.natAbs_neg, neg_sub]⟩) = Finset.Icc 1 T.edgeFinset.card)

theorem main :
    H1 → H2 → OMA.R_RingelConjecture_ringel_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 V _ _ T _ hT hnpath
  by_cases hstar : ∃ c : V, ∀ u v, T.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)
  · obtain ⟨c, hc⟩ := hstar
    exact star_graceful T c hc
  · by_cases hdeg : ∀ v : V, T.degree v ≤ 3
    · exact h1 T hT hnpath hstar hdeg
    · push Not at hdeg
      obtain ⟨v, hv⟩ := hdeg
      exact h2 T hT hnpath hstar ⟨v, by omega⟩

end OMA.R_RingelConjecture_ringel_conjecture_R1_H1_R1_H2_R1
