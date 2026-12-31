import OMAStatements.S_mo_207083
open OMA.S_mo_207083
open Set
namespace OMAAux_S_mo_207083
open Set
theorem main_aux :
    ∀ (n : ℕ) (X Y : Set (Fin 2 → ℝ)) (P : Fin n → Set (Fin 2 → ℝ)),
      X.Infinite → Convex ℝ X → Convex ℝ Y → X ⊆ Y →
      (∀ i, (P i).Nonempty ∧ Convex ℝ (P i)) →
      Pairwise (fun i j => Disjoint (P i) (P j)) →
      (⋃ i, P i) = Y →
      ∃ Q : Finset (Set (Fin 2 → ℝ)),
        Q.card = n ∧
        (∀ s ∈ Q, s.Nonempty ∧ Convex ℝ s ∧ ∃ i, s ⊆ P i) ∧
        (Q : Set (Set (Fin 2 → ℝ))).PairwiseDisjoint id ∧
        ⋃₀ (Q : Set (Set (Fin 2 → ℝ))) = X  := by
  intro n X Y P hX hXc hYc hXY hP hdisj hU
  classical
  let Good : Finset (Set (Fin 2 → ℝ)) → Prop := fun Q =>
    (∀ s ∈ Q, s.Nonempty ∧ Convex ℝ s ∧ ∃ i, s ⊆ P i) ∧
    (Q : Set (Set (Fin 2 → ℝ))).PairwiseDisjoint id ∧ ⋃₀ (Q : Set (Set (Fin 2 → ℝ))) = X
  have h0 : ∃ Q, Good Q ∧ Q.card ≤ n := by
    let Q := (Finset.univ.image fun i => X ∩ P i).filter fun s => s.Nonempty
    have hQ : ∀ s, s ∈ Q ↔ (∃ i, X ∩ P i = s) ∧ s.Nonempty := fun s => by
      simp [Q]
    refine ⟨Q, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro s hs
      obtain ⟨⟨i, rfl⟩, hne⟩ := (hQ s).mp hs
      exact ⟨hne, hXc.inter (hP i).2, i, inter_subset_right⟩
    · intro s hs t ht hst
      obtain ⟨⟨i, rfl⟩, -⟩ := (hQ s).mp hs
      obtain ⟨⟨j, rfl⟩, -⟩ := (hQ t).mp ht
      have hij : i ≠ j := fun h => hst (by rw [h])
      exact (hdisj hij).mono inter_subset_right inter_subset_right
    · apply Subset.antisymm
      · apply sUnion_subset
        intro s hs
        obtain ⟨⟨i, rfl⟩, -⟩ := (hQ s).mp hs
        exact inter_subset_left
      · intro x hx
        have : x ∈ ⋃ i, P i := by rw [hU]; exact hXY hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp this
        exact mem_sUnion.mpr ⟨X ∩ P i, (hQ _).mpr ⟨⟨i, rfl⟩, x, hx, hi⟩, hx, hi⟩
    · exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
  have step : ∀ Q, Good Q → ∃ Q', Good Q' ∧ Q'.card = Q.card + 1 := by
    rintro Q ⟨h1, h2, h3⟩
    have : ∃ s ∈ Q, s.Infinite := by
      by_contra h
      apply hX
      rw [← h3]
      refine Set.Finite.sUnion Q.finite_toSet fun s hs => ?_
      by_contra hf
      exact h ⟨s, hs, hf⟩
    obtain ⟨s, hs, hsinf⟩ := this
    obtain ⟨a, ha, b, hb, hab⟩ := hsinf.nontrivial
    have : ∃ f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ, f a ≠ f b := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
      exact ⟨LinearMap.proj i, hi⟩
    obtain ⟨f, hf⟩ := this
    obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ s, ∃ v ∈ s, f u < f v := by
      rcases lt_or_gt_of_ne hf with h | h
      · exact ⟨a, ha, b, hb, h⟩
      · exact ⟨b, hb, a, ha, h⟩
    let s1 := s ∩ {w | f w ≤ f u}
    let s2 := s ∩ {w | f u < f w}
    have hs1 : s1.Nonempty := ⟨u, hu, le_refl (f u)⟩
    have hs2 : s2.Nonempty := ⟨v, hv, huv⟩
    have h12 : Disjoint s1 s2 := by
      rw [Set.disjoint_left]
      intro w hw1 hw2
      have a : f w ≤ f u := hw1.2
      have b : f u < f w := hw2.2
      exact absurd b (not_lt.mpr a)
    have hss : s1 ∪ s2 = s := by
      ext w
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hw
        rcases le_or_gt (f w) (f u) with h | h
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr ⟨hw, h⟩
    have hother : ∀ t ∈ Q.erase s, Disjoint s t := by
      intro t ht
      obtain ⟨hne, htQ⟩ := Finset.mem_erase.mp ht
      exact h2 hs htQ (Ne.symm hne)
    have hnot : ∀ r : Set (Fin 2 → ℝ), r.Nonempty → r ⊆ s → r ∉ Q.erase s := by
      intro r hr hrs hmem
      obtain ⟨w, hw⟩ := hr
      exact Set.disjoint_left.mp (hother r hmem) (hrs hw) hw
    have h1n : s1 ∉ Q.erase s := hnot s1 hs1 inter_subset_left
    have h2n : s2 ∉ Q.erase s := hnot s2 hs2 inter_subset_left
    have hne12 : s1 ≠ s2 := by
      intro h
      rw [← h] at h12
      exact hs1.ne_empty (disjoint_self.mp h12)
    refine ⟨insert s1 (insert s2 (Q.erase s)), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro t ht
      obtain ⟨-, hsc, i, hi⟩ := h1 s hs
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨hs1, hsc.inter (convex_halfSpace_le f.isLinear _), i, inter_subset_left.trans hi⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨hs2, hsc.inter (convex_halfSpace_gt f.isLinear _), i, inter_subset_left.trans hi⟩
      exact h1 t (Finset.mem_of_mem_erase ht)
    · rw [Finset.coe_insert, Finset.coe_insert]
      refine Set.PairwiseDisjoint.insert (Set.PairwiseDisjoint.insert ?_ ?_) ?_
      · exact h2.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _))
      · intro t ht _
        exact (hother t ht).mono_left inter_subset_left
      · intro t ht _
        rcases ht with rfl | ht
        · exact h12
        · exact (hother t ht).mono_left inter_subset_left
    · rw [← h3]
      conv_rhs => rw [← Finset.insert_erase hs]
      rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_insert, sUnion_insert, sUnion_insert,
        sUnion_insert, ← union_assoc, hss]
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem h2n,
        Finset.card_erase_add_one hs]
      rw [Finset.mem_insert, not_or]
      exact ⟨hne12, h1n⟩
  have all : ∀ k, (∃ Q, Good Q ∧ Q.card ≤ k) → ∀ m, k ≤ m → ∃ Q, Good Q ∧ Q.card = m := by
    intro k ⟨Q, hQ, hk⟩ m hm
    have : ∀ j, ∃ Q', Good Q' ∧ Q'.card = Q.card + j := by
      intro j
      induction j with
      | zero => exact ⟨Q, hQ, rfl⟩
      | succ j ih =>
        obtain ⟨Q1, g1, c1⟩ := ih
        obtain ⟨Q2, g2, c2⟩ := step Q1 g1
        exact ⟨Q2, g2, by omega⟩
    obtain ⟨Q', g, c⟩ := this (m - Q.card)
    exact ⟨Q', g, by omega⟩
  obtain ⟨Q, ⟨g1, g2, g3⟩, c⟩ := all n h0 n le_rfl
  exact ⟨Q, c, g1, g2, g3⟩
end OMAAux_S_mo_207083

theorem OMA.solution : type_of% @OMA.S_mo_207083.main := by exact @OMAAux_S_mo_207083.main_aux
