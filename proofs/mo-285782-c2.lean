import OMAStatements.S_mo_285782_c2

open OMA.S_mo_285782_c2
open Finset


private def closed {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

private theorem count_le {α β : Type*} [Fintype α] [Fintype β]
    (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (g : α → β) (hg : Function.Injective g) (h : ∀ a, p a → q (g a)) :
    (univ.filter p).card ≤ (univ.filter q).card := by
  classical
  apply Finset.card_le_card_of_injOn g
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, h a (mem_filter.mp ha).2⟩
  · exact hg.injOn

private theorem count_layers {α : Type*} [DecidableEq α] [Fintype α]
    (S : Finset α) (k : ℕ) (T : Finset (Finset α))
    (ht : ∀ A ∈ T, A.card ≠ k)
    (p : Finset (Finset α) → Prop) [DecidablePred p]
    (hp : ∀ X ⊆ S.powersetCard k, p (X ∪ T)) :
    2 ^ (S.card.choose k) ≤ (univ.filter p).card := by
  classical
  rw [← card_powersetCard, ← card_powerset]
  apply Finset.card_le_card_of_injOn (fun X : Finset (Finset α) => X ∪ T)
  · intro X hX
    exact mem_filter.mpr ⟨mem_univ _, hp X (mem_powerset.mp hX)⟩
  · intro X hX Y hY hXY
    change X ∪ T = Y ∪ T at hXY
    apply Subset.antisymm
    · intro A ha
      have hc := (mem_powersetCard.mp (mem_powerset.mp hX ha)).2
      have hm : A ∈ Y ∪ T := hXY ▸ mem_union_left T ha
      exact (mem_union.mp hm).resolve_right (fun h => ht A h hc)
    · intro A ha
      have hc := (mem_powersetCard.mp (mem_powerset.mp hY ha)).2
      have hm : A ∈ X ∪ T := hXY.symm ▸ mem_union_left T ha
      exact (mem_union.mp hm).resolve_right (fun h => ht A h hc)

private theorem layer_closed {α : Type*} [DecidableEq α]
    (S : Finset α) (k : ℕ) (X : Finset (Finset α)) (hX : X ⊆ S.powersetCard k) :
    closed (X ∪ S.powerset.filter (fun A => k < A.card)) := by
  intro A ha B hb
  have get : ∀ C ∈ X ∪ S.powerset.filter (fun D => k < D.card),
      C ⊆ S ∧ k ≤ C.card := by
    intro C hc
    rcases mem_union.mp hc with hc | hc
    · obtain ⟨hs, he⟩ := mem_powersetCard.mp (hX hc)
      exact ⟨hs, he.ge⟩
    · obtain ⟨hs, he⟩ := mem_filter.mp hc
      exact ⟨mem_powerset.mp hs, he.le⟩
  by_cases he : A ∪ B = A
  · rwa [he]
  · apply mem_union_right
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (union_subset (get A ha).1 (get B hb).1), ?_⟩
    exact lt_of_le_of_lt (get A ha).2
      (card_lt_card (ssubset_of_subset_of_ne (subset_union_left) (Ne.symm he)))

theorem OMA.solution : type_of% @OMA.S_mo_285782_c2.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    let S : Finset (Fin n) := univ.filter (fun a => a.val < n / 2)
    have hs : S.card = n / 2 := by
      let e : Fin (n / 2) ↪ Fin n := Fin.castLEEmb (by omega)
      have he : S = univ.map e := by
        ext a
        simp only [S, mem_filter, mem_univ, true_and]
        rw [mem_map]
        constructor
        · intro h
          exact ⟨(⟨a.val, h⟩ : Fin (n / 2)), mem_univ _, Fin.ext rfl⟩
        · rintro ⟨b, -, rfl⟩
          exact b.isLt
      simp [he]
    let k := n / 4
    have hk : 0 < k := by dsimp [k]; omega
    let L := S.powerset.filter (fun A => k < A.card)
    change 2 ^ ((n / 2).choose k) ≤ _
    rw [← hs]
    apply count_layers S k (insert ∅ L)
    · intro A ha
      rcases mem_insert.mp ha with rfl | ha
      · simpa using hk.ne
      · exact ne_of_gt (mem_filter.mp ha).2
    · intro X hX
      have he : X ∪ insert ∅ L = insert ∅ (X ∪ L) := by
        ext A
        simp only [mem_union, mem_insert]
        tauto
      rw [he]
      refine ⟨?_, ?_⟩
      · intro A ha B hb
        rcases mem_insert.mp ha with rfl | ha
        · simpa using hb
        rcases mem_insert.mp hb with rfl | hb
        · simpa using mem_insert_of_mem ha
        exact mem_insert_of_mem (layer_closed S k X hX A ha B hb)
      · have bound : ∀ A ∈ X ∪ L, 2 * A.card ≤ n := by
          intro A ha
          have hAS : A ⊆ S := by
            rcases mem_union.mp ha with ha | ha
            · exact (mem_powersetCard.mp (hX ha)).1
            · exact mem_powerset.mp (mem_filter.mp ha).1
          have hc := card_le_card hAS
          omega
        have hz : ∅ ∉ X ∪ L := by
          intro h
          rcases mem_union.mp h with h | h
          · have := (mem_powersetCard.mp (hX h)).2
            simp at this
            omega
          · have := (mem_filter.mp h).2
            simp at this
        rw [sum_insert hz, card_insert_of_notMem hz, card_empty, zero_add, mul_sum]
        calc
          _ ≤ ∑ A ∈ X ∪ L, n := sum_le_sum bound
          _ = n * (X ∪ L).card := by simp [mul_comm]
          _ < n * ((X ∪ L).card + 1) := by rw [Nat.mul_succ]; omega
  · intro n
    have h : 2 ^ ((univ : Finset (Fin n)).card.choose (n / 2)) ≤ u n := by
      unfold u
      apply count_layers (univ : Finset (Fin n)) (n / 2)
        (univ.powerset.filter (fun A : Finset (Fin n) => n / 2 < A.card))
      · intro A ha
        exact ne_of_gt (mem_filter.mp ha).2
      · exact layer_closed univ (n / 2)
    simpa using h
  · intro n hn
    refine ⟨?_, ?_, ?_⟩
    · apply Finset.card_pos.mpr
      refine ⟨{∅}, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      simpa using (show 0 < n by omega)
    · apply Finset.card_lt_card
      apply ssubset_of_subset_of_ne
      · intro F hF
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hF).2.1⟩
      · intro he
        have hu : (∅ : Finset (Finset (Fin n))) ∈ univ.filter
            (fun F => ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) := by simp
        have hf := he.symm ▸ hu
        have hh := (mem_filter.mp hf).2.2
        simp at hh
    · unfold u
      simpa [Fintype.card_finset] using
        (card_filter_le (s := (univ : Finset (Finset (Finset (Fin n)))))
          (p := fun F => ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F))
  · intro n
    let e : Fin n ↪ Fin (n + 1) := Fin.castSuccEmb
    let g : Finset (Fin n) ↪ Finset (Fin (n + 1)) :=
      ⟨map e, map_injective e⟩
    unfold f
    apply count_le _ _ (map g) (map_injective g)
    intro F hF
    refine ⟨?_, ?_⟩
    · intro A ha B hb
      obtain ⟨A₀, ha₀, rfl⟩ := mem_map.mp ha
      obtain ⟨B₀, hb₀, rfl⟩ := mem_map.mp hb
      exact mem_map.mpr ⟨A₀ ∪ B₀, hF.1 A₀ ha₀ B₀ hb₀, map_union A₀ B₀⟩
    · simp only [sum_map, card_map, g, Function.Embedding.coeFn_mk]
      exact lt_of_lt_of_le hF.2 (Nat.mul_le_mul_right _ (Nat.le_succ _))

