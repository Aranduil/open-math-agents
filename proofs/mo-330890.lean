import OMAStatements.S_mo_330890

namespace OMA.Mo330890
open Finset OMA.S_mo_330890

lemma card_le_of_cover {V : Type*} [Fintype V] {a b : ℕ}
    (hab : a ≤ b) (A B : Finset (Finset V))
    (hA : ∀ s ∈ A, s.card = a) (hB : ∀ t ∈ B, t.card = b)
    (hcover : ∀ t ∈ B, ∃ s ∈ A, s ⊆ t) :
    B.card ≤ A.card * (Fintype.card V - a).choose (b - a) := by
  classical
  let extensions (s : Finset V) := (univ.powersetCard b).filter (s ⊆ ·)
  have hsub : B ⊆ A.biUnion extensions := by
    intro t ht
    obtain ⟨s, hs, hst⟩ := hcover t ht
    exact mem_biUnion.mpr ⟨s, hs,
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hB t ht⟩, hst⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro s hs
  dsimp [extensions]
  rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by rwa [hA s hs]),
    card_univ, hA s hs]

lemma mem_monoSets {V : Type*} [Fintype V] {k n : ℕ} {c : Finset V → Bool}
    {s : Finset V} : s ∈ monoSets k n c ↔ s.card = n ∧ Mono k c s := by
  classical
  simp [monoSets]

lemma ramsey_subset {k n R : ℕ} (hR : RamseyAt k n R) {V : Type*}
    (c : Finset V → Bool) (t : Finset V) (ht : t.card = R) :
    ∃ s : Finset V, s ⊆ t ∧ s.card = n ∧ Mono k c s := by
  classical
  let f : Fin R → V := fun i => (t.equivFinOfCardEq ht).symm i
  have hf : Function.Injective f := fun _ _ h =>
    (t.equivFinOfCardEq ht).symm.injective (Subtype.ext h)
  obtain ⟨u, hu, b, hb⟩ := hR (fun e => c (e.image f))
  refine ⟨u.image f, image_subset_iff.mpr (fun i _ => ((t.equivFinOfCardEq ht).symm i).property),
    (card_image_of_injective u hf).trans hu, b, ?_⟩
  intro e he hek
  obtain ⟨d, hd, rfl⟩ := subset_image_iff.mp he
  exact hb d hd (by simpa only [card_image_of_injective d hf] using hek)


lemma blowup_cover {k n h m : ℕ} (hbad : ¬ RamseyAt k n h) :
    ∃ (c : Finset (Fin h × Fin m) → Bool) (pairs : Finset (Finset (Fin h × Fin m))),
      pairs.card ≤ h * m.choose 2 ∧
      (∀ p ∈ pairs, p.card = 2) ∧
      (∀ s, s.card = n → Mono k c s → ∃ p ∈ pairs, p ⊆ s) := by
  classical
  simp only [RamseyAt, not_forall, not_exists] at hbad
  obtain ⟨d, hd⟩ := hbad
  let fiberPairs (i : Fin h) : Finset (Finset (Fin h × Fin m)) :=
    ((univ : Finset (Fin m)).powersetCard 2).image (fun p => p.image (Prod.mk i))
  refine ⟨fun e => d (e.image Prod.fst), univ.biUnion fiberPairs, ?_, ?_, ?_⟩
  · simpa only [card_univ, Fintype.card_fin] using
      (card_biUnion_le_card_mul univ fiberPairs (m.choose 2) (fun i _ => by
        dsimp [fiberPairs]
        exact card_image_le.trans (by simp)))
  · intro p hp
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hi
    rw [card_image_of_injective q (fun _ _ hxy => congrArg Prod.snd hxy)]
    exact (mem_powersetCard.mp hq).2
  · intro s hs hm
    have hinj : ¬ Set.InjOn Prod.fst (s : Set (Fin h × Fin m)) := by
      intro hi
      apply hd (s.image Prod.fst)
      refine ⟨(card_image_of_injOn hi).trans hs, ?_⟩
      obtain ⟨b, hb⟩ := hm
      refine ⟨b, ?_⟩
      intro e he hek
      obtain ⟨a, ha, rfl⟩ := subset_image_iff.mp he
      exact hb a ha (by rwa [card_image_of_injOn (hi.mono (coe_subset.mpr ha))] at hek)
    unfold Set.InjOn at hinj
    push Not at hinj
    obtain ⟨x, hx, y, hy, hxy, hne⟩ := hinj
    have hsnd : x.2 ≠ y.2 := fun he => hne (Prod.ext hxy he)
    refine ⟨{x, y}, mem_biUnion.mpr ⟨x.1, mem_univ _, ?_⟩, ?_⟩
    · refine mem_image.mpr ⟨{x.2, y.2}, mem_powersetCard.mpr ⟨subset_univ _, card_pair hsnd⟩, ?_⟩
      have hyx : (x.1, y.2) = y := Prod.ext hxy rfl
      simp [hyx]
    · exact insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩

end OMA.Mo330890

open OMA.S_mo_330890 OMA.Mo330890 Finset

theorem OMA.solution : type_of% @OMA.S_mo_330890.main := by
  classical
  intro k n hk hkn
  constructor
  · intro R N hnR _ hR c
    have h := card_le_of_cover hnR (monoSets k n c)
      ((univ : Finset (Fin N)).powersetCard R)
      (fun _ hs => (mem_monoSets.mp hs).1) (fun _ ht => (mem_powersetCard.mp ht).2)
      (fun t ht => by
        obtain ⟨s, hst, hs, hm⟩ := ramsey_subset hR c t (mem_powersetCard.mp ht).2
        exact ⟨s, mem_monoSets.mpr ⟨hs, hm⟩, hst⟩)
    simpa only [card_powersetCard, card_univ, Fintype.card_fin] using h
  · intro h hbad m
    obtain ⟨c, pairs, hpairs, hcard, hcover⟩ := blowup_cover (m := m) hbad
    refine ⟨c, ?_⟩
    have hbound := card_le_of_cover (hk.trans hkn) pairs (monoSets k n c)
      hcard (fun _ hs => (mem_monoSets.mp hs).1) (fun s hs =>
        hcover s (mem_monoSets.mp hs).1 (mem_monoSets.mp hs).2)
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      hbound.trans (Nat.mul_le_mul_right _ hpairs)
