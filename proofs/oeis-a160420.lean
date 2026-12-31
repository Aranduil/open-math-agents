import OMAStatements.S_oeis_a160420

open Finset OMA.S_oeis_a160420

private def PInv (S : Finset Toothpick) : Prop := ∀ t ∈ S, (t.2 = true ↔ (t.1.1 + t.1.2) % 2 = 0)
private def dbl (p : ℤ × ℤ) : ℤ × ℤ := (2 * p.1, 2 * p.2)
private def oddPts (S : Finset Toothpick) : Finset (ℤ × ℤ) :=
  (S ×ˢ ({-1, 1} : Finset ℤ)).image fun x => pt (2 * x.1.1.1, 2 * x.1.1.2) x.1.2 x.2

private lemma inv_stage : ∀ n, PInv (stage n)
  | 0 => by simp [PInv, stage]
  | 1 => by simp [PInv, stage]
  | n + 2 => fun x hx => by
    have h := inv_stage (n + 1)
    simp only [stage, step, mem_union, mem_biUnion, mem_image] at hx
    rcases hx with hx | ⟨⟨⟨c1, c2⟩, v⟩, ht, e, he, rfl⟩
    · exact h x hx
    · have h1 := h _ ht
      simp only [exposedEnds, mem_filter, mem_insert, mem_singleton] at he
      rcases he.1 with rfl | rfl <;> cases v <;> simp [pt] at h1 ⊢ <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a160420.main := by
  intro n
  set S := stage n
  have h := inv_stage n
  have dec : (S.biUnion fun t => cover 2 (2 * t.1.1, 2 * t.1.2) t.2) =
      (S.biUnion fun t => cover 1 t.1 t.2).image dbl ∪ oddPts S := by
    ext p
    simp only [cover, oddPts, mem_biUnion, mem_union, mem_image, mem_range, mem_product, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨⟨c1, c2⟩, v⟩, ht, i, hi, rfl⟩
      interval_cases i
      · exact Or.inl ⟨_, ⟨_, ht, 0, by omega, rfl⟩, by cases v <;> simp [pt, dbl] <;> ring⟩
      · exact Or.inr ⟨(((c1, c2), v), -1), ⟨ht, Or.inl rfl⟩, by cases v <;> simp [pt]⟩
      · exact Or.inl ⟨_, ⟨_, ht, 1, by omega, rfl⟩, by cases v <;> simp [pt, dbl]⟩
      · exact Or.inr ⟨(((c1, c2), v), 1), ⟨ht, Or.inr rfl⟩, by cases v <;> simp [pt]⟩
      · exact Or.inl ⟨_, ⟨_, ht, 2, by omega, rfl⟩, by cases v <;> simp [pt, dbl] <;> ring⟩
    · rintro (⟨q, ⟨⟨⟨c1, c2⟩, v⟩, ht, i, hi, rfl⟩, rfl⟩ | ⟨⟨⟨⟨c1, c2⟩, v⟩, s⟩, ⟨ht, hs⟩, rfl⟩)
      · exact ⟨_, ht, 2 * i, by omega, by cases v <;> simp [pt, dbl] <;> ring⟩
      · rcases hs with rfl | rfl
        · exact ⟨_, ht, 1, by omega, by cases v <;> simp [pt]⟩
        · exact ⟨_, ht, 3, by omega, by cases v <;> simp [pt]⟩
  have disj : Disjoint ((S.biUnion fun t => cover 1 t.1 t.2).image dbl) (oddPts S) := by
    rw [disjoint_left]; rintro p hp1 hp2
    simp only [cover, oddPts, mem_biUnion, mem_image, mem_range, mem_product, mem_insert, mem_singleton] at hp1 hp2
    obtain ⟨q, ⟨⟨⟨c1, c2⟩, v⟩, -, i, -, rfl⟩, rfl⟩ := hp1
    obtain ⟨⟨⟨⟨d1, d2⟩, w⟩, s⟩, ⟨-, hs⟩, h'⟩ := hp2
    cases v <;> cases w <;> simp [pt, dbl, Prod.ext_iff] at h' <;> omega
  have dinj : Function.Injective dbl := fun _ _ h => by simp only [dbl, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  have codd : (oddPts S).card = 2 * S.card := by
    rw [oddPts, card_image_of_injOn, card_product]; · simp [mul_comm]
    rintro ⟨⟨⟨c1, c2⟩, v⟩, s⟩ hx ⟨⟨⟨d1, d2⟩, w⟩, t⟩ hy hxy
    simp only [coe_product, Set.mem_prod, mem_coe, mem_insert, mem_singleton] at hx hy
    have h1 := h _ hx.1; have h2 := h _ hy.1; have hs := hx.2; have ht := hy.2
    simp only at h1 h2 hxy
    cases v <;> cases w <;> simp [pt, Prod.ext_iff] at h1 h2 hxy ⊢ <;> omega
  change (S.biUnion fun t => cover 2 (2 * t.1.1, 2 * t.1.2) t.2).card = (S.biUnion fun t => cover 1 t.1 t.2).card + 2 * S.card
  rw [dec, card_union_of_disjoint disj, card_image_of_injective _ dinj, codd]
