import OMAReductions.R_efx_existence_additive_R2_H2_R1_H2_R1_H1_R2

/-!
Rank edges of permutation matchings by successive deletion. Average the
failures over positions, then partition the surviving permutations by the
value at the chosen position. Each new rank is smaller than all previous
ones, leaving their counted families unchanged. When no matching remains,
Hall's theorem supplies the required rectangle.
-/

open Finset
open scoped Classical

variable {n : ℕ}

private lemma deficit (E : Finset (Fin n × Fin n))
    (h : ¬ ∃ σ : Equiv.Perm (Fin n), ∀ k, (σ k, k) ∈ E) :
    ∃ A B : Finset (Fin n), n < A.card + B.card ∧ ∀ i ∈ A, ∀ j ∈ B, (i, j) ∉ E := by
  let t (j : Fin n) := univ.filter fun i => (i, j) ∈ E
  have fail : ¬ ∀ B : Finset (Fin n), B.card ≤ (B.biUnion t).card := by
    intro hall
    obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
    exact h ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
      fun j => (mem_filter.mp (hmem j)).2⟩
  obtain ⟨B, hB⟩ := not_forall.mp fail
  refine ⟨(B.biUnion t)ᶜ, B, ?_, ?_⟩
  · rw [card_compl, Fintype.card_fin]
    omega
  · intro i hi j hj hij
    exact mem_compl.mp hi (mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_univ i, hij⟩⟩)

private def frequent (P : Equiv.Perm (Fin n) → Fin n → Prop)
    (j : Fin n) (F : Finset (Equiv.Perm (Fin n))) : Prop :=
  0 < F.card ∧ F.card ≤ n * (F.filter fun σ => P σ j).card

private lemma choose_edge (S : Finset (Equiv.Perm (Fin n))) (hs : S.Nonempty)
    (P : Equiv.Perm (Fin n) → Fin n → Prop) (h : ∀ σ, ∃ j, P σ j) :
    ∃ j i : Fin n, frequent P j (S.filter fun σ => σ j = i) := by
  let T := fun j => S.filter fun σ => P σ j
  have hu : S ⊆ univ.biUnion T := by
    intro σ hσ
    obtain ⟨j, hj⟩ := h σ
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨hσ, hj⟩⟩
  have hsum : S.card ≤ ∑ j, (T j).card := (card_le_card hu).trans card_biUnion_le
  have hcol : (∑ _ : Fin n, S.card) ≤ ∑ j, n * (T j).card := by
    rw [← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul_left n hsum
  obtain ⟨j₀, _⟩ := h (Equiv.refl _)
  obtain ⟨j, _, hj⟩ := exists_le_of_sum_le ⟨j₀, mem_univ _⟩ hcol
  let f := fun σ : Equiv.Perm (Fin n) => σ j
  have hm : Set.MapsTo f (↑(T j)) (↑(S.image f)) := by
    intro σ hσ
    exact mem_image_of_mem f (mem_filter.mp hσ).1
  have hrow : (∑ i ∈ S.image f, (S.filter fun σ => f σ = i).card) ≤
      ∑ i ∈ S.image f, n * ((T j).filter fun σ => f σ = i).card := by
    rw [← Finset.mul_sum, ← card_eq_sum_card_image f S, ← card_eq_sum_card_fiberwise hm]
    exact hj
  obtain ⟨i, hi, hi'⟩ := exists_le_of_sum_le (hs.image f) hrow
  refine ⟨j, i, ?_, ?_⟩
  · obtain ⟨σ, hσ, he⟩ := mem_image.mp hi
    exact card_pos.mpr ⟨σ, mem_filter.mpr ⟨hσ, he⟩⟩
  · simpa only [T, f, filter_filter, and_comm] using hi'

private def family (r : Fin n × Fin n → ℕ) (x : Fin n × Fin n) :=
  univ.filter fun σ : Equiv.Perm (Fin n) =>
    σ x.2 = x.1 ∧ ∀ k, r (σ k, k) ≤ r x

private def validRanks (P : Equiv.Perm (Fin n) → Fin n → Prop)
    (r : Fin n × Fin n → ℕ) : Prop :=
  ∀ x, 0 < r x → (∀ y, r x = r y → x = y) ∧ frequent P x.2 (family r x)

private lemma eliminate_edges (P : Equiv.Perm (Fin n) → Fin n → Prop)
    (hP : ∀ σ, ∃ j, P σ j) (E : Finset (Fin n × Fin n)) (r : Fin n × Fin n → ℕ)
    (free : ∀ x, r x = 0 ↔ x ∈ E) (large : ∀ x, 0 < r x → E.card < r x)
    (valid : validRanks P r) :
    ∃ R : Fin n × Fin n → ℕ, validRanks P R ∧
      ∃ A B : Finset (Fin n), n < A.card + B.card ∧ ∀ i ∈ A, ∀ j ∈ B, 0 < R (i, j) := by
  induction E using Finset.strongInductionOn generalizing r with
  | _ E ih =>
    let S := univ.filter fun σ : Equiv.Perm (Fin n) => ∀ k, (σ k, k) ∈ E
    by_cases hs : S.Nonempty
    · obtain ⟨j, i, hF⟩ := choose_edge S hs P hP
      let e := (i, j)
      have he : e ∈ E := by
        obtain ⟨σ, hσ⟩ := card_pos.mp hF.1
        obtain ⟨hm, hi⟩ := mem_filter.mp hσ
        change (i, j) ∈ E
        rw [← hi]
        exact (mem_filter.mp hm).2 j
      have hpos : 0 < E.card := card_pos.mpr ⟨e, he⟩
      have hzero := (free e).mpr he
      let u := fun x => if x = e then E.card else r x
      have hue : u e = E.card := if_pos rfl
      have old (x) (hx : x ≠ e) : u x = r x := if_neg hx
      have cut (x) (b : ℕ) (hb : E.card ≤ b) : u x ≤ b ↔ r x ≤ b := by
        by_cases hx : x = e
        · rw [hx, hue, hzero]
          exact iff_of_true hb (Nat.zero_le _)
        · rw [old x hx]
      have at_cut (x) : u x ≤ E.card ↔ x ∈ E := by
        rw [cut x _ le_rfl, ← free x]
        exact ⟨fun hx => Nat.eq_zero_of_not_pos fun h => (large x h).not_ge hx,
          fun hx => hx ▸ Nat.zero_le _⟩
      refine ih (E.erase e) (erase_ssubset he) u ?_ ?_ ?_
      · intro x
        by_cases hx : x = e
        · subst x
          rw [hue]
          simp [hpos.ne']
        · rw [old x hx, free, mem_erase, and_iff_right hx]
      · intro x hx
        apply lt_of_lt_of_le (card_erase_lt_of_mem he)
        by_cases hxe : x = e
        · rw [hxe, hue]
        · rw [old x hxe] at hx ⊢
          exact (large x hx).le
      · intro x hx
        by_cases hxe : x = e
        · subst x
          constructor
          · intro y hy
            by_contra hne
            rw [hue, old y (Ne.symm hne)] at hy
            have := large y (hy ▸ hpos)
            omega
          · have hfamily : family u e = S.filter (fun σ => σ j = i) := by
              ext σ
              simp only [family, S, mem_filter, mem_univ, true_and, hue, at_cut]
              exact and_comm
            rw [hfamily]
            exact hF
        · have hu := old x hxe
          have hp : 0 < r x := hu ▸ hx
          have hgt := large x hp
          constructor
          · intro y hy
            by_cases hye : y = e
            · rw [hu, hye, hue] at hy
              exact (hgt.ne hy.symm).elim
            rw [hu, old y hye] at hy
            exact (valid x hp).1 y hy
          · have hfamily : family u x = family r x := by
              ext σ
              simp only [family, mem_filter, hu, cut _ _ hgt.le]
            rw [hfamily]
            exact (valid x hp).2
    · have hn : ¬ ∃ σ : Equiv.Perm (Fin n), ∀ k, (σ k, k) ∈ E := by
        rintro ⟨σ, hσ⟩
        exact hs ⟨σ, mem_filter.mpr ⟨mem_univ _, hσ⟩⟩
      obtain ⟨A, B, hc, hm⟩ := deficit E hn
      refine ⟨r, valid, A, B, hc, ?_⟩
      intro i hi j hj
      exact Nat.pos_of_ne_zero fun hz => hm i hi j hj ((free _).mp hz)

theorem OMA.solution : OMA.R_efx_existence_additive_R2_H2_R1_H2_R1_H1_R2.H1 := by
  intro n P hP
  obtain ⟨r, hv, A, B, hc, hm⟩ :=
    eliminate_edges P hP univ (fun _ => 0) (by simp) (by simp) (by simp [validRanks])
  refine ⟨fun i j => r (i, j), ?_, ⟨A, B, hc, hm⟩, ?_⟩
  · intro i j k l hp he
    exact Prod.mk.inj ((hv (i, j) hp).1 (k, l) he)
  · intro i j hp
    exact (hv (i, j) hp).2
