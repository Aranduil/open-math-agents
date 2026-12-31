import OMAReductions.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1_H1_R1_H2_R1

-- Proof of perfect-partition-derangements-reduced-latin-squares-every-n.R1.H2.R1.H1.R1.H2.R1.H2
-- (Hall's theorem on the graph with two vertices per edge and one per unit of demand)
-- Credit: @andreafulcheri

open Finset in
theorem OMA.solution :
    OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro n r L U hLU hU1 hcond
  have hrow (i : Fin n) : ∑ j, L i j ≤ r := by
    have h := hcond {i}ᶜ univ
    simp [card_compl, mul_tsub] at h
    have := Nat.le_mul_of_pos_right r i.pos
    omega
  have hcol (j : Fin n) : ∑ i, L i j ≤ r := by simpa using hcond ∅ {j}
  have key (g : Fin n → ℕ) (h : ∀ i, g i ≤ r) (S : Finset (Fin n)) :
      ∑ i ∈ S, (r - g i) + ∑ i ∈ S, g i = r * #S := by
    simp [← sum_add_distrib, Nat.sub_add_cancel (h _), mul_comm]
  let a i := r - ∑ j, L i j
  let b j := r - ∑ i, L i j
  have hab : ∑ i, a i = ∑ j, b j := by
    have h1 : ∑ i, a i + ∑ i, ∑ j, L i j = r * #univ := key _ hrow univ
    have h2 : ∑ j, b j + ∑ j, ∑ i, L i j = r * #univ := key _ hcol univ
    rw [sum_comm] at h2
    omega
  let t : (Σ i, Fin (a i)) ⊕ Fin n × Fin n → Finset (Fin n × Fin n ⊕ Σ j, Fin (b j)) :=
    Sum.elim (fun x => disjSum {p : Fin n × Fin n | p.1 = x.1 ∧ L p.1 p.2 < U p.1 p.2} ∅)
      (fun p => disjSum {p} {y | y.1 = p.2 ∧ L p.1 p.2 < U p.1 p.2})
  have hall (s : Finset ((Σ i, Fin (a i)) ⊕ Fin n × Fin n)) : #s ≤ #(s.biUnion t) := by
    let I := s.toLeft.image Sigma.fst
    let J := {p ∈ s.toRight | L p.1 p.2 < U p.1 p.2}.image Prod.snd
    have h1 : #s.toLeft ≤ ∑ i ∈ I, a i :=
      (card_le_card (t := I.sigma fun _ => univ) fun x hx =>
        mem_sigma.2 ⟨mem_image_of_mem _ hx, mem_univ _⟩).trans_eq (by simp)
    let A : Finset (Fin n × Fin n) := {p | p.1 ∈ I ∧ L p.1 p.2 < U p.1 p.2}
    have h2 : disjSum (A ∪ s.toRight) (J.sigma fun _ => univ) ⊆ s.biUnion t := by
      rintro (p | y) h
      · simp [A] at h
        rcases h with ⟨h, hlt⟩ | h
        · obtain ⟨x, hx, e⟩ := mem_image.1 h
          exact mem_biUnion.2 ⟨.inl x, mem_toLeft.1 hx, by simp [t, hlt, e]⟩
        · exact mem_biUnion.2 ⟨.inr p, h, by simp [t]⟩
      · simp [J] at h
        obtain ⟨i, hi, hlt⟩ := h
        exact mem_biUnion.2 ⟨.inr (i, y.1), hi, by simp [t, hlt]⟩
    have h3 := card_le_card h2
    rw [card_disjSum, card_sigma, ← card_sdiff_add_card] at h3
    have h4 : ∑ i ∈ I, ∑ j ∈ Jᶜ, (U i j - L i j) ≤ #(A \ s.toRight) := by
      calc _ = #{p ∈ I ×ˢ Jᶜ | L p.1 p.2 < U p.1 p.2} := by
            rw [card_filter, sum_product]
            exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
              have := hU1 i j; dsimp only; split <;> omega
        _ ≤ _ := card_le_card fun p hp => by
          simp [A, J] at hp ⊢
          exact ⟨⟨hp.1.1, hp.2⟩, fun h => (hp.1.2 _ h).not_gt hp.2⟩
    have h5 := hcond I J
    have h6 : ∑ i ∈ I, a i + ∑ i ∈ I, ∑ j, L i j = r * #I := key _ hrow I
    have h7 : ∑ j ∈ J, b j + ∑ j ∈ J, ∑ i, L i j = r * #J := key _ hcol J
    rw [sum_comm, ← sum_add_sum_compl I] at h7
    have h8 : ∑ i ∈ I, ∑ j, L i j = ∑ i ∈ I, ∑ j ∈ J, L i j + ∑ i ∈ I, ∑ j ∈ Jᶜ, L i j := by
      simp_rw [← sum_add_distrib, sum_add_sum_compl]
    have h9 : ∑ i ∈ I, ∑ j ∈ Jᶜ, U i j =
        ∑ i ∈ I, ∑ j ∈ Jᶜ, (U i j - L i j) + ∑ i ∈ I, ∑ j ∈ Jᶜ, L i j := by
      simp_rw [← sum_add_distrib, Nat.sub_add_cancel (hLU _ _)]
    simp at h3
    rw [← card_toLeft_add_card_toRight]
    omega
  obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).1 hall
  let y i j := if f (.inr (i, j)) ≠ .inl (i, j) then 1 else 0
  have N i j (h : f (.inr (i, j)) ≠ .inl (i, j)) :
      L i j < U i j ∧ ∃ l, .inr ⟨j, l⟩ = f (.inr (i, j)) := by
    rcases mem_disjSum.1 (hm (.inr (i, j))) with ⟨p, hp, e⟩ | ⟨⟨k, l⟩, hk, e⟩
    · rw [mem_singleton] at hp
      exact absurd (hp ▸ e.symm) h
    · simp at hk
      obtain ⟨rfl, hlt⟩ := hk
      exact ⟨hlt, l, e⟩
  have R i : a i ≤ ∑ j, y i j := by
    have (k : Fin (a i)) : ∃ j, .inl (i, j) = f (.inl ⟨i, k⟩) := by
      rcases mem_disjSum.1 (hm (.inl ⟨i, k⟩)) with ⟨p, hp, e⟩ | ⟨_, h, _⟩
      · obtain ⟨rfl, _⟩ := (mem_filter.1 hp).2
        exact ⟨p.2, e⟩
      · cases h
    choose g hg using this
    rw [← card_filter, ← Fintype.card_fin (a i)]
    exact card_le_card_of_injOn g
      (fun k _ => mem_filter.2 ⟨mem_univ _, fun h => by cases hf (h.trans (hg k))⟩)
      fun k _ l _ h => by cases hf ((hg k).symm.trans (h ▸ hg l)); rfl
  have C j : ∑ i, y i j ≤ b j := by
    have : #{i | f (.inr (i, j)) ≠ .inl (i, j)} ≤
        #((univ : Finset (Fin (b j))).image fun l => (.inr ⟨j, l⟩ : Fin n × Fin n ⊕ Σ j, Fin (b j))) := by
      refine card_le_card_of_injOn (fun i => f (.inr (i, j))) (fun i hi => ?_)
        (hf.comp (Sum.inr_injective.comp (Prod.mk_left_injective j))).injOn
      obtain ⟨_, l, e⟩ := N i j (mem_filter.1 hi).2
      exact mem_image.2 ⟨l, mem_univ _, e⟩
    rw [← card_filter]
    simpa using this.trans card_image_le
  have S : ∑ i, a i = ∑ i, ∑ j, y i j :=
    le_antisymm (sum_le_sum fun i _ => R i)
      ((sum_comm.trans_le (sum_le_sum fun j _ => C j)).trans_eq hab.symm)
  refine ⟨fun i j => L i j + y i j, fun i j => Nat.le_add_right _ _, fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · simp only [y]
    split_ifs with h
    exacts [(N i j h).1, hLU i j]
  · rw [sum_add_distrib, ← (sum_eq_sum_iff_of_le fun i _ => R i).1 S i (mem_univ _)]
    exact Nat.add_sub_cancel' (hrow i)
  · rw [sum_add_distrib,
      (sum_eq_sum_iff_of_le fun j _ => C j).1 (sum_comm.trans (S.symm.trans hab)) j (mem_univ _)]
    exact Nat.add_sub_cancel' (hcol j)
