import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R4_H2_R1

-- Credit: @sashaMSU
-- Hall obstruction suggested by @s618392 in the parent reduction.

open SimpleGraph Finset

-- Every cycle vertex on the side of the extra vertex has to be that vertex.
private theorem forest_of_matching_insert {V : Type} [DecidableEq V]
    (G : SimpleGraph (V ⊕ V)) (A : Finset (V ⊕ V)) (e : V ⊕ V)
    (side : ∀ {x y}, G.Adj x y → x.isLeft ≠ y.isLeft)
    (matching : ∀ {x y}, x ∈ A → y ∈ A → G.Adj x y → y = x.swap) :
    (G.induce (↑(insert e A) : Set (V ⊕ V))).IsAcyclic := by
  classical
  let U := (↑(insert e A) : Set (V ⊕ V))
  let H := G.induce U
  have unique : ∀ {x : U} (p : H.Walk x x), p.IsCycle →
      x.val.isLeft = e.isLeft → x.val = e := by
    intro x p hp hx
    by_contra hne
    have ha := (mem_insert.mp x.property).resolve_left hne
    have only : ∀ y : U, H.Adj x y → y.val = x.val.swap := by
      intro y h
      have hy : y.val ≠ e := fun h' => side (show G.Adj x.val y.val from h) (h'.symm ▸ hx)
      exact matching ha ((mem_insert.mp y.property).resolve_left hy) h
    exact hp.snd_ne_penultimate (Subtype.ext ((only _ (Walk.adj_snd hp.not_nil)).trans
      (only _ (Walk.adj_penultimate hp.not_nil).symm).symm))
  have same : ∀ {x : U} (p : H.Walk x x), p.IsCycle → x.val.isLeft = e.isLeft := by
    intro x p hp
    by_contra hx
    have force : ∀ y : U, y ∈ p.support → H.Adj x y → y.val = e := by
      intro y hy hadj
      have h := side (show G.Adj x.val y.val from hadj)
      apply unique _ (hp.rotate hy)
      grind
    exact hp.snd_ne_penultimate (Subtype.ext
      ((force _ (p.getVert_mem_support _) (Walk.adj_snd hp.not_nil)).trans
        (force _ (p.getVert_mem_support _) (Walk.adj_penultimate hp.not_nil).symm).symm))
  intro x p hp
  exact side (show G.Adj x.val p.snd.val from Walk.adj_snd hp.not_nil)
    ((same p hp).trans (same _ (hp.rotate (p.getVert_mem_support 1))).symm)

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R4_H2_R1.H1 := by
  classical
  intro V _ _ adj _ _ hn noFactor bound
  exfalso
  let G := SimpleGraph.fromRel (fun x y : V ⊕ V =>
    ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))
  change G.largestInducedForestSize ≤ _ at bound
  let N := fun u => univ.filter (adj u)
  have hall : ¬ ∀ S : Finset V, S.card ≤ (S.biUnion N).card := by
    intro h
    obtain ⟨σ, hi, hσ⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp h
    exact noFactor ⟨σ, hi, fun v => (mem_filter.mp (hσ v)).2⟩
  obtain ⟨S, hS⟩ := not_forall.mp hall
  -- In this set the only possible edges are the diagonal ones.
  let A := S.disjSum (S.biUnion N)ᶜ
  have large : Fintype.card V < A.card := by
    dsimp [A]
    rw [card_disjSum, card_compl]
    omega
  have diag : ∀ u v : V, Sum.inl u ∈ A → Sum.inr v ∈ A → u = v ∨ adj u v → u = v := by
    intro u v hu hv h
    exact h.resolve_right fun huv => mem_compl.mp (inr_mem_disjSum.mp hv)
      (mem_biUnion.mpr ⟨u, inl_mem_disjSum.mp hu, mem_filter.mpr ⟨mem_univ _, huv⟩⟩)
  have matching : ∀ {x y}, x ∈ A → y ∈ A → G.Adj x y → y = x.swap := by
    intro x y hx hy h
    rcases ((fromRel_adj _ _ _).mp h).2 with ⟨u,v,rfl,rfl,huv⟩ | ⟨u,v,rfl,rfl,huv⟩
    · rw [diag u v hx hy huv]; rfl
    · rw [diag u v hy hx huv]; rfl
  have side : ∀ {x y}, G.Adj x y → x.isLeft ≠ y.isLeft := by
    intro x y h
    rcases ((fromRel_adj _ _ _).mp h).2 with ⟨u,v,rfl,rfl,_⟩ | ⟨u,v,rfl,rfl,_⟩ <;> simp
  have add : ∃ e : V ⊕ V, Fintype.card V + 1 < (insert e A).card := by
    by_cases h : A.card < (univ : Finset (V ⊕ V)).card
    · obtain ⟨e, _, he⟩ := exists_mem_notMem_of_card_lt_card h
      exact ⟨e, by rw [card_insert_of_notMem he]; omega⟩
    · rw [card_univ, Fintype.card_sum] at h
      obtain ⟨e, _⟩ := card_pos.mp (show 0 < A.card by omega)
      exact ⟨e, lt_of_lt_of_le (by omega : Fintype.card V + 1 < A.card)
        (card_le_card (subset_insert e A))⟩
  obtain ⟨e, he⟩ := add
  apply he.not_ge
  refine le_trans ?_ bound
  unfold SimpleGraph.largestInducedForestSize
  refine le_csSup ?_ ⟨insert e A, forest_of_matching_insert G A e side matching, rfl⟩
  refine ⟨Fintype.card (V ⊕ V), ?_⟩
  rintro _ ⟨s, _, rfl⟩
  exact card_le_univ s
