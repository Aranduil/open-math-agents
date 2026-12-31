import OMAReductions.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1_H2_R1

-- Credit: @PythonProgrammer77
-- The six families and the maximal-word pullback follow @yofabrick,
-- https://github.com/lefttosolve2/open-math-agents/blob/a7f6ea1cd06712f6c0b44907b5839b04dc5619d2/reductions/neural-code-max-closed-dimension-grows.R1.H1.R1.H2.R1.H2.R1.lean

/-!
# A single obstruction for six families of maximal words

Work in the convex set S of the missing singleton's neuron.
The four other sets A, B, C, D cover S. Put T = C ∪ D.
Every listed family has AB, AC and BC intersections in S, but
neither ABC nor ABD. We show this is impossible.

Choose x in S ∩ A ∩ B. For y in S ∩ C, the segment from x to y
meets both sides of the closed cover by A ∪ B and T, hence it
meets their intersection. Classify y by whether such a hit occurs
in A or in B. Each class is closed by compactness of [0,1], and
each is nonempty by the AC and BC witnesses. Connectedness gives
a common y. Of the two hits on that ray, the earlier lies in both
A and B by convexity, contradicting the forbidden triples.

Only C needs to connect the two witnesses. D can be disconnected
from C, so a proof requiring connectedness of T would lose cases.
-/

open Set OMA.S_neural_code_max_closed_dimension_grows

private lemma ray_closed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) {T : Set E} (hT : IsClosed T) :
    IsClosed {y : E | ∃ z ∈ segment ℝ x y, z ∈ T} := by
  let f : E × Icc (0:ℝ) 1 → E := fun p => AffineMap.lineMap x p.1 p.2.val
  have hf : Continuous f := by
    simp only [f, AffineMap.lineMap_apply_module]
    fun_prop
  have h : {y : E | ∃ z ∈ segment ℝ x y, z ∈ T} = Prod.fst '' (f ⁻¹' T) := by
    ext y
    simp only [mem_ofPred_eq, segment_eq_image_lineMap]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hm⟩
      exact ⟨(y, ⟨t, ht⟩), hm, rfl⟩
    · rintro ⟨⟨z, t⟩, hm, rfl⟩
      exact ⟨_, ⟨t.val, t.property, rfl⟩, hm⟩
  rw [h]
  exact isClosedMap_fst_of_compactSpace _ (hT.preimage hf)

private lemma earlier_hit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} {A : Set E} (hA : Convex ℝ A) (hx : x ∈ A)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : AffineMap.lineMap x y t ∈ A) :
    AffineMap.lineMap x y s ∈ A := by
  let f : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  have h : f s ∈ f '' segment ℝ 0 t :=
    mem_image_of_mem f (by rw [segment_eq_Icc (hs.trans hst)]; exact ⟨hs, hst⟩)
  rw [image_segment] at h
  exact hA.segment_subset (show f 0 ∈ A by simpa [f]) ht h

/-- A connected part of the third closed set cannot meet both sides
of the cover unless that set meets their overlap. -/
private lemma ray_obstruction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S A B C T : Set E} (s : Convex ℝ S)
    (ca : IsClosed A) (cb : IsClosed B) (ct : IsClosed T)
    (a : Convex ℝ A) (b : Convex ℝ B) (c : Convex ℝ C) (sub : C ⊆ T)
    (cover : S ⊆ (A ∪ B) ∪ T)
    (ab : (S ∩ A ∩ B).Nonempty) (ac : (S ∩ A ∩ C).Nonempty)
    (bc : (S ∩ B ∩ C).Nonempty) : (S ∩ A ∩ B ∩ T).Nonempty := by
  obtain ⟨x, ⟨xs, xa⟩, xb⟩ := ab
  obtain ⟨p, ⟨ps, pa⟩, pc⟩ := ac
  obtain ⟨q, ⟨qs, qb⟩, qc⟩ := bc
  let R (V : Set E) := {y | ∃ z ∈ segment ℝ x y, z ∈ V ∩ T}
  have split : S ∩ C ⊆ R A ∪ R B := by
    intro y hy
    obtain ⟨z, hz, hab, ht⟩ := isPreconnected_closed_iff.mp
      (convex_segment (𝕜 := ℝ) x y).isPreconnected _ _ (ca.union cb) ct
      ((s.segment_subset xs hy.1).trans cover)
      ⟨x, left_mem_segment ℝ x y, Or.inl xa⟩ ⟨y, right_mem_segment ℝ x y, sub hy.2⟩
    rcases hab with ha | hb
    · exact Or.inl ⟨z, hz, ha, ht⟩
    · exact Or.inr ⟨z, hz, hb, ht⟩
  obtain ⟨y, hy, ⟨u, hu, ua, ut⟩, ⟨v, hv, vb, vt⟩⟩ :=
    isPreconnected_closed_iff.mp (s.inter c).isPreconnected (R A) (R B)
      (ray_closed x (ca.inter ct)) (ray_closed x (cb.inter ct)) split
      ⟨p, ⟨ps, pc⟩, p, right_mem_segment ℝ x p, pa, sub pc⟩
      ⟨q, ⟨qs, qc⟩, q, right_mem_segment ℝ x q, qb, sub qc⟩
  rw [segment_eq_image_lineMap] at hu hv
  obtain ⟨i, hi, rfl⟩ := hu
  obtain ⟨j, hj, rfl⟩ := hv
  rcases le_total i j with h | h
  · exact ⟨_, ⟨⟨s.lineMap_mem xs hy.1 hi, ua⟩, earlier_hit b xb hi.1 h vb⟩, ut⟩
  · exact ⟨_, ⟨⟨s.lineMap_mem xs hy.1 hj, earlier_hit a xa hj.1 h ua⟩, vb⟩, vt⟩

theorem OMA.solution : OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n _ C _ _ _ i e hmiss d U code good F bad
  have common :
      (∃ t ∈ F, 0 ∈ t ∧ 1 ∈ t) ∧ (∃ t ∈ F, 0 ∈ t ∧ 2 ∈ t) ∧
      (∃ t ∈ F, 1 ∈ t ∧ 2 ∈ t) ∧
      ∀ t ∈ F, 0 ∈ t → 1 ∈ t → 2 ∉ t ∧ 3 ∉ t := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at bad
    rcases bad with h|h|h|h|h|h <;> rw [h] <;> decide
  let v : Fin 4 → Fin n := fun a => (e a).val
  let V := fun a => U (v a)
  have pair (a b : Fin 4) (h : ∃ t ∈ F, a ∈ t ∧ b ∈ t) :
      (U i ∩ V a ∩ V b).Nonempty := by
    obtain ⟨t, ht, ha, hb⟩ := h
    have hw : insert i (t.image v) ∈ C := ((Finset.mem_filter.mp ht).2).1
    obtain ⟨x, hx⟩ := (code _).mp hw
    exact ⟨x, ⟨(hx i).mpr (Finset.mem_insert_self _ _),
      (hx _).mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem v ha))⟩,
      (hx _).mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem v hb))⟩
  have other (j : Fin n) (h : j ≠ i) : ∃ a, v a = j := by
    let u : ↥(Finset.univ.erase i) := ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
    exact ⟨e.symm u, by simp [v, u]⟩
  have cover : U i ⊆ (V 0 ∪ V 1) ∪ (V 2 ∪ V 3) := by
    intro y hy
    by_contra hm
    have hn (a : Fin 4) : y ∉ V a := by
      intro ha
      apply hm
      fin_cases a
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr ha)
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr ha)
    apply hmiss
    refine (code _).mpr ⟨y, fun j => ?_⟩
    by_cases hj : j = i
    · simp [hj, hy]
    obtain ⟨a, rfl⟩ := other j hj
    simp [hj, show y ∉ U (v a) from hn a]
  obtain ⟨x, ⟨⟨xi, xa⟩, xb⟩, xt⟩ :=
    ray_obstruction (good i).2 (good (v 0)).1 (good (v 1)).1
      ((good (v 2)).1.union (good (v 3)).1) (good (v 0)).2 (good (v 1)).2
      (good (v 2)).2 subset_union_left cover
      (pair 0 1 common.1) (pair 0 2 common.2.1) (pair 1 2 common.2.2.1)
  -- Extend the pattern at the forced point to a maximal codeword.
  let w := Finset.univ.filter fun j => x ∈ U j
  have hw : w ∈ C := (code w).mpr ⟨x, by simp [w]⟩
  obtain ⟨M, hsub, hmax⟩ := (Set.toFinite C).exists_le_maximal hw
  have mem (j : Fin n) (hj : x ∈ U j) : j ∈ M :=
    hsub (show j ∈ w by simp [w, hj])
  let t := Finset.univ.filter fun a => v a ∈ M
  have hit (a : Fin 4) (ha : x ∈ V a) : a ∈ t := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, mem (v a) ha⟩
  have back : insert i (t.image v) = M := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_image, t, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨a, hm, rfl⟩)
      · exact mem _ xi
      · exact hm
    · intro hj
      by_cases he : j = i
      · exact Or.inl he
      obtain ⟨a, rfl⟩ := other j he
      exact Or.inr ⟨a, hj, rfl⟩
  have ht : t ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    show Maximal (· ∈ C) (insert i (t.image v)) by rwa [back]⟩
  have no := common.2.2.2 t ht (hit 0 xa) (hit 1 xb)
  exact xt.elim (fun h => no.1 (hit 2 h)) (fun h => no.2 (hit 3 h))
