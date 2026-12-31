import OMAReductions.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1

open MvPolynomial in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1.H2 := by
  intro m T v hseq
  by_contra! hno
  classical
  -- degree `d` forms vanishing at all points of `A`
  let V (d : ℕ) (A : Set T) : Submodule ℂ (homogeneousSubmodule (Fin m) ℂ d) :=
    ((vanishingIdeal ℂ (v '' A)).restrictScalars ℂ).comap (Submodule.subtype _)
  -- one more point shrinks every nonzero such space built from the earlier points
  have next : ∀ (n : ℕ) (F : Finset T), ∃ x, ∀ d ≤ n, ∀ I ⊆ F,
      V d I ≠ ⊥ → V d (insert x ↑I) < V d I := by
    intro n F
    let S := (Finset.Iic n ×ˢ F.powerset).filter fun q => V q.1 q.2 ≠ ⊥
    choose! Q hQ hQ0 using fun q : ℕ × Finset T =>
      Submodule.exists_mem_ne_zero_of_ne_bot (p := V q.1 q.2)
    obtain ⟨x, hx⟩ := hno _ (∏ q ∈ S, (Q q).1)
      (Finset.prod_ne_zero_iff.mpr fun q hq => by simpa using hQ0 q (Finset.mem_filter.mp hq).2)
      (IsHomogeneous.prod _ _ Prod.fst fun q _ => (Q q).2)
    rw [map_prod, Finset.prod_ne_zero_iff] at hx
    refine ⟨x, fun d hd I hI h => lt_of_le_not_ge
      (fun _ h y hy => h y (Set.image_mono (Set.subset_insert _ _) hy)) fun hle => ?_⟩
    exact hx (d, I) (by simp [S, hd, hI, h])
      (hle (hQ (d, I) h) _ (Set.mem_image_of_mem v (Set.mem_insert _ _)))
  -- the greedy sequence
  choose a ha using next
  let F : ℕ → Finset T := Nat.rec ∅ fun n s => insert (a n s) s
  let t n := a n (F n)
  have hF : Monotone F := monotone_nat_of_le_succ fun n => Finset.subset_insert _ _
  obtain ⟨d, P, hP, hPd, hinf⟩ := hseq t
  obtain ⟨g, hm, hg⟩ := Filter.extraction_of_frequently_atTop
    ((Filter.eventually_ge_atTop d).and_frequently (Nat.frequently_atTop_iff_infinite.mpr hinf))
  have := Module.Finite.of_fg (homogeneousSubmodule_fg (Fin m) ℂ d)
  refine not_strictAnti_of_wellFoundedLT (fun k => V d ((Finset.range k).image (t ∘ g)))
    (strictAnti_nat_of_succ_lt fun k => ?_)
  rw [Finset.range_add_one, Finset.image_insert, Finset.coe_insert]
  exact ha _ _ d (hg k).1 _
    (Finset.image_subset_iff.mpr fun j hj =>
      hF (hm (Finset.mem_range.mp hj)) (Finset.mem_insert_self _ _))
    ((Submodule.ne_bot_iff _).mpr ⟨⟨P, hPd⟩,
      Set.forall_mem_image.mpr (Finset.forall_mem_image.mpr fun j _ => (hg j).2),
      fun h => hP (congrArg Subtype.val h)⟩)
