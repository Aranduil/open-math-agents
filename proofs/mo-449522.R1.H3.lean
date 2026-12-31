import OMAReductions.R_mo_449522_R1

namespace OMA.Mo449522

open OMA.S_mo_449522
open Set

private theorem has_positive_direction {f : Plane →L[ℝ] ℝ} (hf : f ≠ 0) : ∃ v, 0 < f v := by
  by_contra! nonpos
  apply hf
  ext x
  have hx := nonpos x
  have hneg := nonpos (-x)
  simp only [map_neg] at hneg
  simp only [ContinuousLinearMap.zero_apply]
  linarith

private theorem direction_outside_hull {m : ℕ} {a b : Fin m → Plane} {p : Plane}
    (f : Plane →L[ℝ] ℝ) (hf : f ≠ 0)
    (bound : ∀ x ∈ convexHull ℝ (range a ∪ range b), f x ≤ f p) : Escapes a b p := by
  obtain ⟨v, hv⟩ := has_positive_direction hf
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  apply escape_of_ray hv0
  intro t ht i hhit
  have ha := subset_convexHull ℝ (range a ∪ range b) (Or.inl (mem_range_self i))
  have hb := subset_convexHull ℝ (range a ∪ range b) (Or.inr (mem_range_self i))
  have hmem := (convex_convexHull ℝ (range a ∪ range b)).segment_subset ha hb
    (openSegment_subset_segment ℝ _ _ hhit)
  have hbad := bound _ hmem
  rw [map_add, map_smul, smul_eq_mul] at hbad
  linarith [mul_pos ht hv]

/-- Witness a direct escaping ray whenever the source lies outside the interior of
the convex hull of all mirror endpoints. This includes the boundary and
configurations with lower-dimensional hulls. -/
theorem exterior_escapes {m : ℕ} (a b : Fin m → Plane) (p : Plane)
    (hp : p ∉ interior (convexHull ℝ (range a ∪ range b))) : Escapes a b p := by
  classical
  by_cases hm : m = 0
  · subst m
    obtain ⟨v, hv⟩ := exists_ne (0 : Plane)
    exact escape_of_ray hv (fun _ _ i => i.elim0)
  let K := convexHull ℝ (range a ∪ range b)
  have hconv : Convex ℝ K := convex_convexHull _ _
  by_cases hdim : (interior K).Nonempty
  · obtain ⟨f, hf, hbound⟩ := geometric_hahn_banach_of_nonempty_interior_point hconv hp hdim
    exact direction_outside_hull f hf hbound
  by_cases hpin : p ∈ K
  · let A : AffineSubspace ℝ Plane := affineSpan ℝ K
    have hproper : A ≠ ⊤ := fun ht => hdim ((hconv.interior_nonempty_iff_affineSpan_eq_top).mpr ht)
    obtain ⟨q, hq⟩ : ∃ q : Plane, q ∉ A := by
      by_contra! hall
      apply hproper
      ext x
      simp [hall x]
    have hpA : p ∈ A := subset_affineSpan ℝ K hpin
    have hdir : q - p ∉ A.direction := by
      intro h
      have h' := AffineSubspace.vadd_mem_of_mem_direction h hpA
      change (q - p) + p ∈ A at h'
      exact hq (by simpa using h')
    obtain ⟨f, c, hbound, hsep⟩ := geometric_hahn_banach_closed_point
      A.direction.convex A.direction.closed_of_finiteDimensional hdir
    have hc : 0 < c := by simpa using hbound 0 (Submodule.zero_mem _)
    have hf : f ≠ 0 := by intro hf; simp only [hf, ContinuousLinearMap.zero_apply] at hsep; linarith
    apply direction_outside_hull f hf
    intro x hx
    have hxA : x ∈ A := subset_affineSpan ℝ K hx
    have hsub : x - p ∈ A.direction := AffineSubspace.vsub_mem_direction hxA hpA
    by_contra! hgt
    have hpos : 0 < f (x - p) := by rw [map_sub]; linarith
    let c' := c / f (x - p) + 1
    have he := hbound (c' • (x - p)) (Submodule.smul_mem _ _ hsub)
    rw [map_smul, smul_eq_mul] at he
    dsimp [c'] at he
    rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at he
    linarith
  · have hfinite := (Set.finite_range a).union (Set.finite_range b)
    have hclosed : IsClosed K := hfinite.isClosed_convexHull ℝ
    obtain ⟨f, c, hbound, hsep⟩ := geometric_hahn_banach_closed_point hconv hclosed hpin
    let i : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    have hmem : a i ∈ K := subset_convexHull ℝ _ (Or.inl (mem_range_self i))
    have hf : f ≠ 0 := by
      intro h
      have hc := hbound (a i) hmem
      simp only [h, ContinuousLinearMap.zero_apply] at hc hsep
      linarith
    exact direction_outside_hull f hf (fun x hx => ((hbound x hx).trans hsep).le)

end OMA.Mo449522

theorem OMA.solution : OMA.R_mo_449522_R1.H3 := by
  intro m a b p hp
  exact OMA.Mo449522.exterior_escapes a b p hp
