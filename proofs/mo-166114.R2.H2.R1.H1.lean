import OMAReductions.R_mo_166114_R2_H2_R1

-- Credit: @artnoage
-- Source: https://mathoverflow.net/questions/166114
-- A hemisphere is a component invariant below the tetrahedron diameter.
open Set TopologicalSpace Metric OMA.S_mo_166114
open scoped RealInnerProductSpace

private lemma hull_closed (K : Hyperspace) : IsClosed (convexHull ℝ (K.1 : Set E)) := by
  let S := (K.1 : Set E)
  let : CompactSpace S := isCompact_iff_compactSpace.mp K.1.isCompact
  let F (n : Fin 6) (p : (Fin n.val → S) × ↥(stdSimplex ℝ (Fin n.val))) :=
    ∑ i, p.2.val i • (p.1 i).val
  have he : convexHull ℝ S = ⋃ n, range (F n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι,fi,z,w,sub,ind,pos,one,eq⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have : Nonempty ι := by
        by_contra! h
        simp at one
      have hc : Fintype.card ι < 6 := by
        rw [← ind.finrank_vectorSpan_add_one]
        have h := (vectorSpan ℝ (range z)).finrank_le
        rw [finrank_euclideanSpace_fin] at h
        omega
      let e := (Fintype.equivFin ι).symm
      refine mem_iUnion.mpr ⟨⟨Fintype.card ι,hc⟩, ?_⟩
      refine ⟨⟨fun i ↦ ⟨z (e i),sub (mem_range_self _)⟩,
        ⟨fun i ↦ w (e i),fun i ↦ (pos _).le,(e.sum_comp w).trans one⟩⟩,?_⟩
      exact (e.sum_comp (fun i ↦ w i • z i)).trans eq
    · intro hx
      obtain ⟨n,⟨u,w⟩,rfl⟩ := mem_iUnion.mp hx
      exact (convex_convexHull ℝ S).sum_mem (w := w.val) (z := fun i ↦ (u i).val)
        (fun i _ ↦ w.property.1 i) w.property.2
        (fun i _ ↦ subset_convexHull ℝ S (u i).property)
  change IsClosed (convexHull ℝ S)
  rw [he]
  apply isClosed_iUnion_of_finite
  intro n
  have hc : Continuous (F n) := by
    unfold F
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst))
  exact (isCompact_range hc).isClosed

private lemma no_origin (K : Hyperspace) (v : E) (hv : ‖v‖ = 1)
    (h : ∀ x ∈ (K.1 : Set E), 0 ≤ ⟪x,v⟫) : (0 : E) ∉ convexHull ℝ (K.1 : Set E) := by
  classical
  intro h0
  obtain ⟨ι,fi,z,w,sub,ind,pos,one,eq⟩ := eq_pos_convex_span_of_mem_convexHull h0
  have : Nonempty ι := by
    by_contra! h'
    simp at one
  have mem (i : ι) := sub (mem_range_self i)
  have unit (i : ι) : ‖z i‖ = 1 := mem_sphere_zero_iff_norm.mp (K.2.1 (mem i))
  have bal (u : E) : ∑ i, w i * ⟪z i,u⟫ = 0 := by
    simpa only [sum_inner, real_inner_smul_left, inner_zero_left] using
      congrArg (fun x : E ↦ ⟪x,u⟫) eq
  have ortho (i : ι) : ⟪z i,v⟫ = 0 := by
    have H := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (pos j).le (h _ (mem j)))).mp (bal v) i (Finset.mem_univ _)
    exact (mul_eq_zero.mp H).resolve_left (pos i).ne'
  have proper : vectorSpan ℝ (range z) ≠ ⊤ := by
    have le : vectorSpan ℝ (range z) ≤ LinearMap.ker (innerₛₗ ℝ v) := by
      rw [vectorSpan_def, Submodule.span_le]
      intro x hx
      obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩ := Set.mem_vsub.mp hx
      change ⟪v,z i - z j⟫ = 0
      rw [inner_sub_right, real_inner_comm, ortho, real_inner_comm, ortho, sub_zero]
    intro ht
    rw [ht] at le
    have hz : ⟪v,v⟫ = 0 := le (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ E))
    simp [hv] at hz
  have count : (Fintype.card ι : ℝ) ≤ 4 := by
    have hc := Submodule.finrank_lt proper
    rw [finrank_euclideanSpace_fin] at hc
    exact_mod_cast (show Fintype.card ι ≤ 4 by rw [← ind.finrank_vectorSpan_add_one]; omega)
  have small (i : ι) : w i < 1 / 4 := by
    have hi (j : ι) : -1 < 3 * ⟪z j,z i⟫ := by
      have hd := (dist_le_diam_of_mem K.1.isCompact.isBounded (mem j) (mem i)).trans_lt K.2.2
      rw [dist_eq_norm] at hd
      have hs := (Real.lt_sqrt (norm_nonneg _)).mp hd
      rw [norm_sub_sq_real,unit,unit] at hs
      linarith
    have low (j : ι) : (if i = j then 4 * w i else 0) ≤ w j + 3 * (w j * ⟪z j,z i⟫) := by
      split
      · subst j
        rw [real_inner_self_eq_norm_sq,unit]
        linarith
      · nlinarith [mul_lt_mul_of_pos_left (hi j) (pos j)]
    have diff : ∃ j, i ≠ j := by
      by_contra! ha
      have hbal := bal (z i)
      have allj (j : ι) : ⟪z j,z i⟫ = 1 := by rw [← ha j,real_inner_self_eq_norm_sq,unit,one_pow]
      simp [allj,one] at hbal
    obtain ⟨j,hj⟩ := diff
    have lt := Finset.sum_lt_sum (fun k _ ↦ low k)
      ⟨j,Finset.mem_univ _,by rw [if_neg hj]; nlinarith [mul_lt_mul_of_pos_left (hi j) (pos j)]⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, bal, one] at lt
    simp at lt
    linarith
  have total := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ small i)
  rw [one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
  linarith

private lemma near_points {K L : Hyperspace} {r : ℝ} (hd : dist K L < r)
    {x : E} (hx : x ∈ (K.1 : Set E)) : ∃ y ∈ (L.1 : Set E), dist x y < r :=
  exists_dist_lt_of_hausdorffDist_lt hx hd (edist_ne_top K.1 L.1)

private lemma cap_clopen :
    IsClopen {K : Hyperspace | ∃ v : E, ‖v‖ = 1 ∧ ∀ x ∈ (K.1 : Set E), 0 ≤ ⟪x,v⟫} := by
  let U := sphere (0 : E) 1
  let : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let A := {p : Hyperspace × ↥U | ∀ x ∈ (p.1.1 : Set E), 0 ≤ ⟪x,p.2.val⟫}
  have closed : IsClosed A := by
    apply isOpen_compl_iff.mp
    rw [Metric.isOpen_iff]
    rintro ⟨K,v⟩ h
    change ¬ ∀ x ∈ (K.1 : Set E), 0 ≤ ⟪x,v.val⟫ at h
    push Not at h
    obtain ⟨x,hx,hneg⟩ := h
    have hc : Continuous (fun p : E × E ↦ ⟪p.1,p.2⟫) := continuous_fst.inner continuous_snd
    obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp
      (isOpen_lt hc (continuous_const (y := (0 : ℝ)))) (x,v.val) hneg
    refine ⟨r,hr,?_⟩
    rintro ⟨L,u⟩ hd hp
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at hd
    obtain ⟨y,hy,hxy⟩ := near_points (show dist K L < r by rw [dist_comm]; exact hd.1) hx
    apply not_lt_of_ge (hp y hy)
    exact hB (show (y,u.val) ∈ ball (x,v.val) r by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]; exact ⟨by simpa [dist_comm] using hxy, hd.2⟩)
  constructor
  · have eq : {K : Hyperspace | ∃ v : E, ‖v‖ = 1 ∧ ∀ x ∈ (K.1 : Set E), 0 ≤ ⟪x,v⟫} =
        Prod.fst '' A := by
      ext K
      constructor
      · rintro ⟨v,hv,h⟩
        exact ⟨⟨K,⟨v,mem_sphere_zero_iff_norm.mpr hv⟩⟩,h,rfl⟩
      · rintro ⟨⟨L,v⟩,h,rfl⟩
        exact ⟨v.val,mem_sphere_zero_iff_norm.mp v.property,h⟩
    rw [eq]
    exact isClosedMap_fst_of_compactSpace _ closed
  · rw [Metric.isOpen_iff]
    rintro K ⟨v,hv,h⟩
    obtain ⟨f,c,hc,hf⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ _) (hull_closed K) (no_origin K v hv h)
    rw [map_zero] at hc
    obtain ⟨u,hu⟩ := (InnerProductSpace.toDual ℝ E).surjective f
    have rep (x : E) : ⟪x,u⟫ = f x := by
      rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply,hu]
    have hn : u ≠ 0 := by
      obtain ⟨x,hx⟩ := K.1.nonempty
      have hh := hf x (subset_convexHull ℝ _ hx)
      intro he
      rw [← rep,he,inner_zero_right] at hh
      exact (lt_asymm hc hh)
    obtain ⟨r,hr,hB⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := 0)) c hc
    refine ⟨r,hr,?_⟩
    intro L hd
    refine ⟨NormedSpace.normalize u, NormedSpace.norm_normalize_eq_one_iff.mpr hn, ?_⟩
    intro y hy
    obtain ⟨x,hx,hyx⟩ := near_points (mem_ball.mp hd) hy
    have hx' := hf x (subset_convexHull ℝ _ hx)
    have hxy := hB (show dist (x-y) 0 < r by rw [dist_zero_right,← dist_eq_norm,dist_comm]; exact hyx)
    rw [map_zero,dist_zero_right,map_sub,Real.norm_eq_abs] at hxy
    unfold NormedSpace.normalize
    rw [real_inner_smul_right,rep]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (by linarith [(abs_lt.mp hxy).2])

theorem OMA.solution : OMA.R_mo_166114_R2_H2_R1.H1 := by
  intro K L sk _ hl conn
  obtain ⟨x,hx⟩ := K.1.nonempty
  have hn := mem_sphere_zero_iff_norm.mp (K.2.1 hx)
  obtain ⟨v,hv,h⟩ := cap_clopen.connectedComponent_subset
    (x := K) (by
      refine ⟨x,hn,?_⟩
      intro y hy
      rw [sk hy hx,real_inner_self_eq_norm_sq]
      exact sq_nonneg _) conn
  obtain ⟨y,hy,neg⟩ := hl v (norm_pos_iff.mp (by rw [hv]; exact zero_lt_one))
  exact (not_lt_of_ge (h y hy)) neg

