import OMAReductions.R_mo_449522_R1


namespace OMA.Mo449522

open OMA.S_mo_449522 Set

private theorem separator {a b p : Plane} (hp : p ∉ segment ℝ a b) :
    ∃ ℓ : Plane →L[ℝ] ℝ, ∀ x ∈ segment ℝ a b, ℓ x < ℓ p := by
  have hcompact : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image ℝ a b]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨ℓ, c, hc, hp'⟩ :=
    geometric_hahn_banach_closed_point (convex_segment a b) hcompact.isClosed hp
  exact ⟨ℓ, fun x hx => (hc x hx).trans hp'⟩

private theorem nonzero_in_kernel (ℓ : Plane →L[ℝ] ℝ) :
    ∃ v : Plane, v ≠ 0 ∧ ℓ v = 0 := by
  let F := ℓ.toLinearMap
  have hr : Module.finrank ℝ (LinearMap.range F) ≤ 1 := by
    simpa using (LinearMap.range F).finrank_le
  have hsum : Module.finrank ℝ (LinearMap.range F) + Module.finrank ℝ (LinearMap.ker F) = 2 := by
    simpa using LinearMap.finrank_range_add_finrank_ker F
  have hk : 0 < Module.finrank ℝ (LinearMap.ker F) := by omega
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hk
  exact ⟨v, fun h => hv (Subtype.ext h), v.property⟩

private theorem two_nonnegative (ℓ g : Plane →L[ℝ] ℝ) :
    ∃ v : Plane, v ≠ 0 ∧ 0 ≤ ℓ v ∧ 0 ≤ g v := by
  obtain ⟨v, hv, hℓ⟩ := nonzero_in_kernel ℓ
  by_cases hg : 0 ≤ g v
  · exact ⟨v, hv, hℓ.ge, hg⟩
  · refine ⟨-v, neg_ne_zero.mpr hv, ?_, ?_⟩
    · simp [hℓ]
    · rw [map_neg]
      linarith

private theorem misses_of_nonnegative {a b p v : Plane} {ℓ : Plane →L[ℝ] ℝ}
    (hℓ : ∀ x ∈ segment ℝ a b, ℓ x < ℓ p) (hv : 0 ≤ ℓ v)
    {t : ℝ} (ht : 0 < t) : p + t • v ∉ openSegment ℝ a b := by
  intro hx
  have h := hℓ _ (openSegment_subset_segment ℝ a b hx)
  simp only [map_add, map_smul, smul_eq_mul] at h
  linarith [mul_nonneg ht.le hv]

/-- From a point outside at most two closed segments, one can leave along
    a ray without reflecting. -/
theorem two_has_ray {m : ℕ} (hm : m ≤ 2) (a b : Fin m → Plane) (p : Plane)
    (hp : ∀ i, p ∉ segment ℝ (a i) (b i)) :
    ∃ v : Plane, v ≠ 0 ∧ ∀ t : ℝ, 0 < t → ∀ i,
      p + t • v ∉ openSegment ℝ (a i) (b i) := by
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
  · obtain ⟨v, hv, _, _⟩ := two_nonnegative 0 0
    exact ⟨v, hv, fun _ _ i => i.elim0⟩
  · obtain ⟨ℓ, hℓ⟩ := separator (hp 0)
    obtain ⟨v, hv, hℓv, _⟩ := two_nonnegative ℓ 0
    refine ⟨v, hv, fun t ht i => ?_⟩
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    rw [hi]
    exact misses_of_nonnegative hℓ hℓv ht
  · obtain ⟨ℓ, hℓ⟩ := separator (hp 0)
    obtain ⟨g, hg⟩ := separator (hp 1)
    obtain ⟨v, hv, hℓv, hgv⟩ := two_nonnegative ℓ g
    refine ⟨v, hv, fun t ht i => ?_⟩
    have hi : i = 0 ∨ i = 1 := by
      rcases (show i.val = 0 ∨ i.val = 1 by have := i.isLt; omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hi with rfl | rfl
    · exact misses_of_nonnegative hℓ hℓv ht
    · exact misses_of_nonnegative hg hgv ht

end OMA.Mo449522

theorem OMA.solution : OMA.R_mo_449522_R1.H2 := by
  intro m a b p hm hp
  obtain ⟨v, hv, clear⟩ := OMA.Mo449522.two_has_ray hm a b p hp
  exact OMA.Mo449522.escape_of_ray hv clear
