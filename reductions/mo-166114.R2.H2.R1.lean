import OMAReductions.R_mo_166114_R2

-- Credit: @artnoage
-- Source: https://mathoverflow.net/questions/166114
-- Moving every point towards the pole of a closed hemisphere, followed by
-- normalization, strictly reduces any positive diameter.
namespace OMA.R_mo_166114_R2_H2_R1
open OMA.S_mo_166114 TopologicalSpace Set Metric NormedSpace
open scoped RealInnerProductSpace

lemma radial (a b : E) (ha : 1 < ‖a‖) (hb : 1 < ‖b‖)
    (hne : normalize a ≠ normalize b) :
    dist (normalize a) (normalize b) < dist a b := by
  have na : ‖normalize a‖ = 1 :=
    norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp (by linarith))
  have nb : ‖normalize b‖ = 1 :=
    norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp (by linarith))
  have e : dist a b ^ 2 = (‖a‖ - ‖b‖)^2 +
      ‖a‖ * ‖b‖ * dist (normalize a) (normalize b)^2 := by
    have h := norm_sub_sq_real (‖a‖ • normalize a) (‖b‖ • normalize b)
    rw [real_inner_smul_left, real_inner_smul_right, norm_smul_normalize,
      norm_smul_normalize] at h
    rw [dist_eq_norm, h, dist_eq_norm, norm_sub_sq_real, na, nb]
    ring
  have h := mul_lt_mul_of_pos_right (one_lt_mul_of_lt_of_le ha hb.le)
    (sq_pos_of_pos (dist_pos.mpr hne))
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), (dist_nonneg : 0 ≤ dist a b),
    (dist_nonneg : 0 ≤ dist (normalize a) (normalize b))]

lemma pole_move (x w : E) (hx : ‖x‖ = 1) (hw : w ≠ 0) (h : 0 ≤ ⟪x,w⟫) :
    1 < ‖x + w‖ ∧ dist x (normalize (x + w)) ≤ 2 * ‖w‖ := by
  have h1 : 1 < ‖x+w‖ := by
    nlinarith [norm_add_sq_real x w, norm_nonneg (x+w), sq_pos_of_pos (norm_pos_iff.mpr hw)]
  refine ⟨h1, (dist_triangle x (x+w) _).trans ?_⟩
  have hn : ‖normalize (x+w)‖ = 1 :=
    norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp (by linarith))
  have eq : dist (x+w) (normalize (x+w)) = ‖x+w‖ - 1 := by
    have hdiff : x+w - normalize (x+w) = (‖x+w‖ - 1) • normalize (x+w) := by
      rw [sub_smul, one_smul, norm_smul_normalize]
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hn, mul_one]
  rw [eq, dist_eq_norm, sub_add_cancel_left, norm_neg]
  linarith [norm_add_le x w]

lemma dichotomy (K : Hyperspace) (fin : (K.1 : Set E).Finite)
    (test : ∃ δ : ℝ, 0 < δ ∧ ∀ y : ↥(K.1 : Set E) → E,
      (∀ x, y x ∈ sphere (0 : E) 1 ∧ dist x.val (y x) ≤ δ) →
        diameter K ≤ diam (range y)) :
    (K.1 : Set E).Subsingleton ∨
      ∀ v : E, v ≠ 0 → ∃ x ∈ (K.1 : Set E), ⟪x,v⟫ < 0 := by
  classical
  by_cases hs : (K.1 : Set E).Subsingleton
  · exact Or.inl hs
  right
  intro v hv
  by_contra hn
  obtain ⟨δ, hd, ht⟩ := test
  let w := (δ / 2) • normalize v
  have hw : ‖w‖ = δ / 2 := by
    unfold w
    rw [norm_smul, norm_normalize_eq_one_iff.mpr hv, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hd)]
  have hw' : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ half_pos hd)
  have move (x : ↥(K.1 : Set E)) :
      1 < ‖x.val+w‖ ∧ dist x.val (normalize (x.val+w)) ≤ 2 * ‖w‖ := by
    have hx : ‖x.val‖ = 1 := by simpa [mem_sphere] using K.2.1 x.property
    apply pole_move _ _ hx hw'
    have h : 0 ≤ ⟪x.val,v⟫ := le_of_not_gt (fun h ↦ hn ⟨_,x.property,h⟩)
    unfold w NormedSpace.normalize
    rw [real_inner_smul_right, real_inner_smul_right]
    exact mul_nonneg (half_pos hd).le (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) h)
  let y (x : ↥(K.1 : Set E)) := normalize (x.val+w)
  have hy : diameter K ≤ diam (range y) := by
    apply ht y
    intro x
    have he := move x
    constructor
    · rw [mem_sphere, dist_zero_right]
      exact norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp (by linarith [he.1]))
    · exact he.2.trans (by rw [hw]; linarith)
  have hdpos : 0 < diameter K := by
    by_contra hp
    apply hs
    intro a ha b hb
    exact dist_le_zero.mp ((dist_le_diam_of_mem K.1.isCompact.isBounded ha hb).trans
      (le_of_not_gt hp))
  let I := ↥(K.1 : Set E)
  let : Finite I := fin
  let : Nonempty I := K.1.nonempty.to_subtype
  obtain ⟨⟨a,b⟩, _, hmax⟩ := Set.exists_max_image (Set.univ : Set (I × I))
    (fun z ↦ dist (y z.1) (y z.2)) Set.finite_univ Set.univ_nonempty
  have hl : diameter K ≤ dist (y a) (y b) := by
    apply hy.trans
    apply diam_le_of_forall_dist_le dist_nonneg
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact hmax (i,j) (Set.mem_univ _)
  have he := radial _ _ (move a).1 (move b).1 (dist_pos.mp (hdpos.trans_le hl))
  rw [dist_add_right] at he
  exact (not_lt_of_ge (dist_le_diam_of_mem K.1.isCompact.isBounded a.property b.property))
    (hl.trans_lt he)

-- Can a configuration meeting every open hemisphere be deformed to a singleton?
def H1 : Prop :=
  ∀ K L : Hyperspace, (K.1 : Set E).Subsingleton → (L.1 : Set E).Finite →
    (∀ v : E, v ≠ 0 → ∃ x ∈ (L.1 : Set E), ⟪x,v⟫ < 0) →
    L ∉ connectedComponent K

-- Rigidity is needed only for finite configurations meeting every open hemisphere.
def H2 : Prop :=
  ∀ K L : Hyperspace, (K.1 : Set E).Finite → (L.1 : Set E).Finite →
    L ∈ connectedComponent K →
    (∀ v : E, v ≠ 0 → ∃ x ∈ (K.1 : Set E), ⟪x,v⟫ < 0) →
    (∀ v : E, v ≠ 0 → ∃ x ∈ (L.1 : Set E), ⟪x,v⟫ < 0) →
    (∀ J ∈ ({K,L} : Set Hyperspace), ∃ δ : ℝ, 0 < δ ∧ ∀ y : ↥(J.1 : Set E) → E,
      (∀ x, y x ∈ sphere (0 : E) 1 ∧ dist x.val (y x) ≤ δ) →
        diameter J ≤ diam (range y)) →
    Congruent K L

theorem main : H1 → H2 → OMA.R_mo_166114_R2.H2 := by
  intro separate rigid K L fk fl conn test
  rcases dichotomy K fk (test K (by simp)) with sk | pk <;>
    rcases dichotomy L fl (test L (by simp)) with sl | pl
  · obtain ⟨x,hx⟩ := K.1.nonempty
    obtain ⟨y,hy⟩ := L.1.nonempty
    have nx : ‖x‖ = 1 := by simpa [mem_sphere] using K.2.1 hx
    have ny : ‖y‖ = 1 := by simpa [mem_sphere] using L.2.1 hy
    refine ⟨(Submodule.span ℝ ({x-y} : Set E)).orthogonal.reflection, ?_⟩
    rw [sk.eq_singleton_of_mem hx, sl.eq_singleton_of_mem hy, Set.image_singleton,
      Submodule.reflection_sub (nx.trans ny.symm)]
  · exact (separate K L sk fl pl conn).elim
  · apply (separate L K sl fk pk _).elim
    rw [← connectedComponent_eq conn]
    exact mem_connectedComponent
  · exact rigid K L fk fl conn pk pl test

end OMA.R_mo_166114_R2_H2_R1
