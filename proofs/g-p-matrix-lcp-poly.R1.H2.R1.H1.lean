import OMAReductions.R_g_p_matrix_lcp_poly_R1_H2_R1

/-!
Interpolate the rows of the identity and M independently until their dot
products with x are in the prescribed interval. For a fixed right hand
side both the determinant and each Cramer numerator are affine in a single
row. Thus positivity and the two bounds for each numerator pass from the
row selections to all interpolated matrices.
-/

open Matrix

variable {n : ℕ}

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

private lemma affine_det (A B C : Mat n) (i : Fin n) (t : ℚ)
    (hB : ∀ k, k ≠ i → A k = B k) (hC : ∀ k, k ≠ i → A k = C k)
    (hi : A i = (1 - t) • B i + t • C i) :
    A.det = (1 - t) * B.det + t * C.det := by
  have restore (U : Mat n) (h : ∀ k, k ≠ i → A k = U k) : A.updateRow i (U i) = U := by
    ext k l
    by_cases hk : k = i
    · subst k
      rw [updateRow_self]
    · rw [updateRow_ne hk, h k hk]
  calc
    A.det = (A.updateRow i ((1 - t) • B i + t • C i)).det := by
      rw [← hi, updateRow_eq_self]
    _ = _ := by
      rw [det_updateRow_add, det_updateRow_smul, det_updateRow_smul, restore B hB, restore C hC]

private def boundedDet (r R : ℚ) (A : Mat n) : Prop :=
  0 < A.det ∧ ∀ b : Fin n → ℚ, (∀ k, |b k| ≤ r) →
    ∀ j, |(A.updateCol j b).det| ≤ R * A.det

private lemma col_det (B : Mat n) (x : Fin n → ℚ) (j : Fin n) :
    (B.updateCol j (B.mulVec x)).det = B.det * x j := by
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul,
    smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]

private lemma to_det (B : Mat n) {r R : ℚ} (hd : 0 < B.det)
    (h : ∀ u : Fin n → ℚ, (∀ i, |B.mulVec u i| ≤ r) → ∀ i, |u i| ≤ R) :
    boundedDet r R B := by
  refine ⟨hd, ?_⟩
  intro b hb j
  have hu : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hd.ne')
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.mpr hu b
  rw [col_det, abs_mul, abs_of_pos hd, mul_comm]
  exact mul_le_mul_of_nonneg_right (h x hb j) hd.le

private lemma mix_bound {r R t : ℚ} (A B C : Mat n) (i : Fin n)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hB : ∀ k, k ≠ i → A k = B k) (hC : ∀ k, k ≠ i → A k = C k)
    (hi : A i = (1 - t) • B i + t • C i)
    (hb : boundedDet r R B) (hc : boundedDet r R C) : boundedDet r R A := by
  have ha := affine_det A B C i t hB hC hi
  have hu := sub_nonneg.mpr ht'
  constructor
  · rw [ha]
    rcases ht.eq_or_lt with he | hp
    · rw [← he, sub_zero, one_mul, zero_mul, add_zero]
      exact hb.1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hu hb.1.le) (mul_pos hp hc.1)
  intro b h j
  have col : (A.updateCol j b).det =
      (1 - t) * (B.updateCol j b).det + t * (C.updateCol j b).det := by
    apply affine_det _ _ _ i
    · intro k hk
      funext l
      rw [updateCol_apply, updateCol_apply, hB k hk]
    · intro k hk
      funext l
      rw [updateCol_apply, updateCol_apply, hC k hk]
    · funext l
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, updateCol_apply]
      split
      · ring
      · rw [hi]
        rfl
  rw [col, ha]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg ht]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hb.2 b h j) hu)
    (mul_le_mul_of_nonneg_left (hc.2 b h j) ht)).trans_eq (by ring)

private lemma interpolate {r R : ℚ} (M : Mat n) (t : Fin n → ℚ)
    (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1)
    (base : ∀ B : Mat n, (∀ i, B i = (1 : Mat n) i ∨ B i = M i) → boundedDet r R B)
    (S : Finset (Fin n)) (A : Mat n)
    (rows : ∀ k, A k = (1 : Mat n) k ∨ A k = M k ∨
      k ∈ S ∧ A k = (1 - t k) • (1 : Mat n) k + t k • M k) :
    boundedDet r R A := by
  induction S using Finset.induction_on generalizing A with
  | empty => exact base A (by simpa using rows)
  | @insert i S _ ih =>
    have endpoint (v : Fin n → ℚ) (hv : v = (1 : Mat n) i ∨ v = M i) :
        boundedDet r R (A.updateRow i v) := by
      apply ih
      intro k
      by_cases hk : k = i
      · subst k
        rw [updateRow_self]
        exact hv.imp_right Or.inl
      · rw [updateRow_ne hk]
        simpa only [Finset.mem_insert, or_iff_right hk] using rows k
    rcases rows i with hi | hi | ⟨_, hi⟩
    · simpa using endpoint (A i) (Or.inl hi)
    · simpa using endpoint (A i) (Or.inr hi)
    · exact mix_bound A _ _ i (ht i) (ht' i)
        (fun _ hk => (updateRow_ne hk).symm) (fun _ hk => (updateRow_ne hk).symm)
        (by rw [updateRow_self, updateRow_self]; exact hi)
        (endpoint _ (Or.inl rfl)) (endpoint _ (Or.inr rfl))

private lemma blend (a b r : ℚ) (hr : 0 ≤ r)
    (h : (a ≤ r ∨ b ≤ r) ∧ (-r ≤ a ∨ -r ≤ b)) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ |(1 - t) * a + t * b| ≤ r := by
  by_cases ha : |a| ≤ r
  · exact ⟨0, le_rfl, zero_le_one, by simpa using ha⟩
  by_cases hb : |b| ≤ r
  · exact ⟨1, zero_le_one, le_rfl, by simpa using hb⟩
  rw [abs_le] at ha hb
  have hop : a < 0 ∧ 0 < b ∨ 0 < a ∧ b < 0 := by grind
  obtain ⟨hn, hp⟩ | ⟨hp, hn⟩ := hop
  · have hd : 0 < b - a := by linarith
    refine ⟨-a / (b - a), div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith), ?_⟩
    rw [show (1 - -a / (b - a)) * a + -a / (b - a) * b = 0 by field_simp; ring, abs_zero]
    exact hr
  · have hd : 0 < a - b := by linarith
    refine ⟨a / (a - b), div_nonneg hp.le hd.le, (div_le_one hd).mpr (by linarith), ?_⟩
    rw [show (1 - a / (a - b)) * a + a / (a - b) * b = 0 by field_simp; ring, abs_zero]
    exact hr

theorem OMA.solution : OMA.R_g_p_matrix_lcp_poly_R1_H2_R1.H1 := by
  intro n M r R hr h x hx
  choose t ht ht' hval using fun i => blend (x i) (M.mulVec x i) r hr (hx i)
  let A : Mat n := Matrix.of fun i => (1 - t i) • (1 : Mat n) i + t i • M i
  have base (B : Mat n) (hb : ∀ i, B i = (1 : Mat n) i ∨ B i = M i) : boundedDet r R B :=
    to_det B (h B hb).1 (h B hb).2
  have ha := interpolate M t ht ht' base Finset.univ A
    (fun k => Or.inr (Or.inr ⟨Finset.mem_univ k, rfl⟩))
  have hax (i : Fin n) : |A.mulVec x i| ≤ r := by
    change |((1 - t i) • (1 : Mat n) i + t i • M i) ⬝ᵥ x| ≤ r
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have e : (1 : Mat n) i ⬝ᵥ x = x i := congrFun (one_mulVec x) i
    rw [e]
    exact hval i
  intro j
  have bound := ha.2 _ hax j
  rw [col_det, abs_mul, abs_of_pos ha.1, mul_comm A.det] at bound
  exact le_of_mul_le_mul_right bound ha.1
