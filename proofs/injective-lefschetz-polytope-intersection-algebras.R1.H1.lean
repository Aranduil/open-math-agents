import OMAReductions.R_injective_lefschetz_polytope_intersection_algebras_R1

-- Credit: @sashaMSU
-- Source: H1 in the reduction by @Qwert-ly
/- The segment product is unchanged by a shear. To factor the difference
through a global linear form X, truncate X to its positive part inside
the other support function. The resulting auxiliary function has just
three linear pieces. This yields the determinant law for any frame. -/
namespace FrameVolume
open Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R] {V : Type} [AddCommGroup V] [Module ℝ V]

private lemma volume (h : V → R)
    (scale : ∀ c : ℝ, ∀ x, h (c • x) = |c| • h x)
    (shear : ∀ x y, ∀ c : ℝ, h x * h (y + c • x) = h x * h y)
    {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    ∀ v : ι → V, (∏ j, h (∑ i, M i j • v i)) = |M.det| • ∏ i, h (v i) := by
  induction M using Matrix.diagonal_transvection_induction with
  | hdiag D _ =>
    intro v
    simp only [diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, scale, det_diagonal, Algebra.smul_def,
      Finset.prod_mul_distrib, ← map_prod, ← Finset.abs_prod]
  | htransvec t =>
    intro v
    have eq (k : ι) : (∑ i, t.toMatrix i k • v i) =
        v k + if t.j = k then t.c • v t.i else 0 := by
      simp [TransvectionStruct.toMatrix, transvection, add_smul, Finset.sum_add_distrib,
        Matrix.one_apply, Matrix.single_apply, ite_smul]
      by_cases he : t.j = k <;> simp [he]
    simp_rw [eq]
    rw [t.det, abs_one, one_smul]
    let s := (Finset.univ : Finset ι).erase t.j
    have hi : t.i ∈ s := Finset.mem_erase.mpr ⟨t.hij, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t.j),
      ← Finset.mul_prod_erase _ (fun i => h (v i)) (Finset.mem_univ t.j), if_pos rfl]
    have aux : (∏ k ∈ s, h (v k + if t.j = k then t.c • v t.i else 0)) =
        ∏ k ∈ s, h (v k) := Finset.prod_congr rfl fun k hk => by
      rw [if_neg (Finset.mem_erase.mp hk).1.symm, add_zero]
    rw [aux, ← Finset.mul_prod_erase s _ hi, ← mul_assoc, ← mul_assoc, mul_comm _ (h (v t.i)),
      shear, mul_comm (h (v t.i))]
  | hmul A B ha hb =>
    intro v
    have eq (j : ι) : (∑ i, (A * B) i j • v i) =
        ∑ k, B k j • ∑ i, A i k • v i := by
      simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [mul_comm (A _ _)]
    simp_rw [eq]
    rw [hb, ha, det_mul, abs_mul, mul_smul, smul_comm]
open OMA.S_injective_lefschetz_polytope_intersection_algebras

private lemma rules {n : ℕ} (A : Subalgebra ℝ (E n → ℝ))
    (hA : A = Algebra.adjoin ℝ {f : E n → ℝ | Continuous f ∧
      ∃ t : Finset (E n), ∀ z, ∃ w ∈ t, f z = inner ℝ z w})
    (φ : A →ₐ[ℝ] R)
    (ker : ∀ f : A, φ f = 0 ↔ f ∈ Ideal.span {g : A | ∃ w : E n, ∀ z, g.val z = inner ℝ z w})
    (s : E n → A) (hs : ∀ v z, (s v).val z = max 0 (inner ℝ z v)) :
    (∀ c : ℝ, ∀ x, φ (s (c • x)) = |c| • φ (s x)) ∧
    ∀ x y, ∀ c : ℝ, φ (s x) * φ (s (y + c • x)) = φ (s x) * φ (s y) := by
  classical
  have neg (x : E n) : φ (s x - s (-x)) = 0 := by
    refine (ker _).mpr (Ideal.subset_span ⟨x, fun z => ?_⟩)
    change (s x).val z - (s (-x)).val z = _
    rw [hs, hs, inner_neg_right]
    rw [max_comm, max_comm 0, max_zero_sub_max_neg_zero_eq_self]
  constructor
  · have pos (c : ℝ) (hc : 0 ≤ c) (x : E n) : s (c • x) = c • s x := by
      apply Subtype.ext
      funext z
      change (s _).val z = c * (s x).val z
      rw [hs, hs, inner_smul_right, mul_max_of_nonneg _ _ hc, mul_zero]
    intro c x
    rcases le_total 0 c with hc|hc
    · rw [pos c hc, map_smul, abs_of_nonneg hc]
    · have h := neg x
      rw [map_sub, sub_eq_zero] at h
      rw [← neg_smul_neg c x, pos (-c) (neg_nonneg.mpr hc), map_smul, ← h, abs_of_nonpos hc]
  · intro x y c
    let F (z : E n) := max 0 (inner ℝ z y + c * max 0 (inner ℝ z x))
    have mem : F ∈ A := by
      rw [hA]
      apply Algebra.subset_adjoin
      refine ⟨by unfold F; fun_prop, {0, y, y + c • x}, fun z => ?_⟩
      unfold F
      rcases le_total (inner ℝ z y + c * max 0 (inner ℝ z x)) 0 with hz|hz
      · exact ⟨0, by simp, by rw [max_eq_left hz, inner_zero_right]⟩
      rw [max_eq_right hz]
      rcases le_total (inner ℝ z x) 0 with hh|hh
      · exact ⟨y, by simp, by rw [max_eq_left hh, mul_zero, add_zero]⟩
      exact ⟨y + c • x, by simp, by rw [max_eq_right hh, inner_add_right, inner_smul_right]⟩
    have eq : s x * (s (y + c • x) - s y) = (s x - s (-x)) * (⟨F,mem⟩ - s y) := by
      apply Subtype.ext
      funext z
      change (s x).val z * ((s _).val z - (s y).val z) =
        ((s x).val z - (s (-x)).val z) * (F z - (s y).val z)
      simp only [hs, inner_add_right, inner_smul_right, inner_neg_right, F]
      rcases le_total (inner ℝ z x) 0 with hz|hz
      · simp [max_eq_left hz]
      · simp [max_eq_right hz, max_eq_left (neg_nonpos.mpr hz)]
    rw [← sub_eq_zero, ← mul_sub, ← map_sub, ← map_mul, eq, map_mul, neg, zero_mul]

end FrameVolume
open FrameVolume Matrix Module OMA.S_injective_lefschetz_polytope_intersection_algebras

theorem OMA.solution : OMA.R_injective_lefschetz_polytope_intersection_algebras_R1.H1 := by
  intro n A hA R _ _ φ _ ker s hs h ι _ _ v hv U hu
  obtain ⟨scale, shear⟩ := rules A hA φ ker s hs
  let e : ι ≃ Fin (finrank ℝ U) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← hu, finrank_span_eq_card hv])
  let b := (stdOrthonormalBasis ℝ U).reindex e.symm
  let w (i : ι) : U := ⟨v i, by rw [← hu]; exact Submodule.subset_span (Set.mem_range_self i)⟩
  let M : Matrix ι ι ℝ := Matrix.of fun i j => b.repr (w j) i
  have gram : Matrix.gram ℝ v = Mᵀ * M := by
    ext i j
    change inner ℝ (w i) (w j) = _
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, b.repr_apply_apply]
    exact (b.sum_inner_mul_inner (w i) (w j)).symm.trans (Finset.sum_congr rfl fun k _ =>
      congrArg (· * inner ℝ (b k) (w j)) (real_inner_comm (b k) (w i)))
  have det : Real.sqrt (Matrix.gram ℝ v).det = |M.det| := by
    rw [gram, det_mul, det_transpose, ← sq, Real.sqrt_sq_eq_abs]
  let g (x : U) := h x.val
  have a : ∀ c : ℝ, ∀ x, g (c • x) = |c| • g x := fun c x => scale c x.val
  have t : ∀ x y, ∀ c : ℝ, g x * g (y + c • x) = g x * g y :=
    fun x y c => shear x.val y.val c
  have z := volume g a t M b
  have ex (j : ι) : (∑ i, M i j • b i) = w j := b.sum_repr _
  simp_rw [ex] at z
  rw [det, ← Equiv.prod_comp e]
  simpa only [g, b, OrthonormalBasis.reindex_apply, Equiv.symm_symm, w] using z
