import OMAReductions.R_shuffle_square_two_cuts_R3
import Mathlib

/-!
# Integer weights preserving all strict subset-sum comparisons

Credit to @Qwert-ly for the target in shuffle-square-two-cuts.R3.

Normalize every strict comparison to have slack at least one. Start with the
coordinate basis. For a basis row not yet tight, move against the dual vector
until the first constraint becomes tight. Pivot this constraint into the basis.
Every previously tight basis row is preserved. At a fully tight basis, Cramer's
rule and the determinant bound give integral weights at most n factorial.
-/

namespace WeightCompression

open Finset Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma pivot (A : Matrix ι ι ℚ) (ha : IsUnit A) (i : ι) (d w : ι → ℚ)
    (hd : A *ᵥ d = Pi.single i 1) (hw : 0 < w ⬝ᵥ d) :
    IsUnit (A.updateRow i w) := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y h
  let z := x - y
  have hz : (A.updateRow i w) *ᵥ z = 0 := by
    rw [show z = x - y from rfl, mulVec_sub, h, sub_self]
  let t := (A *ᵥ z) i
  have ez : z = t • d := by
    apply mulVec_injective_of_isUnit ha
    rw [mulVec_smul, hd]
    ext j
    by_cases hj : j = i
    · subst j
      simp [t]
    · have h0 := congrFun hz j
      change A.updateRow i w j ⬝ᵥ z = 0 at h0
      rw [updateRow_ne hj] at h0
      simp [mulVec, h0, hj]
  have h0 := congrFun hz i
  change A.updateRow i w i ⬝ᵥ z = 0 at h0
  rw [updateRow_self, ez, dotProduct_smul, smul_eq_mul] at h0
  have ht := (mul_eq_zero.mp h0).resolve_right hw.ne'
  exact sub_eq_zero.mp (show z = 0 by rw [ez, ht, zero_smul])

omit [DecidableEq ι] in
private lemma firstHit (R : Finset (ι → ℚ)) (v d : ι → ℚ)
    (hv : ∀ w ∈ R, 1 ≤ w ⬝ᵥ v) (hd : ∃ w ∈ R, 0 < w ⬝ᵥ d) :
    ∃ w ∈ R, 0 < w ⬝ᵥ d ∧ ∃ t : ℚ, w ⬝ᵥ (v - t • d) = 1 ∧
      ∀ u ∈ R, 1 ≤ u ⬝ᵥ (v - t • d) := by
  let U := R.filter (fun w => 0 < w ⬝ᵥ d)
  have hU : U.Nonempty := by
    obtain ⟨w,hw,he⟩ := hd
    exact ⟨w, mem_filter.mpr ⟨hw,he⟩⟩
  let f := fun w : ι → ℚ => (w ⬝ᵥ v - 1) / (w ⬝ᵥ d)
  obtain ⟨w,hw,hm⟩ := exists_min_image U f hU
  obtain ⟨hwr,hp⟩ := mem_filter.mp hw
  have ht : 0 ≤ f w := div_nonneg (sub_nonneg.mpr (hv w hwr)) hp.le
  refine ⟨w,hwr,hp,f w,?_,?_⟩
  · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    unfold f
    rw [div_mul_cancel₀ _ hp.ne']
    ring
  intro u hu
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  by_cases h : 0 < u ⬝ᵥ d
  · have hh := (le_div_iff₀ h).mp (hm u (mem_filter.mpr ⟨hu,h⟩))
    linarith
  · have hh := mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt h)
    linarith [hv u hu]

private lemma tight (R : Finset (ι → ℚ)) (v₀ : ι → ℚ)
    (hv₀ : ∀ w ∈ R, 1 ≤ w ⬝ᵥ v₀) (idR : ∀ i, (1 : Matrix ι ι ℚ) i ∈ R) :
    ∃ (A : Matrix ι ι ℚ) (v : ι → ℚ), IsUnit A ∧ (∀ i, A i ∈ R) ∧
      (∀ w ∈ R, 1 ≤ w ⬝ᵥ v) ∧ A *ᵥ v = 1 := by
  classical
  let P := fun B : Finset ι => ∃ (A : Matrix ι ι ℚ) (v : ι → ℚ), IsUnit A ∧
    (∀ i, A i ∈ R) ∧ (∀ w ∈ R, 1 ≤ w ⬝ᵥ v) ∧ ∀ i ∈ B, A i ⬝ᵥ v = 1
  have hP : (univ.filter P).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_univ _,1,v₀,isUnit_one,idR,hv₀,by simp⟩⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image _ Finset.card hP
  obtain ⟨A,v,ha,hr,hv,hb⟩ := (mem_filter.mp hB).2
  refine ⟨A,v,ha,hr,hv,?_⟩
  ext i
  by_cases hi : i ∈ B
  · exact hb i hi
  let d := A⁻¹ *ᵥ Pi.single i (1 : ℚ)
  have hd : A *ᵥ d = Pi.single i 1 := by
    rw [show d = _ from rfl, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp ha), one_mulVec]
  have pos : 0 < A i ⬝ᵥ d := by
    change 0 < (A *ᵥ d) i
    simp [hd]
  obtain ⟨w,hw,hp,t,hwv,hv'⟩ := firstHit R v d hv ⟨A i,hr i,pos⟩
  have better : P (insert i B) := by
    refine ⟨A.updateRow i w,v - t • d,pivot A ha i d w hd hp,?_,hv',?_⟩
    · intro j
      by_cases hj : j = i
      · subst j; rwa [updateRow_self]
      · rw [updateRow_ne hj]; exact hr j
    intro j hj
    rcases mem_insert.mp hj with rfl | hm
    · rwa [updateRow_self]
    · have hji : j ≠ i := fun e => hi (e ▸ hm)
      have hj0 : A j ⬝ᵥ d = 0 := by
        change (A *ᵥ d) j = 0
        simp [hd, hji]
      rw [updateRow_ne hji, dotProduct_sub, dotProduct_smul, hj0, smul_zero, sub_zero, hb j hm]
  have absurd := hmax _ (mem_filter.mpr ⟨mem_univ _,better⟩)
  rw [card_insert_of_notMem hi] at absurd
  omega

private lemma integerScale (A : Matrix ι ι ℚ) (v : ι → ℚ)
    (ha : IsUnit A) (hv : A *ᵥ v = 1) (hp : ∀ i, 1 ≤ v i)
    (hrow : ∀ i j, ∃ z : ℤ, |z| ≤ 1 ∧ (z : ℚ) = A i j) :
    ∃ y : ι → ℕ, (∀ i, 1 ≤ y i ∧ y i ≤ (Fintype.card ι).factorial) ∧
      ∃ c : ℚ, 0 < c ∧ ∀ i, (y i : ℚ) = c * v i := by
  choose z hz he using hrow
  let M : Matrix ι ι ℤ := Matrix.of z
  have hdet := (isUnit_iff_isUnit_det A).mp ha
  have cr := det_smul_inv_mulVec_eq_cramer A (1 : ι → ℚ) hdet
  have hi : A⁻¹ *ᵥ (1 : ι → ℚ) = v := by
    rw [← hv, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  rw [hi] at cr
  let y := fun i => (M.updateCol i 1).det.natAbs
  have hc : 0 < |A.det| := abs_pos.mpr hdet.ne_zero
  have eq (i : ι) : (y i : ℚ) = |A.det| * v i := by
    have em : (M.updateCol i 1).map (fun x : ℤ => (x : ℚ)) = A.updateCol i 1 := by
      ext a b
      simp [Matrix.map_apply, updateCol_apply, M, he]
    have hi' := congrFun cr i
    rw [Pi.smul_apply, smul_eq_mul, cramer_apply] at hi'
    unfold y
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_det, em, ← hi', abs_mul,
      abs_of_nonneg (show 0 ≤ v i by linarith [hp i])]
  refine ⟨y, ?_, |A.det|, hc, eq⟩
  intro i
  constructor
  · have hpos : (0 : ℚ) < y i := by
      rw [eq]
      exact mul_pos hc (by linarith [hp i])
    exact_mod_cast hpos
  · have hbound : ∀ a b, AbsoluteValue.abs ((M.updateCol i 1) a b) ≤ (1 : ℤ) := by
      intro a b
      change |(M.updateCol i 1) a b| ≤ 1
      rw [updateCol_apply]
      split
      · simp
      · exact hz a b
    have hle := Matrix.det_le hbound
    change |(M.updateCol i 1).det| ≤ (Fintype.card ι).factorial • (1 : ℤ) ^ _ at hle
    simp only [one_pow, nsmul_eq_mul, mul_one] at hle
    unfold y
    apply Int.ofNat_le.mp
    rw [Nat.cast_natAbs]
    exact hle

variable {α : Type} [DecidableEq α]

private def row (V S T : Finset α) (i : ↥V) : ℚ :=
  (if i.val ∈ T then 1 else 0) - (if i.val ∈ S then 1 else 0)

private lemma rowSum (V S T : Finset α) (hs : S ⊆ V) (ht : T ⊆ V) (x : α → ℚ) :
    row V S T ⬝ᵥ (fun i : ↥V => x i.val) = (∑ i ∈ T, x i) - ∑ i ∈ S, x i := by
  have part (U : Finset α) (hu : U ⊆ V) :
      (∑ i : ↥V, if i.val ∈ U then x i.val else 0) = ∑ i ∈ U, x i := by
    rw [← Finset.sum_subtype V (p := fun i => i ∈ V) (fun _ => Iff.rfl)
      (fun i => if i ∈ U then x i else 0), ← sum_filter]
    congr 1
    ext i
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hu h,h⟩⟩
  simp only [dotProduct, row, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, part T ht, part S hs]

theorem compress (V : Finset α) (x : α → ℕ) (hx : ∀ i ∈ V, 0 < x i) :
    ∃ y : α → ℕ, (∀ i ∈ V, 1 ≤ y i ∧ y i ≤ V.card.factorial) ∧
      ∀ S T : Finset α, S ⊆ V → T ⊆ V → (∑ i ∈ S, x i) < ∑ i ∈ T, x i →
        (∑ i ∈ S, y i) < ∑ i ∈ T, y i := by
  let pairs := (V.powerset ×ˢ V.powerset).filter fun p =>
    (∑ i ∈ p.1, x i) < ∑ i ∈ p.2, x i
  let R := pairs.image (fun p => row V p.1 p.2)
  have mem (S T : Finset α) (hs : S ⊆ V) (ht : T ⊆ V)
      (h : (∑ i ∈ S, x i) < ∑ i ∈ T, x i) : row V S T ∈ R :=
    mem_image.mpr ⟨(S,T), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_powerset.mpr hs,mem_powerset.mpr ht⟩,h⟩,rfl⟩
  have ids (i : ↥V) : (1 : Matrix ↥V ↥V ℚ) i ∈ R := by
    have e : (1 : Matrix ↥V ↥V ℚ) i = row V ∅ {i.val} := by
      funext j
      by_cases hij : i = j
      · subst j; simp [row]
      · have hji : j.val ≠ i.val := fun e => hij (Subtype.ext e.symm)
        simp [row, hij, hji]
    rw [e]
    exact mem _ _ (empty_subset V) (singleton_subset_iff.mpr i.property) (by simp [hx _ i.property])
  have feas : ∀ w ∈ R, 1 ≤ w ⬝ᵥ (fun i : ↥V => (x i.val : ℚ)) := by
    intro w hw
    obtain ⟨⟨S,T⟩,h,rfl⟩ := mem_image.mp hw
    obtain ⟨hp,ht⟩ := mem_filter.mp h
    obtain ⟨hs,hT⟩ := mem_product.mp hp
    change (∑ i ∈ S, x i) < ∑ i ∈ T, x i at ht
    rw [rowSum V S T (mem_powerset.mp hs) (mem_powerset.mp hT) (fun i => (x i : ℚ))]
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast ht
  obtain ⟨A,v,ha,hr,hv,hA⟩ := tight R _ feas ids
  have pos (i : ↥V) : 1 ≤ v i := by
    have h := hv _ (ids i)
    change 1 ≤ ((1 : Matrix ↥V ↥V ℚ) *ᵥ v) i at h
    rwa [one_mulVec] at h
  have entries (i j : ↥V) : ∃ z : ℤ, |z| ≤ 1 ∧ (z : ℚ) = A i j := by
    obtain ⟨⟨S,T⟩,_,he⟩ := mem_image.mp (hr i)
    rw [← he]
    refine ⟨(if j.val ∈ T then 1 else 0) - (if j.val ∈ S then 1 else 0), ?_, ?_⟩
    · split_ifs <;> norm_num
    · simp [row]
  obtain ⟨y,hy,c,hc,eq⟩ := integerScale A v ha hA pos entries
  let f := fun i => if h : i ∈ V then y ⟨i,h⟩ else 0
  refine ⟨f, ?_, ?_⟩
  · intro i hi
    simpa [f,hi] using hy ⟨i,hi⟩
  intro S T hs ht hst
  have he : (fun i : ↥V => (f i.val : ℚ)) = c • v := by
    funext i
    simpa [f,i.property] using eq i
  have h := hv _ (mem S T hs ht hst)
  have gt : 0 < row V S T ⬝ᵥ (fun i : ↥V => (f i.val : ℚ)) := by
    rw [he, dotProduct_smul, smul_eq_mul]
    exact mul_pos hc (by linarith)
  rw [rowSum V S T hs ht (fun i => (f i : ℚ)), sub_pos] at gt
  exact_mod_cast gt

end WeightCompression

theorem OMA.solution : OMA.R_shuffle_square_two_cuts_R3.H1 := by
  classical
  intro α V x h
  apply WeightCompression.compress V x
  intro i hi
  by_contra! hn
  have he := h {i} ∅ (Finset.singleton_subset_iff.mpr hi) (Finset.empty_subset _)
    (by simp [show x i = 0 by omega])
  simp at he
