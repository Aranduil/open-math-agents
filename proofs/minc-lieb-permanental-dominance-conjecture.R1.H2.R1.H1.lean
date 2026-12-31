import OMAReductions.R_minc_lieb_permanental_dominance_conjecture_R1_H2_R1

-- Step minc-lieb-permanental-dominance-conjecture.R1.H2.R1.H1: hypothesis H1 of reduction minc-lieb-permanental-dominance-conjecture.R1.H2.R1
-- Credit: @BeckettKaplinski
-- H1 := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), IsHermitianPSD A → ∀ i : Fin n,     ∃ t : ℂ, IsHermitianPSD (A - Matrix.single i i t) ∧       (∃ x : Fin n → ℂ, x ≠ 0 ∧ (A - Matrix.single i i t) *ᵥ x = 0) ∧       IsHermitianPSD (Matrix.of fun j k =>         if j = i then (if k = i then t else 0) else (if k = i then 0 else A j k))

open Matrix
open scoped ComplexOrder
open OMA.S_minc_lieb_permanental_dominance_conjecture

namespace PivotSplit
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

lemma toPSD (h : A.PosSemidef) : IsHermitianPSD A :=
  ⟨h.1, fun x => (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg x)).1⟩

lemma isolated (ha : A.PosSemidef) (i : Fin n) {t : ℂ} (ht : 0 ≤ t) :
    IsHermitianPSD (Matrix.of fun j k =>
      if j = i then (if k = i then t else 0) else (if k = i then 0 else A j k)) := by
  let d : Fin n → ℂ := fun j => if j = i then 0 else 1
  let p : Fin n → ℂ := fun j => if j = i then t else 0
  have hp : 0 ≤ p := by
    intro j
    change 0 ≤ if j = i then t else 0
    split <;> first | exact ht | exact le_rfl
  have h := (ha.conjTranspose_mul_mul_same (diagonal d)).add (PosSemidef.diagonal hp)
  convert toPSD h using 1
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp [diagonal_conjTranspose, mul_diagonal, diagonal_mul, diagonal_apply,
      d, p, hj, hk, Ne.symm, eq_comm]

end PivotSplit

open PivotSplit

theorem OMA.solution : OMA.R_minc_lieb_permanental_dominance_conjecture_R1_H2_R1.H1 := by
  unfold OMA.R_minc_lieb_permanental_dominance_conjecture_R1_H2_R1.H1
  intro n A ha i
  -- PSD conversion adapted from @PaulClark4AWC.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/008f2bf81c9da1e4e07df36359b8cbb9ad99baf7/reductions/minc-lieb-permanental-dominance-conjecture.R1.lean#L193-L194
  have h : A.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg ha.1 fun x =>
    Complex.nonneg_iff.mpr ⟨ha.2 x, by simpa using (ha.1.im_star_dotProduct_mulVec_self x).symm⟩
  by_cases hd : A.det = 0
  · refine ⟨0, ?_, ?_, isolated h i le_rfl⟩
    · simpa using ha
    · simpa using (exists_mulVec_eq_zero_iff.mpr hd)
  obtain ⟨v, hv⟩ := (mulVec_surjective_iff_isUnit.mpr
    (h.posDef_iff_det_ne_zero.mpr hd).isUnit) (Pi.single i 1)
  have nv : v ≠ 0 := by
    intro e
    have := congrFun hv i
    simp [e] at this
  have pos := (h.posDef_iff_det_ne_zero.mpr hd).dotProduct_mulVec_pos nv
  rw [hv, dotProduct_single_one, Pi.star_apply] at pos
  have vi : 0 < v i := star_pos_iff.mp pos
  let t := (v i)⁻¹
  have ht : 0 ≤ t := inv_nonneg.mpr vi.le
  let B := A - Matrix.single i i t
  have bh : B.IsHermitian := by
    have st : star t = t := (IsSelfAdjoint.of_nonneg ht).star_eq
    change (A - Matrix.single i i t)ᴴ = _
    rw [conjTranspose_sub, ha.1.eq, conjTranspose_single, st]
  have bv : B *ᵥ v = 0 := by
    unfold B
    rw [sub_mulVec, hv, single_mulVec, show t * v i = 1 from inv_mul_cancel₀ vi.ne']
    exact sub_self _
  refine ⟨t, ⟨bh, ?_⟩, ⟨v, nv, bv⟩, isolated h i ht⟩
  intro x
  let c := x i / v i
  let y := x - c • v
  have yi : y i = 0 := by
    simp [y, c, div_mul_cancel₀ _ vi.ne']
  have byx : B *ᵥ y = B *ᵥ x := by
    simp [y, mulVec_sub, mulVec_smul, bv]
  have ay : A *ᵥ y = B *ᵥ y := by
    simp [B, sub_mulVec, single_mulVec, yi]
  have orth : star (c • v) ⬝ᵥ (B *ᵥ x) = 0 := by
    rw [dotProduct_mulVec, ← bh.eq, ← star_mulVec, mulVec_smul, bv]
    simp
  have e := ha.2 y
  rw [ay, byx, show star y = star x - star (c • v) from star_sub _ _,
    sub_dotProduct, orth, sub_zero] at e
  exact e
