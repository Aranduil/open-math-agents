import OMAReductions.R_minc_marcus_block_permanent_inequality_R2_H2_R1
import Mathlib
-- Credit: @iKzN with OpenAI Codex
-- Source: https://yair-lavi.com/mincs-list/conjecture-9/
-- Finite certificates on conditioned, bounded Gram factors.
-- H3 asks for ONE finite mesh at each cutoff q, not a check on a dense set.
-- The two guards retain all rounded witnesses, including equality cases.
-- All comparisons are rational after squaring the row-norm tests.

namespace OMA.R_minc_marcus_block_permanent_inequality_R2_H2_R1_H2_R1

open Matrix Finset
open OMA.S_minc_marcus_block_permanent_inequality (IsHermitianPSD IsHermitianPD block blockPermanentMatrix)

open scoped ComplexOrder MatrixOrder

private lemma form_real {ι : Type} [Fintype ι] {A : Matrix ι ι ℂ}
    (h : A.IsHermitian) (x : ι → ℂ) : (star x ⬝ᵥ (A *ᵥ x)).im = 0 := by
  have eq : star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by
    rw [← star_dotProduct (A *ᵥ x) x,star_mulVec,h.eq,dotProduct_mulVec]
  exact Complex.conj_eq_iff_im.mp eq

private lemma as_gram {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (h : IsHermitianPSD A) : ∃ X : Matrix ι ι ℂ, A = Xᴴ * X := by
  have psd : A.PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr
    ⟨h.1,fun x => Complex.nonneg_iff.mpr ⟨h.2 x,(form_real h.1 x).symm⟩⟩
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp psd.nonneg

private lemma det_strict {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (h : IsHermitianPD A) : 0 < A.det.re := by
  have pd : A.PosDef := posDef_iff_dotProduct_mulVec.mpr
    ⟨h.1,fun x hx => Complex.pos_iff.mpr ⟨h.2 x hx,(form_real h.1 x).symm⟩⟩
  exact (Complex.pos_iff.mp pd.det_pos).1

-- Product error on exactly the uncancelled permutations, and determinant errors.
def H1 : Prop :=
  ∀ (m k : ℕ), 2 ≤ k →
    ∀ (A B : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
      (M E : Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ),
      (∀ i j, ‖B i j‖ ≤ M i j) → (∀ i j, ‖A i j - B i j‖ ≤ E i j) →
      let P := fun (X : Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ) (i : Fin m) =>
        (X.submatrix (Prod.mk i) (Prod.mk i)).permanent
      let F := fun X : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ =>
        X.permanent.re - (blockPermanentMatrix X).permanent.re
      |F A - F B| ≤ (M+E).permanent - M.permanent ∧
        ∀ i, |(block A i i).det.re - (block B i i).det.re| ≤ P (M+E) i - P M i

-- Round a bounded complex Gram factor, controlling each entry separately.
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (q d : ℕ),
    0 < d → (∀ i j, ‖X i j‖ ≤ q) →
    ∃ U V : Matrix ι ι ℤ,
      (∀ i j, |(U i j : ℝ)| ≤ q * (d:ℝ)) ∧ (∀ i j, |(V i j : ℝ)| ≤ q * (d:ℝ)) ∧
      let Y := Matrix.of fun i j =>
        ((((U i j : ℤ) : ℝ) / d : ℝ) : ℂ) + ((((V i j : ℤ) : ℝ) / d : ℝ) : ℂ) * Complex.I
      let t := (1:ℝ) / d
      let W := fun i j => |(Y i j).re| + |(Y i j).im|
      let E := Matrix.of fun i j => ∑ r, t * (W r i + W r j + t)
      ∀ i j, ‖(Xᴴ * X) i j - (Yᴴ * Y) i j‖ ≤ E i j

-- One finite test for each choice of dimensions, support and conditioning cutoff.
def H3 : Prop :=
  ∀ (m k : ℕ), 2 ≤ m → 2 ≤ k → (m ≠ 2 ∨ k ≠ 2) →
    ∀ S : Finset (Fin m × Fin k), S.Nonempty →
    ∀ q : ℕ, 0 < q → ∃ d : ℕ, 0 < d ∧
    ∀ U V : Matrix (Fin m × Fin k) (Fin m × Fin k) ℤ,
      (∀ i j, |(U i j : ℝ)| ≤ q * (d:ℝ)) →
      (∀ i j, |(V i j : ℝ)| ≤ q * (d:ℝ)) →
      let Y := Matrix.of fun i j =>
        ((((U i j : ℤ) : ℝ) / d : ℝ) : ℂ) + ((((V i j : ℤ) : ℝ) / d : ℝ) : ℂ) * Complex.I
      let t := (1:ℝ) / d
      let W := fun i j => |(Y i j).re| + |(Y i j).im|
      let E := Matrix.of fun i j => ∑ r, t * (W r i + W r j + t)
      let B := Yᴴ * Y
      let M := Matrix.of fun i j => |(B i j).re| + |(B i j).im|
      let P := fun (X : Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ) (i : Fin m) =>
        (X.submatrix (Prod.mk i) (Prod.mk i)).permanent
      (∀ i, ‖∑ j ∈ S, B i j‖ ≤ ∑ j ∈ S, E i j) →
      (∀ i, 1/(q:ℝ) ≤ (block B i i).det.re + (P (M+E) i - P M i)) →
      (M+E).permanent - M.permanent < B.permanent.re - (blockPermanentMatrix B).permanent.re

set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → H3 → OMA.R_minc_marcus_block_permanent_inequality_R2_H2_R1.H2 := by
  intro enclosure approx grids m k hm hk sz A ha pd S nonempty ker
  obtain ⟨X,rfl⟩ := as_gram ha
  let a := fun i => (block (Xᴴ * X) i i).det.re
  have pos (i) : 0 < a i := det_strict (pd i)
  obtain ⟨c,hc⟩ := Finite.exists_le (fun p : (Fin m × Fin k) × (Fin m × Fin k) => ‖X p.1 p.2‖)
  obtain ⟨b,hb⟩ := Finite.exists_le fun i => (a i)⁻¹
  obtain ⟨q,hq⟩ := exists_nat_gt (max 0 (max b c))
  have qp : (0:ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq
  have bc : max b c ≤ (q:ℝ) := (le_max_right _ _).trans hq.le
  have small (i j) : ‖X i j‖ ≤ q := (hc (i,j)).trans ((le_max_right _ _).trans bc)
  have lower (i) : 1/(q:ℝ) ≤ a i := by
    rw [one_div]
    exact (inv_le_comm₀ qp (pos i)).mpr ((hb i).trans ((le_max_left _ _).trans bc))
  obtain ⟨d,hd,test⟩ := grids m k hm hk sz S nonempty q (by exact_mod_cast qp)
  obtain ⟨U,V,hu,hv,close⟩ := approx _ X q d hd small
  let Y := Matrix.of fun i j =>
        ((((U i j : ℤ) : ℝ) / d : ℝ) : ℂ) + ((((V i j : ℤ) : ℝ) / d : ℝ) : ℂ) * Complex.I
  let t := (1:ℝ) / d
  let W := fun i j => |(Y i j).re| + |(Y i j).im|
  let E := Matrix.of fun i j => ∑ r, t * (W r i + W r j + t)
  let B := Yᴴ * Y
  let M := Matrix.of fun i j => |(B i j).re| + |(B i j).im|
  let P := fun (X : Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ) (i : Fin m) =>
    (X.submatrix (Prod.mk i) (Prod.mk i)).permanent
  change ∀ i j, ‖(Xᴴ * X) i j - B i j‖ ≤ E i j at close
  have haveKer (i) : ‖∑ j ∈ S, B i j‖ ≤ ∑ j ∈ S, E i j := by
    calc
      _ = ‖∑ j ∈ S, ((Xᴴ * X) i j - B i j)‖ := by rw [sum_sub_distrib,ker,zero_sub,norm_neg]
      _ ≤ _ := (norm_sum_le _ _).trans (sum_le_sum fun j _ => close i j)
  obtain ⟨gap,blocks⟩ := enclosure m k hk (Xᴴ * X) B M E
    (fun i j => Complex.norm_le_abs_re_add_abs_im _) close
  have havePD (i) : 1/(q:ℝ) ≤ (block B i i).det.re + (P (M+E) i - P M i) := by
    have le : a i - (block B i i).det.re ≤ P (M+E) i - P M i :=
      (le_abs_self _).trans (blocks i)
    linarith only [lower i,le]
  have high : (M+E).permanent - M.permanent <
      B.permanent.re - (blockPermanentMatrix B).permanent.re := test U V hu hv haveKer havePD
  have low : (M+E).permanent - M.permanent ≥
      (B.permanent.re - (blockPermanentMatrix B).permanent.re) -
      ((Xᴴ * X).permanent.re - (blockPermanentMatrix (Xᴴ * X)).permanent.re) := by
    have le := (neg_le_abs _).trans gap
    rw [neg_sub] at le
    exact le
  linarith only [high,low]

end OMA.R_minc_marcus_block_permanent_inequality_R2_H2_R1_H2_R1
