import OMAReductions.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1_H4_R1
/-
改编自 OpenAI 的 Local smoothing for the Euclidean wave equation
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI
及 @laurilehtinen 的 Lean 4.33.1 移植 https://github.com/lefttosolve2/open-math-agents/pull/383245
Apache-2.0。按内核依赖重组，改写方程与估计之间的接口。
-/
open OMA.R_wpc_restriction_conjecture_R3_H1_R1 OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1 OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1 OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1_H4_R1
section
open Module Set
open scoped ContDiff Topology
end
section

noncomputable section
namespace Rp.Pkt
open Set
open scoped ContDiff Manifold
end Rp.Pkt
end
end

namespace OAI.QCompat
open _root_.Quaternion
@[simp] theorem re_zero : (0 : _root_.Quaternion ℝ).re = 0 := rfl
@[simp] theorem imI_zero : (0 : _root_.Quaternion ℝ).imI = 0 := rfl
@[simp] theorem imJ_zero : (0 : _root_.Quaternion ℝ).imJ = 0 := rfl
@[simp] theorem imK_zero : (0 : _root_.Quaternion ℝ).imK = 0 := rfl
@[simp] theorem re_one : (1 : _root_.Quaternion ℝ).re = 1 := rfl
@[simp] theorem imI_one : (1 : _root_.Quaternion ℝ).imI = 0 := rfl
@[simp] theorem imJ_one : (1 : _root_.Quaternion ℝ).imJ = 0 := rfl
@[simp] theorem imK_one : (1 : _root_.Quaternion ℝ).imK = 0 := rfl
@[simp] theorem re_mul (a b : _root_.Quaternion ℝ) :
    (a * b).re = a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK := _root_.Quaternion.re_mul a b
@[simp] theorem imI_mul (a b : _root_.Quaternion ℝ) :
    (a * b).imI = a.re * b.imI + a.imI * b.re + a.imJ * b.imK - a.imK * b.imJ := _root_.Quaternion.imI_mul a b
@[simp] theorem imJ_mul (a b : _root_.Quaternion ℝ) :
    (a * b).imJ = a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI := _root_.Quaternion.imJ_mul a b
@[simp] theorem imK_mul (a b : _root_.Quaternion ℝ) :
    (a * b).imK = a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re := _root_.Quaternion.imK_mul a b
@[simp] theorem re_smul (s : ℝ) (a : _root_.Quaternion ℝ) : (s • a).re = s * a.re := _root_.Quaternion.re_smul a s
@[simp] theorem imI_smul (s : ℝ) (a : _root_.Quaternion ℝ) : (s • a).imI = s * a.imI := _root_.Quaternion.imI_smul a s
@[simp] theorem imJ_smul (s : ℝ) (a : _root_.Quaternion ℝ) : (s • a).imJ = s * a.imJ := _root_.Quaternion.imJ_smul a s
@[simp] theorem imK_smul (s : ℝ) (a : _root_.Quaternion ℝ) : (s • a).imK = s * a.imK := _root_.Quaternion.imK_smul a s
public def mkQ (r i j k : ℝ) : _root_.Quaternion ℝ := ⟨r, i, j, k⟩
@[simp] theorem re_mkQ (r i j k : ℝ) : (mkQ r i j k).re = r := rfl
@[simp] theorem imI_mkQ (r i j k : ℝ) : (mkQ r i j k).imI = i := rfl
@[simp] theorem imJ_mkQ (r i j k : ℝ) : (mkQ r i j k).imJ = j := rfl
@[simp] theorem imK_mkQ (r i j k : ℝ) : (mkQ r i j k).imK = k := rfl
end OAI.QCompat
section
namespace Rp.Quat
open scoped Matrix
noncomputable section
public abbrev Q := Quaternion ℝ
public def gradientMap {m s : Type*} [Fintype s] (e : s → Q)
    (ξ : m × s → ℝ) (a : m) : Q := ∑ α, ξ (a, α) • e α
public def hessianMap {m s : Type*} [Fintype s] (e : s → Q)
    (H : Matrix (m × s) (m × s) ℝ) : Matrix m m Q :=
  fun a b => ∑ α, ∑ β, H (a, α) (b, β) • (e α * star (e β))
public def outer {m : Type*} (g : m → Q) : Matrix m m Q :=
  fun a b => g a * star (g b)
public def fourSlots : Fin 4 → Q := ![1, OAI.QCompat.mkQ 0 1 0 0, OAI.QCompat.mkQ 0 0 1 0, OAI.QCompat.mkQ 0 0 0 1]
theorem gradientMap_fourSlots {m : Type*} (ξ : m × Fin 4 → ℝ) (a : m) :
    gradientMap fourSlots ξ a = ⟨ξ (a, 0), ξ (a, 1), ξ (a, 2), ξ (a, 3)⟩ := by
  ext <;> simp [gradientMap, fourSlots, Fin.sum_univ_four]
theorem gradientMap_fourSlots_injective {m : Type*} :
    Function.Injective (gradientMap (m := m) fourSlots) := by
  intro ξ η h
  funext ⟨a, α⟩
  have ha := congrFun h a
  rw [gradientMap_fourSlots, gradientMap_fourSlots] at ha
  fin_cases α
  · exact congrArg (fun q : Q => q.re) ha
  · exact congrArg (fun q : Q => q.imI) ha
  · exact congrArg (fun q : Q => q.imJ) ha
  · exact congrArg (fun q : Q => q.imK) ha
theorem outer_isHermitian {m : Type*} (g : m → Q) :
    (outer g).IsHermitian := by
  apply Matrix.ext
  intro a b
  simp [Matrix.conjTranspose_apply, outer]
theorem hessianMap_rankOne {m s : Type*} [Fintype s] (e : s → Q)
    (ξ : m × s → ℝ) :
    hessianMap e (fun a b => ξ a * ξ b) = outer (gradientMap e ξ) := by
  apply Matrix.ext
  intro a b
  simp only [hessianMap, outer, gradientMap, star_sum, Quaternion.star_smul,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rw [mul_comm]
theorem hessianMap_add {m s : Type*} [Fintype s] (e : s → Q)
    (A B : Matrix (m × s) (m × s) ℝ) :
    hessianMap e (A + B) = hessianMap e A + hessianMap e B := by
  apply Matrix.ext
  intro a b
  simp [hessianMap, add_smul, Finset.sum_add_distrib]
theorem hessianMap_smul {m s : Type*} [Fintype s] (e : s → Q)
    (A : Matrix (m × s) (m × s) ℝ) (c : ℝ) :
    hessianMap e (c • A) = c • hessianMap e A := by
  apply Matrix.ext
  intro a b
  simp [hessianMap, Finset.smul_sum, mul_smul]
end
end Rp.Quat
end
section
noncomputable section
namespace Rp.Dir
open Rp.Quat
open scoped Matrix
public abbrev CoordinateSpace (m s : ℕ) := EuclideanSpace ℝ (Fin m × Fin s)
public def coordinateVector {m s : ℕ} (i : Fin m × Fin s) : CoordinateSpace m s :=
  EuclideanSpace.single i 1
public def realHessian {m s : ℕ} (f : CoordinateSpace m s → ℝ) (x : CoordinateSpace m s) :
    Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ :=
  fun i j ↦ (fderiv ℝ (fderiv ℝ f) x (coordinateVector i)) (coordinateVector j)
public def quaternionHessian {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : CoordinateSpace m s → ℝ) (x : CoordinateSpace m s) :
    Matrix (Fin m) (Fin m) (Quaternion ℝ) :=
  Rp.Quat.hessianMap e (realHessian f x)
end Rp.Dir
end
end
section
namespace Rp.Moore
open Set
theorem positive_of_scalar_linear_ode {f c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 1))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (c t * f t) t)
    (h0 : 0 < f 0) : 0 < f 1 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hfc : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ht hz
    let g : ℝ → ℝ := fun s ↦ f (t - s)
    have hmem : ∀ s ∈ Icc 0 t, t - s ∈ Icc (0 : ℝ) 1 := by
      intro s hs
      constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
    have hg : ContinuousOn g (Icc 0 t) :=
      hfc.comp (continuous_const.sub continuous_id).continuousOn hmem
    have hg' : ∀ s ∈ Ico 0 t,
        HasDerivWithinAt g (-(c (t - s) * f (t - s))) (Ici s) s := by
      intro s hs
      have hd := (hf (t - s) (hmem s ⟨hs.1, hs.2.le⟩)).comp s
        ((hasDerivAt_const s t).sub (hasDerivAt_id s))
      convert! hd.hasDerivWithinAt using 1
      simp
    have hb : ∀ s ∈ Ico 0 t, ‖-(c (t - s) * f (t - s))‖ ≤ C * ‖g s‖ := by
      intro s hs
      simpa only [norm_neg, norm_mul, g] using
        mul_le_mul_of_nonneg_right (hC (t - s) (hmem s ⟨hs.1, hs.2.le⟩))
          (norm_nonneg (f (t - s)))
    have hzall := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hg hg'
      (show g 0 = 0 by simpa [g] using hz) hb
    have hz0 := hzall t ⟨ht.1, le_rfl⟩
    simp only [g, sub_self] at hz0
    linarith
  by_contra hn
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hfc
    (show 0 ∈ Icc (f 1) (f 0) from ⟨le_of_not_gt hn, h0.le⟩)
  exact hne t ht hft
end Rp.Moore
end
section
noncomputable section
namespace Rp.Dir
open Rp.Quat
open scoped Matrix MatrixOrder
public def quaternionForm {m : ℕ} (A : Matrix (Fin m) (Fin m) (Quaternion ℝ))
    (z : Fin m → Quaternion ℝ) : Quaternion ℝ :=
  ∑ i, ∑ j, star (z i) * A i j * z j
end Rp.Dir
end
end
section
namespace Rp.Moore
open Matrix
public def quaternionMatrix (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]
theorem quaternionMatrix_add (p q : Quaternion ℝ) :
    quaternionMatrix (p + q) = quaternionMatrix p + quaternionMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionMatrix] <;> ring
theorem quaternionMatrix_zero : quaternionMatrix 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionMatrix]
theorem quaternionMatrix_one : quaternionMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionMatrix]
theorem quaternionMatrix_mul (p q : Quaternion ℝ) :
    quaternionMatrix (p * q) = quaternionMatrix p * quaternionMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quaternionMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
public def quaternionMatrixHom : Quaternion ℝ →+* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := quaternionMatrix
  map_zero' := quaternionMatrix_zero
  map_one' := quaternionMatrix_one
  map_add' := quaternionMatrix_add
  map_mul' := quaternionMatrix_mul
theorem quaternionMatrix_star (q : Quaternion ℝ) :
    quaternionMatrix (star q) = (quaternionMatrix q)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionMatrix]
theorem quaternionMatrix_injective : Function.Injective quaternionMatrix := by
  intro p q h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  have hr := congrArg Complex.re h00
  have hi := congrArg Complex.im h00
  have hj := congrArg Complex.re h01
  have hk := congrArg Complex.im h01
  exact Quaternion.ext p q hr hi hj hk
public def complexify {m n : Type*} (A : Matrix m n (Quaternion ℝ)) :
    Matrix (m × Fin 2) (n × Fin 2) ℂ :=
  fun i j => quaternionMatrix (A i.1 j.1) i.2 j.2
theorem complexify_add {m n : Type*} (A B : Matrix m n (Quaternion ℝ)) :
    complexify (A + B) = complexify A + complexify B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (quaternionMatrix_add (A i j) (B i j))
theorem complexify_star {m n : Type*} (A : Matrix m n (Quaternion ℝ)) :
    complexify Aᴴ = (complexify A)ᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (quaternionMatrix_star (A j i))
theorem complexify_injective {m n : Type*} :
    Function.Injective (complexify : Matrix m n (Quaternion ℝ) → _) := by
  intro A B h
  funext i j
  apply quaternionMatrix_injective
  ext a b
  exact congrArg (fun M : Matrix (m × Fin 2) (n × Fin 2) ℂ => M (i, a) (j, b)) h
theorem complexify_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n (Quaternion ℝ)) (B : Matrix n p (Quaternion ℝ)) :
    complexify (A * B) = complexify A * complexify B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change quaternionMatrixHom (∑ k, A i k * B k j) a b =
    ∑ k : n × Fin 2, quaternionMatrix (A i k.1) a k.2 * quaternionMatrix (B k.1 j) k.2 b
  simp only [map_sum, map_mul, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rfl
theorem complexify_isHermitian {n : Type*} {A : Matrix n n (Quaternion ℝ)}
    (hA : A.IsHermitian) : (complexify A).IsHermitian := by
  rw [Matrix.IsHermitian, ← complexify_star, hA]
public def symplecticUnit : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
public def skewQuaternion (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  quaternionMatrix q * symplecticUnit
theorem skewQuaternion_star (q : Quaternion ℝ) :
    skewQuaternion (star q) = -(skewQuaternion q)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [skewQuaternion, quaternionMatrix, symplecticUnit, Matrix.mul_apply,
      Fin.sum_univ_two]
public def skewComplexify {n : Type*} (A : Matrix n n (Quaternion ℝ)) :
    Matrix (n × Fin 2) (n × Fin 2) ℂ :=
  fun i j => skewQuaternion (A i.1 j.1) i.2 j.2
public noncomputable def pfaffian (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) : ℂ :=
  (2 ^ n * (n.factorial : ℂ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin n × Fin 2),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ (i, 0)) (σ (i, 1))
public noncomputable def mooreDet (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : ℝ :=
  (pfaffian n (skewComplexify A)).re
theorem skewQuaternion_smul (c : ℝ) (q : Quaternion ℝ) :
    skewQuaternion (c • q) = (c : ℂ) • skewQuaternion q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [skewQuaternion, quaternionMatrix, symplecticUnit, Matrix.mul_apply,
      Fin.sum_univ_two]
public def pairingMultilinear {I : Type*} [Fintype I] (M : Matrix I I ℂ) :
    MultilinearMap ℂ (fun _ : Fin 2 => I → ℂ) ℂ :=
  MultilinearMap.mk' (fun v => v 0 ⬝ᵥ (M *ᵥ v 1))
    (by
      intro v i x y
      fin_cases i <;>
        simp [Function.update, add_dotProduct, dotProduct_add, Matrix.mulVec_add])
    (by
      intro v i c x
      fin_cases i <;>
        simp [Function.update, smul_dotProduct, dotProduct_smul, Matrix.mulVec_smul])
public def pairProduct (n : ℕ) (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    MultilinearMap ℂ (fun _ : Fin n × Fin 2 => (Fin n × Fin 2) → ℂ) ℂ :=
  (((MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compMultilinearMap
    (fun _ => pairingMultilinear M)).domDomCongr (Equiv.sigmaEquivProd (Fin n) (Fin 2)))
theorem pairProduct_apply (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (v : (Fin n × Fin 2) → (Fin n × Fin 2) → ℂ) :
    pairProduct n M v = ∏ i : Fin n, v (i, 0) ⬝ᵥ (M *ᵥ v (i, 1)) := by
  rfl
public noncomputable def pfaffianAlternating (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    AlternatingMap ℂ ((Fin n × Fin 2) → ℂ) ℂ (Fin n × Fin 2) :=
  (2 ^ n * (n.factorial : ℂ))⁻¹ • (pairProduct n M).alternatization
theorem pfaffianAlternating_apply (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (v : (Fin n × Fin 2) → (Fin n × Fin 2) → ℂ) :
    pfaffianAlternating n M v =
      pfaffian n (of fun i j => v i ⬝ᵥ (M *ᵥ v j)) := by
  simp only [pfaffianAlternating, AlternatingMap.smul_apply,
    MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
    pairProduct_apply, pfaffian, of_apply, smul_eq_mul,
    Units.smul_def, zsmul_eq_mul]
theorem pfaffianAlternating_basis (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffianAlternating n M (Pi.basisFun ℂ (Fin n × Fin 2)) = pfaffian n M := by
  rw [pfaffianAlternating_apply]
  congr 1
  ext i j
  simp [Pi.basisFun_apply, dotProduct, Matrix.mulVec, Pi.single_apply]
theorem pfaffian_congruence (n : ℕ)
    (M B : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffian n (B * M * Bᵀ) = B.det * pfaffian n M := by
  have hb : (of fun i j => B i ⬝ᵥ (M *ᵥ B j)) = B * M * Bᵀ := by
    ext i j
    simp only [of_apply, Matrix.mul_apply, transpose_apply, dotProduct, mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have ht := (pfaffianAlternating n M).eq_smul_basis_det
    (Pi.basisFun ℂ (Fin n × Fin 2))
  have he := congrArg (fun f : AlternatingMap ℂ ((Fin n × Fin 2) → ℂ) ℂ (Fin n × Fin 2) =>
    f (fun i j => B i j)) ht
  rw [AlternatingMap.smul_apply, pfaffianAlternating_basis, Pi.basisFun_det_apply,
    pfaffianAlternating_apply, hb] at he
  change pfaffian n (B * M * Bᵀ) = pfaffian n M * B.det at he
  exact he.trans (mul_comm _ _)
public def symplecticMatrix (n : ℕ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  of fun i j => if i.1 = j.1 then symplecticUnit i.2 j.2 else 0
theorem complexify_mul_symplectic (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    complexify A * symplecticMatrix n = skewComplexify A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, complexify, symplecticMatrix,
    skewComplexify, skewQuaternion, mul_ite]
theorem symplectic_mul_transpose (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    symplecticMatrix n * (complexify A)ᵀ = complexify Aᴴ * symplecticMatrix n := by
  rw [complexify_mul_symplectic]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, symplecticMatrix, of_apply,
    Matrix.transpose_apply, complexify, skewComplexify, Matrix.conjTranspose_apply]
  simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change (symplecticUnit * (quaternionMatrix (A j i))ᵀ) a b =
    skewQuaternion (star (A j i)) a b
  rw [skewQuaternion_star, skewQuaternion, Matrix.transpose_mul]
  have hj : symplecticUnitᵀ = -symplecticUnit := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symplecticUnit]
  rw [hj, Matrix.neg_mul, neg_neg]
theorem skewComplexify_congruence (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    skewComplexify (B * A * Bᴴ) =
      complexify B * skewComplexify A * (complexify B)ᵀ := by
  rw [← complexify_mul_symplectic, complexify_mul, complexify_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← symplectic_mul_transpose]
  rw [← complexify_mul_symplectic n A]
  simp only [Matrix.mul_assoc]
theorem quaternionic_pfaffian_congruence (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    pfaffian n (skewComplexify (B * A * Bᴴ)) =
      (complexify B).det * pfaffian n (skewComplexify A) := by
  rw [skewComplexify_congruence, pfaffian_congruence]
theorem det_symplecticMatrix (n : ℕ) : (symplecticMatrix n).det = 1 := by
  have hk : symplecticMatrix n =
      Matrix.kronecker (1 : Matrix (Fin n) (Fin n) ℂ) symplecticUnit := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [symplecticMatrix, Matrix.one_apply, ite_mul]
  rw [hk]
  change (Matrix.kroneckerMap (fun x y : ℂ => x * y)
    (1 : Matrix (Fin n) (Fin n) ℂ) symplecticUnit).det = 1
  have hd := Matrix.det_kronecker (1 : Matrix (Fin n) (Fin n) ℂ) symplecticUnit
  have hj : symplecticUnit.det = 1 := by norm_num [symplecticUnit, Matrix.det_fin_two]
  simpa only [Matrix.det_one, hj, one_pow, mul_one] using hd
theorem complexify_det_real (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (complexify A).det.im = 0 := by
  have h := congrArg Matrix.det (symplectic_mul_transpose n A)
  rw [Matrix.det_mul, Matrix.det_mul, complexify_star, Matrix.det_conjTranspose,
    Matrix.det_transpose, det_symplecticMatrix, one_mul, mul_one] at h
  have hi := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith
theorem mooreDet_congruence (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDet n (B * A * Bᴴ) = (complexify B).det.re * mooreDet n A := by
  unfold mooreDet
  rw [quaternionic_pfaffian_congruence, Complex.mul_re, complexify_det_real,
    zero_mul, sub_zero]
end Rp.Moore
end
section
namespace Rp.Moore
open Matrix
public noncomputable def pfaffianDifferential (n : ℕ)
    (M N : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) : ℂ :=
  (2 ^ n * (n.factorial : ℂ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin n × Fin 2), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M (σ (j, 0)) (σ (j, 1))) *
        N (σ (i, 0)) (σ (i, 1))
theorem hasDerivAt_pfaffian_path (n : ℕ)
    (M : ℝ → Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (N : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (N i j) t) :
    HasDerivAt (fun s => pfaffian n (M s)) (pfaffianDifferential n (M t) N) t := by
  unfold pfaffian pfaffianDifferential
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  simpa only [smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun i _ => h (σ (i, 0)) (σ (i, 1))))
public def skewQuaternionEntryLinear (a b : Fin 2) : Quaternion ℝ →ₗ[ℝ] ℂ where
  toFun q := skewQuaternion q a b
  map_add' p q := by
    unfold skewQuaternion
    rw [quaternionMatrix_add, Matrix.add_mul]
    rfl
  map_smul' s q := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b) (skewQuaternion_smul s q)
    simpa only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply] using h
public noncomputable def skewQuaternionEntryCLM (a b : Fin 2) : Quaternion ℝ →L[ℝ] ℂ :=
  (skewQuaternionEntryLinear a b).toContinuousLinearMap
public noncomputable def mooreDifferential (n : ℕ)
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : ℝ :=
  (pfaffianDifferential n (skewComplexify A) (skewComplexify D)).re
theorem hasDerivAt_mooreDet_path (n : ℕ)
    (A : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t) :
    HasDerivAt (fun s => mooreDet n (A s)) (mooreDifferential n (A t) D) t := by
  have hsk : ∀ i j : Fin n × Fin 2,
      HasDerivAt (fun s => skewComplexify (A s) i j) (skewComplexify D i j) t := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    exact (skewQuaternionEntryCLM a b).hasFDerivAt.comp_hasDerivAt t (h i j)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pfaffian_path n (fun s => skewComplexify (A s)) (skewComplexify D) t hsk)
end Rp.Moore
end
section
namespace Rp.Moore
open Matrix
public def pairPermutation (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) : Equiv.Perm (Fin n × Fin 2) :=
  Equiv.prodCongrLeft (fun _ : Fin 2 => τ) * Equiv.prodCongrRight ρ
theorem pairPermutation_apply (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) (i : Fin n) (a : Fin 2) :
    pairPermutation n τ ρ (i, a) = (τ i, ρ i a) := by
  rfl
theorem pairPermutation_sign (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) :
    Equiv.Perm.sign (pairPermutation n τ ρ) = ∏ i, Equiv.Perm.sign (ρ i) := by
  rw [pairPermutation, Equiv.Perm.sign_mul, Equiv.Perm.sign_prodCongrLeft,
    Equiv.Perm.sign_prodCongrRight, Fin.prod_univ_two, Int.units_mul_self, one_mul]
theorem pairPermutation_injective (n : ℕ) : Function.Injective
    (fun p : Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin 2)) =>
      pairPermutation n p.1 p.2) := by
  intro ⟨τ, ρ⟩ ⟨τ', ρ'⟩ h
  have ht : τ = τ' := by
    apply Equiv.ext
    intro i
    exact congrArg (fun σ : Equiv.Perm (Fin n × Fin 2) => (σ (i, 0)).1) h
  have hr : ρ = ρ' := by
    funext i
    apply Equiv.ext
    intro a
    exact congrArg (fun σ : Equiv.Perm (Fin n × Fin 2) => (σ (i, a)).2) h
  exact Prod.ext ht hr
public def PreservesPairs (n : ℕ) (σ : Equiv.Perm (Fin n × Fin 2)) : Prop :=
  ∀ i : Fin n, (σ (i, 0)).1 = (σ (i, 1)).1
theorem pairPermutation_preserves (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) : PreservesPairs n (pairPermutation n τ ρ) := by
  intro i
  rfl
theorem exists_pairPermutation (n : ℕ) (σ : Equiv.Perm (Fin n × Fin 2))
    (hσ : PreservesPairs n σ) :
    ∃ (τ : Equiv.Perm (Fin n)) (ρ : Fin n → Equiv.Perm (Fin 2)),
      pairPermutation n τ ρ = σ := by
  have hf (i : Fin n) (a : Fin 2) : (σ (i, a)).1 = (σ (i, 0)).1 := by
    fin_cases a
    · rfl
    · exact (hσ i).symm
  have hinj (i : Fin n) : Function.Injective (fun a : Fin 2 => (σ (i, a)).2) := by
    intro a b hab
    have he : σ (i, a) = σ (i, b) := Prod.ext ((hf i a).trans (hf i b).symm) hab
    exact congrArg Prod.snd (σ.injective he)
  let ρ : Fin n → Equiv.Perm (Fin 2) := fun i =>
    Equiv.ofBijective (fun a : Fin 2 => (σ (i, a)).2) ((Finite.injective_iff_bijective).mp (hinj i))
  have hτ : Function.Injective (fun i : Fin n => (σ (i, 0)).1) := by
    intro i j hij
    obtain ⟨b, hb⟩ := (ρ j).surjective ((σ (i, 0)).2)
    have he : σ (i, 0) = σ (j, b) := Prod.ext (hij.trans (hf j b).symm) hb.symm
    exact congrArg Prod.fst (σ.injective he)
  let τ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (fun i : Fin n => (σ (i, 0)).1) ((Finite.injective_iff_bijective).mp hτ)
  refine ⟨τ, ρ, ?_⟩
  apply Equiv.ext
  rintro ⟨i, a⟩
  apply Prod.ext
  · exact (hf i a).symm
  · rfl
theorem symplecticUnit_perm (ρ : Equiv.Perm (Fin 2)) :
    symplecticUnit (ρ 0) (ρ 1) = ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
  have hs : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hu : ({1, Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2))) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hs, Fintype.card_perm]
  have hm : ρ ∈ ({1, Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2))) := by
    rw [hu]
    exact Finset.mem_univ ρ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl <;>
    simp [symplecticUnit, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
theorem pairPermutation_summand (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) :
    ((Equiv.Perm.sign (pairPermutation n τ ρ) : ℤ) : ℂ) *
      (∏ i : Fin n, symplecticMatrix n
        (pairPermutation n τ ρ (i, 0)) (pairPermutation n τ ρ (i, 1))) = 1 := by
  simp only [pairPermutation_apply, symplecticMatrix, of_apply, ite_true,
    symplecticUnit_perm, pairPermutation_sign, Units.coe_prod, Int.cast_prod]
  rw [← Finset.prod_mul_distrib]
  have hunit (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
    have hz : (u : ℤ) * (u : ℤ) = 1 := by
      simp
    exact_mod_cast hz
  simp [hunit]
theorem pfaffian_symplecticMatrix (n : ℕ) : pfaffian n (symplecticMatrix n) = 1 := by
  classical
  let term (σ : Equiv.Perm (Fin n × Fin 2)) : ℂ :=
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i : Fin n, symplecticMatrix n (σ (i, 0)) (σ (i, 1))
  have hz (σ : Equiv.Perm (Fin n × Fin 2)) (hσ : ¬ PreservesPairs n σ) : term σ = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp hσ
    unfold term
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    simp [symplecticMatrix, hi]
  have hsum : (∑ σ, term σ) =
      ∑ p : Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin 2)),
        term (pairPermutation n p.1 p.2) := by
    calc
      _ = ∑ σ ∈ Finset.univ.filter (PreservesPairs n), term σ := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro σ _ hσ
        apply hz
        simpa using hσ
      _ = _ := by
        symm
        refine Finset.sum_bij (fun p _ => pairPermutation n p.1 p.2) ?_ ?_ ?_ ?_
        · intro p _
          simp [pairPermutation_preserves]
        · intro p _ q _ hpq
          exact pairPermutation_injective n hpq
        · intro σ hσ
          have hp : PreservesPairs n σ := (Finset.mem_filter.mp hσ).2
          obtain ⟨τ, ρ, h⟩ := exists_pairPermutation n σ hp
          exact ⟨(τ, ρ), Finset.mem_univ _, h⟩
        · intro p _
          rfl
  unfold pfaffian
  change (2 ^ n * (n.factorial : ℂ))⁻¹ * (∑ σ, term σ) = 1
  rw [hsum]
  have hterm (p : Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin 2))) :
      term (pairPermutation n p.1 p.2) = 1 := pairPermutation_summand n p.1 p.2
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin]
  norm_num only [Nat.factorial_two, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
theorem complexify_one (n : ℕ) :
    complexify (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst j
    simp [complexify, Matrix.one_apply, quaternionMatrix_one]
  · simp [complexify, hij, quaternionMatrix_zero]
theorem mooreDet_identity (n : ℕ) :
    mooreDet n (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) = 1 := by
  unfold mooreDet
  rw [← complexify_mul_symplectic, complexify_one, Matrix.one_mul,
    pfaffian_symplecticMatrix]
  rfl
end Rp.Moore
end
section
namespace Rp.Moore
open Matrix
public noncomputable def complexDetDifferential {I : Type*} [Fintype I] [DecidableEq I]
    (M N : Matrix I I ℂ) : ℂ :=
  ∑ σ : Equiv.Perm I, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∑ i : I, (∏ j ∈ Finset.univ.erase i, M (σ j) j) * N (σ i) i
theorem hasDerivAt_complexDet_path {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (N i j) t) :
    HasDerivAt (fun s => (M s).det) (complexDetDifferential (M t) N) t := by
  simp only [Matrix.det_apply', complexDetDifferential]
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  simpa only [smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => h (σ i) i))
theorem complexDetDifferential_one {I : Type*} [Fintype I] [DecidableEq I]
    (N : Matrix I I ℂ) : complexDetDifferential 1 N = N.trace := by
  classical
  have hex (σ : Equiv.Perm I) (hσ : σ ≠ 1) (i : I) :
      ∃ j, j ≠ i ∧ σ j ≠ j := by
    by_contra h
    push Not at h
    apply hσ
    apply Equiv.ext
    intro j
    by_cases hj : j = i
    · subst j
      by_cases hi : σ i = i
      · exact hi
      · exact σ.injective (h (σ i) hi)
    · exact h j hj
  unfold complexDetDifferential
  rw [Finset.sum_eq_single (1 : Equiv.Perm I)]
  · simp [Matrix.trace, Matrix.one_apply]
  · intro σ _ hσ
    apply mul_eq_zero.mpr
    right
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨j, hji, hj⟩ := hex σ hσ i
    have hp : (∏ l ∈ Finset.univ.erase i, (1 : Matrix I I ℂ) (σ l) l) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
      simp [hj]
    rw [hp, zero_mul]
  · simp
theorem hasDerivAt_complexDet_identity {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ) (hM : M t = 1)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (N i j) t) :
    HasDerivAt (fun s => (M s).det) N.trace t := by
  have hd := hasDerivAt_complexDet_path M N t h
  rw [hM, complexDetDifferential_one] at hd
  exact hd
theorem hasDerivAt_quaternionMatrix_mul {I J K : Type*} [Fintype J]
    (A : ℝ → Matrix I J (Quaternion ℝ)) (B : ℝ → Matrix J K (Quaternion ℝ))
    (D : Matrix I J (Quaternion ℝ)) (E : Matrix J K (Quaternion ℝ)) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t)
    (hB : ∀ j k, HasDerivAt (fun s => B s j k) (E j k) t) :
    ∀ i k, HasDerivAt (fun s => (A s * B s) i k)
      ((D * B t + A t * E) i k) t := by
  intro i k
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hA i j).mul (hB j k))
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, Pi.mul_apply] using! h
public def quaternionStarLinear : Quaternion ℝ →ₗ[ℝ] Quaternion ℝ where
  toFun := star
  map_add' := star_add
  map_smul' s q := by
    ext <;> simp
public noncomputable def quaternionStarCLM : Quaternion ℝ →L[ℝ] Quaternion ℝ :=
  quaternionStarLinear.toContinuousLinearMap
theorem hasDerivAt_quaternionMatrix_star {I J : Type*}
    (A : ℝ → Matrix I J (Quaternion ℝ)) (D : Matrix I J (Quaternion ℝ)) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t) :
    ∀ j i, HasDerivAt (fun s => (A s)ᴴ j i) (Dᴴ j i) t := by
  intro j i
  exact quaternionStarCLM.hasFDerivAt.comp_hasDerivAt t (hA i j)
theorem quaternionMatrix_real_smul (s : ℝ) (q : Quaternion ℝ) :
    quaternionMatrix (s • q) = s • quaternionMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionMatrix]
theorem complexify_real_smul {I J : Type*} (s : ℝ) (A : Matrix I J (Quaternion ℝ)) :
    complexify (s • A) = s • complexify A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (quaternionMatrix_real_smul s (A i j))
theorem complexify_trace_real (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (complexify A).trace.re = 2 * ∑ i : Fin n, (A i i).re := by
  simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, complexify, quaternionMatrix,
    Finset.mul_sum, two_mul]
theorem mooreDifferential_congruence (n : ℕ)
    (A E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDifferential n A (E * A + A * Eᴴ) =
      (complexify E).trace.re * mooreDet n A := by
  let B : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun s => 1 + s • E
  have hB0 : B 0 = 1 := by simp [B]
  have hB : ∀ i j, HasDerivAt (fun s => B s i j) (E i j) 0 := by
    intro i j
    change HasDerivAt (fun s : ℝ => (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j +
      s • E i j) (E i j) 0
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (E i j)).const_add
      ((1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j) using 1
    simp
  have hBA : ∀ i j, HasDerivAt (fun s => (B s * A) i j) ((E * A) i j) 0 := by
    have h := hasDerivAt_quaternionMatrix_mul B (fun _ => A) E 0 0 hB
      (fun i j => hasDerivAt_const 0 (A i j))
    simpa only [hB0, Matrix.mul_zero, add_zero] using h
  have hF : ∀ i j, HasDerivAt (fun s => (B s * A * (B s)ᴴ) i j)
      ((E * A + A * Eᴴ) i j) 0 := by
    have h := hasDerivAt_quaternionMatrix_mul (fun s => B s * A) (fun s => (B s)ᴴ)
      (E * A) Eᴴ 0 hBA (hasDerivAt_quaternionMatrix_star B E 0 hB)
    simpa only [hB0, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul] using h
  have hm := hasDerivAt_mooreDet_path n (fun s => B s * A * (B s)ᴴ) (E * A + A * Eᴴ) 0 hF
  simp only [hB0, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul] at hm
  have hCB (s : ℝ) : complexify (B s) = 1 + s • complexify E := by
    dsimp only [B]
    rw [complexify_add, complexify_one, complexify_real_smul]
  have hC : ∀ i j : Fin n × Fin 2,
      HasDerivAt (fun s => complexify (B s) i j) (complexify E i j) 0 := by
    intro i j
    simp only [hCB]
    change HasDerivAt (fun s : ℝ => (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) i j +
      s • complexify E i j) (complexify E i j) 0
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (complexify E i j)).const_add
      ((1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) i j) using 1
    simp
  have hd := hasDerivAt_complexDet_identity (fun s => complexify (B s)) (complexify E) 0
    (by rw [hB0, complexify_one]) hC
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd).mul_const (mooreDet n A)
  have hf : (fun s => mooreDet n (B s * A * (B s)ᴴ)) =
      fun s => (complexify (B s)).det.re * mooreDet n A := by
    funext s
    exact mooreDet_congruence n A (B s)
  rw [hf] at hm
  exact hm.unique hr
theorem quaternionMatrix_conjTranspose_real_smul {I J : Type*}
    (s : ℝ) (A : Matrix I J (Quaternion ℝ)) : (s • A)ᴴ = s • Aᴴ := by
  apply Matrix.ext
  intro i j
  exact quaternionStarLinear.map_smul s (A j i)
theorem quaternionRealTrace_mul_comm (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (∑ i, ((A * B) i i).re) = ∑ i, ((B * A) i i).re := by
  have h := congrArg Complex.re (Matrix.trace_mul_comm (complexify A) (complexify B))
  rw [← complexify_mul, ← complexify_mul, complexify_trace_real, complexify_trace_real] at h
  linarith
theorem mooreDifferential_inverse (n : ℕ)
    (A D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hAC : A * C = 1) (hCA : C * A = 1) :
    mooreDifferential n A D = mooreDet n A * ∑ i, ((C * D) i i).re := by
  have hAe : Aᴴ = A := hA
  have hDe : Dᴴ = D := hD
  have hCe : Cᴴ = C := by
    have hleft : Cᴴ * A = 1 := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hAe] using
        congrArg Matrix.conjTranspose hAC
    calc
      Cᴴ = Cᴴ * (A * C) := by rw [hAC, Matrix.mul_one]
      _ = (Cᴴ * A) * C := (Matrix.mul_assoc _ _ _).symm
      _ = C := by rw [hleft, Matrix.one_mul]
  let E : Matrix (Fin n) (Fin n) (Quaternion ℝ) := (1 / 2 : ℝ) • (D * C)
  have hEL : E * A = (1 / 2 : ℝ) • D := by
    dsimp only [E]
    rw [Matrix.smul_mul, Matrix.mul_assoc, hCA, Matrix.mul_one]
  have hER : A * Eᴴ = (1 / 2 : ℝ) • D := by
    dsimp only [E]
    rw [quaternionMatrix_conjTranspose_real_smul, Matrix.conjTranspose_mul, hCe, hDe,
      Matrix.mul_smul, ← Matrix.mul_assoc, hAC, Matrix.one_mul]
  have hE : E * A + A * Eᴴ = D := by
    rw [hEL, hER, ← add_smul]
    norm_num
  have htrace : (complexify E).trace.re = ∑ i, ((C * D) i i).re := by
    rw [complexify_trace_real]
    calc
      2 * ∑ i : Fin n, (E i i).re = 2 * ∑ i : Fin n, (1 / 2 : ℝ) * ((D * C) i i).re := rfl
      _ = ∑ i : Fin n, ((D * C) i i).re := by rw [← Finset.mul_sum]; ring
      _ = _ := quaternionRealTrace_mul_comm n D C
  have h := mooreDifferential_congruence n A E
  rw [hE, htrace] at h
  exact h.trans (mul_comm _ _)
end Rp.Moore
end
section
namespace Rp.Moore
open Matrix
open scoped MatrixOrder ComplexOrder
theorem isHermitian_of_complexify {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : (complexify A).IsHermitian) : A.IsHermitian := by
  apply complexify_injective
  rw [complexify_star]
  exact hA
theorem complexify_inverse_posDef (n : ℕ)
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hAC : A * C = 1) :
    (complexify C).PosDef := by
  have h : complexify A * complexify C = 1 := by
    rw [← complexify_mul, hAC, complexify_one]
  rw [← Matrix.inv_eq_right_inv h]
  exact hA.inv
end Rp.Moore
end
section
noncomputable section
namespace Rp.Moore
open scoped MatrixOrder ComplexOrder
open Matrix Rp.Dir Rp.Quat
public def complexVector {n : ℕ} (z : Fin n → Quaternion ℝ) : Fin n × Fin 2 → ℂ :=
  fun i ↦ quaternionMatrix (z i.1) i.2 0
public def quaternionVector {n : ℕ} (v : Fin n × Fin 2 → ℂ) : Fin n → Quaternion ℝ :=
  fun i ↦ ⟨(v (i, 0)).re, (v (i, 0)).im, -(v (i, 1)).re, (v (i, 1)).im⟩
@[simp] theorem complexVector_quaternionVector {n : ℕ} (v : Fin n × Fin 2 → ℂ) :
    complexVector (quaternionVector v) = v := by
  funext ⟨i, a⟩
  fin_cases a <;> apply Complex.ext <;> simp [complexVector, quaternionVector, quaternionMatrix]
@[simp] theorem quaternionVector_complexVector {n : ℕ} (z : Fin n → Quaternion ℝ) :
    quaternionVector (complexVector z) = z := by
  funext i
  ext <;> simp [complexVector, quaternionVector, quaternionMatrix]
@[simp] theorem complexVector_zero (n : ℕ) : complexVector (0 : Fin n → Quaternion ℝ) = 0 := by
  funext ⟨i, a⟩
  fin_cases a <;> apply Complex.ext <;> simp [complexVector, quaternionMatrix]
@[simp] theorem quaternionVector_zero (n : ℕ) :
    quaternionVector (0 : Fin n × Fin 2 → ℂ) = 0 := by
  funext i
  ext <;> simp [quaternionVector]
theorem complexVector_injective (n : ℕ) :
    Function.Injective (complexVector (n := n)) :=
  Function.LeftInverse.injective quaternionVector_complexVector
theorem quaternionVector_injective (n : ℕ) :
    Function.Injective (quaternionVector (n := n)) :=
  Function.LeftInverse.injective complexVector_quaternionVector
theorem quaternionMatrix_triple_entry (p q r : Quaternion ℝ) :
    quaternionMatrix (star p * q * r) 0 0 =
      ∑ a : Fin 2, ∑ b : Fin 2,
        star (quaternionMatrix p a 0) * quaternionMatrix q a b * quaternionMatrix r b 0 := by
  rw [quaternionMatrix_mul, quaternionMatrix_mul, quaternionMatrix_star]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
theorem complexVector_quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin n → Quaternion ℝ) :
    star (complexVector z) ⬝ᵥ complexify A *ᵥ complexVector z =
      quaternionMatrix (Rp.Dir.quaternionForm A z) 0 0 := by
  change _ = quaternionMatrixHom (∑ i, ∑ j, star (z i) * A i j * z j) 0 0
  simp only [map_sum, Matrix.sum_apply]
  change _ = ∑ i, ∑ j, quaternionMatrix (star (z i) * A i j * z j) 0 0
  simp only [quaternionMatrix_triple_entry]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum,
    complexVector, complexify, Pi.star_apply, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
theorem complexVector_quadratic_re {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin n → Quaternion ℝ) :
    (star (complexVector z) ⬝ᵥ complexify A *ᵥ complexVector z).re =
      (Rp.Dir.quaternionForm A z).re := by
  rw [complexVector_quadratic]
  rfl
theorem hermitian_quadratic_im {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ A *ᵥ v).im = 0 := by
  have hself : star (star v ⬝ᵥ A *ᵥ v) = star v ⬝ᵥ A *ᵥ v := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_sum, star_mul', Pi.star_apply, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : star (A j i) = A i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq i) j
    rw [hij]; ring
  have h := congrArg Complex.im hself
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith
theorem complexify_posDef_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian) :
    (complexify A).PosDef ↔ ∀ z ≠ 0, 0 < (Rp.Dir.quaternionForm A z).re := by
  constructor
  · intro h z hz
    have hcz : complexVector z ≠ 0 := by
      intro heq
      exact hz ((complexVector_injective n) (heq.trans (complexVector_zero n).symm))
    have hq := h.dotProduct_mulVec_pos hcz
    have hre := (Complex.pos_iff.mp hq).1
    simpa only [complexVector_quadratic_re] using hre
  · intro h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (complexify_isHermitian hA) ?_
    intro v hv
    have hqv : quaternionVector v ≠ 0 := by
      intro heq
      exact hv ((quaternionVector_injective n) (heq.trans (quaternionVector_zero n).symm))
    apply Complex.pos_iff.mpr
    constructor
    · have hz := h (quaternionVector v) hqv
      rwa [← complexVector_quadratic_re, complexVector_quaternionVector] at hz
    · exact (hermitian_quadratic_im (complexify_isHermitian hA) v).symm
end Rp.Moore
end
end
section
noncomputable section
namespace Rp.Moore
open Matrix Rp.Dir
open scoped MatrixOrder ComplexOrder
public def quaternionMulVecLinear {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (Fin n → Quaternion ℝ) →ₗ[ℝ] (Fin n → Quaternion ℝ) where
  toFun := A.mulVec
  map_add' := A.mulVec_add
  map_smul' := by
    intro c z
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.smul_sum]
theorem quaternionForm_eq_dotProduct {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (z : Fin n → Quaternion ℝ) :
    Rp.Dir.quaternionForm A z = star z ⬝ᵥ A *ᵥ z := by
  simp only [Rp.Dir.quaternionForm, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply,
    mul_assoc]
theorem quaternionMulVec_injective_of_pos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hpos : ∀ z ≠ 0, 0 < (Rp.Dir.quaternionForm A z).re) : Function.Injective A.mulVec := by
  change Function.Injective (quaternionMulVecLinear A)
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro z hz
  by_contra hne
  have hp := hpos z hne
  have hz' : A *ᵥ z = 0 := hz
  rw [quaternionForm_eq_dotProduct, hz'] at hp
  simp at hp
theorem exists_quaternion_inverse_of_pos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hpos : ∀ z ≠ 0, 0 < (Rp.Dir.quaternionForm A z).re) :
    ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ), A * C = 1 ∧ C * A = 1 := by
  have hi := quaternionMulVec_injective_of_pos A hpos
  have hs : Function.Surjective (quaternionMulVecLinear A) :=
    LinearMap.surjective_of_injective hi
  choose v hv using hs
  let C : Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun i j ↦ v (Pi.single j 1) i
  have hAC : A * C = 1 := by
    apply Matrix.ext
    intro i j
    have h := congrFun (hv (Pi.single j 1)) i
    change (A *ᵥ v (Pi.single j 1)) i = (Pi.single j (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i at h
    change (A *ᵥ v (Pi.single j 1)) i = (1 : Matrix _ _ _) i j
    simpa only [Matrix.one_apply, Pi.single_apply, eq_comm] using h
  refine ⟨C, hAC, ?_⟩
  have he : A * (C * A) = A * 1 := by rw [← Matrix.mul_assoc, hAC, one_mul, mul_one]
  apply Matrix.ext
  intro i j
  apply congrFun (hi (a₁ := fun k ↦ (C * A) k j) (a₂ := fun k ↦ (1 : Matrix _ _ _) k j) ?_) i
  funext k
  exact congrFun (congrFun he k) j
theorem exists_quaternion_inverse_of_complexify_posDef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (complexify A).PosDef) :
    ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ), A * C = 1 ∧ C * A = 1 :=
  exists_quaternion_inverse_of_pos A
    ((complexify_posDef_iff (isHermitian_of_complexify hA.isHermitian)).mp hA)
end Rp.Moore
end
end
section
noncomputable section
namespace Rp.Moore
open Matrix Set
open scoped MatrixOrder ComplexOrder
theorem complexify_sub {m n : Type*} (A B : Matrix m n (Quaternion ℝ)) :
    complexify (A - B) = complexify A - complexify B := by
  apply Matrix.ext
  intro ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M a b)
    (quaternionMatrixHom.map_sub (A i j) (B i j))
theorem mooreDifferential_eq_complex_inverse {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : D.IsHermitian) :
    mooreDifferential n A D = mooreDet n A *
      (((complexify A)⁻¹ * complexify D).trace.re / 2) := by
  obtain ⟨C, hAC, hCA⟩ := exists_quaternion_inverse_of_complexify_posDef A hA
  have hi : (complexify A)⁻¹ = complexify C := by
    apply Matrix.inv_eq_right_inv
    rw [← complexify_mul, hAC, complexify_one]
  rw [mooreDifferential_inverse n A D C (isHermitian_of_complexify hA.isHermitian)
    hD hAC hCA, hi, ← complexify_mul, complexify_trace_real]
  ring
theorem complex_posDef_segment_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) • (1 : Matrix ι ι ℂ) + t • A).PosDef := by
  by_cases he : t = 1
  · simpa [he] using hA
  · exact (Matrix.PosDef.one.smul (sub_pos.mpr (lt_of_le_of_ne ht.2 he))).add_posSemidef
      (hA.posSemidef.smul ht.1)
theorem continuousAt_complex_matrix_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : ContinuousAt Inv.inv A := by
  apply continuousAt_matrix_inv
  have hd : A.det ≠ 0 := hA.det_pos.ne'
  simpa only [Ring.inverse_eq_inv'] using!
    (continuousAt_id.inv₀ hd : ContinuousAt (fun z : ℂ ↦ z⁻¹) A.det)
theorem mooreDet_pos_of_complexify_posDef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (complexify A).PosDef) :
    0 < mooreDet n A := by
  let D := A - 1
  let B : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun t ↦ 1 + t • D
  have hD : D.IsHermitian := (isHermitian_of_complexify hA.isHermitian).sub isHermitian_one
  have hBform (t : ℝ) : complexify (B t) =
      (1 - t) • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) + t • complexify A := by
    simp only [B, D, complexify_add, complexify_real_smul, complexify_sub, complexify_one,
      smul_sub, sub_smul, one_smul]
    abel
  have hBpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (complexify (B t)).PosDef := by
    rw [hBform]
    exact complex_posDef_segment_identity hA ht
  have hBcont : Continuous (fun t ↦ complexify (B t)) := by
    simp_rw [hBform]
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let c : ℝ → ℝ := fun t ↦ (((complexify (B t))⁻¹ * complexify D).trace.re / 2)
  have hc : ContinuousOn c (Icc (0 : ℝ) 1) := by
    intro t ht
    have hi : ContinuousAt (fun s : ℝ ↦ (complexify (B s))⁻¹) t :=
      (continuousAt_complex_matrix_inverse (hBpos t ht)).comp
        (f := fun s : ℝ ↦ complexify (B s)) hBcont.continuousAt
    have htrace : ContinuousAt (fun s : ℝ ↦
        ((complexify (B s))⁻¹ * complexify D).trace) t := by
      exact continuous_id.matrix_trace.continuousAt.comp
        (f := fun s : ℝ ↦ (complexify (B s))⁻¹ * complexify D) (hi.mul continuousAt_const)
    have hr : ContinuousAt (fun s : ℝ ↦
        ((complexify (B s))⁻¹ * complexify D).trace.re) t :=
      Complex.continuous_re.continuousAt.comp
        (f := fun s : ℝ ↦ ((complexify (B s))⁻¹ * complexify D).trace) htrace
    exact (hr.div_const 2).continuousWithinAt
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s ↦ mooreDet n (B s)) (c t * mooreDet n (B t)) t := by
    have hentry (i j : Fin n) : HasDerivAt (fun s ↦ B s i j) (D i j) t := by
      convert! (hasDerivAt_const t ((1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j)).add
        ((hasDerivAt_id t).smul_const (D i j)) using 1
      simp
    convert! hasDerivAt_mooreDet_path n B D t hentry using 1
    rw [mooreDifferential_eq_complex_inverse (B t) D (hBpos t ht) hD]
    exact mul_comm _ _
  have hp := positive_of_scalar_linear_ode hc hder
    (show 0 < mooreDet n (B 0) by simp [B, mooreDet_identity])
  simpa [B, D] using hp
end Rp.Moore
end
end
section
noncomputable section
namespace Rp.Moore
open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
theorem contDiff_skewComplexify_entry {n : ℕ} (k : ℕ∞ω) (i j : Fin n × Fin 2) :
    ContDiff ℝ k (fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ skewComplexify A i j) := by
  exact (skewQuaternionEntryCLM i.2 j.2).contDiff.comp
    (contDiff_apply_apply ℝ (Quaternion ℝ) i.1 j.1)
theorem contDiff_mooreDet (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (mooreDet n) := by
  change ContDiff ℝ k (Complex.reCLM ∘ fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    pfaffian n (skewComplexify A))
  apply (Complex.reCLM.contDiff : ContDiff ℝ k Complex.reCLM).comp
  unfold pfaffian
  apply contDiff_const.mul
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact contDiff_skewComplexify_entry k (σ (i, 0)) (σ (i, 1))
end Rp.Moore
end
end
section
open scoped Matrix
noncomputable section
namespace Rp.Dir
public abbrev Q := Quaternion ℝ
end Rp.Dir
end
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem linear_form_exists_negative (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ w, g w < 0 := by
  have he : ∃ w, g w ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    ext w
    exact h w
  obtain ⟨w, hw⟩ := he
  by_cases hn : g w < 0
  · exact ⟨w, hn⟩
  · refine ⟨-w, ?_⟩
    simp only [map_neg]
    exact neg_neg_of_pos (lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hw))
end Rp.Dir
end
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem real_linear_form_range_top (g : E →L[ℝ] ℝ) (hg : g ≠ 0) : g.range = ⊤ := by
  obtain ⟨w, hw⟩ := linear_form_exists_negative g hg
  apply LinearMap.range_eq_top.mpr
  intro t
  refine ⟨(t / g w) • w, ?_⟩
  change g ((t / g w) • w) = t
  simp only [map_smul, smul_eq_mul]
  exact div_mul_cancel₀ _ hw.ne
end Rp.Dir
end
end
section
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
open scoped Matrix ComplexOrder
theorem quaternion_re_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]
theorem quaternion_re_mul_comm (a b : Quaternion ℝ) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]
  ring
theorem quaternionRealTrace_outer {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (g : Fin n → Quaternion ℝ) :
    (∑ i, ((C * Rp.Quat.outer g) i i).re) = (quaternionForm C g).re := by
  simp only [Matrix.mul_apply, Rp.Quat.outer, quaternionForm, quaternion_re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simpa only [mul_assoc] using quaternion_re_mul_comm (C i j * g j) (star (g i))
theorem mooreDifferential_outer_pos {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (g : Fin n → Quaternion ℝ)
    (hA : (Rp.Moore.complexify A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < Rp.Moore.mooreDet n A) (hg : g ≠ 0) :
    0 < Rp.Moore.mooreDifferential n A (Rp.Quat.outer g) := by
  have hC := Rp.Moore.complexify_inverse_posDef n A C hA hAC
  have hq := (Rp.Moore.complexify_posDef_iff (Rp.Moore.isHermitian_of_complexify hC.isHermitian)).mp hC g hg
  rw [Rp.Moore.mooreDifferential_inverse n A (Rp.Quat.outer g) C (Rp.Moore.isHermitian_of_complexify hA.isHermitian)
    (Rp.Quat.outer_isHermitian g) hAC hCA, quaternionRealTrace_outer]
  exact mul_pos hdet hq
theorem moore_principalSymbol_pos {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : Function.Injective (Rp.Quat.gradientMap (m := Fin n) e))
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (Rp.Moore.complexify A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < Rp.Moore.mooreDet n A) (ξ : Fin n × Fin s → ℝ) (hξ : ξ ≠ 0) :
    0 < Rp.Moore.mooreDifferential n A (Rp.Quat.hessianMap e (fun i j ↦ ξ i * ξ j)) := by
  rw [Rp.Quat.hessianMap_rankOne]
  apply mooreDifferential_outer_pos A C _ hA hAC hCA hdet
  intro hg
  apply hξ
  apply he
  rw [hg]
  funext a
  simp [Rp.Quat.gradientMap]
theorem moore_fourSlot_principalSymbol_pos {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (Rp.Moore.complexify A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < Rp.Moore.mooreDet n A) (ξ : Fin n × Fin 4 → ℝ) (hξ : ξ ≠ 0) :
    0 < Rp.Moore.mooreDifferential n A (Rp.Quat.hessianMap Rp.Quat.fourSlots (fun i j ↦ ξ i * ξ j)) :=
  moore_principalSymbol_pos Rp.Quat.fourSlots Rp.Quat.gradientMap_fourSlots_injective A C hA hAC hCA hdet ξ hξ
end Rp.Dir
end
end
section
noncomputable section
namespace Rp.Green
open Set Filter
open scoped Topology Manifold
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_smooth_cutoff_near_compact {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {k : ℕ∞} :
    ∃ χ : E → ℝ, ContDiff ℝ k χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ x ∈ K, χ =ᶠ[𝓝 x] (fun _ => 1)) ∧
      (∀ x ∉ U, χ =ᶠ[𝓝 x] (fun _ => 0)) := by
  have hd : Disjoint Uᶜ K := disjoint_left.mpr (fun x hx hk => hx (hKU hk))
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ, E)) hU.isClosed_compl hK.isClosed hd (n := k)
  refine ⟨f, ?_, hf, ?_, ?_⟩
  · exact contMDiff_iff_contDiff.mp f.contMDiff
  · intro x hx
    exact hf1.filter_mono (nhds_le_nhdsSet hx)
  · intro x hx
    exact hf0.filter_mono (nhds_le_nhdsSet hx)
omit [FiniteDimensional ℝ E] in
theorem contDiff_cutoff_smul {U : Set E} (hU : IsOpen U) {k : ℕ∞}
    {χ : E → ℝ} (hχ : ContDiff ℝ k χ)
    (hzero : ∀ x ∉ U, χ =ᶠ[𝓝 x] (fun _ => 0))
    {f : E → F} (hf : ContDiffOn ℝ k f U) :
    ContDiff ℝ k (fun x => χ x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul ((hf x hx).contDiffAt (hU.mem_nhds hx))
  · apply (contDiffAt_const : ContDiffAt ℝ k (fun _ : E => (0 : F)) x).congr_of_eventuallyEq
    filter_upwards [hzero x hx] with y hy
    simp only [hy, zero_smul]
end Rp.Green
end
end
section
open Set Module
open scoped Topology
noncomputable section
namespace Rp.Dir
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def latticeRepresentative (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (x : E) : E :=
  e.symm (ZSpan.fract b (e x).1, (e x).2)
public def LatticePeriodic {W : Type*} (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (f : E → W) : Prop :=
  ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    f (e.symm ((e x).1 + (l : P), (e x).2)) = f x
theorem LatticePeriodic.representative {W : Type*} {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {f : E → W} (hf : LatticePeriodic e b f) (x : E) :
    f (latticeRepresentative e b x) = f x := by
  simpa only [latticeRepresentative, ZSpan.fract_apply, Submodule.coe_neg, sub_eq_add_neg]
    using hf x (-ZSpan.floor b (e x).1)
public def latticeSublevelCell (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (C : Set V)
    (r : E → ℝ) : Set E :=
  e.symm '' ((parallelepiped b) ×ˢ C) ∩ {x | r x ≤ 0}
theorem isCompact_latticeSublevelCell (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r) :
    IsCompact (latticeSublevelCell e b C r) := by
  apply IsCompact.inter_right _ (isClosed_le hr continuous_const)
  exact (b.parallelepiped.isCompact.prod hC).image e.symm.continuous
theorem latticeRepresentative_mem_sublevelCell (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} {r : E → ℝ} (hr : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C) {x : E} (hx : r x ≤ 0) :
    latticeRepresentative e b x ∈ latticeSublevelCell e b C r := by
  constructor
  · refine ⟨(ZSpan.fract b (e x).1, (e x).2), ⟨?_, hbounded x hx⟩, rfl⟩
    exact ZSpan.fundamentalDomain_subset_parallelepiped b
      (ZSpan.fract_mem_fundamentalDomain b (e x).1)
  · change r (latticeRepresentative e b x) ≤ 0
    rw [hr.representative]
    exact hx
end Rp.Dir
end
end
section
open Set Module
noncomputable section
namespace Rp.Dir
open Rp.Quat
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
omit [Fintype ι] in
theorem LatticePeriodic.comp {W X : Type*} {f : E → W} (hf : LatticePeriodic e b f)
    (g : W → X) : LatticePeriodic e b (fun x ↦ g (f x)) := by
  intro x l
  exact congrArg g (hf x l)
theorem lattice_translate_eq (e : E ≃L[ℝ] P × V) (x : E) (l : P) :
    e.symm ((e x).1 + l, (e x).2) = e.symm (l, 0) + x := by
  apply e.injective
  simp only [e.apply_symm_apply, map_add]
  exact Prod.ext (add_comm _ _) (zero_add _).symm
end Rp.Dir
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
public def closedHalfBall (v : E) : Set E := {x | ‖x‖ ≤ 1 ∧ 0 ≤ inner ℝ v x}
public def openHalfBall (v : E) : Set E := {x | ‖x‖ < 1 ∧ 0 < inner ℝ v x}
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter InnerProductSpace
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_contDiff_extension_near_compact {K : Set E} (hK : IsCompact K)
    {f : E → F} {k : ℕ} (hf : ∀ x ∈ K, ContDiffAt ℝ k f x) :
    ∃ g : E → F, ContDiff ℝ k g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  let U : Set E := {x | ContDiffAt ℝ k f x}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx =>
    (show ContDiffAt ℝ k f x from hx).eventually (by simp)
  obtain ⟨χ, hχ, _, hχone, hχzero⟩ :=
    Rp.Green.exists_smooth_cutoff_near_compact hK hU hf (k := (k : ℕ∞))
  refine ⟨fun x => χ x • f x, Rp.Green.contDiff_cutoff_smul hU hχ hχzero
    (fun x hx => (show ContDiffAt ℝ k f x from hx).contDiffWithinAt), ?_⟩
  intro x hx
  filter_upwards [hχone x hx] with y hy
  simp only [hy, one_smul]
end Rp.Ell
end
end
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem quaternionHessian_congr_germ {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f g : CoordinateSpace m s → ℝ} {x : CoordinateSpace m s}
    (hfg : f =ᶠ[𝓝 x] g) : quaternionHessian e f x = quaternionHessian e g x := by
  have hD := (hfg.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  change Rp.Quat.hessianMap e
      (fun i j ↦ fderiv ℝ (fderiv ℝ f) x (coordinateVector i) (coordinateVector j)) =
    Rp.Quat.hessianMap e
      (fun i j ↦ fderiv ℝ (fderiv ℝ g) x (coordinateVector i) (coordinateVector j))
  rw [hD]
end Rp.Dir
end
end
section
open Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Rp.Var
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]
public def discretePeriodization (L : T →+ E) (φ : E → ℝ) (x : E) : ℝ :=
  ∑' z, φ (x + L z)
omit [NormedSpace ℝ E] in
theorem locallyFinite_discrete_translates (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} (hφ : HasCompactSupport φ) :
    LocallyFinite (fun z : T ↦ Function.support (fun x ↦ φ (x + L z))) := by
  obtain ⟨R, hR, hbound⟩ := hφ.isBounded.exists_pos_norm_le
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x (by norm_num), ?_⟩
  apply (hL (R + (‖x‖+1))).subset
  rintro z ⟨y, hy, hyx⟩
  have hnorm := hbound (y + L z) (subset_tsupport _ hy)
  have hxy : ‖y-x‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hyx
  have hny : ‖y‖ ≤ ‖y-x‖ + ‖x‖ := by
    simpa only [sub_add_cancel] using norm_add_le (y-x) x
  have hz : ‖L z‖ ≤ ‖y+L z‖ + ‖y‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (y+L z) y
  change ‖L z‖ ≤ R + (‖x‖+1)
  linarith
omit [NormedSpace ℝ E] in
theorem discretePeriodization_add (L : T →+ E) (φ : E → ℝ) (k : T) (x : E) :
    discretePeriodization L φ (x + L k) = discretePeriodization L φ x := by
  classical
  simpa only [discretePeriodization, Equiv.coe_addRight, map_add, add_assoc, add_comm,
    add_left_comm] using (Equiv.addRight k).tsum_eq (fun z ↦ φ (x + L z))
end Rp.Var
end
end
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
open Rp.Var
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]
theorem contDiff_discretePeriodization_order (L : T →+ E)
    (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} {q : ℕ} (hφ : ContDiff ℝ q φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ q (Rp.Var.discretePeriodization L φ) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨U,hU,hfin⟩ := Rp.Var.locallyFinite_discrete_translates L hL hc x
  have heq : Rp.Var.discretePeriodization L φ =ᶠ[𝓝 x]
      (fun y ↦ ∑z ∈ hfin.toFinset, φ (y + L z)) := by
    filter_upwards [hU] with y hy
    apply tsum_eq_sum
    intro z hz
    by_contra hne
    exact hz (hfin.mem_toFinset.mpr ⟨y,hne,hy⟩)
  have hs : ContDiff ℝ q (fun y ↦ ∑z ∈ hfin.toFinset, φ (y + L z)) :=
    ContDiff.sum (fun z _ ↦ hφ.comp (contDiff_id.add contDiff_const))
  exact hs.contDiffAt.congr_of_eventuallyEq heq
omit [NormedSpace ℝ E] in
theorem summable_discrete_translates (L : T →+ E)
    (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} (hc : HasCompactSupport φ) (x : E) :
    Summable (fun z ↦ φ (x + L z)) := by
  have hf : (Function.support (fun z ↦ φ (x + L z))).Finite :=
    (Rp.Var.locallyFinite_discrete_translates L hL hc).point_finite x
  exact summable_of_hasFiniteSupport hf
public def smoothReciprocal (t : ℝ) : ℝ := Real.smoothTransition (2*t-1) / t
theorem contDiff_smoothReciprocal : ContDiff ℝ ∞ smoothReciprocal := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    have he : smoothReciprocal =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ 0) := by
      filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)] with y hy
      simp [smoothReciprocal,Real.smoothTransition.zero_of_nonpos (show 2*y-1 ≤ 0 by linarith)]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt.div
      contDiffAt_id ht)
theorem smoothReciprocal_mul {t : ℝ} (ht : 1 ≤ t) : smoothReciprocal t * t = 1 := by
  have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht)
  simp [smoothReciprocal,Real.smoothTransition.one_of_one_le (show 1 ≤ 2*t-1 by linarith),ht0]
end OAI.Analysis.Calculus.SmoothExtension
end
end
section
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Dir
open Rp.Quat
local instance hessianMatrixOperatorNorm {n s : ℕ} :
    Norm (Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →L[ℝ] Matrix (Fin n) (Fin n) Q) :=
  ContinuousLinearMap.hasOpNorm
public def hessianMatrixLinear {n s : ℕ} (e : Fin s → Q) :
    Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) Q where
  toFun := Rp.Quat.hessianMap e
  map_add' := Rp.Quat.hessianMap_add e
  map_smul' c A := Rp.Quat.hessianMap_smul e A c
public def hessianMatrixCLM {n s : ℕ} (e : Fin s → Q) :
    Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →L[ℝ] Matrix (Fin n) (Fin n) Q where
  toLinearMap := hessianMatrixLinear e
  cont := (hessianMatrixLinear e).continuous_of_finiteDimensional
end Rp.Dir
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Rp.Hld
public abbrev DistinctPairs (X : Type*) := {p : X × X // p.1 ≠ p.2}
variable (X F : Type*) [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
public def holderGraph (α : ℝ) : Submodule ℝ ((X →ᵇ F) × (DistinctPairs X →ᵇ F)) where
  carrier := {p | ∀ q : DistinctPairs X,
    (dist q.val.1 q.val.2) ^ α • p.2 q = p.1 q.val.1 - p.1 q.val.2}
  zero_mem' := by simp
  add_mem' := by
    intro p r hp hr q
    change (dist q.val.1 q.val.2) ^ α • (p.2 q + r.2 q) =
      (p.1 q.val.1 + r.1 q.val.1) - (p.1 q.val.2 + r.1 q.val.2)
    rw [smul_add, hp q, hr q]
    abel
  smul_mem' := by
    intro c p hp q
    change (dist q.val.1 q.val.2) ^ α • (c • p.2 q) =
      c • p.1 q.val.1 - c • p.1 q.val.2
    rw [smul_comm, hp q, smul_sub]
public abbrev HolderMap (α : ℝ) : Type _ := ↥(holderGraph X F α)
variable {X F}
namespace HolderMap
variable {α : ℝ}
public def value (f : HolderMap X F α) : X →ᵇ F := f.val.1
theorem value_norm_le (f : HolderMap X F α) : ‖HolderMap.value f‖ ≤ ‖f‖ :=
  le_max_left _ _
theorem norm_sub_le (f : HolderMap X F α) (x y : X) :
    ‖HolderMap.value f x - HolderMap.value f y‖ ≤ ‖f‖ * (dist x y) ^ α := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero]
    positivity
  let q : DistinctPairs X := ⟨(x, y), hxy⟩
  have hq : (dist x y) ^ α • f.val.2 q = f.val.1 x - f.val.1 y := f.property q
  have hweight : 0 ≤ (dist x y) ^ α := Real.rpow_nonneg dist_nonneg _
  change ‖f.val.1 x - f.val.1 y‖ ≤ _
  rw [← hq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hweight]
  have hbound : ‖f.val.2 q‖ ≤ ‖f‖ :=
    (f.val.2.norm_coe_le_norm q).trans (le_max_right _ _)
  exact (mul_le_mul_of_nonneg_left hbound hweight).trans_eq (mul_comm _ _)
end HolderMap
end Rp.Hld
end
end
section
open scoped BoundedContinuousFunction
noncomputable section
namespace Rp.Hld.HolderMap
variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
@[simp] theorem value_zero : HolderMap.value (0 : HolderMap X F α) = 0 := rfl
@[simp] theorem value_add (f g : HolderMap X F α) : HolderMap.value (f + g) = HolderMap.value f + HolderMap.value g := rfl
@[simp] theorem value_smul (c : ℝ) (f : HolderMap X F α) : HolderMap.value (c • f) = c • HolderMap.value f := rfl
public def valueLinear : HolderMap X F α →ₗ[ℝ] (X →ᵇ F) where
  toFun := HolderMap.value
  map_add' := HolderMap.value_add
  map_smul' := HolderMap.value_smul
public def valueCLM : HolderMap X F α →L[ℝ] (X →ᵇ F) :=
  (HolderMap.valueLinear (X := X) (F := F) (α := α)).mkContinuous 1 (by
    intro f
    change ‖HolderMap.value f‖ ≤ 1 * ‖f‖
    simpa only [one_mul] using HolderMap.value_norm_le f)
@[simp] theorem valueCLM_apply (f : HolderMap X F α) : HolderMap.valueCLM f = HolderMap.value f := rfl
end Rp.Hld.HolderMap
end
end
section
open Set Metric Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
public def zeroExtend {E Y : Type*} [Zero Y] {K : Set E} (f : K → Y) (x : E) : Y := by
  classical
  exact if hx : x ∈ K then f ⟨x, hx⟩ else 0
theorem zeroExtend_apply {E Y : Type*} [Zero Y] {K : Set E}
    (f : K → Y) {x : E} (hx : x ∈ K) : zeroExtend f x = f ⟨x, hx⟩ := by
  simp only [zeroExtend, dif_pos hx]
end Rp.Dir
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Rp.Hld
open Rp.Dir
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def boundedZeroExtension {K : Set E} (f : K →ᵇ F) : E → F := Rp.Dir.zeroExtend (fun x ↦ f x)
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem boundedZeroExtension_apply {K : Set E} (f : K →ᵇ F) {x : E} (hx : x ∈ K) :
    boundedZeroExtension f x = f ⟨x, hx⟩ := Rp.Dir.zeroExtend_apply _ hx
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem boundedZeroExtension_zero {K : Set E} :
    boundedZeroExtension (0 : K →ᵇ F) = 0 := by
  ext x
  by_cases hx : x ∈ K <;> simp [boundedZeroExtension, Rp.Dir.zeroExtend, hx]
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem boundedZeroExtension_add {K : Set E} (f g : K →ᵇ F) :
    boundedZeroExtension (f + g) = boundedZeroExtension f + boundedZeroExtension g := by
  ext x
  by_cases hx : x ∈ K <;> simp [boundedZeroExtension, Rp.Dir.zeroExtend, hx]
omit [NormedSpace ℝ E] in
theorem boundedZeroExtension_smul {K : Set E} (c : ℝ) (f : K →ᵇ F) :
    boundedZeroExtension (c • f) = c • boundedZeroExtension f := by
  ext x
  by_cases hx : x ∈ K <;> simp [boundedZeroExtension, Rp.Dir.zeroExtend, hx]
public def derivativeGraph {Ω K : Set E} (hΩK : Ω ⊆ K) :
    Submodule ℝ ((K →ᵇ F) × (K →ᵇ (E →L[ℝ] F))) where
  carrier := {p | ∀ x (hx : x ∈ Ω),
    HasFDerivAt (boundedZeroExtension p.1) (p.2 ⟨x, hΩK hx⟩) x}
  zero_mem' := by
    intro x hx
    change HasFDerivAt (boundedZeroExtension (0 : K →ᵇ F)) 0 x
    rw [boundedZeroExtension_zero]
    exact hasFDerivAt_const (0 : F) x
  add_mem' := by
    intro p q hp hq x hx
    change HasFDerivAt (boundedZeroExtension (p.1 + q.1))
      (p.2 ⟨x, hΩK hx⟩ + q.2 ⟨x, hΩK hx⟩) x
    rw [boundedZeroExtension_add]
    exact (hp x hx).add (hq x hx)
  smul_mem' := by
    intro c p hp x hx
    change HasFDerivAt (boundedZeroExtension (c • p.1)) (c • p.2 ⟨x, hΩK hx⟩) x
    rw [boundedZeroExtension_smul]
    exact (hp x hx).const_smul c
end Rp.Hld
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Rp.Hld
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance firstDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance firstDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance secondDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance secondDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
public abbrev SecondJetAmbient (K : Set E) (α : ℝ) :=
  (K →ᵇ F) × (K →ᵇ (E →L[ℝ] F)) × HolderMap K (E →L[ℝ] E →L[ℝ] F) α
public def valueGradientMap (K : Set E) (α : ℝ) :
    SecondJetAmbient (F := F) K α →L[ℝ] ((K →ᵇ F) × (K →ᵇ (E →L[ℝ] F))) where
  toFun p := (p.1, p.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.prodMk continuous_snd.fst
public def gradientHessianMap (K : Set E) (α : ℝ) :
    SecondJetAmbient (F := F) K α →L[ℝ]
      ((K →ᵇ (E →L[ℝ] F)) × (K →ᵇ (E →L[ℝ] E →L[ℝ] F))) where
  toFun p := (p.2.1, Rp.Hld.HolderMap.value p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_snd.fst.prodMk (Rp.Hld.HolderMap.valueCLM.continuous.comp continuous_snd.snd)
public def secondJetGraph {Ω K : Set E} (hΩK : Ω ⊆ K) (α : ℝ) :
    Submodule ℝ (SecondJetAmbient (F := F) K α) :=
  (derivativeGraph (F := F) hΩK).comap (valueGradientMap K α).toLinearMap ⊓
  (derivativeGraph (F := E →L[ℝ] F) hΩK).comap (gradientHessianMap K α).toLinearMap
public abbrev C2Holder {Ω K : Set E} (hΩK : Ω ⊆ K) (α : ℝ) : Type _ :=
  ↥(secondJetGraph (F := F) hΩK α)
public instance instC2HolderNormedAddCommGroup {Ω K : Set E} (hΩK : Ω ⊆ K) (α : ℝ) :
    NormedAddCommGroup (C2Holder (F := F) hΩK α) := inferInstance
public instance instC2HolderNormedSpace {Ω K : Set E} (hΩK : Ω ⊆ K) (α : ℝ) :
    NormedSpace ℝ (C2Holder (F := F) hΩK α) := inferInstance
namespace C2Holder
variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
public def value (f : C2Holder (F := F) hΩK α) : K →ᵇ F := f.val.1
public def firstDerivative (f : C2Holder (F := F) hΩK α) : K →ᵇ (E →L[ℝ] F) := f.val.2.1
public def secondDerivative (f : C2Holder (F := F) hΩK α) : K →ᵇ (E →L[ℝ] E →L[ℝ] F) :=
  Rp.Hld.HolderMap.value f.val.2.2
theorem hasFDerivAt_value (f : C2Holder (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (boundedZeroExtension (C2Holder.value f)) (C2Holder.firstDerivative f ⟨x, hΩK hx⟩) x :=
  f.property.1 x hx
theorem hasFDerivAt_firstDerivative (f : C2Holder (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (boundedZeroExtension (C2Holder.firstDerivative f))
      (C2Holder.secondDerivative f ⟨x, hΩK hx⟩) x := f.property.2 x hx
end C2Holder
end Rp.Hld
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Rp.Hld
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuousOn_boundedZeroExtension {K : Set E} (f : K →ᵇ F) :
    ContinuousOn (boundedZeroExtension f) K := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have heq : (fun x : K ↦ boundedZeroExtension f x) = fun x ↦ f x := by
    funext x
    exact boundedZeroExtension_apply f x.property
  change Continuous (fun x : K ↦ boundedZeroExtension f x)
  rw [heq]
  exact f.continuous
theorem contDiffOn_two_of_derivative_fields {Ω : Set E} (hΩ : IsOpen Ω)
    {v : E → F} {G : E → E →L[ℝ] F} {H : E → E →L[ℝ] E →L[ℝ] F}
    (hv : ∀ x ∈ Ω, HasFDerivAt v (G x) x)
    (hG : ∀ x ∈ Ω, HasFDerivAt G (H x) x)
    (hH : ContinuousOn H Ω) : ContDiffOn ℝ 2 v Ω := by
  have hGcont : ContDiffOn ℝ 1 G Ω := by
    change ContDiffOn ℝ (0 + 1) G Ω
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨fun x hx ↦ (hG x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hH.congr (fun x hx ↦ (hG x hx).fderiv)
  change ContDiffOn ℝ (1 + 1) v Ω
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  exact ⟨fun x hx ↦ (hv x hx).differentiableAt.differentiableWithinAt, by simp,
    hGcont.congr (fun x hx ↦ (hv x hx).fderiv)⟩
namespace C2Holder
variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
theorem hasFDerivAt_value_extension (f : C2Holder (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (boundedZeroExtension (C2Holder.value f))
      (boundedZeroExtension (C2Holder.firstDerivative f) x) x := by
  rw [boundedZeroExtension_apply _ (hΩK hx)]
  exact C2Holder.hasFDerivAt_value f hx
theorem hasFDerivAt_first_extension (f : C2Holder (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (boundedZeroExtension (C2Holder.firstDerivative f))
      (boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative f) x) x := by
  rw [boundedZeroExtension_apply _ (hΩK hx)]
  exact C2Holder.hasFDerivAt_firstDerivative f hx
theorem contDiffOn_value (hΩ : IsOpen Ω) (f : C2Holder (F := F) hΩK α) :
    ContDiffOn ℝ 2 (boundedZeroExtension (C2Holder.value f)) Ω :=
  contDiffOn_two_of_derivative_fields hΩ
    (fun _ hx ↦ C2Holder.hasFDerivAt_value_extension f hx)
    (fun _ hx ↦ C2Holder.hasFDerivAt_first_extension f hx)
    ((continuousOn_boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F)
      (C2Holder.secondDerivative f)).mono hΩK)
end C2Holder
end Rp.Hld
end
end
section
open Set
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Rp.Hld.C2Holder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance dirichletFirstDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance dirichletFirstDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance dirichletSecondDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance dirichletSecondDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
public def valueCLM : C2Holder (F := F) hΩK α →L[ℝ] (K →ᵇ F) where
  toFun := C2Holder.value
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.comp continuous_subtype_val
end Rp.Hld.C2Holder
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Rp.Dir
section ParameterTrick
variable {P X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
theorem contDiffAt_of_implicit_global_uniqueness
    (Q : P × X → Y) {a : P} {x : X} {q : ℕ∞ω}
    (hQ : ContDiffAt ℝ q Q (a, x)) (hq : q ≠ 0)
    (hderiv : ((fderiv ℝ Q (a, x)).comp (ContinuousLinearMap.inr ℝ P X)).IsInvertible)
    (c : P → X) {S : Set X} (hS : S ∈ 𝓝 x)
    (hunique : ∀ᶠ t in 𝓝 a, ∀ y ∈ S, Q (t, y) = Q (a, x) → y = c t) :
    ContDiffAt ℝ q c a := by
  let g : P → X := hQ.implicitFunction hq hderiv
  have hg : ContDiffAt ℝ q g a := hQ.contDiffAt_implicitFunction hq hderiv
  have hga : g a = x := hQ.implicitFunction_apply_self hq hderiv
  have hgS : ∀ᶠ t in 𝓝 a, g t ∈ S := by
    have ht : Tendsto g (𝓝 a) (𝓝 x) := by simpa only [hga] using hg.continuousAt.tendsto
    exact ht hS
  have he : c =ᶠ[𝓝 a] g := by
    filter_upwards [hunique, hgS, hQ.eventually_apply_implicitFunction hq hderiv]
      with t ht hgt hQt
    exact (ht (g t) hgt hQt).symm
  exact hg.congr_of_eventuallyEq he
end ParameterTrick
section Invertibility
variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
end Invertibility
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Rp.Dir
variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem contDiffAt_parametric_invFun
    (F : P × E → E) {a : P} {y : E} {q : ℕ∞ω} (hq : q ≠ 0)
    (hbij : ∀ᶠ t in 𝓝 a, Function.Bijective (fun x ↦ F (t, x)))
    (hF : ContDiffAt ℝ q F (a, Function.invFun (fun x ↦ F (a, x)) y))
    (hD : (fderiv ℝ (fun x ↦ F (a, x))
      (Function.invFun (fun x ↦ F (a, x)) y)).IsInvertible) :
    ContDiffAt ℝ q (fun ty : P × E ↦ Function.invFun (fun x ↦ F (ty.1, x)) ty.2) (a, y) := by
  let x := Function.invFun (fun x ↦ F (a, x)) y
  have hx : F (a, x) = y := Function.invFun_eq ((hbij.self_of_nhds).surjective y)
  let Q : (P × E) × E → E := fun p ↦ F (p.1.1, p.2) - p.1.2
  have hQ : ContDiffAt ℝ q Q ((a, y), x) :=
    (hF.comp ((a, y), x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  have hdQ : DifferentiableAt ℝ Q ((a, y), x) := hQ.differentiableAt hq
  have hslice : DifferentiableAt ℝ (fun z ↦ F (a, z)) x :=
    (hF.comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt hq
  have hpart : ((fderiv ℝ Q ((a, y), x)).comp
      (ContinuousLinearMap.inr ℝ (P × E) E)) = fderiv ℝ (fun z ↦ F (a, z)) x := by
    have hi : HasFDerivAt (fun z : E ↦ ((a, y), z))
        (ContinuousLinearMap.inr ℝ (P × E) E) x := by
      change HasFDerivAt (fun z : E ↦ ((a, y), z))
        ((0 : E →L[ℝ] P × E).prod (ContinuousLinearMap.id ℝ E)) x
      simpa only [id_eq] using
        (hasFDerivAt_const (a, y) x).prodMk (hasFDerivAt_id x)
    exact ((hdQ.hasFDerivAt.comp x hi).fderiv).symm.trans (hslice.hasFDerivAt.sub_const y).fderiv
  apply contDiffAt_of_implicit_global_uniqueness Q hQ hq (hpart ▸ hD) _
    (S := univ) univ_mem
  have ht : ∀ᶠ p : P × E in 𝓝 (a, y), Function.Bijective (fun z ↦ F (p.1, z)) :=
    (continuous_fst.tendsto (a, y)).eventually hbij
  filter_upwards [ht] with p hp z hz heq
  have he : F (p.1, z) = p.2 := by
    change F (p.1, z) - p.2 = F (a, x) - y at heq
    rw [hx, sub_self] at heq
    exact sub_eq_zero.mp heq
  exact hp.injective (he.trans (Function.invFun_eq (hp.surjective p.2)).symm)
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Rp.Dir
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def inverseFamily (Φ : ℝ × E → E) (t : ℝ) (x : E) : E :=
  Function.invFun (fun y ↦ Φ (t, y)) x
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace Rp.Sch
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def levelGlue (ℓ : E → ℝ) (f g : E → F) (x : E) : F :=
  if 0 ≤ ℓ x then f x else g x
end Rp.Sch
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension
open Rp.Sch
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuous_of_closed_halves (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f : E → F)
    (hp : ContinuousOn f {x | 0 ≤ ℓ x}) (hm : ContinuousOn f {x | ℓ x ≤ 0}) :
    Continuous f := by
  have hu : {x | 0 ≤ ℓ x} ∪ {x | ℓ x ≤ 0} = univ := by
    ext x
    simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]
    exact le_total _ _
  have h := (continuousOn_union_iff_of_isClosed
    (isClosed_le continuous_const hℓ) (isClosed_le hℓ continuous_const)).mpr ⟨hp, hm⟩
  simpa only [hu, continuousOn_univ] using h
theorem hasFDerivAt_of_closed_halves (ℓ : E → ℝ) (hℓ : Continuous ℓ)
    (f : E → F) (D : E → E →L[ℝ] F)
    (hp : ∀ x, 0 ≤ ℓ x → HasFDerivWithinAt f (D x) {y | 0 ≤ ℓ y} x)
    (hm : ∀ x, ℓ x ≤ 0 → HasFDerivWithinAt f (D x) {y | ℓ y ≤ 0} x)
    (x : E) : HasFDerivAt f (D x) x := by
  have hpos : HasFDerivWithinAt f (D x) {y | 0 ≤ ℓ y} x := by
    by_cases hx : 0 ≤ ℓ x
    · exact hp x hx
    · apply HasFDerivWithinAt.of_notMem_closure
      simpa only [(isClosed_le continuous_const hℓ).closure_eq, Set.mem_ofPred_eq] using hx
  have hneg : HasFDerivWithinAt f (D x) {y | ℓ y ≤ 0} x := by
    by_cases hx : ℓ x ≤ 0
    · exact hm x hx
    · apply HasFDerivWithinAt.of_notMem_closure
      simpa only [(isClosed_le hℓ continuous_const).closure_eq, Set.mem_ofPred_eq] using hx
  have hu : {y | 0 ≤ ℓ y} ∪ {y | ℓ y ≤ 0} = univ := by
    ext y
    simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]
    exact le_total _ _
  simpa only [hu, hasFDerivWithinAt_univ] using hpos.union hneg
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuous_levelGlue_of_closed_halves (ℓ : E → ℝ) (hℓ : Continuous ℓ)
    (f g : E → F) (hf : ContinuousOn f {x | 0 ≤ ℓ x})
    (hg : ContinuousOn g {x | ℓ x ≤ 0})
    (heq : ∀ x, ℓ x = 0 → f x = g x) : Continuous (Rp.Sch.levelGlue ℓ f g) := by
  apply continuous_of_closed_halves ℓ hℓ
  · apply hf.congr
    intro x hx
    exact if_pos hx
  · apply hg.congr
    intro x hx
    by_cases hp : 0 ≤ ℓ x
    · exact (if_pos hp).trans (heq x (le_antisymm hx hp))
    · exact if_neg hp
theorem hasFTaylorSeriesUpTo_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ)
    {N : ℕ} (f g : E → F) (p q : E → FormalMultilinearSeries ℝ E F)
    (hp : HasFTaylorSeriesUpToOn N f p {x | 0 ≤ ℓ x})
    (hq : HasFTaylorSeriesUpToOn N g q {x | ℓ x ≤ 0})
    (heq : ∀ m ≤ N, ∀ x, ℓ x = 0 → p x m = q x m) :
    HasFTaylorSeriesUpTo N (Rp.Sch.levelGlue ℓ f g)
      (fun x m => Rp.Sch.levelGlue ℓ (fun y => p y m) (fun y => q y m) x) := by
  constructor
  · intro x
    by_cases hx : 0 ≤ ℓ x
    · simpa only [Rp.Sch.levelGlue, if_pos hx] using hp.zero_eq x hx
    · simpa only [Rp.Sch.levelGlue, if_neg hx] using hq.zero_eq x (le_of_not_ge hx)
  · intro m hm
    have hmN : m < N := by exact_mod_cast hm
    apply hasFDerivAt_of_closed_halves ℓ hℓ
    · intro x hx
      simp only [Rp.Sch.levelGlue, if_pos hx]
      apply (hp.fderivWithin m hm x hx).congr'
      · intro y hy
        exact if_pos hy
      · exact hx
    · intro x hx
      have hd : Rp.Sch.levelGlue ℓ (fun y => p y m.succ) (fun y => q y m.succ) x = q x m.succ := by
        by_cases hp0 : 0 ≤ ℓ x
        · exact (if_pos hp0).trans (heq _ (by omega) x (le_antisymm hx hp0))
        · exact if_neg hp0
      rw [hd]
      apply (hq.fderivWithin m hm x hx).congr'
      · intro y hy
        by_cases hp0 : 0 ≤ ℓ y
        · exact (if_pos hp0).trans (heq m (by omega) y (le_antisymm hy hp0))
        · exact if_neg hp0
      · exact hx
  · intro m hm
    apply continuous_levelGlue_of_closed_halves ℓ hℓ _ _ (hp.cont m hm) (hq.cont m hm)
    exact heq m (by exact_mod_cast hm)
end OAI.Analysis.Calculus.FiniteExtension
end
end
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace Rp.Sob
public def reflectionNode {N : ℕ} (j : Fin N) : ℝ := -((j.val : ℝ)+1)
public def reflectionCoefficient (N : ℕ) (j : Fin N) : ℝ :=
  (Lagrange.basis Finset.univ reflectionNode j).eval 1
theorem reflectionNode_negative {N : ℕ} (j : Fin N) : reflectionNode j<0 := by
  dsimp [reflectionNode]
  linarith [Nat.cast_nonneg (α:=ℝ) j.val]
theorem reflectionNode_injective (N : ℕ) : Function.Injective (@reflectionNode N) := by
  intro i j hij
  apply Fin.ext
  dsimp [reflectionNode] at hij
  have hc : (i.val:ℝ)=j.val := by linarith
  exact_mod_cast hc
theorem reflectionCoefficient_moment {N r : ℕ} (hr : r<N) :
    ∑ j : Fin N, reflectionCoefficient N j * reflectionNode j ^ r = 1 := by
  have hinj : Set.InjOn (@reflectionNode N) (Finset.univ : Finset (Fin N)) :=
    (reflectionNode_injective N).injOn
  have hdeg : ((X : ℝ[X])^r).degree < (Finset.univ : Finset (Fin N)).card := by
    rw [Polynomial.degree_X_pow]
    simpa using hr
  have he := congrArg (Polynomial.eval (1:ℝ)) (Lagrange.eq_interpolate hinj hdeg)
  simp only [Polynomial.eval_pow,Polynomial.eval_X,one_pow,Lagrange.interpolate_apply,
    Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro j _
  simp only [reflectionCoefficient]
  ring
end Rp.Sob
end
end
section
noncomputable section
open Set
open scoped BigOperators
namespace OAI.Analysis.Calculus.FiniteExtension
open Rp.Sob
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem multilinear_piecewise_smul {q : ℕ}
    (A : MultilinearMap ℝ (fun _ : Fin q => E) F)
    (t v : Fin q → E) (s : Finset (Fin q)) (a : ℝ) :
    A (s.piecewise (fun i => a • v i) t) = a ^ s.card • A (s.piecewise v t) := by
  classical
  have he : s.piecewise (fun i => a • v i) t =
      s.piecewise (fun i => a • s.piecewise v t i) (s.piecewise v t) := by
    funext i
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
  rw [he, A.map_piecewise_smul]
  simp
theorem reflection_multilinear_moments {N q : ℕ} (hq : q < N)
    (A : MultilinearMap ℝ (fun _ : Fin q => E) F) (t v : Fin q → E) :
    (∑ j : Fin N, Rp.Sob.reflectionCoefficient N j •
      A (fun i => t i + Rp.Sob.reflectionNode j • v i)) = A (fun i => t i + v i) := by
  classical
  have hexpand (a : ℝ) : A (fun i => t i + a • v i) =
      ∑ s : Finset (Fin q), a ^ s.card • A (s.piecewise v t) := by
    have he : (fun i => t i + a • v i) = (fun i => a • v i) + t := by
      funext i
      simp only [Pi.add_apply, add_comm]
    rw [he, A.map_add_univ]
    apply Finset.sum_congr rfl
    intro s _
    exact multilinear_piecewise_smul A t v s a
  simp_rw [hexpand, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hm (s : Finset (Fin q)) :
      (∑ j : Fin N, Rp.Sob.reflectionCoefficient N j * Rp.Sob.reflectionNode j ^ s.card) = 1 := by
    apply Rp.Sob.reflectionCoefficient_moment
    have hcard : s.card ≤ q := by simpa using s.card_le_univ
    omega
  simp_rw [← Finset.sum_smul, hm, one_smul]
  have he : (fun i => t i + v i) = v + t := by funext i; simp only [Pi.add_apply, add_comm]
  rw [he, A.map_add_univ]
theorem reflection_continuousMultilinear_moments {N q : ℕ} (hq : q < N)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) F)
    (T R : E →L[ℝ] E) (hTR : T + R = ContinuousLinearMap.id ℝ E) :
    (∑ j : Fin N, Rp.Sob.reflectionCoefficient N j •
      A.compContinuousLinearMap (fun _ => T + Rp.Sob.reflectionNode j • R)) = A := by
  classical
  ext v
  simp only [sum_apply, smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change (∑ j : Fin N, Rp.Sob.reflectionCoefficient N j •
    A (fun i => T (v i) + Rp.Sob.reflectionNode j • R (v i))) = A v
  calc
    _ = A (fun i => T (v i) + R (v i)) :=
      reflection_multilinear_moments hq A.toMultilinearMap (fun i => T (v i)) (fun i => R (v i))
    _ = A v := by
      congr 1
      funext i
      exact congrArg (fun L : E →L[ℝ] E => L (v i)) hTR
end OAI.Analysis.Calculus.FiniteExtension
end
end
section
noncomputable section
open Set
namespace OAI.Analysis.Calculus.FiniteExtension
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def reflectionLinear (ℓ : E →L[ℝ] ℝ) (ν : E) (a : ℝ) : E →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ E - ℓ.smulRight ν) + a • ℓ.smulRight ν
theorem reflectionLinear_apply (ℓ : E →L[ℝ] ℝ) (ν : E) (a : ℝ) (x : E) :
    reflectionLinear ℓ ν a x = x - ℓ x • ν + a • (ℓ x • ν) := rfl
theorem reflectionLinear_normal (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    (a : ℝ) (x : E) : ℓ (reflectionLinear ℓ ν a x) = a * ℓ x := by
  simp only [reflectionLinear_apply, map_add, map_sub, map_smul, hν, smul_eq_mul, mul_one]
  ring
theorem reflectionLinear_boundary (ℓ : E →L[ℝ] ℝ) (ν : E) (a : ℝ)
    {x : E} (hx : ℓ x = 0) : reflectionLinear ℓ ν a x = x := by
  simp only [reflectionLinear_apply, hx, zero_smul, sub_zero, smul_zero, add_zero]
theorem reflectionLinear_maps_negative (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {a : ℝ} (ha : a ≤ 0) :
    MapsTo (reflectionLinear ℓ ν a) {x | ℓ x ≤ 0} {x | 0 ≤ ℓ x} := by
  intro x hx
  change 0 ≤ ℓ (reflectionLinear ℓ ν a x)
  rw [reflectionLinear_normal ℓ ν hν]
  exact mul_nonneg_of_nonpos_of_nonpos ha hx
theorem reflectionLinear_jet_moments {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N q : ℕ} (hq : q < N) (ℓ : E →L[ℝ] ℝ) (ν : E)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) F) :
    (∑ j : Fin N, Rp.Sob.reflectionCoefficient N j •
      A.compContinuousLinearMap (fun _ => reflectionLinear ℓ ν (Rp.Sob.reflectionNode j))) = A :=
  reflection_continuousMultilinear_moments hq A _ _ (sub_add_cancel _ _)
end OAI.Analysis.Calculus.FiniteExtension
end
end
section
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension
open Rp.Sob Rp.Sch
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem taylor_zero (N : ℕ) (s : Set E) :
    HasFTaylorSeriesUpToOn N (fun _ : E => (0 : F))
      (fun _ : E => (0 : FormalMultilinearSeries ℝ E F)) s := by
  constructor
  · intro x hx
    rfl
  · intro m hm x hx
    have h := (hasFDerivAt_const (𝕜 := ℝ)
      (0 : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F) x).hasFDerivWithinAt (s := s)
    exact h.congr_fderiv (ContinuousLinearMap.ext fun v => ContinuousMultilinearMap.ext fun w => rfl)
  · intro m hm
    exact continuousOn_const
theorem taylor_const_smul {N : ℕ} {s : Set E} {f : E → F}
    {p : E → FormalMultilinearSeries ℝ E F}
    (hp : HasFTaylorSeriesUpToOn N f p s) (c : ℝ) :
    HasFTaylorSeriesUpToOn N (fun x => c • f x) (fun x m => c • p x m) s := by
  constructor
  · intro x hx
    change c • (p x 0).curry0 = c • f x
    rw [hp.zero_eq x hx]
  · intro m hm x hx
    have h := (hp.fderivWithin m hm x hx).const_smul c
    exact h.congr_fderiv (ContinuousLinearMap.ext fun v => ContinuousMultilinearMap.ext fun w => rfl)
  · intro m hm
    exact (hp.cont m hm).const_smul c
theorem taylor_finset_sum {N : ℕ} {s : Set E} {ι : Type*} (t : Finset ι)
    (f : ι → E → F) (p : ι → E → FormalMultilinearSeries ℝ E F)
    (hp : ∀ i ∈ t, HasFTaylorSeriesUpToOn N (f i) (p i) s) :
    HasFTaylorSeriesUpToOn N (fun x => ∑ i ∈ t, f i x)
      (fun x m => ∑ i ∈ t, p i x m) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine (taylor_zero (F := F) N s).congr_series ?_ |>.congr ?_
    · intro m hm x hx
      simp
    · intro x hx
      simp
  | @insert i t hi ih =>
    have hh := (hp i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj)))
    refine (hh.congr ?_).congr_series ?_
    · intro x hx
      simp only [Finset.sum_insert hi, Pi.add_apply]
    · intro m hm x hx
      simp [Finset.sum_insert hi]
      rfl
public def reflectedValue (N : ℕ) (ℓ : E →L[ℝ] ℝ) (ν : E) (f : E → F) (x : E) : F :=
  ∑ j : Fin N, Rp.Sob.reflectionCoefficient N j • f (reflectionLinear ℓ ν (Rp.Sob.reflectionNode j) x)
public def reflectedTaylor (N : ℕ) (ℓ : E →L[ℝ] ℝ) (ν : E)
    (p : E → FormalMultilinearSeries ℝ E F) (x : E) : FormalMultilinearSeries ℝ E F :=
  fun m => ∑ j : Fin N, Rp.Sob.reflectionCoefficient N j •
    (p (reflectionLinear ℓ ν (Rp.Sob.reflectionNode j) x) m).compContinuousLinearMap
      (fun _ => reflectionLinear ℓ ν (Rp.Sob.reflectionNode j))
theorem reflectedTaylor_boundary {N m : ℕ} (hm : m < N)
    (ℓ : E →L[ℝ] ℝ) (ν : E) (p : E → FormalMultilinearSeries ℝ E F)
    {x : E} (hx : ℓ x = 0) : reflectedTaylor N ℓ ν p x m = p x m := by
  unfold reflectedTaylor
  simp_rw [reflectionLinear_boundary ℓ ν _ hx]
  exact reflectionLinear_jet_moments hm ℓ ν (p x m)
theorem reflectedTaylor_hasFTaylor {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    (f : E → F) (p : E → FormalMultilinearSeries ℝ E F)
    (hp : HasFTaylorSeriesUpToOn N f p {x | 0 ≤ ℓ x}) :
    HasFTaylorSeriesUpToOn N (reflectedValue (N+1) ℓ ν f)
      (reflectedTaylor (N+1) ℓ ν p) {x | ℓ x ≤ 0} := by
  apply taylor_finset_sum
  intro j hj
  apply taylor_const_smul
  apply (hp.compContinuousLinearMap (reflectionLinear ℓ ν (Rp.Sob.reflectionNode j))).mono
  exact reflectionLinear_maps_negative ℓ ν hν (Rp.Sob.reflectionNode_negative j).le
theorem contDiff_finite_reflection {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    (f : E → F) (p : E → FormalMultilinearSeries ℝ E F)
    (hp : HasFTaylorSeriesUpToOn N f p {x | 0 ≤ ℓ x}) :
    ContDiff ℝ N (Rp.Sch.levelGlue ℓ f (reflectedValue (N+1) ℓ ν f)) := by
  apply HasFTaylorSeriesUpTo.contDiff
  apply hasFTaylorSeriesUpTo_levelGlue ℓ ℓ.continuous f _ p _ hp
    (reflectedTaylor_hasFTaylor ℓ ν hν f p hp)
  intro m hm x hx
  exact (reflectedTaylor_boundary (by omega) ℓ ν p hx).symm
end OAI.Analysis.Calculus.FiniteExtension
end
end
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension
open Rp.Sch
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem uniqueDiffOn_positive_halfspace (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) :
    UniqueDiffOn ℝ {x | 0 ≤ ℓ x} := by
  apply uniqueDiffOn_convex
  · exact convex_halfSpace_ge
      (show IsLinearMap ℝ (fun x => ℓ x) from ⟨ℓ.map_add, ℓ.map_smul⟩) 0
  · refine ⟨ν, ?_⟩
    apply mem_interior_iff_mem_nhds.mpr
    have hopen : IsOpen {x : E | (0 : ℝ) < ℓ x} :=
      isOpen_lt continuous_const ℓ.continuous
    have hmem : ν ∈ {x : E | (0 : ℝ) < ℓ x} := by
      simpa only [Set.mem_ofPred_eq, hν] using (zero_lt_one : (0 : ℝ) < 1)
    refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
    intro x hx
    change 0 ≤ ℓ x
    exact le_of_lt hx
theorem contDiff_extension_of_contDiffOn_halfspace {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (hf : ContDiffOn ℝ N f {x | 0 ≤ ℓ x}) :
    ContDiff ℝ N (Rp.Sch.levelGlue ℓ f (reflectedValue (N+1) ℓ ν f)) ∧
      EqOn (Rp.Sch.levelGlue ℓ f (reflectedValue (N+1) ℓ ν f)) f {x | 0 ≤ ℓ x} := by
  refine ⟨contDiff_finite_reflection ℓ ν hν f _
    (hf.ftaylorSeriesWithin (uniqueDiffOn_positive_halfspace ℓ ν hν)), ?_⟩
  intro x hx
  exact if_pos hx
theorem exists_contDiff_extension_of_contDiffOn_halfspace {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (hf : ContDiffOn ℝ N f {x | 0 ≤ ℓ x}) :
    ∃ g : E → F, ContDiff ℝ N g ∧ EqOn g f {x | 0 ≤ ℓ x} :=
  ⟨_, contDiff_extension_of_contDiffOn_halfspace ℓ ν hν f hf⟩
end OAI.Analysis.Calculus.FiniteExtension
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem contDiffOn_cutoff_smul {N : ℕ} {s U : Set E} (hU : IsOpen U)
    (f : E → F) (hf : ContDiffOn ℝ N f (s ∩ U))
    (η : E → ℝ) (hη : ContDiff ℝ N η) (hsupport : tsupport η ⊆ U) :
    ContDiffOn ℝ N (fun x => η x • f x) s := by
  intro x hx
  by_cases hxU : x ∈ U
  · have hfx : ContDiffWithinAt ℝ N f s x :=
      (contDiffWithinAt_inter (hU.mem_nhds hxU)).mp (hf x ⟨hx, hxU⟩)
    exact hη.contDiffAt.contDiffWithinAt.smul hfx
  · have hnot : x ∉ tsupport η := fun h => hxU (hsupport h)
    have he : (fun y => η y • f y) =ᶠ[𝓝 x] (fun _ => (0 : F)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy
      simp only [hy, Pi.zero_apply, zero_smul]
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
theorem exists_contDiff_extension_of_local_halfspace {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {U : Set E} (hU : IsOpen U) (f : E → F)
    (hf : ContDiffOn ℝ N f ({x | 0 ≤ ℓ x} ∩ U))
    (η : E → ℝ) (hη : ContDiff ℝ N η) (hsupport : tsupport η ⊆ U) :
    ∃ g : E → F, ContDiff ℝ N g ∧
      ∀ x, 0 ≤ ℓ x → η x = 1 → g x = f x := by
  obtain ⟨g, hg, heq⟩ := exists_contDiff_extension_of_contDiffOn_halfspace ℓ ν hν
    (fun x => η x • f x) (contDiffOn_cutoff_smul hU f hf η hη hsupport)
  refine ⟨g, hg, ?_⟩
  intro x hx hηx
  simpa only [hηx, one_smul] using heq hx
end OAI.Analysis.Calculus.FiniteExtension
end
end
section
noncomputable section
open Set Metric
open scoped ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension
variable {m N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_contDiff_extension_halfball
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {R : ℝ} (hR : 0 < R) (f : (EuclideanSpace ℝ (Fin m)) → F)
    (hf : ContDiffOn ℝ N f ({x | 0 ≤ ℓ x} ∩ ball 0 R)) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → F, ContDiff ℝ N g ∧
      EqOn g f ({x | 0 ≤ ℓ x} ∩ closedBall 0 (R/2)) := by
  let b : ContDiffBump (0 : (EuclideanSpace ℝ (Fin m))) := ⟨R/2, 3*R/4, by positivity, by linarith⟩
  have hb : tsupport (b : (EuclideanSpace ℝ (Fin m)) → ℝ) ⊆ ball 0 R := by
    have hs : tsupport (b : (EuclideanSpace ℝ (Fin m)) → ℝ) ⊆ closedBall 0 (3*R/4) := by
      apply closure_minimal _ isClosed_closedBall
      intro x hx
      change b x ≠ 0 at hx
      by_contra hn
      have hdist : 3*R/4 ≤ dist x 0 := (lt_of_not_ge hn).le
      exact hx (b.zero_of_le_dist hdist)
    exact hs.trans (closedBall_subset_ball (by linarith))
  obtain ⟨g, hg, heq⟩ := exists_contDiff_extension_of_local_halfspace ℓ ν hν
    isOpen_ball f hf b b.contDiff hb
  refine ⟨g, hg, ?_⟩
  intro x hx
  exact heq x hx.1 (b.one_of_mem_closedBall hx.2)
end OAI.Analysis.Calculus.FiniteExtension
end
end
section
open Set Filter
open scoped Topology ContDiff Manifold
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_contDiff_extension_of_local {K : Set E} (hK : IsClosed K)
    (q : ℕ) (u : E → F)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → F, ContDiff ℝ q g ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → F, ContDiff ℝ q g ∧ ∀x ∈ K, g x = u x := by
  classical
  choose U hU hxU g hg heq using (fun x : K ↦ hl x x.property)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ,E)) hK U hU (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩)
  refine ⟨fun x ↦ ∑ᶠi : K, ρ i x • g i x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    exact ρ.contDiffAt_finsum (fun i _ ↦ (hg i).contDiffAt)
  · intro x hx
    calc
      (∑ᶠi : K, ρ i x • g i x) = ∑ᶠi : K, ρ i x • u x := by
        apply finsum_congr
        intro i
        by_cases hi : ρ i x = 0
        · simp [hi]
        · rw [heq i x ⟨hx,hρ i (subset_tsupport _ hi)⟩]
      _ = (∑i ∈ ρ.finsupport x, ρ i x) • u x := by
        rw [← ρ.sum_finsupport_smul_eq_finsum x (fun _ _ ↦ u x), Finset.sum_smul]
      _ = u x := by rw [ρ.sum_finsupport x hx,one_smul]
theorem exists_contDiff_extension_of_local_on {K : Set E} (hK : IsClosed K)
    (q : ℕ) (u : E → F)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → F, ContDiffOn ℝ q g U ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → F, ContDiff ℝ q g ∧ ∀x ∈ K, g x = u x := by
  classical
  choose U hU hxU g hg heq using (fun x : K ↦ hl x x.property)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ,E)) hK U hU (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩)
  refine ⟨fun x ↦ ∑ᶠi : K, ρ i x • g i x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    exact ρ.contDiffAt_finsum (fun i hi ↦
      (hg i).contDiffAt ((hU i).mem_nhds (hρ i hi)))
  · intro x hx
    calc
      (∑ᶠi : K, ρ i x • g i x) = ∑ᶠi : K, ρ i x • u x := by
        apply finsum_congr
        intro i
        by_cases hi : ρ i x = 0
        · simp [hi]
        · rw [heq i x ⟨hx,hρ i (subset_tsupport _ hi)⟩]
      _ = (∑i ∈ ρ.finsupport x, ρ i x) • u x := by
        rw [← ρ.sum_finsupport_smul_eq_finsum x (fun _ _ ↦ u x), Finset.sum_smul]
      _ = u x := by rw [ρ.sum_finsupport x hx,one_smul]
end OAI.Analysis.Calculus.SmoothExtension
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def flatteningMap (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E) (y : E) : E :=
  (y - x) + (r y - r x - g (y - x)) • w
theorem flatteningMap_base (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E) :
    flatteningMap r x g w x = 0 := by simp [flatteningMap]
theorem flatteningMap_level (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E)
    (hw : g w = 1) (y : E) : g (flatteningMap r x g w y) = r y - r x := by
  simp only [flatteningMap, map_add, map_smul, hw, smul_eq_mul, mul_one]
  ring
theorem contDiff_flatteningMap {r : E → ℝ} {n : WithTop ℕ∞}
    (hr : ContDiff ℝ n r) (x : E) (g : E →L[ℝ] ℝ) (w : E) :
    ContDiff ℝ n (flatteningMap r x g w) := by
  exact (contDiff_id.sub contDiff_const).add
    (((hr.sub contDiff_const).sub (g.contDiff.comp (contDiff_id.sub contDiff_const))).smul contDiff_const)
theorem hasFDerivAt_flatteningMap {r : E → ℝ} {x : E} {g : E →L[ℝ] ℝ}
    (hr : HasFDerivAt r g x) (w : E) :
    HasFDerivAt (flatteningMap r x g w) (ContinuousLinearMap.id ℝ E) x := by
  have hid : HasFDerivAt (fun y : E => y - x) (ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_id x).sub_const x
  have hg : HasFDerivAt (fun y : E => g (y - x)) g x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using g.hasFDerivAt.comp x hid
  have hz : HasFDerivAt (fun y => r y - r x - g (y - x)) (0 : E →L[ℝ] ℝ) x := by
    simpa using! (hr.sub_const (r x)).sub hg
  have h := hid.add (hz.smul_const w)
  change HasFDerivAt (flatteningMap r x g w)
    (ContinuousLinearMap.id ℝ E + (0 : E →L[ℝ] ℝ).smulRight w) x at h
  simpa using h
theorem exists_boundary_flattening [CompleteSpace E]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (x : E) (hg : fderiv ℝ r x ≠ 0) :
    ∃ (w : E) (F : E → E) (R : ℝ), 0 < R ∧ fderiv ℝ r x w = 1 ∧ F 0 = x ∧
      HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0 ∧
      (∀ y ∈ Metric.closedBall 0 R, ContDiffAt ℝ 3 F y) ∧
      (∀ y ∈ Metric.closedBall 0 R, flatteningMap r x (fderiv ℝ r x) w (F y) = y) ∧
      (∀ y ∈ Metric.closedBall 0 R, r (F y) - r x = fderiv ℝ r x y) := by
  have hsurj := Rp.Dir.real_linear_form_range_top (fderiv ℝ r x) hg
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp hsurj 1
  let P := flatteningMap r x (fderiv ℝ r x) w
  have hP : ContDiffAt ℝ 3 P x := (contDiff_flatteningMap hr x _ w).contDiffAt
  have hd : HasFDerivAt P (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x :=
    hasFDerivAt_flatteningMap (hr.differentiable (by norm_num) x).hasFDerivAt w
  let F := hP.localInverse hd (by norm_num)
  have hPx : P x = 0 := flatteningMap_base r x _ w
  have hF0 : F 0 = x := by rw [← hPx]; exact hP.localInverse_apply_image hd (by norm_num)
  have hF : ContDiffAt ℝ 3 F 0 := by
    rw [← hPx]; exact hP.to_localInverse hd (by norm_num)
  have hstrict := hP.hasStrictFDerivAt' hd (by norm_num)
  have hDF : HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0 := by
    simpa [F, ContDiffAt.localInverse, hstrict, hPx] using hstrict.to_localInverse.hasFDerivAt
  have hinv : ∀ᶠ y in 𝓝 (0 : E), P (F y) = y := by
    simpa [F, ContDiffAt.localInverse, hstrict, hPx] using hstrict.eventually_right_inverse
  have hgood : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ 3 F y ∧ P (F y) = y :=
    (hF.eventually (by norm_num)).and hinv
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  have hsmall : Metric.closedBall (0 : E) (ε / 2) ⊆ Metric.ball 0 ε :=
    Metric.closedBall_subset_ball (by linarith)
  refine ⟨w, F, ε / 2, by positivity, hw, hF0, hDF,
    (fun y hy => (heps (hsmall hy)).1), (fun y hy => (heps (hsmall hy)).2), ?_⟩
  intro y hy
  have he := congrArg (fderiv ℝ r x) (heps (hsmall hy)).2
  rwa [flatteningMap_level r x _ w hw] at he
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Filter
open scoped Topology
theorem second_fderiv_comp
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => f (g y))) x v w =
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) +
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x v w) := by
  have hfg : (fun y => fderiv ℝ (fun z => f (g z)) y) =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ f (g y)).comp (fderiv ℝ g y)) := by
    filter_upwards [hg.eventually (by norm_num),
      hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))] with y hgy hfy
    exact fderiv_fun_comp y (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  have h1 := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp x
    (hg.differentiableAt (by norm_num)).hasFDerivAt
  have h2 := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hd := h1.clm_comp h2
  have he := hfg.fderiv_eq.trans hd.fderiv
  have hh := congrArg (fun L => L v w) he
  simpa [ContinuousLinearMap.comp_apply, add_comm] using hh
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem clm_left_inverse_comm (D J : E →L[ℝ] E)
    (hJD : J.comp D = ContinuousLinearMap.id ℝ E) : D.comp J = ContinuousLinearMap.id ℝ E := by
  have hleft : Function.LeftInverse J D := fun v => congrArg (fun T : E →L[ℝ] E => T v) hJD
  have hsurj : Function.Surjective D := LinearMap.surjective_of_injective (f := D.toLinearMap) hleft.injective
  ext v
  obtain ⟨w, rfl⟩ := hsurj v
  change D (J (D w)) = D w
  rw [hleft w]
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem exists_inward_unit_normal (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ (v : E) (c : ℝ), ‖v‖ = 1 ∧ 0 < c ∧ ∀ y, g y = -c * inner ℝ v y := by
  let ξ := (toDual ℝ E).symm g
  have hξ : ξ ≠ 0 := by
    intro hz
    have h := congrArg (toDual ℝ E) hz
    apply hg
    simpa [ξ] using h
  have hp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let v := -(‖ξ‖⁻¹ : ℝ) • ξ
  refine ⟨v, ‖ξ‖, ?_, hp, ?_⟩
  · simp [v, norm_smul, hp.ne']
  · intro y
    have he : inner ℝ ξ y = g y := by
      change ((toDual ℝ E) ((toDual ℝ E).symm g)) y = _
      rw [LinearIsometryEquiv.apply_symm_apply]
    simp only [v, real_inner_smul_left, he]
    field_simp
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem exists_doubled_boundary_chart {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧
      ContDiff ℝ 3 G ∧ ContDiff ℝ 3 P ∧ G 0 = x ∧
      ∀ z ∈ Metric.closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z) - r x = -c * inner ℝ v z := by
  obtain ⟨v, c0, hv, hc0, hnormal⟩ := exists_inward_unit_normal (fderiv ℝ r x) hg
  obtain ⟨w, F, R, hR, hw, hF0, hDF, hF, hright, hlevel⟩ := exists_boundary_flattening hr x hg
  have hFU : ∀ᶠ y in 𝓝 (0 : E), F y ∈ U := by
    have hh := hDF.continuousAt.tendsto.eventually (hU.mem_nhds (show F 0 ∈ U by simpa [hF0]))
    exact hh
  have hgood : ∀ᶠ y in 𝓝 (0 : E), y ∈ Metric.ball 0 R ∧ F y ∈ U :=
    Filter.Eventually.and (Metric.ball_mem_nhds (0 : E) hR) hFU
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  let ρ := ε / 8
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let S : E → E := fun z => F (ρ • z)
  let P : E → E := fun y => ρ⁻¹ • flatteningMap r x (fderiv ℝ r x) w y
  have hscaled (z : E) (hz : ‖z‖ ≤ 4) : ρ • z ∈ Metric.ball (0 : E) ε := by
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    dsimp [ρ]
    nlinarith
  have hinR (z : E) (hz : ‖z‖ ≤ 4) : ρ • z ∈ Metric.closedBall (0 : E) R :=
    Metric.ball_subset_closedBall (heps (hscaled z hz)).1
  have hS (z : E) (hz : z ∈ Metric.closedBall (0 : E) 2) : ContDiffAt ℝ 3 S z := by
    have hz' : ‖z‖ ≤ 4 := by have := Metric.mem_closedBall.mp hz; simp only [dist_zero_right] at this; linarith
    exact (hF _ (hinR z hz')).comp z (contDiffAt_const.smul contDiffAt_id)
  obtain ⟨G, hG, hGS⟩ := exists_contDiff_extension_near_compact (k := 3) (isCompact_closedBall (0 : E) 2)
    (fun z hz => by simpa using hS z hz)
  have hG0 : G 0 = x := by
    rw [(hGS 0 (by simp)).eq_of_nhds]
    simpa [S] using hF0
  have hP : ContDiff ℝ 3 P := contDiff_const.smul (contDiff_flatteningMap hr x _ w)
  refine ⟨v, ρ * c0, G, P, hv, mul_pos hρ hc0, by simpa using hG, hP, hG0, ?_⟩
  intro z hz
  have hz1 : ‖z‖ ≤ 2 := by simpa using hz
  have hGSz := (hGS z hz).eq_of_nhds
  refine ⟨?_, ?_, ?_⟩
  · rw [hGSz]
    exact (heps (hscaled z (by linarith))).2
  · have hznear : z ∈ Metric.ball (0 : E) 4 := by simpa using (show ‖z‖ < 4 by linarith)
    filter_upwards [hGS z hz, Metric.isOpen_ball.mem_nhds hznear] with y hy hyball
    rw [hy]
    have hnorm : ‖y‖ ≤ 4 := by have := Metric.mem_ball.mp hyball; simp only [dist_zero_right] at this; exact this.le
    change ρ⁻¹ • flatteningMap r x (fderiv ℝ r x) w (F (ρ • y)) = y
    rw [hright _ (hinR y hnorm), smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  · rw [hGSz]
    change r (F (ρ • z)) - r x = _
    rw [hlevel _ (hinR z (by linarith)), hnormal]
    simp only [real_inner_smul_right]
    ring
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter
open scoped Topology
section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem compact_C3_derivative_bounds {f : E → F} (hf : ContDiff ℝ 3 f)
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K,
      ‖fderiv ℝ f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 3 f x‖ ≤ C := by
  have hc (j : ℕ) (hj : j ≤ 3) : Continuous (fun x => ‖iteratedFDeriv ℝ j f x‖) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hf.contDiffAt.continuousAt_iteratedFDeriv (by exact_mod_cast hj)).norm
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn (hc 1 (by norm_num)).continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn (hc 2 (by norm_num)).continuousOn
  obtain ⟨C3, hC3⟩ := hK.exists_bound_of_continuousOn (hc 3 (by norm_num)).continuousOn
  let C := max 1 (max C1 (max C2 C3))
  have h1 : C1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : C2 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h3 : C3 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · exact (by simpa [norm_iteratedFDeriv_one] using hC1 x hx : ‖fderiv ℝ f x‖ ≤ C1).trans h1
  · exact (by simpa using hC2 x hx : ‖iteratedFDeriv ℝ 2 f x‖ ≤ C2).trans h2
  · exact (by simpa using hC3 x hx : ‖iteratedFDeriv ℝ 3 f x‖ ≤ C3).trans h3
end General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem chart_jacobians_inverse {P G : E → E} {z : E}
    (hP : DifferentiableAt ℝ P (G z)) (hG : DifferentiableAt ℝ G z)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id) :
    (fderiv ℝ P (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ E ∧
    (fderiv ℝ G z).comp (fderiv ℝ P (G z)) = ContinuousLinearMap.id ℝ E := by
  have hd := hinv.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (P ∘ G) z = fderiv ℝ id z at hd
  rw [(hP.hasFDerivAt.comp z hG.hasFDerivAt).fderiv] at hd
  have hleft : (fderiv ℝ P (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ E := by
    simpa using hd
  exact ⟨hleft, clm_left_inverse_comm (fderiv ℝ G z) (fderiv ℝ P (G z)) hleft⟩
theorem exists_bounded_normalized_chart {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c C : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧ 1 ≤ C ∧
      ContDiff ℝ 3 G ∧ ContDiff ℝ 3 P ∧ G 0 = x ∧
      ∀ z ∈ Metric.closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z) - r x = -c * inner ℝ v z ∧
        ‖fderiv ℝ G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 G z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 G z‖ ≤ C ∧ ‖fderiv ℝ P (G z)‖ ≤ C := by
  obtain ⟨v, c, G, P, hv, hc, hG, hP, hG0, hchart⟩ := exists_doubled_boundary_chart hr x hg hU hxU
  obtain ⟨C1, hC1, hB1⟩ := compact_C3_derivative_bounds hG (isCompact_closedBall (0 : E) 2)
  obtain ⟨C2, hC2, hB2⟩ := compact_C3_derivative_bounds hP
    ((isCompact_closedBall (0 : E) 2).image hG.continuous)
  refine ⟨v, c, max C1 C2, G, P, hv, hc, hC1.trans (le_max_left _ _), hG, hP, hG0, ?_⟩
  intro z hz
  have h1 := hB1 z hz
  have h2 := hB2 (G z) ⟨z, hz, rfl⟩
  exact ⟨(hchart z hz).1, (hchart z hz).2.1, (hchart z hz).2.2,
    h1.1.trans (le_max_left _ _), h1.2.1.trans (le_max_left _ _),
    h1.2.2.trans (le_max_left _ _), h2.1.trans (le_max_right _ _)⟩
end Rp.Ell
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
theorem exists_smooth_inverse_chart
    (P : E → E) (hP : ContDiff ℝ ∞ P) (x : E) (hPx : P x = 0)
    (hd : HasFDerivAt P (ContinuousLinearMap.id ℝ E) x) :
    ∃ (G : E → E) (R : ℝ) (V : Set E),
      ContDiff ℝ ∞ G ∧ 0 < R ∧ IsOpen V ∧ Bornology.IsBounded V ∧ x ∈ V ∧ G 0 = x ∧
      MapsTo G (ball 0 R) V ∧ MapsTo P V (ball 0 R) ∧
      (∀ y ∈ ball 0 R, P (G y) = y) ∧ (∀ z ∈ V, G (P z) = z) := by
  have hd' : HasFDerivAt P (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x := hd
  let e := hP.contDiffAt.toOpenPartialHomeomorph P hd' (by simp)
  have hex : x ∈ e.source := hP.contDiffAt.mem_toOpenPartialHomeomorph_source hd' (by simp)
  have he0 : (0 : E) ∈ e.target := by
    simpa only [hPx] using hP.contDiffAt.image_mem_toOpenPartialHomeomorph_target hd' (by simp)
  have ecoe : (e : E → E) = P := rfl
  have heinv : e.symm 0 = x := by
    rw [← hPx]
    exact e.left_inv hex
  have hDP : Continuous (fderiv ℝ P) :=
    (hP.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)) : ContDiff ℝ 1 P).continuous_fderiv one_ne_zero
  have hdeq : fderiv ℝ P x = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) := hd.fderiv
  have hgoodx : {z : E | ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = fderiv ℝ P z} ∈ 𝓝 x := by
    change (fderiv ℝ P) ⁻¹' {T : E →L[ℝ] E | ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = T} ∈ 𝓝 x
    apply hDP.continuousAt.preimage_mem_nhds
    rw [hdeq]
    exact (ContinuousLinearEquiv.refl ℝ E).nhds
  have hcont : ContinuousAt e.symm (0 : E) := e.symm.continuousAt he0
  have hgood : ∀ᶠ y in 𝓝 (0 : E), y ∈ e.target ∧
      ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = fderiv ℝ P (e.symm y) := by
    have hh := hcont.preimage_mem_nhds (by simpa [heinv] using hgoodx)
    exact Filter.Eventually.and (e.open_target.mem_nhds he0) hh
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  have hF : ContDiffOn ℝ ∞ e.symm (ball 0 ε) := by
    intro y hy
    obtain ⟨hyt, L, hL⟩ := heps hy
    apply ContDiffAt.contDiffWithinAt
    apply e.contDiffAt_symm hyt
    · change HasFDerivAt P (L : E →L[ℝ] E) (e.symm y)
      rw [hL]
      exact (hP.differentiable (by simp) _).hasFDerivAt
    · change ContDiffAt ℝ ∞ P (e.symm y)
      exact hP.contDiffAt
  obtain ⟨χ, hχ, _, hχone, hχzero⟩ := Rp.Green.exists_smooth_cutoff_near_compact
    (isCompact_closedBall (0 : E) (ε / 2)) (isOpen_ball : IsOpen (ball (0 : E) ε))
    (closedBall_subset_ball (by linarith)) (k := ⊤)
  let G : E → E := fun y => χ y • e.symm y
  have hG : ContDiff ℝ ∞ G := Rp.Green.contDiff_cutoff_smul isOpen_ball hχ hχzero hF
  have hGeq (y) (hy : y ∈ closedBall (0 : E) (ε / 2)) : G y = e.symm y := by
    change χ y • e.symm y = e.symm y
    rw [(hχone y hy).eq_of_nhds, one_smul]
  let V : Set E := e.source ∩ P ⁻¹' ball 0 (ε / 2)
  have hV : IsOpen V := e.open_source.inter (isOpen_ball.preimage hP.continuous)
  have hVimage : V ⊆ G '' closedBall 0 (ε / 2) := by
    intro z hz
    refine ⟨P z, ball_subset_closedBall hz.2, ?_⟩
    rw [hGeq _ (ball_subset_closedBall hz.2)]
    exact e.left_inv hz.1
  refine ⟨G, ε / 2, V, hG, by positivity, hV,
    ((isCompact_closedBall (0 : E) (ε / 2)).image hG.continuous).isBounded.subset hVimage,
    ⟨hex, by change P x ∈ ball 0 (ε / 2); rw [hPx]; exact mem_ball_self (by positivity)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hGeq _ (mem_closedBall_self (by positivity)), heinv]
  · intro y hy
    have hyε : y ∈ ball (0 : E) ε := ball_subset_ball (by linarith) hy
    have hyt := (heps hyε).1
    rw [hGeq _ (ball_subset_closedBall hy)]
    refine ⟨e.map_target hyt, ?_⟩
    change P (e.symm y) ∈ ball 0 (ε / 2)
    rw [← ecoe, e.right_inv hyt]
    exact hy
  · exact fun z hz => hz.2
  · intro y hy
    rw [hGeq _ (ball_subset_closedBall hy)]
    exact e.right_inv (heps (ball_subset_ball (by linarith) hy)).1
  · intro z hz
    rw [hGeq _ (ball_subset_closedBall hz.2)]
    exact e.left_inv hz.1
end Rp.Ell
end
end
section
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem exists_smooth_doubled_boundary_chart {r : E → ℝ} (hr : ContDiff ℝ ∞ r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧
      ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧ G 0 = x ∧
      ∀ z ∈ closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z)-r x = -c*inner ℝ v z := by
  let g := fderiv ℝ r x
  obtain ⟨v,c₀,hv,hc₀,hnormal⟩ := exists_inward_unit_normal g hg
  obtain ⟨w,hw⟩ := LinearMap.range_eq_top.mp (Rp.Dir.real_linear_form_range_top g hg) 1
  let P₀ := flatteningMap r x g w
  have hP₀ : ContDiff ℝ ∞ P₀ := contDiff_flatteningMap hr x g w
  have hP₀x : P₀ x = 0 := flatteningMap_base r x g w
  have hdP₀ : HasFDerivAt P₀ (ContinuousLinearMap.id ℝ E) x :=
    hasFDerivAt_flatteningMap (hr.differentiable (by simp) x).hasFDerivAt w
  obtain ⟨G₀,R,W,hG₀,hR,hW,hWb,hxW,hG₀0,hG₀W,hP₀W,hPG,hGP⟩ :=
    exists_smooth_inverse_chart P₀ hP₀ x hP₀x hdP₀
  have hGU : ∀ᶠ y in 𝓝 (0:E), G₀ y ∈ U :=
    hG₀.continuous.continuousAt.tendsto.eventually (hU.mem_nhds (by simpa only [hG₀0] using hxU))
  have hgood : ∀ᶠ y in 𝓝 (0:E), y ∈ ball 0 R ∧ G₀ y ∈ U :=
    Filter.Eventually.and (ball_mem_nhds (0:E) hR) hGU
  obtain ⟨ε,hε,hεgood⟩ := Metric.mem_nhds_iff.mp hgood
  let ρ := ε/8
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  let G : E → E := fun z => G₀ (ρ • z)
  let P : E → E := fun y => ρ⁻¹ • P₀ y
  have hscaled z (hz : ‖z‖ ≤ 4) : ρ • z ∈ ball (0:E) ε := by
    simp only [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
    dsimp only [ρ]
    nlinarith
  have hin z (hz : ‖z‖ ≤ 4) : ρ • z ∈ ball (0:E) R := (hεgood (hscaled z hz)).1
  refine ⟨v,ρ*c₀,G,P,hv,mul_pos hρ hc₀,
    hG₀.comp (contDiff_const.smul contDiff_id),contDiff_const.smul hP₀,?_,?_⟩
  · simpa only [G,smul_zero] using hG₀0
  · intro z hz
    have hz2 : ‖z‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hz
    refine ⟨(hεgood (hscaled z (by linarith))).2,?_,?_⟩
    · filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0:E) 4 by
        simpa only [mem_ball,dist_zero_right] using (show ‖z‖ < 4 by linarith))] with y hy
      have hyn : ‖y‖ ≤ 4 := (show ‖y‖ < 4 by simpa only [mem_ball,dist_zero_right] using hy).le
      change ρ⁻¹ • P₀ (G₀ (ρ • y)) = y
      rw [hPG _ (hin y hyn),smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]
    · have he := flatteningMap_level r x g w hw (G₀ (ρ • z))
      change g (P₀ (G₀ (ρ • z))) = r (G z)-r x at he
      rw [hPG _ (hin z (by linarith)),map_smul,hnormal] at he
      change ρ * (-c₀ * inner ℝ v z) = _ at he
      rw [← he]
      ring
end Rp.Ell
end
end
section
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace Rp.Ell
theorem compact_C4_derivative_bounds {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 4 f) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K,
      ‖fderiv ℝ f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 3 f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 4 f x‖ ≤ C := by
  obtain ⟨A,hA,hAjet⟩ := compact_C3_derivative_bounds (hf.of_le (by norm_num)) hK
  have hc : Continuous (iteratedFDeriv ℝ 4 f) := continuous_iff_continuousAt.mpr
    (fun x => hf.contDiffAt.continuousAt_iteratedFDeriv (by norm_num))
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := hAjet x hx
  exact ⟨h₁.trans (le_max_left _ _),h₂.trans (le_max_left _ _),h₃.trans (le_max_left _ _),
    (hB x hx).trans (le_max_right _ _)⟩
theorem exists_smooth_bounded_coordinate_chart {m : ℕ} (k : Fin m)
    {r : EuclideanSpace ℝ (Fin m) → ℝ} (hr : ContDiff ℝ ∞ r)
    (x : EuclideanSpace ℝ (Fin m)) (hg : fderiv ℝ r x ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (c C : ℝ) (G P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
      0 < c ∧ 1 ≤ C ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧ G 0 = x ∧
      ∀ z ∈ closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z)-r x = -c*z k ∧
        ‖fderiv ℝ G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 G z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 G z‖ ≤ C ∧ ‖fderiv ℝ P (G z)‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 4 G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 P (G z)‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 P (G z)‖ ≤ C ∧ ‖iteratedFDeriv ℝ 4 P (G z)‖ ≤ C := by
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨v,c,G₀,P₀,hv,hc,hG₀,hP₀,hGzero,hchart⟩ :=
    exists_smooth_doubled_boundary_chart hr x hg hU hxU
  let e : E := EuclideanSpace.single k 1
  have he : ‖e‖ = 1 := by
    change ‖(EuclideanSpace.single k (1:ℝ) : EuclideanSpace ℝ (Fin m))‖ = 1
    simp
  let Q := Submodule.reflection (ℝ ∙ (e-v))ᗮ
  have hQ : Q e = v := Submodule.reflection_sub (he.trans hv.symm)
  let G := fun y : E => G₀ (Q y)
  let P := fun y : E => Q.symm (P₀ y)
  have hG : ContDiff ℝ ∞ G := hG₀.comp Q.contDiff
  have hP : ContDiff ℝ ∞ P := Q.symm.contDiff.comp hP₀
  obtain ⟨C₁,hC₁,hB₁⟩ := compact_C4_derivative_bounds (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    (isCompact_closedBall (0:E) 2)
  obtain ⟨C₂,hC₂,hB₂⟩ := compact_C4_derivative_bounds (hP.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    ((isCompact_closedBall (0:E) 2).image hG.continuous)
  refine ⟨c,max C₁ C₂,G,P,hc,hC₁.trans (le_max_left _ _),hG,hP,?_,?_⟩
  · simpa only [G,map_zero] using hGzero
  · intro z hz
    have hzQ : Q z ∈ closedBall 0 2 := by
      simpa only [mem_closedBall,dist_zero_right,Q.norm_map] using hz
    have hch := hchart (Q z) hzQ
    have hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id := by
      have hh := hch.2.1.comp_tendsto (Q.continuous.tendsto z)
      filter_upwards [hh] with y hy
      change Q.symm (P₀ (G₀ (Q y))) = y
      change P₀ (G₀ (Q y)) = Q y at hy
      rw [hy,Q.symm_apply_apply]
    have hnormal : inner ℝ v (Q z) = z k := by
      rw [← hQ,Q.inner_map_map]
      change inner ℝ (EuclideanSpace.single k (1:ℝ)) z = z k
      simp only [EuclideanSpace.inner_single_left,map_one,one_mul]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hB₁ z hz
    obtain ⟨hP₁,hP₂,hP₃,hP₄⟩ := hB₂ (G z) ⟨z,hz,rfl⟩
    exact ⟨hch.1,hinv,hch.2.2.trans (congrArg (fun t : ℝ => -c*t) hnormal),
      h₁.trans (le_max_left _ _),h₂.trans (le_max_left _ _),h₃.trans (le_max_left _ _),
      hP₁.trans (le_max_right _ _),h₄.trans (le_max_left _ _),hP₂.trans (le_max_right _ _),
      hP₃.trans (le_max_right _ _),hP₄.trans (le_max_right _ _)⟩
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem chart_local_left_inverse {P G : E → E} {z : E}
    (hP : DifferentiableAt ℝ P (G z)) (hG : ContDiff ℝ 3 G)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id) :
    (fun y => G (P y)) =ᶠ[𝓝 (G z)] id := by
  have hJ := chart_jacobians_inverse hP (hG.differentiable (by norm_num) z) hinv
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ G z) (fderiv ℝ P (G z))
    (fun y => congrArg (fun L : E →L[ℝ] E => L y) hJ.1)
    (fun y => congrArg (fun L : E →L[ℝ] E => L y) hJ.2)
  have ha : HasStrictFDerivAt G (A : E →L[ℝ] E) z :=
    hG.hasStrictFDerivAt (by norm_num)
  have heq := ha.localInverse_unique hinv
  filter_upwards [heq, ha.eventually_right_inverse] with y hy hy'
  rw [hy]
  exact hy'
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem exists_inverse_chart_neighborhood {P G : E → E} {a : E}
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : E)] id)
    {δ : ℝ} (hδ : 0 < δ) :
    P a = 0 ∧ ∃ R : ℝ, 0 < R ∧ ∃ V : Set E,
      IsOpen V ∧ a ∈ V ∧ Metric.closedBall a R ⊆ V ∧
      (∀ x ∈ V, G (P x) = x) ∧ MapsTo P V (Metric.ball 0 δ) := by
  have hPa : P a = 0 := by simpa [hG0] using hinv.eq_of_nhds
  have hleft : (fun x => G (P x)) =ᶠ[𝓝 a] id := by
    simpa only [hG0] using
      chart_local_left_inverse (hP.differentiable (by norm_num) (G 0)) hG hinv
  have hsmall : ∀ᶠ x in 𝓝 a, ‖P x‖ < δ := by
    have hc : ContinuousAt (fun x => ‖P x‖) a := hP.continuous.continuousAt.norm
    exact hc.tendsto.eventually
      (eventually_lt_nhds (by simpa only [hPa, norm_zero] using hδ))
  have hgood : ∀ᶠ x in 𝓝 a, G (P x) = x ∧ ‖P x‖ < δ := by
    filter_upwards [hleft, hsmall] with x hx hs
    exact ⟨hx, hs⟩
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨hPa, ε / 2, by positivity, Metric.ball a ε,
    Metric.isOpen_ball, Metric.mem_ball_self hε,
    Metric.closedBall_subset_ball (by linarith), ?_, ?_⟩
  · intro x hx
    exact (heps hx).1
  · intro x hx
    simpa only [Metric.mem_ball, dist_zero_right] using (heps hx).2
end Rp.Ell
end
end
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
open Rp.Var
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]
theorem exists_periodic_extension_of_weight
    (L : T →+ E) (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {q : ℕ} {K : Set E} (hK : ∀x ∈ K, ∀z, x + L z ∈ K)
    (u g ρ : E → ℝ) (hu : ∀x ∈ K, ∀z, u (x + L z) = u x)
    (hg : ContDiff ℝ q g) (hgu : ∀x ∈ K, g x = u x)
    (hρ : ContDiff ℝ q ρ) (hρc : HasCompactSupport ρ)
    (hρ0 : ∀x, 0 ≤ ρ x) (hρ1 : ∀x ∈ K, ∃z, ρ (x + L z) = 1) :
    ∃f : E → ℝ, ContDiff ℝ q f ∧
      (∀x z, f (x + L z) = f x) ∧ ∀x ∈ K, f x = u x := by
  let D := Rp.Var.discretePeriodization L ρ
  let B := Rp.Var.discretePeriodization L (fun x ↦ ρ x * g x)
  have hDc : ContDiff ℝ q D := contDiff_discretePeriodization_order L hL hρ hρc
  have hBc : ContDiff ℝ q B :=
    contDiff_discretePeriodization_order L hL (hρ.mul hg) hρc.mul_right
  refine ⟨fun x ↦ smoothReciprocal (D x) * B x,
    ((contDiff_smoothReciprocal.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).comp hDc).mul hBc, ?_, ?_⟩
  · intro x z
    simp only [D,B,Rp.Var.discretePeriodization_add]
  · intro x hx
    have hD1 : 1 ≤ D x := by
      obtain ⟨z,hz⟩ := hρ1 x hx
      rw [← hz]
      exact (summable_discrete_translates L hL hρc x).le_tsum z (fun j _ ↦ hρ0 _)
    have hB : B x = D x * u x := by
      calc
        B x = ∑'z, ρ (x + L z) * u x := by
          apply tsum_congr
          intro z
          change ρ (x + L z) * g (x + L z) = _
          rw [hgu _ (hK x hx z),hu x hx z]
        _ = D x * u x := by rw [tsum_mul_right]; rfl
    change smoothReciprocal (D x) * B x = u x
    rw [hB,← mul_assoc,smoothReciprocal_mul hD1,one_mul]
end OAI.Analysis.Calculus.SmoothExtension
end
end
section
open Set Filter Metric
open scoped Topology ContDiff Manifold
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem exists_smooth_compact_one_on_compact {C : Set E} (hC : IsCompact C) :
    ∃ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀x, 0 ≤ ρ x) ∧ ∀x ∈ C, ρ x = 1 := by
  obtain ⟨R,hR,hCR⟩ := hC.isBounded.exists_pos_norm_le
  have hsub : C ⊆ interior (closedBall (0 : E) (R + 1)) := by
    intro x hx
    apply isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall
    simp only [mem_ball,dist_zero_right]
    linarith [hCR x hx]
  obtain ⟨ρ,hρ1,hρ0,hρ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ,E)) hC.isClosed hsub (n := (⊤ : ℕ∞))
  refine ⟨ρ,?_,?_,fun x ↦ (hρ x).1,fun x hx ↦ hρ1.self_of_nhdsSet x hx⟩
  · exact contMDiff_iff_contDiff.mp ρ.contMDiff
  · exact HasCompactSupport.intro (isCompact_closedBall (0 : E) (R + 1)) hρ0
end OAI.Analysis.Calculus.SmoothExtension
end
end
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup T]
theorem exists_periodic_contDiff_extension_of_local
    (L : T →+ E) (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K C : Set E} (hK : IsClosed K) (hC : IsCompact C)
    (hKper : ∀x ∈ K, ∀z, x + L z ∈ K)
    (hcover : ∀x ∈ K, ∃z, x + L z ∈ C)
    (q : ℕ) (u : E → ℝ) (huper : ∀x ∈ K, ∀z, u (x + L z) = u x)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → ℝ, ContDiff ℝ q g ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → ℝ, ContDiff ℝ q g ∧
      (∀x z, g (x + L z) = g x) ∧ ∀x ∈ K, g x = u x := by
  obtain ⟨g,hg,hgu⟩ := exists_contDiff_extension_of_local hK q u hl
  obtain ⟨ρ,hρ,hρc,hρ0,hρ1⟩ := exists_smooth_compact_one_on_compact hC
  apply exists_periodic_extension_of_weight L hL hKper u g ρ huper hg hgu
    (hρ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hρc hρ0
  intro x hx
  obtain ⟨z,hz⟩ := hcover x hx
  exact ⟨z,hρ1 _ hz⟩
end OAI.Analysis.Calculus.SmoothExtension
end
end
section
open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
open Rp.Dir
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def latticeShiftHom (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Submodule.span ℤ (Set.range b) →+ E where
  toFun l := e.symm ((l : P),0)
  map_zero' := by simp
  map_add' l m := by
    change e.symm ((l : P) + (m : P),0) = _
    rw [← map_add]
    simp
omit [FiniteDimensional ℝ E] in
theorem finite_latticeShiftHom_norm (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (R : ℝ) :
    {z | ‖latticeShiftHom e b z‖ ≤ R}.Finite := by
  let : FiniteDimensional ℝ P := b.finiteDimensional_of_finite
  have hf := ZSpan.setFinite_inter b (Metric.isBounded_closedBall
    (x := (0 : P)) (r := ‖e.toContinuousLinearMap‖ * R))
  have hsub : (fun z : Submodule.span ℤ (Set.range b) ↦ (z : P)) ''
      {z | ‖latticeShiftHom e b z‖ ≤ R} ⊆
      Metric.closedBall (0 : P) (‖e.toContinuousLinearMap‖ * R) ∩ Submodule.span ℤ (Set.range b) := by
    rintro y ⟨z,hz,rfl⟩
    refine ⟨?_,z.property⟩
    simp only [Metric.mem_closedBall,dist_zero_right]
    have h0 : ‖(z : P)‖ ≤ ‖e (latticeShiftHom e b z)‖ := by
      simp [latticeShiftHom]
    exact h0.trans ((e.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
  exact (hf.subset hsub).of_finite_image Subtype.val_injective.injOn
theorem exists_latticePeriodic_contDiff_extension_of_local
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K C : Set E} (hK : IsClosed K) (hC : IsCompact C)
    (hKper : Rp.Dir.LatticePeriodic e b (fun x ↦ x ∈ K))
    (hrep : ∀x ∈ K, Rp.Dir.latticeRepresentative e b x ∈ C)
    (q : ℕ) (u : E → ℝ) (huper : Rp.Dir.LatticePeriodic e b u)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → ℝ, ContDiff ℝ q g ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → ℝ, ContDiff ℝ q g ∧ Rp.Dir.LatticePeriodic e b g ∧ ∀x ∈ K, g x = u x := by
  have hshift (x : E) (z : Submodule.span ℤ (Set.range b)) :
      x + latticeShiftHom e b z = e.symm ((e x).1 + (z : P),(e x).2) := by
    change x + e.symm ((z : P),0) = _
    simpa only [add_comm] using
      (Rp.Dir.lattice_translate_eq e x (z : P)).symm
  have hcover : ∀x ∈ K, ∃z, x + latticeShiftHom e b z ∈ C := by
    intro x hx
    refine ⟨-ZSpan.floor b (e x).1,?_⟩
    rw [hshift]
    simpa only [Rp.Dir.latticeRepresentative,ZSpan.fract_apply,Submodule.coe_neg,sub_eq_add_neg]
      using hrep x hx
  obtain ⟨g,hg,hgp,hgK⟩ := exists_periodic_contDiff_extension_of_local
    (latticeShiftHom e b) (finite_latticeShiftHom_norm e b) hK hC
    (fun x hx z ↦ by rw [hshift]; exact Eq.mpr (hKper x z) hx)
    hcover q u (fun x _ z ↦ by rw [hshift]; exact huper x z) hl
  refine ⟨g,hg,?_,hgK⟩
  intro x z
  rw [← hshift]
  exact hgp x z
end OAI.Analysis.Calculus.SmoothExtension
end
end
section
open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
open Rp.Dir
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_latticePeriodic_contDiff_sublevel_extension
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀x, r x ≤ 0 → (e x).2 ∈ C)
    (q : ℕ) (u : E → ℝ) (huper : Rp.Dir.LatticePeriodic e b u)
    (hl : ∀x, r x ≤ 0 → ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → ℝ, ContDiff ℝ q g ∧ ∀y ∈ U, r y ≤ 0 → g y = u y) :
    ∃g : E → ℝ, ContDiff ℝ q g ∧ Rp.Dir.LatticePeriodic e b g ∧
      ∀x, r x ≤ 0 → g x = u x := by
  apply exists_latticePeriodic_contDiff_extension_of_local e b
    (isClosed_le hr continuous_const) (Rp.Dir.isCompact_latticeSublevelCell e b hC hr)
    (hrper.comp (fun t ↦ t ≤ 0))
    (fun x hx ↦ Rp.Dir.latticeRepresentative_mem_sublevelCell e b hrper hbounded hx) q u huper
  intro x hx
  obtain ⟨U,hU,hxU,g,hg,hgu⟩ := hl x hx
  exact ⟨U,hU,hxU,g,hg,fun y hy ↦ hgu y hy.2 hy.1⟩
theorem exists_latticePeriodic_contDiff_sublevel_extension_on
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀x, r x ≤ 0 → (e x).2 ∈ C)
    (q : ℕ) (u : E → ℝ) (huper : Rp.Dir.LatticePeriodic e b u)
    (hl : ∀x, r x ≤ 0 → ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → ℝ, ContDiffOn ℝ q g U ∧ ∀y ∈ U, r y ≤ 0 → g y = u y) :
    ∃g : E → ℝ, ContDiff ℝ q g ∧ Rp.Dir.LatticePeriodic e b g ∧
      ∀x, r x ≤ 0 → g x = u x := by
  obtain ⟨g,hg,hgu⟩ := exists_contDiff_extension_of_local_on
    (isClosed_le hr continuous_const) q u (by
      intro x hx
      obtain ⟨U,hU,hxU,g,hg,hgu⟩ := hl x hx
      exact ⟨U,hU,hxU,g,hg,fun y hy ↦ hgu y hy.2 hy.1⟩)
  apply exists_latticePeriodic_contDiff_sublevel_extension e b hC hr hrper hbounded q u huper
  intro x hx
  exact ⟨univ,isOpen_univ,mem_univ x,g,hg,fun y _ hy ↦ hgu y hy⟩
end OAI.Analysis.Calculus.SmoothExtension
end
end
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Sch
public def coordinateReindex {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) :
    EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ J :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
public def flattenFourSlots (n : ℕ) :
    CoordinateSpace n 4 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n * 4)) :=
  coordinateReindex finProdFinEquiv
end Rp.Dir
end
end
section
open Set Module
open scoped Topology ContDiff
noncomputable section
namespace Rp.Dir
variable {E F P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem regular_level_comp_equiv (L : E ≃L[ℝ] F) {r : F → ℝ}
    (hr : Differentiable ℝ r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    ∀ x, (r ∘ L) x = 0 → fderiv ℝ (r ∘ L) x ≠ 0 := by
  intro x hx hz
  apply hreg (L x) hx
  have hcomp : fderiv ℝ (r ∘ L) x = (fderiv ℝ r (L x)).comp L.toContinuousLinearMap := by
    rw [fderiv_comp x (hr (L x)) L.differentiableAt, L.fderiv]
  rw [hcomp] at hz
  ext v
  have hv := congrArg (fun A : E →L[ℝ] ℝ => A (L.symm v)) hz
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    L.apply_symm_apply, zero_apply] using hv
end Rp.Dir
end
end
section
noncomputable section
open Set Metric
open scoped BoundedContinuousFunction
namespace Rp.Sch
open Rp.Hld
public abbrev EuclideanHessian (m : ℕ) :=
  EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ
public instance instEuclideanHessianNormedGroup (m : ℕ) : NormedAddCommGroup (EuclideanHessian m) :=
  inferInstanceAs (NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ))
public instance instEuclideanHessianNormedSpace (m : ℕ) : NormedSpace ℝ (EuclideanHessian m) :=
  inferInstanceAs (NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ))
end Rp.Sch
end
end
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Rp.Weak
open Rp.Var
theorem closure_strict_sublevel_of_regular {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : E → ℝ) (hr : ContDiff ℝ 1 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    closure {x | r x < 0} = {x | r x ≤ 0} := by
  apply Subset.antisymm
  · exact closure_minimal (fun x (hx : r x < 0) ↦ hx.le) (isClosed_le hr.continuous continuous_const)
  · intro x hx
    by_cases hz : r x = 0
    · obtain ⟨v,hv⟩ := Rp.Dir.linear_form_exists_negative (fderiv ℝ r x) (hreg x hz)
      have hline : HasDerivAt (fun t : ℝ ↦ x+t • v) v 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
      have hr' : DifferentiableAt ℝ r (x+(0 : ℝ) • v) := by
        simpa using hr.differentiable (by norm_num) x
      have hslope : Tendsto (fun t : ℝ ↦ r (x+t • v)/t) (𝓝[>] 0)
          (𝓝 (fderiv ℝ r x v)) := by
        simpa [hz,div_eq_inv_mul] using
          (hr'.hasFDerivAt.comp_hasDerivAt 0 hline).tendsto_slope_zero_right
      have hpoint : Tendsto (fun t : ℝ ↦ x+t • v) (𝓝[>] 0) (𝓝 x) := by
        simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      apply mem_closure_of_tendsto hpoint
      filter_upwards [hslope.eventually (eventually_lt_nhds hv),self_mem_nhdsWithin] with t ht htp
      simpa using (div_lt_iff₀ (show 0 < t from htp)).mp ht
    · exact subset_closure (lt_of_le_of_ne hx hz)
variable {m : ℕ}
end Rp.Weak
end
end
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Rp.Dir
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance closedTraceFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance closedTraceFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance closedTraceSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedTraceSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedTraceThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedTraceThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedTraceFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedTraceFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
theorem hasFDerivWithinAt_closure_of_continuous_trace
    {Ω : Set E} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    {f : E → F} {G : E → E →L[ℝ] F}
    (hf : ContinuousOn f (closure Ω)) (hG : ContinuousOn G (closure Ω))
    (hd : ∀ x ∈ Ω, HasFDerivAt f (G x) x)
    {x : E} (hx : x ∈ closure Ω) :
    HasFDerivWithinAt f (G x) (closure Ω) x := by
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) hc hΩ
    (fun y hy => (hf y hy).mono subset_closure)
  have he : G =ᶠ[𝓝[Ω] x] fderiv ℝ f := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hd y hy).fderiv.symm
  exact ((hG x hx).mono subset_closure).congr' he
theorem contDiffOn_succ_of_derivative_field (n : ℕ) {S : Set E}
    {f : E → F} {G : E → E →L[ℝ] F}
    (hG : ContDiffOn ℝ n G S)
    (hd : ∀ x ∈ S, HasFDerivWithinAt f (G x) S x) :
    ContDiffOn ℝ (n+1) f S := by
  apply (contDiffOn_succ_iff_hasFDerivWithinAt (n := (n : ℕ∞ω)) (by simp)).mpr
  intro x hx
  rw [insert_eq_of_mem hx]
  exact ⟨S, self_mem_nhdsWithin, by simp, G, hd, hG⟩
end Rp.Dir
end
end
section
open Set Filter
open scoped Topology
noncomputable section
namespace Rp.Dir
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem hasFDerivWithinAt_of_chart_trace
    {Ω D S K : Set E} (hS : IsOpen S) (hc : Convex ℝ S)
    {G P : E → E} (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hGD : MapsTo G (closure S) D) (hGΩ : MapsTo G S Ω)
    (hPK : MapsTo P K (closure S))
    {a : E} (hPa : P a ∈ closure S) (hK : K ∈ 𝓝[D] a)
    (hinv : (fun x => G (P x)) =ᶠ[𝓝 a] id)
    {f : E → F} {A : E → E →L[ℝ] F}
    (hf : ContinuousOn f D) (hA : ContinuousOn A D)
    (hd : ∀ x ∈ Ω, HasFDerivAt f (A x) x) :
    HasFDerivWithinAt f (A a) D a := by
  let B := fun z => (A (G z)).comp (fderiv ℝ G z)
  have hfG : ContinuousOn (fun z => f (G z)) (closure S) :=
    hf.comp hG.continuous.continuousOn hGD
  have hB : ContinuousOn B (closure S) :=
    (hA.comp hG.continuous.continuousOn hGD).clm_comp
      (hG.continuous_fderiv (by norm_num)).continuousOn
  have hdG : ∀ z ∈ S, HasFDerivAt (fun y => f (G y)) (B z) z := by
    intro z hz
    exact (hd (G z) (hGΩ hz)).comp z
      ((hG.differentiable (by norm_num) z).hasFDerivAt)
  have hclosed := hasFDerivWithinAt_closure_of_continuous_trace hS hc hfG hB hdG hPa
  have hcomposed := hclosed.comp a
    ((hP.differentiable (by norm_num) a).hasFDerivAt.hasFDerivWithinAt) hPK
  have hGP : G (P a) = a := hinv.eq_of_nhds
  have hlinear : (fderiv ℝ G (P a)).comp (fderiv ℝ P a) =
      ContinuousLinearMap.id ℝ E := by
    have hh := hinv.fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ (G ∘ P) a = fderiv ℝ id a at hh
    rw [((hG.differentiable (by norm_num) (P a)).hasFDerivAt.comp a
      ((hP.differentiable (by norm_num) a).hasFDerivAt)).fderiv, fderiv_id] at hh
    exact hh
  have hder : (B (P a)).comp (fderiv ℝ P a) = A a := by
    dsimp [B]
    rw [ContinuousLinearMap.comp_assoc, hlinear, ContinuousLinearMap.comp_id, hGP]
  rw [hder] at hcomposed
  have he : (fun x => f (G (P x))) =ᶠ[𝓝 a] f := hinv.fun_comp f
  exact (hcomposed.congr_of_eventuallyEq
    (he.symm.filter_mono nhdsWithin_le_nhds) he.symm.eq_of_nhds).mono_of_mem_nhdsWithin hK
end Rp.Dir
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem flat_boundary_mem_closure_halfBall {v z : E} (hv : ‖v‖ = 1)
    (hz : ‖z‖ < 1) (hvz : inner ℝ v z = 0) : z ∈ closure (openHalfBall v) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let t := min ((1 - ‖z‖) / 2) (ε / 2)
  have ht : 0 < t := lt_min (by linarith) (by linarith)
  have ht1 : t ≤ (1 - ‖z‖) / 2 := min_le_left _ _
  have ht2 : t ≤ ε / 2 := min_le_right _ _
  refine ⟨z + t • v, ⟨?_, ?_⟩, ?_⟩
  · have hn : ‖t • v‖ = t := by simp [norm_smul, abs_of_pos ht, hv]
    exact (norm_add_le _ _).trans_lt (by rw [hn]; linarith)
  · simp only [inner_add_right, real_inner_smul_right, hvz, real_inner_self_eq_norm_sq, hv]
    nlinarith
  · have hn : dist (z + t • v) z = t := by
      simp [dist_eq_norm, norm_smul, abs_of_pos ht, hv]
    simpa only [dist_comm z] using (hn.trans_lt (by linarith : t < ε))
end Rp.Ell
end
end
section
open Set Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace Rp.Dir
open Rp.Ell
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem openHalfBall_open (v : E) : IsOpen (Rp.Ell.openHalfBall v) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (innerSL ℝ v).continuous)
omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem openHalfBall_convex (v : E) : Convex ℝ (Rp.Ell.openHalfBall v) := by
  have he : Rp.Ell.openHalfBall v = Metric.ball 0 1 ∩ (innerSL ℝ v) ⁻¹' Ioi 0 := by
    ext x
    simp [Rp.Ell.openHalfBall, Metric.mem_ball, dist_zero_right]
  rw [he]
  exact (convex_ball _ _).inter ((convex_Ioi 0).linear_preimage (innerSL ℝ v).toLinearMap)
omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem closure_openHalfBall_subset (v : E) :
    closure (Rp.Ell.openHalfBall v) ⊆ Rp.Ell.closedHalfBall v := by
  apply closure_minimal
  · intro x hx
    exact ⟨hx.1.le, hx.2.le⟩
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const (innerSL ℝ v).continuous)
omit [Nontrivial E] [FiniteDimensional ℝ E] in
private theorem mem_closure_openHalfBall {v z : E} (hv : ‖v‖ = 1)
    (hn : ‖z‖ < 1) (hi : 0 ≤ inner ℝ v z) : z ∈ closure (Rp.Ell.openHalfBall v) := by
  rcases hi.eq_or_lt with he | hp
  · exact Rp.Ell.flat_boundary_mem_closure_halfBall hv hn he.symm
  · exact subset_closure ⟨hn, hp⟩
omit [Nontrivial E] in
theorem hasFDerivWithinAt_regular_sublevel_of_continuous_trace
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {f : E → F} {A : E → E →L[ℝ] F}
    (hf : ContinuousOn f {x | r x ≤ 0})
    (hA : ContinuousOn A {x | r x ≤ 0})
    (hd : ∀ x, r x < 0 → HasFDerivAt f (A x) x)
    {a : E} (ha : r a ≤ 0) :
    HasFDerivWithinAt f (A a) {x | r x ≤ 0} a := by
  by_cases hzero : r a = 0
  · obtain ⟨v, c, C, G, P, hv, hc, _, hG, hP, hG0, hchart⟩ :=
      Rp.Ell.exists_bounded_normalized_chart hr a (hreg a hzero) isOpen_univ (mem_univ a)
    have hz : (0 : E) ∈ Metric.closedBall 0 2 := by simp
    obtain ⟨hPa, R, hR, V, hV, haV, _, hGP, hPV⟩ :=
      Rp.Ell.exists_inverse_chart_neighborhood hP hG hG0 (hchart 0 hz).2.1
        (by norm_num : (0 : ℝ) < 1/2)
    have hball (z : E) (hz : ‖z‖ ≤ 1) : z ∈ Metric.closedBall 0 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using (hz.trans (by norm_num : (1 : ℝ) ≤ 2))
    have hlevel (z : E) (hz : ‖z‖ ≤ 1) : r (G z) = -c * inner ℝ v z := by
      simpa only [hzero, sub_zero] using (hchart z (hball z hz)).2.2.1
    have hGD : MapsTo G (closure (Rp.Ell.openHalfBall v)) {x | r x ≤ 0} := by
      intro z hz
      have hh := closure_openHalfBall_subset v hz
      change r (G z) ≤ 0
      rw [hlevel z hh.1]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hh.2
    have hGΩ : MapsTo G (Rp.Ell.openHalfBall v) {x | r x < 0} := by
      intro z hz
      change r (G z) < 0
      rw [hlevel z hz.1.le]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hz.2
    have hPK : MapsTo P (V ∩ {x | r x ≤ 0}) (closure (Rp.Ell.openHalfBall v)) := by
      intro y hy
      have hn : ‖P y‖ < 1/2 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hPV hy.1
      have hn1 : ‖P y‖ < 1 := hn.trans (by norm_num)
      apply mem_closure_openHalfBall hv hn1
      have hval := hlevel (P y) hn1.le
      rw [hGP y hy.1] at hval
      have hnonpos : r y ≤ 0 := hy.2
      nlinarith
    have hK : V ∩ {x | r x ≤ 0} ∈ 𝓝[{x | r x ≤ 0}] a :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds haV)) self_mem_nhdsWithin
    have hinv : (fun x => G (P x)) =ᶠ[𝓝 a] id := by
      filter_upwards [hV.mem_nhds haV] with x hx
      exact hGP x hx
    have hPclosure : P a ∈ closure (Rp.Ell.openHalfBall v) := by
      rw [hPa]
      exact mem_closure_openHalfBall hv (by simp) (by simp)
    exact hasFDerivWithinAt_of_chart_trace (openHalfBall_open v) (openHalfBall_convex v)
      (hG.of_le (by norm_num)) (hP.of_le (by norm_num)) hGD hGΩ hPK hPclosure hK hinv hf hA hd
  · exact (hd a (lt_of_le_of_ne ha hzero)).hasFDerivWithinAt
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension
variable {E F T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup T]
public def vectorPeriodization (L : T →+ E) (f : E → F) (x : E) : F :=
  ∑' z, f (x + L z)
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem vectorPeriodization_add (L : T →+ E) (f : E → F) (k : T) (x : E) :
    vectorPeriodization L f (x + L k) = vectorPeriodization L f x := by
  classical
  simpa only [vectorPeriodization, Equiv.coe_addRight, map_add, add_assoc, add_comm,
    add_left_comm] using (Equiv.addRight k).tsum_eq (fun z ↦ f (x + L z))
omit [NormedSpace ℝ E] in
theorem exists_positive_period_gap (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : T, z ≠ 0 → d ≤ ‖L z‖ := by
  classical
  have hfinite (s : Finset T) : ∃ d : ℝ, 0 < d ∧ ∀ z ∈ s, z ≠ 0 → d ≤ ‖L z‖ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨d, hd, hs⟩ := ih
      by_cases haz : a = 0
      · refine ⟨d, hd, ?_⟩
        intro z hz hn
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (hn haz).elim
        · exact hs z hz hn
      · have hna : 0 < ‖L a‖ := norm_pos_iff.mpr (by
          intro h
          exact haz (hLi (h.trans (map_zero L).symm)))
        refine ⟨min d ‖L a‖, lt_min hd hna, ?_⟩
        intro z hz hn
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hs z hz hn)
  obtain ⟨d, hd, hs⟩ := hfinite (hL 1).toFinset
  refine ⟨min d 1, lt_min hd zero_lt_one, ?_⟩
  intro z hz
  by_cases hn : ‖L z‖ ≤ 1
  · exact (min_le_left _ _).trans (hs z ((hL 1).mem_toFinset.mpr hn) hz)
  · exact (min_le_right _ _).trans (le_of_not_ge hn)
end OAI.Analysis.Calculus.SmoothExtension
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem exists_homeomorph_of_lipschitz_displacement [CompleteSpace E] [Nontrivial E]
    (g : E → E) {K : NNReal} (hg : LipschitzWith K g) (hK : K < 1) :
    ∃ H : E ≃ₜ E, ∀ x, H x = x + g x := by
  have happ : ApproximatesLinearOn (fun x : E ↦ x + g x)
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) univ K := by
    intro x hx y hy
    simpa only [ContinuousLinearEquiv.coe_refl, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.id_apply, id_eq,
      show x + g x - (y + g y) - (x-y) = g x - g y by abel] using hg.norm_sub_le x y
  have hsmall : Subsingleton E ∨ K <
      ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    right
    simpa using hK
  exact ⟨happ.toHomeomorph (fun x : E ↦ x + g x) hsmall, fun _ ↦ rfl⟩
public def cutoffShift (η : E → ℝ) (v : E) (t : ℝ) (x : E) : E := x + (t * η x) • v
theorem contDiff_cutoffShift {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (v : E) :
    ContDiff ℝ ∞ (fun tx : ℝ × E ↦ cutoffShift η v tx.1 tx.2) := by
  exact contDiff_snd.add ((contDiff_fst.mul (hη.comp contDiff_snd)).smul contDiff_const)
theorem cutoffShift_zero (η : E → ℝ) (v x : E) : cutoffShift η v 0 x = x := by
  simp [cutoffShift]
theorem cutoffShift_eq_self {η : E → ℝ} (v : E) (t : ℝ) {x : E} (hx : η x = 0) :
    cutoffShift η v t x = x := by simp [cutoffShift, hx]
theorem cutoffShift_preserves_linear (η : E → ℝ) (v : E) (t : ℝ)
    (ℓ : E →L[ℝ] ℝ) (hv : ℓ v = 0) (x : E) :
    ℓ (cutoffShift η v t x) = ℓ x := by simp [cutoffShift, hv]
theorem cutoffShift_displacement_lipschitz {η : E → ℝ} {K : NNReal}
    (hη : LipschitzWith K η) (v : E) (t : ℝ) :
    LipschitzWith (‖t‖₊ * K * ‖v‖₊) (fun x ↦ (t * η x) • v) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  rw [← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs, abs_mul]
  change |t| * |η x - η y| * ‖v‖ ≤ (|t| * (K : ℝ) * ‖v‖) * ‖x-y‖
  calc
    _ ≤ |t| * ((K : ℝ) * ‖x-y‖) * ‖v‖ := by
      gcongr
      simpa only [Real.norm_eq_abs] using hη.norm_sub_le x y
    _ = _ := by ring
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mapsTo_of_injective_eq_self_off {F : E → E} (hi : Function.Injective F)
    {S : Set E} (hoff : ∀ x ∉ S, F x = x) : MapsTo F S S := by
  intro x hx
  by_contra hn
  have he : F (F x) = F x := hoff (F x) hn
  have hxF : F x = x := hi he
  exact hn (hxF.symm ▸ hx)
theorem cutoffShift_mapsTo {η : E → ℝ} (v : E) (t : ℝ) {S : Set E}
    (hs : Function.support η ⊆ S) (hi : Function.Injective (cutoffShift η v t)) :
    MapsTo (cutoffShift η v t) S S := by
  apply mapsTo_of_injective_eq_self_off hi
  intro x hx
  apply cutoffShift_eq_self
  by_contra hn
  exact hx (hs hn)
public def chartShiftDisplacement (G P : E → E) (ρ η : E → ℝ) (v : E)
    (t : ℝ) (x : E) : E :=
  ρ x • (G (cutoffShift η v t (P x)) - G (P x))
theorem contDiff_chartShiftDisplacement {G P : E → E} {ρ η : E → ℝ}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hρ : ContDiff ℝ ∞ ρ) (hη : ContDiff ℝ ∞ η) (v : E) :
    ContDiff ℝ ∞ (fun p : ℝ × E ↦ chartShiftDisplacement G P ρ η v p.1 p.2) := by
  exact (hρ.comp contDiff_snd).smul
    ((hG.comp ((contDiff_cutoffShift hη v).comp
      (contDiff_fst.prodMk (hP.comp contDiff_snd)))).sub (hG.comp (hP.comp contDiff_snd)))
theorem chartShiftDisplacement_zero (G P : E → E) (ρ η : E → ℝ) (v x : E) :
    chartShiftDisplacement G P ρ η v 0 x = 0 := by
  simp [chartShiftDisplacement, cutoffShift_zero]
theorem chartShiftDisplacement_eq_zero (G P : E → E) (ρ η : E → ℝ) (v : E)
    (t : ℝ) {x : E} (hx : ρ x = 0) : chartShiftDisplacement G P ρ η v t x = 0 := by
  simp [chartShiftDisplacement, hx]
theorem chartShiftDisplacement_preserves_level
    (G P : E → E) (ρ η r : E → ℝ) (v : E) (t : ℝ)
    {U W : Set E} (hρ : Function.support ρ ⊆ U) (hη : Function.support η ⊆ W)
    (hP : MapsTo P U W) (hGP : ∀ x ∈ U, G (P x) = x)
    (hplateau : ∀ x ∈ U, η (P x) ≠ 0 → ρ x = 1)
    (hi : Function.Injective (cutoffShift η v t))
    (ℓ : E →L[ℝ] ℝ) (c : ℝ) (hlevel : ∀ z ∈ W, r (G z) = c + ℓ z)
    (hv : ℓ v = 0) (x : E) :
    r (x + chartShiftDisplacement G P ρ η v t x) = r x := by
  by_cases hρx : ρ x = 0
  · simp [chartShiftDisplacement_eq_zero G P ρ η v t hρx]
  by_cases hηx : η (P x) = 0
  · simp [chartShiftDisplacement, cutoffShift_eq_self v t hηx]
  have hx : x ∈ U := hρ hρx
  have hz : P x ∈ W := hP hx
  have hs : cutoffShift η v t (P x) ∈ W := cutoffShift_mapsTo v t hη hi hz
  rw [chartShiftDisplacement, hplateau x hx hηx, one_smul, hGP x hx, add_sub_cancel]
  rw [hlevel _ hs, cutoffShift_preserves_linear η v t ℓ hv]
  rw [← hlevel _ hz, hGP x hx]
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Rp.Dir
open OAI.Analysis.Calculus.SmoothExtension
variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup T]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem disjoint_period_translates_of_radius (L : T →+ E)
    {d R : ℝ} (hgap : ∀ z : T, z ≠ 0 → d ≤ ‖L z‖) (hR : 2 * R < d) (a : E) :
    ∀ x z w, x + L z ∈ closedBall a R → x + L w ∈ closedBall a R → z = w := by
  intro x z w hz hw
  by_contra hne
  have hzw : z - w ≠ 0 := sub_ne_zero.mpr hne
  have hl := hgap (z - w) hzw
  have ht := dist_triangle (x + L z) a (x + L w)
  have he : dist (x + L z) (x + L w) = ‖L (z-w)‖ := by
    simp only [dist_eq_norm, map_sub]
    congr 1
    abel
  rw [he, dist_comm a] at ht
  have hz' : dist (x + L z) a ≤ R := hz
  have hw' : dist (x + L w) a ≤ R := hw
  linarith
theorem exists_nested_chart_cutoffs {G : E → E} (hG : Continuous G)
    {a : E} (hG0 : G 0 = a) {R : ℝ} (hR : 0 < R) :
    ∃ ρ η : E → ℝ, ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ η ∧
      HasCompactSupport η ∧
      (∀ x, R ≤ dist x a → ρ x = 0) ∧
      Function.support η ⊆ ball 0 1 ∧
      (∀ z, η z ≠ 0 → ρ (G z) = 1) ∧
      (ρ =ᶠ[𝓝 a] fun _ ↦ 1) ∧ (η =ᶠ[𝓝 (0 : E)] fun _ ↦ 1) := by
  let ρ : ContDiffBump a := ⟨R/2, R, by positivity, by linarith⟩
  have hpre : G ⁻¹' ball a (R/2) ∈ 𝓝 (0 : E) :=
    hG.continuousAt.preimage_mem_nhds (by rw [hG0]; exact ball_mem_nhds a (by positivity))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hpre
  let s : ℝ := min (ε/2) (1/2)
  have hs : 0 < s := lt_min (by positivity) (by norm_num)
  have hsε : s < ε := (min_le_left _ _).trans_lt (by linarith)
  have hs1 : s < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let η : ContDiffBump (0 : E) := ⟨s/2, s, by positivity, by linarith⟩
  refine ⟨ρ, η, ρ.contDiff, η.contDiff, η.hasCompactSupport, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ρ.zero_of_le_dist hx
  · intro z hz
    have hdist : dist z 0 < s := by
      by_contra hn
      exact hz (η.zero_of_le_dist (le_of_not_gt hn))
    exact hdist.trans hs1
  · intro z hz
    have hdist : dist z 0 < s := by
      by_contra hn
      exact hz (η.zero_of_le_dist (le_of_not_gt hn))
    have him : G z ∈ ball a (R/2) := hb (hdist.trans hsε)
    exact ρ.one_of_mem_closedBall (ball_subset_closedBall him)
  · filter_upwards [ball_mem_nhds a (show 0 < R/2 by positivity)] with x hx
    exact ρ.one_of_mem_closedBall (ball_subset_closedBall hx)
  · filter_upwards [ball_mem_nhds (0 : E) (show 0 < s/2 by positivity)] with x hx
    exact η.one_of_mem_closedBall (ball_subset_closedBall hx)
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem exists_uniform_small_linear_perturbation (M : ℝ) (hM : 0 ≤ M) :
    ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t| < d → ∀ B : E →L[ℝ] E,
      ‖B‖ ≤ M → (ContinuousLinearMap.id ℝ E + t • B).IsInvertible := by
  refine ⟨1 / (M + 1), div_pos one_pos (by positivity), ?_⟩
  intro t ht B hB
  have hnorm : ‖-(t • B)‖ < 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    calc
      |t| * ‖B‖ ≤ |t| * M := mul_le_mul_of_nonneg_left hB (abs_nonneg t)
      _ ≤ |t| * (M + 1) := by gcongr; linarith
      _ < 1 := (lt_div_iff₀ (by positivity : 0 < M + 1)).mp ht
  let u : (E →L[ℝ] E)ˣ := Units.oneSub (-(t • B)) hnorm
  refine ⟨ContinuousLinearEquiv.equivOfInverse u.val u.inv
    (fun x => congrArg (fun f : E →L[ℝ] E => f x) u.inv_val)
    (fun x => congrArg (fun f : E →L[ℝ] E => f x) u.val_inv), ?_⟩
  ext x
  simp [u, sub_neg_eq_add]
omit [CompleteSpace E] in
theorem fderiv_add_smul_id {g : E → E} (hg : Differentiable ℝ g) (t : ℝ) (x : E) :
    fderiv ℝ (fun y ↦ y + t • g y) x =
      ContinuousLinearMap.id ℝ E + t • fderiv ℝ g x := by
  exact ((hasFDerivAt_id x).add ((hg x).hasFDerivAt.const_smul t)).fderiv
theorem exists_smooth_small_displacement_inverse [Nontrivial E]
    {g : E → E} {K : NNReal} (hg : ContDiff ℝ ∞ g) (hK : LipschitzWith K g) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (fun x ↦ x + t • g x)) ∧
      ContDiffOn ℝ ∞
        (fun p : ℝ × E ↦ Function.invFun (fun x ↦ x + p.1 • g x) p.2)
        {p | |p.1| < d} := by
  obtain ⟨d, hd, hderiv⟩ := exists_uniform_small_linear_perturbation (E := E) (K : ℝ) K.coe_nonneg
  let a : ℝ := min d ((K + 1 : ℝ)⁻¹)
  have ha : 0 < a := lt_min hd (inv_pos.mpr (by positivity))
  have hbij (t : ℝ) (ht : |t| < a) : Function.Bijective (fun x ↦ x + t • g x) := by
    have hc : ‖t‖₊ * K < 1 := by
      change |t| * (K : ℝ) < 1
      have hta : |t| < (K + 1 : ℝ)⁻¹ := lt_of_lt_of_le ht (min_le_right _ _)
      calc
        |t| * (K : ℝ) ≤ |t| * (K + 1 : ℝ) := by gcongr; linarith
        _ < 1 := (lt_div_iff₀ (by positivity : 0 < (K : ℝ) + 1)).mp (by simpa only [one_div] using hta)
    have hl : LipschitzWith (‖t‖₊ * K) (fun x ↦ t • g x) := by
      rw [lipschitzWith_iff_norm_sub_le]
      intro x y
      rw [← smul_sub, norm_smul]
      change ‖t‖ * ‖g x - g y‖ ≤ (‖t‖ * (K : ℝ)) * ‖x-y‖
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hK.norm_sub_le x y) (norm_nonneg t)
    obtain ⟨H, hH⟩ := exists_homeomorph_of_lipschitz_displacement
      (fun x ↦ t • g x) hl hc
    have heq : (fun x ↦ x + t • g x) = H := funext (fun x ↦ (hH x).symm)
    rw [heq]
    exact H.bijective
  refine ⟨a, ha, hbij, ?_⟩
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_parametric_invFun (fun p : ℝ × E ↦ p.2 + p.1 • g p.2) (by simp)
  · have hopen : IsOpen {t : ℝ | |t| < a} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds hp] with t ht
    exact hbij t ht
  · exact (contDiff_snd.add (contDiff_fst.smul (hg.comp contDiff_snd))).contDiffAt
  · rw [fderiv_add_smul_id (hg.differentiable (by simp))]
    exact hderiv p.1 (lt_of_lt_of_le hp (min_le_left _ _)) _
      (norm_fderiv_le_of_lipschitz ℝ hK)
theorem exists_smooth_cutoffShift_inverse [Nontrivial E]
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (v : E) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (cutoffShift η v t)) ∧
      ContDiffOn ℝ ∞
        (fun p : ℝ × E ↦ Function.invFun (cutoffShift η v p.1) p.2)
        {p | |p.1| < d} := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hη (by simp)
  have hl : LipschitzWith (K * ‖v‖₊) (fun x ↦ η x • v) := by
    simpa using cutoffShift_displacement_lipschitz hK v 1
  have he (t : ℝ) : cutoffShift η v t = fun x ↦ x + t • (η x • v) := by
    funext x
    simp only [cutoffShift, mul_smul]
  simp_rw [he]
  exact exists_smooth_small_displacement_inverse (g := fun x ↦ η x • v)
    (hη.smul contDiff_const) hl
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
theorem fderiv_slice_right {h : ℝ × E → E} (hh : Differentiable ℝ h) (t : ℝ) (x : E) :
    fderiv ℝ (fun y ↦ h (t, y)) x =
      (fderiv ℝ h (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have hi : HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x := by
    change HasFDerivAt (fun y : E ↦ (t, y))
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) x
    simpa only [id_eq] using (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact ((hh (t, x)).hasFDerivAt.comp x hi).fderiv
omit [CompleteSpace E] in
theorem eventually_uniform_fderiv_small
    {h : ℝ × E → E} (hh : ContDiff ℝ ∞ h) {K : Set E} (hK : IsCompact K)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, ‖fderiv ℝ (fun y ↦ h (t, y)) x‖ < ε := by
  let D : ℝ × E → E →L[ℝ] E := fun p ↦
    (fderiv ℝ h p).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hD : Continuous D :=
    (hh.continuous_fderiv (by simp)).clm_comp continuous_const
  have hslice (t : ℝ) (x : E) : fderiv ℝ (fun y ↦ h (t, y)) x = D (t, x) :=
    fderiv_slice_right (hh.differentiable (by simp)) t x
  have hDzero (x : E) : D (0, x) = 0 := by
    rw [← hslice]
    have he : (fun y ↦ h (0, y)) = fun _ ↦ (0 : E) := funext hzero
    rw [he]
    exact (hasFDerivAt_const (0 : E) x).fderiv
  have hk : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, ‖D (t, x)‖ < ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    exact hD.norm.continuousAt.eventually_lt continuousAt_const (by simpa [hDzero] using hε)
  filter_upwards [hk] with t ht x
  by_cases hx : x ∈ K
  · simpa only [hslice] using ht x hx
  · have he : (fun y ↦ h (t, y)) =ᶠ[𝓝 x] fun _ ↦ (0 : E) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact hs t y hy
    rw [he.fderiv_eq, (hasFDerivAt_const (0 : E) x).fderiv, norm_zero]
    exact hε
theorem exists_smooth_compact_deformation_inverse [Nontrivial E]
    {h : ℝ × E → E} (hh : ContDiff ℝ ∞ h) {K : Set E} (hK : IsCompact K)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (fun x ↦ x + h (t, x))) ∧
      ContDiffOn ℝ ∞
        (fun p : ℝ × E ↦ Function.invFun (fun x ↦ x + h (p.1, x)) p.2)
        {p | |p.1| < d} := by
  let ε : ℝ := 1
  have hε : 0 < ε := one_pos
  let c : NNReal := ⟨min (1/2) ε, lt_min (by norm_num) hε |>.le⟩
  have hc : 0 < (c : ℝ) := lt_min (by norm_num) hε
  obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp (eventually_uniform_fderiv_small hh hK hs hzero hc)
  have hsmall (t : ℝ) (ht : |t| < d) (x : E) :
      ‖fderiv ℝ (fun y ↦ h (t, y)) x‖ < (c : ℝ) := by
    apply hb
    simpa only [mem_ball, Real.dist_eq, sub_zero] using ht
  have hbij (t : ℝ) (ht : |t| < d) : Function.Bijective (fun x ↦ x + h (t, x)) := by
    have hl : LipschitzWith c (fun x ↦ h (t, x)) := by
      apply lipschitzWith_of_nnnorm_fderiv_le
        ((hh.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      intro x
      exact (hsmall t ht x).le
    have hc1 : c < 1 := by
      change min (1/2 : ℝ) ε < 1
      exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨H, hH⟩ := exists_homeomorph_of_lipschitz_displacement _ hl hc1
    have he : (fun x ↦ x + h (t, x)) = H := funext (fun x ↦ (hH x).symm)
    rw [he]
    exact H.bijective
  refine ⟨d, hd, hbij, ?_⟩
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_parametric_invFun (fun p : ℝ × E ↦ p.2 + h p) (by simp)
  · have hopen : IsOpen {t : ℝ | |t| < d} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds hp] with t ht
    exact hbij t ht
  · exact (contDiff_snd.add hh).contDiffAt
  · let x := Function.invFun (fun x ↦ x + h (p.1, x)) p.2
    change (fderiv ℝ (fun y ↦ y + h (p.1, y)) x).IsInvertible
    have hsmooth : Differentiable ℝ (fun y ↦ h (p.1, y)) :=
      (hh.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have hder : fderiv ℝ (fun y ↦ y + h (p.1, y)) x =
        ContinuousLinearMap.id ℝ E + fderiv ℝ (fun y ↦ h (p.1, y)) x :=
      ((hasFDerivAt_id x).add (hsmooth x).hasFDerivAt).fderiv
    rw [hder]
    have hnorm : ‖-fderiv ℝ (fun y ↦ h (p.1, y)) x‖ < 1 := by
      rw [norm_neg]
      exact (hsmall p.1 hp _).trans_le (min_le_right _ _)
    let u : (E →L[ℝ] E)ˣ := Units.oneSub (-fderiv ℝ (fun y ↦ h (p.1, y)) x) hnorm
    refine ⟨ContinuousLinearEquiv.equivOfInverse u.val u.inv
      (fun y => congrArg (fun f : E →L[ℝ] E => f y) u.inv_val)
      (fun y => congrArg (fun f : E →L[ℝ] E => f y) u.val_inv), ?_⟩
    ext y
    simp [u, sub_neg_eq_add]
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Rp.Dir
open OAI.Analysis.Calculus.SmoothExtension
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]
public def periodicPerturbation (L : T →+ E) (h : E → E) (x : E) : E :=
  x + OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L h x
omit [NormedSpace ℝ E] in
theorem periodicPerturbation_add (L : T →+ E) (h : E → E) (z : T) (x : E) :
    periodicPerturbation L h (x + L z) = periodicPerturbation L h x + L z := by
  simp only [periodicPerturbation, OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization_add]
  abel
omit [NormedSpace ℝ E] in
theorem periodicPerturbation_at (L : T →+ E) (h : E → E) {K : Set E}
    (hs : ∀ x ∉ K, h x = 0)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (x : E) (z : T) (hz : x + L z ∈ K) :
    periodicPerturbation L h x = x + h (x + L z) := by
  classical
  unfold periodicPerturbation OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization
  congr 1
  apply tsum_eq_single z
  intro w hw
  apply hs
  intro hh
  exact hw (hdis x w z hh hz)
omit [NormedSpace ℝ E] in
theorem periodicPerturbation_eq_self (L : T →+ E) (h : E → E) {K : Set E}
    (hs : ∀ x ∉ K, h x = 0) (x : E) (hx : ∀ z, x + L z ∉ K) :
    periodicPerturbation L h x = x := by
  have he : (fun z ↦ h (x + L z)) = 0 := funext (fun z ↦ hs _ (hx z))
  rw [periodicPerturbation, OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization, he]
  change x + (∑' _ : T, (0 : E)) = x
  rw [tsum_zero, add_zero]
omit [NormedSpace ℝ E] in
theorem periodicPerturbation_leftInverse (L : T →+ E) (h g : E → E) {K : Set E}
    (hs : ∀ x ∉ K, h x = 0) (gs : ∀ x ∉ K, g x = 0)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (hinv : Function.LeftInverse (fun x ↦ x + g x) (fun x ↦ x + h x)) :
    Function.LeftInverse (periodicPerturbation L g) (periodicPerturbation L h) := by
  classical
  intro x
  by_cases hx : ∃ z, x + L z ∈ K
  · obtain ⟨z, hz⟩ := hx
    have hm : MapsTo (fun x ↦ x + h x) K K :=
      mapsTo_of_injective_eq_self_off hinv.injective (fun x hx ↦ by simp [hs x hx])
    have he : periodicPerturbation L h x + L z = (x + L z) + h (x + L z) := by
      rw [periodicPerturbation_at L h hs hdis x z hz]
      abel
    rw [periodicPerturbation_at L g gs hdis _ z (he.symm ▸ hm hz), he,
      periodicPerturbation_at L h hs hdis x z hz]
    have hh := hinv (x + L z)
    dsimp at hh
    have : h (x + L z) + g (x + L z + h (x + L z)) = 0 := by
      apply add_left_cancel (a := x + L z)
      simpa only [add_assoc, add_zero] using hh
    simpa only [add_assoc, add_zero] using congrArg (fun y ↦ x + y) this
  · have ho : ∀ z, x + L z ∉ K := by simpa only [not_exists] using hx
    rw [periodicPerturbation_eq_self L h hs x ho, periodicPerturbation_eq_self L g gs x ho]
omit [NormedSpace ℝ E] in
theorem periodicPerturbation_bijective (L : T →+ E) (h g : E → E) {K : Set E}
    (hs : ∀ x ∉ K, h x = 0) (gs : ∀ x ∉ K, g x = 0)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (hl : Function.LeftInverse (fun x ↦ x + g x) (fun x ↦ x + h x))
    (hr : Function.LeftInverse (fun x ↦ x + h x) (fun x ↦ x + g x)) :
    Function.Bijective (periodicPerturbation L h) :=
  ⟨(periodicPerturbation_leftInverse L h g hs gs hdis hl).injective,
    (periodicPerturbation_leftInverse L g h gs hs hdis hr).surjective⟩
omit [NormedSpace ℝ E] in
theorem periodicPerturbation_preserves_level (L : T →+ E) (h : E → E) (r : E → ℝ)
    {K : Set E} (hs : ∀ x ∉ K, h x = 0)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (hr : ∀ x z, r (x + L z) = r x)
    (hl : ∀ x, r (x + h x) = r x) (x : E) :
    r (periodicPerturbation L h x) = r x := by
  classical
  by_cases hx : ∃ z, x + L z ∈ K
  · obtain ⟨z, hz⟩ := hx
    rw [periodicPerturbation_at L h hs hdis x z hz]
    calc
      r (x + h (x + L z)) = r (x + h (x + L z) + L z) := (hr _ z).symm
      _ = r ((x + L z) + h (x + L z)) := by congr 1; abel
      _ = r (x + L z) := hl _
      _ = r x := hr x z
  · rw [periodicPerturbation_eq_self L h hs x (by simpa only [not_exists] using hx)]
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Rp.Dir
open OAI.Analysis.Calculus.SmoothExtension
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]
omit [NormedSpace ℝ E] in
theorem locallyFinite_compact_translates (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) :
    LocallyFinite (fun z : T ↦ {x | x + L z ∈ K}) := by
  obtain ⟨R, hR, hb⟩ := hK.isBounded.exists_pos_norm_le
  intro x
  refine ⟨ball x 1, ball_mem_nhds x (by norm_num), ?_⟩
  apply (hL (R + (‖x‖ + 1))).subset
  rintro z ⟨y, hy, hyx⟩
  have hn := hb (y + L z) hy
  have hd : ‖y - x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hyx
  have hny : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
  have hz : ‖L z‖ ≤ ‖y + L z‖ + ‖y‖ := by simpa using norm_sub_le (y + L z) y
  change ‖L z‖ ≤ R + (‖x‖ + 1)
  linarith
theorem contDiffAt_parametricPeriodization
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : ℝ × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0)
    (p : ℝ × E) {q : ℕ∞ω} (hh : ∀ z, ContDiffAt ℝ q h (p.1, p.2 + L z)) :
    ContDiffAt ℝ q (fun a : ℝ × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2) p := by
  classical
  obtain ⟨U, hU, hfin⟩ := locallyFinite_compact_translates L hL hK p.2
  have heq : (fun a : ℝ × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2) =ᶠ[𝓝 p]
      (fun a ↦ ∑ z ∈ hfin.toFinset, h (a.1, a.2 + L z)) := by
    filter_upwards [(continuous_snd.tendsto p).eventually hU] with a ha
    apply tsum_eq_sum
    intro z hz
    apply hs
    intro hmem
    exact hz (hfin.mem_toFinset.mpr ⟨a.2, hmem, ha⟩)
  have hf : ContDiffAt ℝ q (fun a : ℝ × E ↦ ∑ z ∈ hfin.toFinset, h (a.1, a.2 + L z)) p := by
    apply ContDiffAt.sum
    intro z hz
    exact (hh z).comp p (contDiffAt_fst.prodMk (contDiffAt_snd.add contDiffAt_const))
  exact hf.congr_of_eventuallyEq heq
theorem contDiffOn_parametricPeriodization
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : ℝ × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0)
    {I : Set ℝ} (hI : IsOpen I) {q : ℕ∞ω}
    (hh : ContDiffOn ℝ q h {p | p.1 ∈ I}) :
    ContDiffOn ℝ q (fun a : ℝ × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2)
      {p | p.1 ∈ I} := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_parametricPeriodization L hL hK h hs p
  intro z
  exact (hh (p.1, p.2 + L z) hp).contDiffAt
    ((hI.preimage continuous_fst).mem_nhds hp)
theorem contDiff_parametricPeriodization
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : ℝ × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) {q : ℕ∞ω}
    (hh : ContDiff ℝ q h) :
    ContDiff ℝ q (fun a : ℝ × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  exact contDiffAt_parametricPeriodization L hL hK h hs p (fun _ ↦ hh.contDiffAt)
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Rp.Dir
open OAI.Analysis.Calculus.SmoothExtension
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Nontrivial E] [AddCommGroup T]
theorem exists_smooth_periodic_deformation_inverse
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (h : ℝ × E → E) (hh : ContDiff ℝ ∞ h)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (periodicPerturbation L (fun x ↦ h (t, x)))) ∧
      ContDiffOn ℝ ∞
        (fun p : ℝ × E ↦ Function.invFun (periodicPerturbation L (fun x ↦ h (p.1, x))) p.2)
        {p | |p.1| < d} := by
  classical
  obtain ⟨d, hd, hbij, hInv⟩ := exists_smooth_compact_deformation_inverse hh hK hs hzero
  let g : ℝ × E → E := fun p ↦
    if |p.1| < d then Function.invFun (fun x ↦ x + h (p.1, x)) p.2 - p.2 else 0
  have hfg (t : ℝ) (ht : |t| < d) (x : E) :
      (x + g (t, x)) + h (t, x + g (t, x)) = x := by
    have he := Function.invFun_eq ((hbij t ht).surjective x)
    simpa only [g, if_pos ht, add_sub_cancel] using he
  have hgf (t : ℝ) (ht : |t| < d) (x : E) :
      (x + h (t, x)) + g (t, x + h (t, x)) = x := by
    apply (hbij t ht).injective
    exact hfg t ht (x + h (t, x))
  have gs : ∀ t x, x ∉ K → g (t, x) = 0 := by
    intro t x hx
    by_cases ht : |t| < d
    · have he : x + g (t, x) = x := by
        apply (hbij t ht).injective
        dsimp only
        rw [hfg t ht, hs t x hx, add_zero]
      exact (add_eq_left.mp he)
    · simp [g, ht]
  have hI : IsOpen {t : ℝ | |t| < d} := isOpen_lt continuous_abs continuous_const
  have hg : ContDiffOn ℝ ∞ g {p | |p.1| < d} := by
    apply (hInv.sub contDiffOn_snd).congr
    intro p hp
    change |p.1| < d at hp
    simp [g, hp]
  have hperbij (t : ℝ) (ht : |t| < d) :
      Function.Bijective (periodicPerturbation L (fun x ↦ h (t, x))) :=
    periodicPerturbation_bijective L _ _ (hs t) (gs t) hdis (hgf t ht) (hfg t ht)
  refine ⟨d, hd, hperbij, ?_⟩
  have hpG : ContDiffOn ℝ ∞
      (fun p : ℝ × E ↦ periodicPerturbation L (fun x ↦ g (p.1, x)) p.2)
      {p | |p.1| < d} := by
    exact contDiffOn_snd.add (contDiffOn_parametricPeriodization L hL hK g gs hI hg)
  apply hpG.congr
  intro p hp
  apply (hperbij p.1 hp).injective
  rw [Function.invFun_eq ((hperbij p.1 hp).surjective p.2)]
  exact (periodicPerturbation_leftInverse L _ _ (gs p.1) (hs p.1) hdis (hfg p.1 hp) p.2).symm
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Rp.Dir
open OAI.Analysis.Calculus.SmoothExtension Rp.Ell
variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [AddCommGroup T]
theorem exists_periodic_chart_shift
    (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (r : E → ℝ) (hrp : ∀ x z, r (x + L z) = r x)
    {G P : E → E} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    {a : E} (hG0 : G 0 = a)
    (hinv : (fun z ↦ P (G z)) =ᶠ[𝓝 (0 : E)] id)
    (ℓ : E →L[ℝ] ℝ) (c : ℝ)
    (hlevel : ∀ z ∈ ball (0 : E) 1, r (G z) = c + ℓ z)
    (v : E) (hv : ℓ v = 0) :
    ∃ Φ : ℝ × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0, x) = x) ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (fun x ↦ Φ (t, x))) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ Function.invFun (fun x ↦ Φ (p.1, x)) p.2)
        {p | |p.1| < d} ∧
      (∀ t x z, Φ (t, x + L z) = Φ (t, x) + L z) ∧
      (∀ t : ℝ, |t| < d → ∀ x, r (Φ (t, x)) = r x) ∧
      ((fun p : ℝ × E ↦ Φ (p.1, G p.2)) =ᶠ[𝓝 (0, (0 : E))]
        (fun p ↦ G (p.2 + p.1 • v))) := by
  classical
  obtain ⟨hPa, R₀, hR₀, U, hU, haU, hRU, hGP, hPU⟩ :=
    Rp.Ell.exists_inverse_chart_neighborhood (hP.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      hG0 hinv (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨gap, hgap, hgapL⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_positive_period_gap L hLi hL
  let R : ℝ := min R₀ (gap/4)
  have hR : 0 < R := lt_min hR₀ (by positivity)
  have hRR : R ≤ R₀ := min_le_left _ _
  have hRg : 2 * R < gap := by
    have : R ≤ gap/4 := min_le_right _ _
    linarith
  let K : Set E := closedBall a R
  have hK : IsCompact K := isCompact_closedBall a R
  have hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w :=
    disjoint_period_translates_of_radius L hgapL hRg a
  obtain ⟨ρ, η, hρ, hη, hηc, hρoff, hηW, hplateau, hρone, hηone⟩ :=
    exists_nested_chart_cutoffs hG.continuous hG0 hR
  have hρU : Function.support ρ ⊆ U := by
    intro x hx
    have hdist : dist x a < R := by
      by_contra hn
      exact hx (hρoff x (le_of_not_gt hn))
    exact hRU (hdist.le.trans hRR)
  let h : ℝ × E → E := fun p ↦ chartShiftDisplacement G P ρ η v p.1 p.2
  have hh : ContDiff ℝ ∞ h := contDiff_chartShiftDisplacement hG hP hρ hη v
  have hs : ∀ t x, x ∉ K → h (t, x) = 0 := by
    intro t x hx
    exact chartShiftDisplacement_eq_zero G P ρ η v t
      (hρoff x (le_of_not_ge hx))
  have hz : ∀ x, h (0, x) = 0 := chartShiftDisplacement_zero G P ρ η v
  obtain ⟨d₀, hd₀, hb, hInv⟩ := exists_smooth_periodic_deformation_inverse L hL hK hdis h hh hs hz
  obtain ⟨d₁, hd₁, hsb, _⟩ := exists_smooth_cutoffShift_inverse hη hηc v
  let d : ℝ := min d₀ d₁
  have hd : 0 < d := lt_min hd₀ hd₁
  let Φ : ℝ × E → E := fun p ↦ periodicPerturbation L (fun x ↦ h (p.1, x)) p.2
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_snd.add (contDiff_parametricPeriodization L hL hK h hs hh)
  refine ⟨Φ, d, hd, hΦ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change x + (∑' z, h (0, x + L z)) = x
    simp only [hz, tsum_zero, add_zero]
  · intro t ht
    exact hb t (ht.trans_le (min_le_left _ _))
  · apply hInv.mono
    intro p hp
    change |p.1| < d₀
    exact (show |p.1| < d from hp).trans_le (min_le_left _ _)
  · intro t x z
    exact periodicPerturbation_add L _ z x
  · intro t ht x
    apply periodicPerturbation_preserves_level L _ r (hs t) hdis hrp
    intro y
    apply chartShiftDisplacement_preserves_level G P ρ η r v t hρU hηW hPU hGP
    · intro z hz hne
      rw [← hGP z hz]
      exact hplateau (P z) hne
    · exact (hsb t (ht.trans_le (min_le_right _ _))).injective
    · exact hlevel
    · exact hv
  · have hρG : (fun z ↦ ρ (G z)) =ᶠ[𝓝 (0 : E)] fun _ ↦ 1 := by
      exact hρone.comp_tendsto (by simpa only [hG0] using hG.continuous.tendsto (0 : E))
    have hGK : ∀ᶠ z in 𝓝 (0 : E), G z ∈ K := by
      have hbK : K ∈ 𝓝 a := closedBall_mem_nhds a hR
      exact (show Tendsto G (𝓝 (0 : E)) (𝓝 a) by
        simpa only [hG0] using hG.continuous.tendsto (0 : E)).eventually hbK
    filter_upwards [(continuous_snd.tendsto (0, (0 : E))).eventually hinv,
      (continuous_snd.tendsto (0, (0 : E))).eventually hρG,
      (continuous_snd.tendsto (0, (0 : E))).eventually hηone,
      (continuous_snd.tendsto (0, (0 : E))).eventually hGK] with p hpg hrho heta hgk
    change periodicPerturbation L (fun x ↦ h (p.1, x)) (G p.2) = _
    have he := periodicPerturbation_at L (fun x ↦ h (p.1, x)) (hs p.1) hdis
      (G p.2) 0 (by simpa only [map_zero, add_zero] using hgk)
    simp only [map_zero, add_zero] at he
    rw [he]
    change G p.2 + ρ (G p.2) • (G (cutoffShift η v p.1 (P (G p.2))) - G (P (G p.2))) = _
    change P (G p.2) = p.2 at hpg
    rw [hrho, one_smul, hpg]
    simp only [cutoffShift, heta, mul_one, add_sub_cancel]
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Rp.Dir
variable {X E T : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [AddCommGroup T]
theorem exists_periodic_chart_shift_isometry
    (e : X ≃ₗᵢ[ℝ] E) (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (r : E → ℝ) (hrp : ∀ x z, r (x + L z) = r x)
    {G : X → E} {P : E → X} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    {a : E} (hG0 : G 0 = a)
    (hinv : (fun z ↦ P (G z)) =ᶠ[𝓝 (0 : X)] id)
    (ℓ : X →L[ℝ] ℝ) (c : ℝ)
    (hlevel : ∀ z ∈ ball (0 : X) 1, r (G z) = c + ℓ z)
    (v : X) (hv : ℓ v = 0) :
    ∃ Φ : ℝ × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0, x) = x) ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (fun x ↦ Φ (t, x))) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ Function.invFun (fun x ↦ Φ (p.1, x)) p.2)
        {p | |p.1| < d} ∧
      (∀ t x z, Φ (t, x + L z) = Φ (t, x) + L z) ∧
      (∀ t : ℝ, |t| < d → ∀ x, r (Φ (t, x)) = r x) ∧
      ((fun p : ℝ × X ↦ Φ (p.1, G p.2)) =ᶠ[𝓝 (0, (0 : X))]
        (fun p ↦ G (p.2 + p.1 • v))) := by
  let G' : E → E := G ∘ e.symm
  let P' : E → E := e ∘ P
  let ℓ' : E →L[ℝ] ℝ := ℓ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hG' : ContDiff ℝ ∞ G' := hG.comp e.symm.toContinuousLinearEquiv.contDiff
  have hP' : ContDiff ℝ ∞ P' := e.toContinuousLinearEquiv.contDiff.comp hP
  have hzero : G' 0 = a := by simpa [G'] using hG0
  have hinv' : (fun z ↦ P' (G' z)) =ᶠ[𝓝 (0 : E)] id := by
    have ht : Tendsto e.symm (𝓝 (0 : E)) (𝓝 (0 : X)) := by
      simpa only [map_zero] using e.symm.continuous.tendsto (0 : E)
    filter_upwards [ht.eventually hinv] with z hz
    change e (P (G (e.symm z))) = z
    change P (G (e.symm z)) = e.symm z at hz
    rw [hz,e.apply_symm_apply]
  have hlevel' (z : E) (hz : z ∈ ball (0 : E) 1) : r (G' z) = c + ℓ' z := by
    apply hlevel
    simpa only [mem_ball,dist_zero_right,e.symm.norm_map] using hz
  have hv' : ℓ' (e v) = 0 := by simpa [ℓ'] using hv
  obtain ⟨Φ,d,hd,hΦ,hΦ0,hbij,hi,hper,hlev,hgerm⟩ :=
    exists_periodic_chart_shift L hLi hL r hrp hG' hP' hzero hinv' ℓ' c hlevel' (e v) hv'
  refine ⟨Φ,d,hd,hΦ,hΦ0,hbij,hi,hper,hlev,?_⟩
  have ht : Tendsto (fun p : ℝ × X ↦ (p.1,e p.2))
      (𝓝 (0,(0 : X))) (𝓝 (0,(0 : E))) := by
    simpa only [Function.comp_apply,map_zero] using
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)).tendsto ((0 : ℝ),(0 : X))
  filter_upwards [ht.eventually hgerm] with p hp
  simpa only [G',Function.comp_apply,e.symm_apply_apply,map_add,map_smul] using hp
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace Rp.Dir
variable {E F : Type*} [TopologicalSpace E]
theorem exists_open_parameter_germ_slices
    {f g : ℝ × E → F} {x : E} (h : f =ᶠ[𝓝 (0, x)] g) :
    ∃ O : Set E, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O,
      (fun t : ℝ ↦ f (t, y)) =ᶠ[𝓝 0] fun t ↦ g (t, y) := by
  rw [nhds_prod_eq] at h
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨O, hOV, hO, hxO⟩ := mem_nhds_iff.mp hV
  refine ⟨O, hO, hxO, ?_⟩
  intro y hy
  filter_upwards [hU] with t ht
  exact hUV ⟨ht, hOV hy⟩
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
namespace Rp.Dir
open Rp.Hld
variable {X Y E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance parameterJetFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance parameterJetFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance parameterJetSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance parameterJetSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
theorem deriv_clm_curve (L : X →L[ℝ] Y) {u : ℝ → X} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) :
    deriv (fun s ↦ L (u s)) t = L (deriv u t) :=
  (L.hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt).deriv
theorem second_deriv_clm_curve (L : X →L[ℝ] Y) {u : ℝ → X} {t : ℝ}
    (hu : ContDiffAt ℝ 2 u t) :
    deriv (deriv (fun s ↦ L (u s))) t = L (deriv (deriv u) t) := by
  have he : deriv (fun s ↦ L (u s)) =ᶠ[𝓝 t] fun s ↦ L (deriv u s) := by
    filter_upwards [hu.eventually (by norm_num)] with s hs
    exact deriv_clm_curve L (hs.differentiableAt (by norm_num))
  rw [he.deriv_eq]
  exact deriv_clm_curve L ((hu.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
theorem deriv_affine_line {f : E → F} {x : E} (v : E)
    (hf : DifferentiableAt ℝ f x) :
    deriv (fun t : ℝ ↦ f (x + t • v)) 0 = fderiv ℝ f x v := by
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hp : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact (hp.comp_hasDerivAt 0 hl).deriv
theorem second_deriv_affine_line {f : E → F} {x : E} (v : E)
    (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv (fun t : ℝ ↦ f (x + t • v))) 0 =
      fderiv ℝ (fderiv ℝ f) x v v := by
  have hl (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add x
  have hcont : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ ↦ x + t • v) from by fun_prop).tendsto 0
  have he : deriv (fun t : ℝ ↦ f (x + t • v)) =ᶠ[𝓝 0]
      fun t ↦ fderiv ℝ f (x + t • v) v := by
    filter_upwards [hcont.eventually (hf.eventually (by norm_num))] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  rw [he.deriv_eq]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hv : HasFDerivAt (fun y ↦ fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ F v).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x hd.hasFDerivAt
  rw [deriv_affine_line v hv.differentiableAt, hv.fderiv]
  rfl
variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance parameterHolderGroup : NormedAddCommGroup (Rp.Hld.C2Holder (F := F) hΩK α) := inferInstance
local instance parameterHolderSpace : NormedSpace ℝ (Rp.Hld.C2Holder (F := F) hΩK α) := inferInstance
public def jetValueEvaluation (x : K) : Rp.Hld.C2Holder (F := F) hΩK α →L[ℝ] F :=
  (BoundedContinuousFunction.evalCLM ℝ x : (K →ᵇ F) →L[ℝ] F).comp
    (Rp.Hld.C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := α))
theorem value_deriv_curve {U : ℝ → Rp.Hld.C2Holder (F := F) hΩK α} {t : ℝ}
    (hU : DifferentiableAt ℝ U t) (x : K) :
    Rp.Hld.C2Holder.value (deriv U t) x = deriv (fun s ↦ Rp.Hld.C2Holder.value (U s) x) t := by
  let L : Rp.Hld.C2Holder (F := F) hΩK α →L[ℝ] F :=
    jetValueEvaluation (F := F) (hΩK := hΩK) (α := α) x
  have hd : HasDerivAt (fun s ↦ L (U s)) (L (deriv U t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t hU.hasDerivAt
  exact hd.deriv.symm
theorem value_second_deriv_curve {U : ℝ → Rp.Hld.C2Holder (F := F) hΩK α} {t : ℝ}
    (hU : ContDiffAt ℝ 2 U t) (x : K) :
    Rp.Hld.C2Holder.value (deriv (deriv U) t) x =
      deriv (deriv (fun s ↦ Rp.Hld.C2Holder.value (U s) x)) t := by
  let L : Rp.Hld.C2Holder (F := F) hΩK α →L[ℝ] F :=
    jetValueEvaluation (F := F) (hΩK := hΩK) (α := α) x
  exact (second_deriv_clm_curve (X := Rp.Hld.C2Holder (F := F) hΩK α) (Y := F) L hU).symm
theorem second_parameter_jet_matches_tangent
    {U : ℝ → Rp.Hld.C2Holder (F := F) hΩK α} (hU : ContDiffAt ℝ 2 U 0)
    (x : K) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → F} {z : V} (v : V) (hf : ContDiffAt ℝ 2 f z)
    (he : (fun t ↦ Rp.Hld.C2Holder.value (U t) x) =ᶠ[𝓝 0] fun t ↦ f (z + t • v)) :
    Rp.Hld.C2Holder.value (deriv (deriv U) 0) x = fderiv ℝ (fderiv ℝ f) z v v := by
  rw [value_second_deriv_curve hU x, he.deriv.deriv_eq]
  exact second_deriv_affine_line v hf
theorem first_parameter_jet_matches_tangent
    {U : ℝ → Rp.Hld.C2Holder (F := F) hΩK α} (hU : DifferentiableAt ℝ U 0)
    (x : K) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → F} {z : V} (v : V) (hf : DifferentiableAt ℝ f z)
    (he : (fun t ↦ Rp.Hld.C2Holder.value (U t) x) =ᶠ[𝓝 0] fun t ↦ f (z + t • v)) :
    Rp.Hld.C2Holder.value (deriv U 0) x = fderiv ℝ f z v := by
  rw [value_deriv_curve hU x, he.deriv_eq]
  exact deriv_affine_line v hf
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Rp.Dir
open Rp.Hld
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
theorem translation_curve_germs
    {Φ : ℝ × E → E} {G : V → E} {S : Set V} (hGS : MapsTo G S K)
    {ψ B : E → ℝ} {U : ℝ → Rp.Hld.C2Holder (F := ℝ) hΩK α}
    {a v : V}
    (hvalue : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x : K,
      Rp.Hld.C2Holder.value (U t) x = ψ (Φ (t,x)) - B (Φ (t,x)))
    (hflow : (fun p : ℝ × V ↦ Φ (p.1,G p.2)) =ᶠ[𝓝 (0,a)]
      (fun p ↦ G (p.2 + p.1 • v))) :
    ∃ O : Set V, IsOpen O ∧ a ∈ O ∧ ∀ z (hz : z ∈ S ∩ O),
      (fun t ↦ Rp.Hld.C2Holder.value (U t) ⟨G z,hGS hz.1⟩) =ᶠ[𝓝 0]
        fun t ↦ ψ (G (z + t • v)) - B (G (z + t • v)) := by
  obtain ⟨O,hO,ha,hgerm⟩ := exists_open_parameter_germ_slices hflow
  refine ⟨O,hO,ha,?_⟩
  intro z hz
  filter_upwards [hvalue,hgerm z hz.2] with t ht htz
  rw [ht ⟨G z,hGS hz.1⟩]
  change ψ (Φ (t,G z)) - B (Φ (t,G z)) = _
  rw [htz]
end Rp.Dir
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Rp.Dir
open Rp.Hld
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance closedC2FirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance closedC2FirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance closedC2SecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedC2SecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
omit [Nontrivial E] in
theorem c2Holder_closed_derivative_fields
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : Rp.Hld.C2Holder (F := F) hΩD α) {x : E} (hx : r x ≤ 0) :
    HasFDerivWithinAt (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value U))
      (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.firstDerivative U) x) {x | r x ≤ 0} x ∧
    HasFDerivWithinAt (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.firstDerivative U))
      (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.secondDerivative U) x) {x | r x ≤ 0} x := by
  constructor
  · exact hasFDerivWithinAt_regular_sublevel_of_continuous_trace hr hreg
      (Rp.Hld.continuousOn_boundedZeroExtension (Rp.Hld.C2Holder.value U))
      (Rp.Hld.continuousOn_boundedZeroExtension (Rp.Hld.C2Holder.firstDerivative U))
      (fun y hy => Rp.Hld.C2Holder.hasFDerivAt_value_extension U hy) hx
  · exact hasFDerivWithinAt_regular_sublevel_of_continuous_trace hr hreg
      (Rp.Hld.continuousOn_boundedZeroExtension (Rp.Hld.C2Holder.firstDerivative U))
      (Rp.Hld.continuousOn_boundedZeroExtension (Rp.Hld.C2Holder.secondDerivative U))
      (fun y hy => Rp.Hld.C2Holder.hasFDerivAt_first_extension U hy) hx
omit [Nontrivial E] in
theorem c2Holder_contDiffOn_two_closed
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : Rp.Hld.C2Holder (F := F) hΩD α) :
    ContDiffOn ℝ 2 (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value U)) {x | r x ≤ 0} := by
  have hfirst : ContDiffOn ℝ 1 (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.firstDerivative U))
      {x | r x ≤ 0} :=
    contDiffOn_succ_of_derivative_field 0
      (contDiffOn_zero.mpr (Rp.Hld.continuousOn_boundedZeroExtension (Rp.Hld.C2Holder.secondDerivative U)))
      (fun x hx => (c2Holder_closed_derivative_fields hr hreg U hx).2)
  exact contDiffOn_succ_of_derivative_field 1 hfirst
    (fun x hx => (c2Holder_closed_derivative_fields hr hreg U hx).1)
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Rp.Dir
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem contDiffAt_succ_of_fderiv_field {f : E → F} {x : E} {k : ℕ}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hD : ContDiffAt ℝ k (fderiv ℝ f) x) : ContDiffAt ℝ (k+1) f x := by
  apply contDiffAt_succ_iff_hasFDerivAt.mpr
  exact ⟨fderiv ℝ f, ⟨{y | DifferentiableAt ℝ f y}, hf, fun y hy ↦ hy.hasFDerivAt⟩, hD⟩
theorem contDiffAt_of_hessian_field {f : E → F} {x : E} {k : ℕ}
    (hf : ContDiffAt ℝ 2 f x)
    (hD : ContDiffAt ℝ k (fderiv ℝ (fderiv ℝ f)) x) :
    ContDiffAt ℝ (k+2) f x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hD1 : ContDiffAt ℝ (k+1) (fderiv ℝ f) x := contDiffAt_succ_of_fderiv_field
    ((hd.eventually (by norm_num)).mono (fun y hy ↦ hy.differentiableAt (by norm_num))) hD
  exact contDiffAt_succ_of_fderiv_field
    ((hf.eventually (by norm_num)).mono (fun y hy ↦ hy.differentiableAt (by norm_num))) hD1
public def constantDirectional (f : E → ℝ) (v : E) (x : E) : ℝ := fderiv ℝ f x v
theorem fderiv_constantDirectional_apply {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (constantDirectional f v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : fderiv ℝ (constantDirectional f v) x =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [he]
  rfl
public def normalJetRemainder (ℓ : E →L[ℝ] ℝ) (ν : E) (f : E → ℝ) (x : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ f) x - (fderiv ℝ (fderiv ℝ f) x ν ν) • ℓ.smulRight ℓ
theorem normalJetRemainder_apply (ℓ : E →L[ℝ] ℝ) (ν : E) (f : E → ℝ) (x v w : E) :
    normalJetRemainder ℓ ν f x v w =
      fderiv ℝ (fderiv ℝ f) x (v - ℓ v • ν) w +
        ℓ v * fderiv ℝ (fderiv ℝ f) x ν (w - ℓ w • ν) := by
  simp only [normalJetRemainder, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_sub, map_smul, smul_eq_mul]
  ring
private theorem contDiffAt_clm_apply_fd1 {D' E' F' : Type*} [NormedAddCommGroup D'] [NormedSpace ℝ D']
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {k : ℕ∞ω} {f' : D' → E' →L[ℝ] F'} {x' : D'}
    (h : ∀ v, ContDiffAt ℝ k (fun y => f' y v) x') : ContDiffAt ℝ k f' x' := by
  let d := Module.finrank ℝ E'
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (ContinuousLinearEquiv.refl ℝ F')).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f', ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.contDiffAt.comp x' (contDiffAt_pi.mpr fun i => h _)
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Rp.Dir
open Rp.Hld
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance extractionFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance extractionFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance extractionSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance extractionSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem exists_second_tangent_jet_of_parameter_curve
    {U : ℝ → Rp.Hld.C2Holder (F := ℝ) hΩK α} (hU : ContDiffAt ℝ 2 U 0)
    {S : Set V} (G : V → E) (hG : MapsTo G S K) (f : V → ℝ) (v : V)
    (hf : ∀ z ∈ S, ContDiffAt ℝ 2 f z)
    (he : ∀ z (hz : z ∈ S),
      (fun t ↦ Rp.Hld.C2Holder.value (U t) ⟨G z, hG hz⟩) =ᶠ[𝓝 0] fun t ↦ f (z + t • v)) :
    ∃ W : Rp.Hld.C2Holder (F := ℝ) hΩK α, ∀ z (hz : z ∈ S),
      Rp.Hld.C2Holder.value W ⟨G z, hG hz⟩ = fderiv ℝ (fderiv ℝ f) z v v := by
  refine ⟨deriv (deriv U) 0, ?_⟩
  intro z hz
  exact second_parameter_jet_matches_tangent hU _ v (hf z hz) (he z hz)
theorem second_tangent_contDiffOn_of_jet
    (hΩ : IsOpen Ω) {O : Set V} (_ : IsOpen O)
    {G : V → E} (hG : ContDiffOn ℝ 2 G O) (hGO : MapsTo G O Ω)
    {f : V → ℝ} (v w : V) (W : Rp.Hld.C2Holder (F := ℝ) hΩK α)
    (he : ∀ z (hz : z ∈ O), Rp.Hld.C2Holder.value W ⟨G z, hΩK (hGO hz)⟩ =
      fderiv ℝ (fderiv ℝ f) z v w) :
    ContDiffOn ℝ 2 (fun z ↦ fderiv ℝ (fderiv ℝ f) z v w) O := by
  apply ((Rp.Hld.C2Holder.contDiffOn_value hΩ W).comp hG hGO).congr
  intro z hz
  rw [Function.comp_apply, Rp.Hld.boundedZeroExtension_apply _ (hΩK (hGO hz))]
  exact (he z hz).symm
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Rp.Dir
open Rp.Hld
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {r : E → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
local instance closedExtractionFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance closedExtractionFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance closedExtractionSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedExtractionSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedExtractionHolderGroup : NormedAddCommGroup (Rp.Hld.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance closedExtractionHolderSpace : NormedSpace ℝ (Rp.Hld.C2Holder (F := ℝ) hΩD α) := inferInstance
omit [Nontrivial E] in
theorem closed_tangent_contDiffOn_of_jet
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {S : Set V} {G : V → E} (hG : ContDiffOn ℝ 2 G S) (hGS : MapsTo G S {x | r x ≤ 0})
    (W : Rp.Hld.C2Holder (F := ℝ) hΩD α) {f : V → ℝ}
    (he : ∀ z (hz : z ∈ S), Rp.Hld.C2Holder.value W ⟨G z,hGS hz⟩ = f z) :
    ContDiffOn ℝ 2 f S := by
  apply ((c2Holder_contDiffOn_two_closed hr hreg W).comp hG hGS).congr
  intro z hz
  rw [Function.comp_apply,Rp.Hld.boundedZeroExtension_apply _ (hGS hz)]
  exact (he z hz).symm
omit [Nontrivial E] in
theorem first_tangent_contDiffOn_of_parameter_curve
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {U : ℝ → Rp.Hld.C2Holder (F := ℝ) hΩD α} (hU : DifferentiableAt ℝ U 0)
    {S : Set V} {G : V → E} (hG : ContDiffOn ℝ 2 G S) (hGS : MapsTo G S {x | r x ≤ 0})
    {f : V → ℝ} (v : V) (hf : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (he : ∀ z (hz : z ∈ S),
      (fun t ↦ Rp.Hld.C2Holder.value (U t) ⟨G z,hGS hz⟩) =ᶠ[𝓝 0] fun t ↦ f (z + t • v)) :
    ContDiffOn ℝ 2 (constantDirectional f v) S := by
  apply closed_tangent_contDiffOn_of_jet hr hreg hG hGS (deriv U 0)
  intro z hz
  exact first_parameter_jet_matches_tangent hU _ v (hf z hz) (he z hz)
omit [Nontrivial E] in
theorem diagonal_tangent_contDiffOn_of_parameter_curve
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {U : ℝ → Rp.Hld.C2Holder (F := ℝ) hΩD α} (hU : ContDiffAt ℝ 2 U 0)
    {S : Set V} {G : V → E} (hG : ContDiffOn ℝ 2 G S) (hGS : MapsTo G S {x | r x ≤ 0})
    {f : V → ℝ} (v : V) (hf : ∀ z ∈ S, ContDiffAt ℝ 2 f z)
    (he : ∀ z (hz : z ∈ S),
      (fun t ↦ Rp.Hld.C2Holder.value (U t) ⟨G z,hGS hz⟩) =ᶠ[𝓝 0] fun t ↦ f (z + t • v)) :
    ContDiffOn ℝ 2 (fun z ↦ fderiv ℝ (fderiv ℝ f) z v v) S := by
  apply closed_tangent_contDiffOn_of_jet hr hreg hG hGS (deriv (deriv U) 0)
  intro z hz
  exact second_parameter_jet_matches_tangent hU _ v (hf z hz) (he z hz)
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem exists_common_contDiffOn_neighborhood {ι : Type*} [Fintype ι]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {x : E} {q : ℕ∞ω} (f : ι → E → F)
    (h : ∀ i, ∃ O : Set E, IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ q (f i) (S ∩ O)) :
    ∃ O : Set E, IsOpen O ∧ x ∈ O ∧ ∀ i, ContDiffOn ℝ q (f i) (S ∩ O) := by
  classical
  choose O hO hx hf using h
  refine ⟨⋂ i, O i, isOpen_iInter_of_finite hO, by simpa using hx, ?_⟩
  intro i
  exact (hf i).mono (fun y hy ↦ ⟨hy.1,mem_iInter.mp hy.2 i⟩)
theorem tangent_basis_sum {ι : Type*} [Fintype ι]
    (ℓ : E →L[ℝ] ℝ) (b : Basis ι ℝ ℓ.ker) (v : ℓ.ker) :
    (∑ i, b.repr v i • (b i : E)) = v := by
  have h := congrArg ℓ.ker.subtype (b.sum_repr v)
  simpa only [map_sum,map_smul,Submodule.subtype_apply] using h
theorem contDiffOn_tangents_of_basis {ι : Type*} [Fintype ι]
    (ℓ : E →L[ℝ] ℝ) (b : Basis ι ℝ ℓ.ker) {S : Set E} {q : ℕ∞ω}
    (f : E → ℝ) (hb : ∀ i, ContDiffOn ℝ q (constantDirectional f (b i)) S) :
    ∀ v, ℓ v = 0 → ContDiffOn ℝ q (constantDirectional f v) S := by
  classical
  intro v hv
  let w : ℓ.ker := ⟨v,hv⟩
  have he : constantDirectional f v = fun x ↦ ∑ i, b.repr w i * constantDirectional f (b i) x := by
    funext x
    change fderiv ℝ f x (w : E) = _
    rw [← tangent_basis_sum ℓ b w, map_sum]
    simp only [map_smul,smul_eq_mul,constantDirectional]
  rw [he]
  exact ContDiffOn.sum (fun i _ ↦ contDiffOn_const.mul (hb i))
theorem contDiffOn_bilinear_tangents_of_basis {ι : Type*} [Fintype ι]
    (ℓ : E →L[ℝ] ℝ) (b : Basis ι ℝ ℓ.ker) {S : Set E} {q : ℕ∞ω}
    (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hb : ∀ i j, ContDiffOn ℝ q (fun x ↦ B x (b i) (b j)) S) :
    ∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 → ContDiffOn ℝ q (fun x ↦ B x v w) S := by
  classical
  intro v hv w hw
  let v' : ℓ.ker := ⟨v,hv⟩
  let w' : ℓ.ker := ⟨w,hw⟩
  have he : (fun x ↦ B x v w) = fun x ↦
      ∑ i, ∑ j, b.repr v' i * (b.repr w' j * B x (b i) (b j)) := by
    funext x
    change B x (v' : E) (w' : E) = _
    conv_lhs => rw [← tangent_basis_sum ℓ b v', ← tangent_basis_sum ℓ b w']
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    ext i
    congr 1
    ext j
    ring
  rw [he]
  exact ContDiffOn.sum (fun i _ ↦ ContDiffOn.sum (fun j _ ↦
    contDiffOn_const.mul (contDiffOn_const.mul (hb i j))))
theorem contDiffOn_hessian_mixed_of_diagonals
    {S : Set E} {q : ℕ∞ω} {f : E → ℝ} (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (v w : E)
    (hv : ContDiffOn ℝ q (fun x ↦ fderiv ℝ (fderiv ℝ f) x v v) S)
    (hw : ContDiffOn ℝ q (fun x ↦ fderiv ℝ (fderiv ℝ f) x w w) S)
    (hs : ContDiffOn ℝ q (fun x ↦ fderiv ℝ (fderiv ℝ f) x (v+w) (v+w)) S) :
    ContDiffOn ℝ q (fun x ↦ fderiv ℝ (fderiv ℝ f) x v w) S := by
  have hc : ContDiffOn ℝ q (fun x ↦ (1/2 : ℝ) *
      ((fderiv ℝ (fderiv ℝ f) x (v+w) (v+w) - fderiv ℝ (fderiv ℝ f) x v v) -
        fderiv ℝ (fderiv ℝ f) x w w)) S := contDiffOn_const.mul ((hs.sub hv).sub hw)
  apply hc.congr
  intro x hx
  have hsym := ((hf x hx).isSymmSndFDerivAt (by norm_num)).eq v w
  simp only [map_add,add_apply]
  linarith
theorem contDiffOn_second_tangents_of_diagonal_basis {ι : Type*} [Fintype ι]
    (ℓ : E →L[ℝ] ℝ) (b : Basis ι ℝ ℓ.ker) {S : Set E} {q : ℕ∞ω}
    {f : E → ℝ} (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (hd : ∀ i, ContDiffOn ℝ q (fun x ↦ fderiv ℝ (fderiv ℝ f) x (b i) (b i)) S)
    (hs : ∀ i j, ContDiffOn ℝ q (fun x ↦ fderiv ℝ (fderiv ℝ f) x
      ((b i : E) + b j) ((b i : E) + b j)) S) :
    ∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 →
      ContDiffOn ℝ q (constantDirectional (constantDirectional f v) w) S := by
  have hb (i j : ι) : ContDiffOn ℝ q (fun x ↦ fderiv ℝ (fderiv ℝ f) x (b i) (b j)) S :=
    contDiffOn_hessian_mixed_of_diagonals hf (b i) (b j) (hd i) (hd j) (hs i j)
  intro v hv w hw
  apply (contDiffOn_bilinear_tangents_of_basis ℓ b (fderiv ℝ (fderiv ℝ f)) hb w hw v hv).congr
  intro x hx
  exact fderiv_constantDirectional_apply (hf x hx) v w
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Rp.Dir
theorem scalar_clm_isInvertible (L : ℝ →L[ℝ] ℝ) (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  have he (t : ℝ) : L t = t * L 1 := by
    simpa only [smul_eq_mul, mul_one] using L.map_smul t (1 : ℝ)
  have hi : Function.Injective L := by
    intro a b hab
    rw [he a, he b] at hab
    exact mul_right_cancel₀ hL hab
  have hs : Function.Surjective L := by
    intro y
    refine ⟨y / L 1, ?_⟩
    rw [he, div_mul_cancel₀ _ hL]
  exact ⟨ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs), rfl⟩
variable {E Z H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local instance bootstrapFirstGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
local instance bootstrapFirstSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
local instance bootstrapSecondGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance bootstrapSecondSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
theorem fderiv_second_variable {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Q : P × X → Y} {p : P} {x : X} (hQ : DifferentiableAt ℝ Q (p,x)) :
    fderiv ℝ (fun y ↦ Q (p,y)) x =
      (fderiv ℝ Q (p,x)).comp (ContinuousLinearMap.inr ℝ P X) := by
  have hi : HasFDerivAt (fun y : X ↦ (p,y)) (ContinuousLinearMap.inr ℝ P X) x := by
    change HasFDerivAt (fun y : X ↦ (p,y))
      ((0 : X →L[ℝ] P).prod (ContinuousLinearMap.id ℝ X)) x
    simpa only [id_eq] using (hasFDerivAt_const p x).prodMk (hasFDerivAt_id x)
  exact (hQ.hasFDerivAt.comp x hi).fderiv
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Rp.Dir
variable {E Z H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
theorem contDiffWithinAt_of_continuous_implicit_equation
    (Q : Z × ℝ → ℝ) (b : E → Z) (u : E → ℝ) {S : Set E} {x : E} {q : ℕ∞ω}
    (hQ : ContDiffAt ℝ q Q (b x,u x)) (hq : q ≠ 0)
    (hD : ((fderiv ℝ Q (b x,u x)).comp (ContinuousLinearMap.inr ℝ Z ℝ)).IsInvertible)
    (hb : ContDiffWithinAt ℝ q b S x) (hu : ContinuousWithinAt u S x)
    (he : ∀ᶠ y in 𝓝[S] x, Q (b y,u y) = Q (b x,u x)) :
    ContDiffWithinAt ℝ q u S x := by
  let g : Z → ℝ := hQ.implicitFunction hq hD
  have hg : ContDiffAt ℝ q g (b x) := hQ.contDiffAt_implicitFunction hq hD
  have ht : Tendsto (fun y ↦ (b y,u y)) (𝓝[S] x) (𝓝 (b x,u x)) :=
    hb.continuousWithinAt.prodMk hu
  have hiff := ht.eventually (hQ.eventually_apply_eq_iff_implicitFunction hq hD)
  have heq : u =ᶠ[𝓝[S] x] (fun y ↦ g (b y)) := by
    filter_upwards [he,hiff] with y hy hiy
    exact (hiy.mp hy).symm
  apply (hg.comp_contDiffWithinAt x hb).congr_of_eventuallyEq heq
  exact (hQ.implicitFunction_apply_self hq hD).symm
theorem contDiffWithinAt_normal_component
    (F : Z × H → ℝ) (b : E → Z) (R : E → H) (N : H) (u : E → ℝ)
    {S : Set E} {x : E} {k : ℕ} (hk : 1 ≤ k)
    (hF : ContDiffAt ℝ k F (b x,R x + u x • N))
    (hb : ContDiffWithinAt ℝ k b S x) (hR : ContDiffWithinAt ℝ k R S x)
    (hu : ContinuousWithinAt u S x)
    (he : ∀ᶠ y in 𝓝[S] x, F (b y,R y + u y • N) = F (b x,R x + u x • N))
    (hell : fderiv ℝ F (b x,R x + u x • N) (0,N) ≠ 0) :
    ContDiffWithinAt ℝ k u S x := by
  let Q : (Z × H) × ℝ → ℝ := fun p ↦ F (p.1.1,p.1.2 + p.2 • N)
  have hQ : ContDiffAt ℝ k Q ((b x,R x),u x) := hF.comp ((b x,R x),u x)
    ((contDiffAt_fst.fst).prodMk
      (contDiffAt_fst.snd.add (contDiffAt_snd.smul contDiffAt_const)))
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hs : HasDerivAt (fun t : ℝ ↦ F (b x,R x + t • N))
      (fderiv ℝ F (b x,R x + u x • N) (0,N)) (u x) := by
    apply (hF.differentiableAt hk').hasFDerivAt.comp_hasDerivAt
    simpa only [one_smul,zero_add,Pi.add_apply,id_eq] using
      (hasDerivAt_const (u x) (b x)).prodMk
        ((hasDerivAt_const (u x) (R x)).add ((hasDerivAt_id (u x)).smul_const N))
  have hD : ((fderiv ℝ Q ((b x,R x),u x)).comp
      (ContinuousLinearMap.inr ℝ (Z × H) ℝ)).IsInvertible := by
    rw [← fderiv_second_variable (hQ.differentiableAt hk')]
    apply scalar_clm_isInvertible
    change fderiv ℝ (fun t : ℝ ↦ F (b x,R x + t • N)) (u x) 1 ≠ 0
    rw [hs.hasFDerivAt.fderiv]
    simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul] using hell
  exact contDiffWithinAt_of_continuous_implicit_equation Q (fun y ↦ (b y,R y)) u
    hQ hk' hD (hb.prodMk hR) hu he
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance closedNormalFirstGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
local instance closedNormalFirstSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
local instance closedNormalSecondGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance closedNormalSecondSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
omit [FiniteDimensional ℝ E] in
theorem contDiffOn_actual_fderiv {S : Set E} (hS : UniqueDiffOn ℝ S)
    {f : E → ℝ} {k : ℕ} (hf : ContDiffOn ℝ (k+1) f S)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ f x) :
    ContDiffOn ℝ k (fderiv ℝ f) S := by
  apply (hf.fderivWithin hS (by simp)).congr
  intro x hx
  exact (fderivWithin_eq_fderiv (hS x hx) (hd x hx)).symm
theorem contDiffOn_normalJetRemainder
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f : E → ℝ} {k : ℕ}
    (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (ht : ∀ v, ℓ v = 0 → ContDiffOn ℝ (k+1) (constantDirectional f v) S) :
    ContDiffOn ℝ k (normalJetRemainder ℓ ν f) S := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  have hv : ℓ (v - ℓ v • ν) = 0 := by simp [hν]
  have hw : ℓ (w - ℓ w • ν) = 0 := by simp [hν]
  have hd (a : E) (x : E) (hx : x ∈ S) :
      DifferentiableAt ℝ (constantDirectional f a) x :=
    ((hf x hx).fderiv_right (m := 1) (by norm_num) |>.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have ha : ContDiffOn ℝ k (fun y ↦ fderiv ℝ (constantDirectional f (v - ℓ v • ν)) y w) S :=
    (contDiffOn_actual_fderiv hS (ht _ hv) (hd _)).clm_apply contDiffOn_const
  have hb : ContDiffOn ℝ k (fun y ↦ fderiv ℝ (constantDirectional f (w - ℓ w • ν)) y ν) S :=
    (contDiffOn_actual_fderiv hS (ht _ hw) (hd _)).clm_apply contDiffOn_const
  apply (ha.add (contDiffOn_const.mul hb)).congr
  intro y hy
  rw [normalJetRemainder_apply, fderiv_constantDirectional_apply (hf y hy),
    fderiv_constantDirectional_apply (hf y hy),
    ((hf y hy).isSymmSndFDerivAt (by norm_num)).eq (v - ℓ v • ν) w]
theorem contDiffOn_of_nonlinear_equation_and_tangents
    (F : (E × (E →L[ℝ] ℝ)) × (E →L[ℝ] E →L[ℝ] ℝ) → ℝ)
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f : E → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hf : ContDiffOn ℝ (k+1) f S) (hf2 : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (ht : ∀ v, ℓ v = 0 → ContDiffOn ℝ (k+1) (constantDirectional f v) S)
    (hF : ∀ x ∈ S, ContDiffAt ℝ k F ((x,fderiv ℝ f x),fderiv ℝ (fderiv ℝ f) x))
    (he : ∀ x ∈ S, F ((x,fderiv ℝ f x),fderiv ℝ (fderiv ℝ f) x) = 0)
    (hell : ∀ x ∈ S, fderiv ℝ F ((x,fderiv ℝ f x),fderiv ℝ (fderiv ℝ f) x)
      (0,ℓ.smulRight ℓ) ≠ 0) :
    ContDiffOn ℝ (k+2) f S := by
  let R := normalJetRemainder ℓ ν f
  let u : E → ℝ := fun y ↦ fderiv ℝ (fderiv ℝ f) y ν ν
  have hsplit (y : E) : R y + u y • ℓ.smulRight ℓ = fderiv ℝ (fderiv ℝ f) y := by
    dsimp [R,u,normalJetRemainder]
    exact sub_add_cancel _ _
  have hR : ContDiffOn ℝ k R S := contDiffOn_normalJetRemainder ℓ ν hν hS hf2 ht
  have hD : ContDiffOn ℝ k (fderiv ℝ f) S := contDiffOn_actual_fderiv hS hf
    (fun x hx ↦ (hf2 x hx).differentiableAt (by norm_num))
  have hu : ContDiffOn ℝ k u S := by
    intro x hx
    apply contDiffWithinAt_normal_component F (fun y ↦ (y,fderiv ℝ f y)) R (ℓ.smulRight ℓ) u hk
    · simpa only [hsplit] using hF x hx
    · exact contDiffWithinAt_id.prodMk (hD x hx)
    · exact hR x hx
    · exact ((((hf2 x hx).fderiv_right (m := 1) (by norm_num)).fderiv_right
        (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const).clm_apply
          continuousAt_const |>.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [hsplit,he y hy,he x hx]
    · simpa only [hsplit] using hell x hx
  have hH : ContDiffOn ℝ k (fderiv ℝ (fderiv ℝ f)) S :=
    (hR.add (hu.smul contDiffOn_const)).congr (fun y _ ↦ (hsplit y).symm)
  have hD' : ContDiffOn ℝ (k+1) (fderiv ℝ f) S :=
    contDiffOn_succ_of_derivative_field k hH (fun x hx ↦
      ((hf2 x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num) |>.hasFDerivAt.hasFDerivWithinAt)
  exact contDiffOn_succ_of_derivative_field (k+1) hD' (fun x hx ↦
    (hf2 x hx).differentiableAt (by norm_num) |>.hasFDerivAt.hasFDerivWithinAt)
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance linearizedFirstGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
local instance linearizedFirstSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
local instance linearizedSecondGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance linearizedSecondSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance linearizedThirdGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance linearizedThirdSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
public abbrev NonlinearJet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E × (E →L[ℝ] ℝ)) × (E →L[ℝ] E →L[ℝ] ℝ)
public def nonlinearTwoJet (f : E → ℝ) (x : E) : NonlinearJet E :=
  ((x,fderiv ℝ f x),fderiv ℝ (fderiv ℝ f) x)
theorem fderiv_constantDirectional_eq {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v : E) :
    fderiv ℝ (constantDirectional f v) x = fderiv ℝ (fderiv ℝ f) x v := by
  ext w
  rw [fderiv_constantDirectional_apply hf, (hf.isSymmSndFDerivAt (by norm_num)).eq]
theorem hessian_constantDirectional_eq {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 3 f x) (v : E) :
    fderiv ℝ (fderiv ℝ (constantDirectional f v)) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v := by
  have he : fderiv ℝ (constantDirectional f v) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fderiv ℝ f) y v := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact fderiv_constantDirectional_eq (hy.of_le (by norm_num)) v
  rw [he.fderiv_eq]
  have hH := ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hder := ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).hasFDerivAt.comp x hH.hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ f) y v) x = _ at hder
  rw [hder]
  ext w z
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L z)
    (((hf.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by norm_num)).eq w v)
theorem contDiff_nonlinearTwoJet {f : E → ℝ} {k : ℕ} (hf : ContDiff ℝ (k+2) f) :
    ContDiff ℝ k (nonlinearTwoJet f) := by
  exact (contDiff_id.prodMk (hf.fderiv_right (m := k) (by exact_mod_cast (by omega : k+1 ≤ k+2)))).prodMk
    ((hf.fderiv_right (m := k+1) (by norm_cast)).fderiv_right (m := k) (by norm_cast))
theorem fderiv_nonlinearTwoJet_apply {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 3 f x) (v : E) :
    fderiv ℝ (nonlinearTwoJet f) x v =
      ((v,fderiv ℝ (constantDirectional f v) x),
        fderiv ℝ (fderiv ℝ (constantDirectional f v)) x) := by
  have hD := (hf.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hH := ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he := (((hasFDerivAt_id x).prodMk hD.hasFDerivAt).prodMk hH.hasFDerivAt).fderiv
  simp only [id_eq] at he
  change fderiv ℝ (fun y ↦ ((y,fderiv ℝ f y),fderiv ℝ (fderiv ℝ f) y)) x v = _
  rw [he, fderiv_constantDirectional_eq (hf.of_le (by norm_num)), hessian_constantDirectional_eq hf]
  rfl
public def differentiatedResidual (F : NonlinearJet E → ℝ) (f : E → ℝ) (v : E)
    (p : NonlinearJet E) : ℝ :=
  fderiv ℝ F (nonlinearTwoJet f p.1.1) ((v,p.1.2),p.2)
theorem contDiff_differentiatedResidual {F : NonlinearJet E → ℝ} {f : E → ℝ}
    (hF : ContDiff ℝ 2 F) (hf : ContDiff ℝ 3 f) (v : E) :
    ContDiff ℝ 1 (differentiatedResidual F f v) := by
  have hJ : ContDiff ℝ 1 (nonlinearTwoJet f) := contDiff_nonlinearTwoJet hf
  exact ((hF.fderiv_right (m := 1) (by norm_num)).comp
    (hJ.comp contDiff_fst.fst)).clm_apply
      ((contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd)
theorem differentiatedResidual_equation {F : NonlinearJet E → ℝ} {f : E → ℝ}
    (hF : ContDiff ℝ 2 F) (hf : ContDiff ℝ 3 f)
    {S : Set E} (hS : UniqueDiffOn ℝ S)
    (he : ∀ x ∈ S, F (nonlinearTwoJet f x) = 0)
    (v : E) {x : E} (hx : x ∈ S) :
    differentiatedResidual F f v (nonlinearTwoJet (constantDirectional f v) x) = 0 := by
  have hJ : DifferentiableAt ℝ (nonlinearTwoJet f) x :=
    (contDiff_nonlinearTwoJet (k := 1) hf).differentiable (by norm_num) x
  have hd := (hF.differentiable (by norm_num) (nonlinearTwoJet f x)).hasFDerivAt.comp x hJ.hasFDerivAt
  have hz : HasFDerivWithinAt (fun y ↦ F (nonlinearTwoJet f y)) 0 S x :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).hasFDerivWithinAt.congr' he hx
  have hdw : HasFDerivWithinAt (fun y ↦ F (nonlinearTwoJet f y))
      ((fderiv ℝ F (nonlinearTwoJet f x)).comp (fderiv ℝ (nonlinearTwoJet f) x)) S x :=
    hd.hasFDerivWithinAt
  have heD := (hdw.fderivWithin (hS x hx)).symm.trans (hz.fderivWithin (hS x hx))
  have heval := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) heD
  change fderiv ℝ F (nonlinearTwoJet f x) (fderiv ℝ (nonlinearTwoJet f) x v) = 0 at heval
  rw [fderiv_nonlinearTwoJet_apply hf.contDiffAt] at heval
  exact heval
theorem differentiatedResidual_normal_symbol {F : NonlinearJet E → ℝ} {f : E → ℝ}
    (hF : ContDiff ℝ 2 F) (hf : ContDiff ℝ 3 f)
    (v : E) (p : NonlinearJet E) (N : E →L[ℝ] E →L[ℝ] ℝ) :
    fderiv ℝ (differentiatedResidual F f v) p (0,N) =
      fderiv ℝ F (nonlinearTwoJet f p.1.1) (0,N) := by
  have hd := (contDiff_differentiatedResidual hF hf v).differentiable (by norm_num) p
  rw [← deriv_affine_line (0,N) hd]
  have he : (fun t : ℝ ↦ differentiatedResidual F f v (p + t • (0,N))) =
      fun t ↦ differentiatedResidual F f v p +
        t * fderiv ℝ F (nonlinearTwoJet f p.1.1) (0,N) := by
    funext t
    have hpath : p + t • (0,N) = ((p.1.1,p.1.2),p.2 + t • N) := by
      change (p.1 + t • 0,p.2 + t • N) = _
      simp
    rw [hpath]
    dsimp only [differentiatedResidual]
    have hp : ((v,p.1.2),p.2 + t • N) = ((v,p.1.2),p.2) + t • (0,N) := by simp
    rw [hp, map_add, map_smul, smul_eq_mul]
  rw [he]
  simpa only [one_mul,id_eq] using (((hasDerivAt_id (0 : ℝ)).mul_const
    (fderiv ℝ F (nonlinearTwoJet f p.1.1) (0,N))).const_add
      (differentiatedResidual F f v p)).deriv
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance roughFourthBootstrapFirstGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
local instance roughFourthBootstrapFirstSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
local instance roughFourthBootstrapSecondGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance roughFourthBootstrapSecondSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
theorem contDiffOn_four_of_second_tangents
    (F : NonlinearJet E → ℝ) (hF : ContDiff ℝ 2 F)
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    (ht : ∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 →
      ContDiffOn ℝ 2 (constantDirectional (constantDirectional f v) w) S)
    (he : ∀ x ∈ S, F (nonlinearTwoJet f x) = 0)
    (hell : ∀ x ∈ S, fderiv ℝ F (nonlinearTwoJet f x) (0,ℓ.smulRight ℓ) ≠ 0) :
    ContDiffOn ℝ 4 f S := by
  have ht3 (v : E) (hv : ℓ v = 0) : ContDiffOn ℝ 3 (constantDirectional f v) S := by
    have hg : ContDiff ℝ 2 (constantDirectional f v) :=
      (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
    apply contDiffOn_of_nonlinear_equation_and_tangents
      (differentiatedResidual F f v) ℓ ν hν hS (k := 1) (by norm_num)
      hg.contDiffOn (fun x _ ↦ hg.contDiffAt) (ht v hv)
    · intro x hx
      exact (contDiff_differentiatedResidual hF hf v).contDiffAt
    · exact fun x hx ↦ differentiatedResidual_equation hF hf hS he v hx
    · intro x hx
      rw [differentiatedResidual_normal_symbol hF hf]
      exact hell x hx
  exact contDiffOn_of_nonlinear_equation_and_tangents F ℓ ν hν hS
    (k := 2) (by norm_num) hf.contDiffOn (fun x _ ↦ hf.contDiffAt.of_le (by norm_num))
    ht3 (fun x _ ↦ hF.contDiffAt) he hell
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Rp.Dir
theorem eqOn_fderiv_of_uniqueDiff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f g : E → F} (he : EqOn g f S)
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f x) (hg : ∀ x ∈ S, DifferentiableAt ℝ g x) :
    EqOn (fderiv ℝ g) (fderiv ℝ f) S := by
  intro x hx
  rw [← fderivWithin_eq_fderiv (hS x hx) (hg x hx),
    fderivWithin_congr' he hx, fderivWithin_eq_fderiv (hS x hx) (hf x hx)]
variable {m : ℕ}
local instance halfballBootstrapFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance halfballBootstrapFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance halfballBootstrapSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance halfballBootstrapSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem exists_C4_halfball_representative
    (F : NonlinearJet (EuclideanSpace ℝ (Fin m)) → ℝ) (hF : ContDiff ℝ 2 F)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1) {R : ℝ} (hR : 0 < R)
    {f : (EuclideanSpace ℝ (Fin m)) → ℝ} (hf : ContDiff ℝ 2 f)
    (ht : ∀ v, ℓ v = 0 → ContDiffOn ℝ 2 (constantDirectional f v) ({x | 0 ≤ ℓ x} ∩ ball 0 R))
    (htt : ∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 →
      ContDiffOn ℝ 2 (constantDirectional (constantDirectional f v) w)
        ({x | 0 ≤ ℓ x} ∩ ball 0 R))
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), F (nonlinearTwoJet f x) = 0)
    (hell : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      fderiv ℝ F (nonlinearTwoJet f x) (0,ℓ.smulRight ℓ) ≠ 0) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 g ∧
      EqOn g f ({x | 0 ≤ ℓ x} ∩ closedBall 0 (R/4)) := by
  let S : Set (EuclideanSpace ℝ (Fin m)) := {x | 0 ≤ ℓ x} ∩ ball 0 R
  have hS : UniqueDiffOn ℝ S :=
    (OAI.Analysis.Calculus.FiniteExtension.uniqueDiffOn_positive_halfspace ℓ ν hν).inter isOpen_ball
  have hf3 : ContDiffOn ℝ 3 f S :=
    contDiffOn_of_nonlinear_equation_and_tangents F ℓ ν hν hS (k := 1) (by norm_num)
      hf.contDiffOn (fun x _ ↦ hf.contDiffAt) ht
      (fun x _ ↦ (hF.of_le (by norm_num)).contDiffAt) he hell
  obtain ⟨g,hg,hgf⟩ := OAI.Analysis.Calculus.FiniteExtension.exists_contDiff_extension_halfball ℓ ν hν hR f hf3
  let T : Set (EuclideanSpace ℝ (Fin m)) := {x | 0 ≤ ℓ x} ∩ ball 0 (R/2)
  have hT : UniqueDiffOn ℝ T :=
    (OAI.Analysis.Calculus.FiniteExtension.uniqueDiffOn_positive_halfspace ℓ ν hν).inter isOpen_ball
  have hTS : T ⊆ S := fun x hx ↦ ⟨hx.1, ball_subset_ball (by linarith) hx.2⟩
  have he0 : EqOn g f T := fun x hx ↦ hgf ⟨hx.1,ball_subset_closedBall hx.2⟩
  have he1 : EqOn (fderiv ℝ g) (fderiv ℝ f) T := eqOn_fderiv_of_uniqueDiff hT he0
    (fun x _ ↦ hf.differentiable (by norm_num) x)
    (fun x _ ↦ hg.differentiable (by norm_num) x)
  have he2 : EqOn (fderiv ℝ (fderiv ℝ g)) (fderiv ℝ (fderiv ℝ f)) T :=
    eqOn_fderiv_of_uniqueDiff hT he1
      (fun x _ ↦ (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
      (fun x _ ↦ (hg.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) x)
  have hjet (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ T) : nonlinearTwoJet g x = nonlinearTwoJet f x := by
    simp only [nonlinearTwoJet,he1 hx,he2 hx]
  have ht2 (v : (EuclideanSpace ℝ (Fin m))) (hv : ℓ v = 0) (w : (EuclideanSpace ℝ (Fin m))) (hw : ℓ w = 0) :
      ContDiffOn ℝ 2 (constantDirectional (constantDirectional g v) w) T := by
    apply ((htt v hv w hw).mono hTS).congr
    intro x hx
    change fderiv ℝ (constantDirectional g v) x w = fderiv ℝ (constantDirectional f v) x w
    rw [fderiv_constantDirectional_apply (hg.contDiffAt.of_le (by norm_num)),
      fderiv_constantDirectional_apply hf.contDiffAt,he2 hx]
  have hg4 : ContDiffOn ℝ 4 g T := contDiffOn_four_of_second_tangents F hF ℓ ν hν hT hg ht2
    (fun x hx ↦ by rw [hjet x hx]; exact he x (hTS hx))
    (fun x hx ↦ by rw [hjet x hx]; exact hell x (hTS hx))
  obtain ⟨u,hu,hug⟩ := OAI.Analysis.Calculus.FiniteExtension.exists_contDiff_extension_halfball ℓ ν hν
    (half_pos hR) g hg4
  refine ⟨u,hu,?_⟩
  intro x hx
  have hhalf : R/2/2 = R/4 := by ring
  rw [hug ⟨hx.1,by simpa only [hhalf] using hx.2⟩]
  exact hgf ⟨hx.1,closedBall_subset_closedBall (by linarith) hx.2⟩
end Rp.Dir
end
end
section
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Sch
open Rp.Hld Rp.Dir Rp.Quat Rp.Moore
theorem second_fderiv_add_at
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fderiv ℝ (fun y => f y+g y)) x =
      fderiv ℝ (fderiv ℝ f) x+fderiv ℝ (fderiv ℝ g) x := by
  have he : fderiv ℝ (fun y => f y+g y) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ f y+fderiv ℝ g y) := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with y hfy hgy
    simpa only [Pi.add_apply] using! fderiv_add
      (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  exact he.fderiv_eq.trans
    (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.add
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
variable {n : ℕ} {X : Type*} [MetricSpace X] {α : ℝ}
local instance backgroundDualGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance backgroundDualSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance backgroundEndGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance backgroundEndSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance backgroundSecondGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance backgroundSecondSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance backgroundMapGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance backgroundMapSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
end Rp.Sch
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace Rp.Dir
open Rp.Quat Rp.Moore
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance residualFirstGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
local instance residualFirstSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
local instance residualSecondGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance
local instance residualSecondSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance
public def mooreChartMatrix (Bg : ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) (J : (CoordinateSpace n 4) →L[ℝ] E) (T : ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E))
    (p : E →L[ℝ] ℝ) (B : (E →L[ℝ] E →L[ℝ] ℝ)) : Matrix (Fin n) (Fin n) Q :=
  Rp.Quat.hessianMap Rp.Quat.fourSlots (fun i j ↦
    Bg (coordinateVector i) (coordinateVector j) +
      (B (J (coordinateVector i)) (J (coordinateVector j)) +
        p (T (coordinateVector i) (coordinateVector j))))
public def mooreChartResidual (Bg : E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) (J : E → (CoordinateSpace n 4) →L[ℝ] E)
    (T : E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)) (load : E → ℝ) (p : NonlinearJet E) : ℝ :=
  Rp.Moore.mooreDet n (mooreChartMatrix (Bg p.1.1) (J p.1.1) (T p.1.1) p.1.2 p.2) - load p.1.1
theorem contDiff_mooreChartResidual {k : ℕ∞ω}
    {Bg : E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)} {J : E → (CoordinateSpace n 4) →L[ℝ] E} {T : E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)} {load : E → ℝ}
    (hBg : ContDiff ℝ k Bg) (hJ : ContDiff ℝ k J) (hT : ContDiff ℝ k T)
    (hl : ContDiff ℝ k load) : ContDiff ℝ k (mooreChartResidual Bg J T load) := by
  let M : NonlinearJet E → Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ := fun p i j ↦
    Bg p.1.1 (coordinateVector i) (coordinateVector j) +
      (p.2 (J p.1.1 (coordinateVector i)) (J p.1.1 (coordinateVector j)) +
        p.1.2 (T p.1.1 (coordinateVector i) (coordinateVector j)))
  have hM : ContDiff ℝ k M := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    have hx : ContDiff ℝ k (fun p : NonlinearJet E ↦ p.1.1) := contDiff_fst.fst
    have hBg' := hBg.comp hx
    have hJ' := hJ.comp hx
    have hT' := hT.comp hx
    exact ((hBg'.clm_apply contDiff_const).clm_apply contDiff_const).add
      (((contDiff_snd.clm_apply (hJ'.clm_apply contDiff_const)).clm_apply
        (hJ'.clm_apply contDiff_const)).add
          (contDiff_fst.snd.clm_apply ((hT'.clm_apply contDiff_const).clm_apply contDiff_const)))
  exact ((Rp.Moore.contDiff_mooreDet n k).comp ((hessianMatrixCLM Rp.Quat.fourSlots).contDiff.comp hM)).sub
    (hl.comp contDiff_fst.fst)
theorem mooreChartMatrix_normal_add (Bg : ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) (J : (CoordinateSpace n 4) →L[ℝ] E) (T : ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E))
    (p : E →L[ℝ] ℝ) (B : (E →L[ℝ] E →L[ℝ] ℝ)) (ℓ : E →L[ℝ] ℝ) (t : ℝ) :
    mooreChartMatrix Bg J T p (B + t • ℓ.smulRight ℓ) =
      mooreChartMatrix Bg J T p B + t • Rp.Quat.hessianMap Rp.Quat.fourSlots
        (fun i j ↦ ℓ (J (coordinateVector i)) * ℓ (J (coordinateVector j))) := by
  let A : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ := fun i j ↦
    Bg (coordinateVector i) (coordinateVector j) +
      (B (J (coordinateVector i)) (J (coordinateVector j)) +
        p (T (coordinateVector i) (coordinateVector j)))
  let D : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ := fun i j ↦
    ℓ (J (coordinateVector i)) * ℓ (J (coordinateVector j))
  have he : (fun i j ↦ Bg (coordinateVector i) (coordinateVector j) +
      ((B + t • ℓ.smulRight ℓ) (J (coordinateVector i)) (J (coordinateVector j)) +
        p (T (coordinateVector i) (coordinateVector j))) :
      Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) = A + t • D := by
    ext i j
    change Bg (coordinateVector i) (coordinateVector j) +
      ((B + t • ℓ.smulRight ℓ) (J (coordinateVector i)) (J (coordinateVector j)) +
        p (T (coordinateVector i) (coordinateVector j))) = A i j + t * D i j
    dsimp only [A,D]
    simp only [add_apply,smul_apply,
      ContinuousLinearMap.smulRight_apply,smul_eq_mul]
    ring
  have hh := congrArg (hessianMatrixCLM Rp.Quat.fourSlots) he
  rw [map_add,map_smul] at hh
  exact hh
theorem mooreChartResidual_normal_symbol
    {Bg : E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)} {J : E → (CoordinateSpace n 4) →L[ℝ] E} {T : E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)} {load : E → ℝ}
    (p : NonlinearJet E) (ℓ : E →L[ℝ] ℝ)
    (hd : DifferentiableAt ℝ (mooreChartResidual Bg J T load) p) :
    fderiv ℝ (mooreChartResidual Bg J T load) p (0,ℓ.smulRight ℓ) =
      Rp.Moore.mooreDifferential n (mooreChartMatrix (Bg p.1.1) (J p.1.1) (T p.1.1) p.1.2 p.2)
        (Rp.Quat.hessianMap Rp.Quat.fourSlots
          (fun i j ↦ ℓ (J p.1.1 (coordinateVector i)) * ℓ (J p.1.1 (coordinateVector j)))) := by
  let A := mooreChartMatrix (Bg p.1.1) (J p.1.1) (T p.1.1) p.1.2 p.2
  let D := Rp.Quat.hessianMap Rp.Quat.fourSlots
    (fun i j ↦ ℓ (J p.1.1 (coordinateVector i)) * ℓ (J p.1.1 (coordinateVector j)))
  rw [← deriv_affine_line (0,ℓ.smulRight ℓ) hd]
  have he : (fun t : ℝ ↦ mooreChartResidual Bg J T load (p + t • (0,ℓ.smulRight ℓ))) =
      fun t ↦ Rp.Moore.mooreDet n (A + t • D) - load p.1.1 := by
    funext t
    have hpath : p + t • (0,ℓ.smulRight ℓ) = ((p.1.1,p.1.2),p.2 + t • ℓ.smulRight ℓ) := by
      change (p.1 + t • 0,p.2 + t • ℓ.smulRight ℓ) = _
      simp
    rw [hpath]
    exact congrArg (fun A ↦ Rp.Moore.mooreDet n A - load p.1.1)
      (mooreChartMatrix_normal_add _ _ _ _ _ _ _)
  rw [he]
  have hentry (i j : Fin n) : HasDerivAt (fun t : ℝ ↦ (A + t • D) i j) (D i j) 0 := by
    simpa only [Matrix.add_apply, Matrix.smul_apply, id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (D i j)).const_add (A i j)
  have hdet := Rp.Moore.hasDerivAt_mooreDet_path n (fun t : ℝ ↦ A + t • D) D 0 hentry
  simpa only [zero_smul,add_zero] using (hdet.sub_const (load p.1.1)).deriv
theorem covector_coordinate_nonzero (L : (CoordinateSpace n 4) →L[ℝ] ℝ) (hL : L ≠ 0) :
    (fun i : Fin n × Fin 4 ↦ L (coordinateVector i)) ≠ 0 := by
  intro he
  apply hL
  ext x
  have hx : (∑ i, x i • coordinateVector i) = x := by
    simpa [coordinateVector] using (EuclideanSpace.basisFun (Fin n × Fin 4) ℝ).sum_repr x
  rw [← hx, map_sum]
  simp only [map_smul, zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hi := congrFun he i
  simp only [Pi.zero_apply,hi,smul_zero]
theorem mooreChartResidual_normal_pos
    {Bg : E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)} {J : E → (CoordinateSpace n 4) →L[ℝ] E} {T : E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)} {load : E → ℝ}
    (p : NonlinearJet E) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hJ : Function.Surjective (J p.1.1))
    (hA : (Rp.Moore.complexify (mooreChartMatrix (Bg p.1.1) (J p.1.1) (T p.1.1) p.1.2 p.2)).PosDef)
    (hd : DifferentiableAt ℝ (mooreChartResidual Bg J T load) p) :
    0 < fderiv ℝ (mooreChartResidual Bg J T load) p (0,ℓ.smulRight ℓ) := by
  rw [mooreChartResidual_normal_symbol p ℓ hd]
  let A := mooreChartMatrix (Bg p.1.1) (J p.1.1) (T p.1.1) p.1.2 p.2
  obtain ⟨C,hAC,hCA⟩ := Rp.Moore.exists_quaternion_inverse_of_complexify_posDef A hA
  apply moore_fourSlot_principalSymbol_pos A C hA hAC hCA (Rp.Moore.mooreDet_pos_of_complexify_posDef A hA)
  apply covector_coordinate_nonzero (ℓ.comp (J p.1.1))
  intro hz
  apply hℓ
  ext y
  obtain ⟨x,rfl⟩ := hJ y
  exact congrArg (fun L : (CoordinateSpace n 4) →L[ℝ] ℝ ↦ L x) hz
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace Rp.Dir
open Rp.Quat Rp.Moore
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance mooreChartFirstGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
local instance mooreChartFirstSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
local instance mooreChartSecondGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance
local instance mooreChartSecondSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance
theorem mooreChartMatrix_eq_quaternionHessian
    {u₀ : (CoordinateSpace n 4) → ℝ} {u : E → ℝ} {P : (CoordinateSpace n 4) → E} {x : (CoordinateSpace n 4)}
    (h₀ : ContDiffAt ℝ 2 u₀ x) (hu : ContDiffAt ℝ 2 u (P x))
    (hP : ContDiffAt ℝ 2 P x) :
    mooreChartMatrix (fderiv ℝ (fderiv ℝ u₀) x) (fderiv ℝ P x)
      (fderiv ℝ (fderiv ℝ P) x) (fderiv ℝ u (P x)) (fderiv ℝ (fderiv ℝ u) (P x)) =
    quaternionHessian Rp.Quat.fourSlots (fun y ↦ u₀ y + u (P y)) x := by
  unfold mooreChartMatrix quaternionHessian realHessian
  congr 1
  funext i j
  have hadd := Rp.Sch.second_fderiv_add_at h₀ (hu.comp x hP)
  simp only [Function.comp_def] at hadd
  rw [hadd]
  simp only [add_apply]
  congr 1
  exact (Rp.Ell.second_fderiv_comp hu hP (coordinateVector i) (coordinateVector j)).symm
theorem fderiv_left_inverse_surjective
    {G : E → (CoordinateSpace n 4)} {P : (CoordinateSpace n 4) → E} {x : E}
    (hG : DifferentiableAt ℝ G x) (hP : DifferentiableAt ℝ P (G x))
    (hi : (fun y ↦ P (G y)) =ᶠ[𝓝 x] id) :
    Function.Surjective (fderiv ℝ P (G x)) := by
  have he : (fderiv ℝ P (G x)).comp (fderiv ℝ G x) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp x hP hG]
    simpa only [Function.comp_def,fderiv_id] using hi.fderiv_eq (𝕜 := ℝ)
  intro y
  refine ⟨fderiv ℝ G x y,?_⟩
  exact congrArg (fun L : E →L[ℝ] E ↦ L y) he
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace Rp.Dir
open Rp.Quat Rp.Moore
variable {m n : ℕ}
local instance mooreBootstrapFirstGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
local instance mooreBootstrapFirstSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
local instance mooreBootstrapSecondGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance
local instance mooreBootstrapSecondSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance
theorem exists_C4_halfball_moore_representative
    (Bg : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) (J : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (T : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (load : (EuclideanSpace ℝ (Fin m)) → ℝ)
    (hBg : ContDiff ℝ 2 Bg) (hJ : ContDiff ℝ 2 J) (hT : ContDiff ℝ 2 T)
    (hl : ContDiff ℝ 2 load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1) {R : ℝ} (hR : 0 < R)
    {f : (EuclideanSpace ℝ (Fin m)) → ℝ} (hf : ContDiff ℝ 2 f)
    (ht : ∀ v, ℓ v = 0 → ContDiffOn ℝ 2 (constantDirectional f v) ({x | 0 ≤ ℓ x} ∩ ball 0 R))
    (htt : ∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 →
      ContDiffOn ℝ 2 (constantDirectional (constantDirectional f v) w)
        ({x | 0 ≤ ℓ x} ∩ ball 0 R))
    (honto : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), Function.Surjective (J x))
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      (Rp.Moore.complexify (mooreChartMatrix (Bg x) (J x) (T x) (fderiv ℝ f x)
        (fderiv ℝ (fderiv ℝ f) x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      Rp.Moore.mooreDet n (mooreChartMatrix (Bg x) (J x) (T x) (fderiv ℝ f x)
        (fderiv ℝ (fderiv ℝ f) x)) = load x) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 g ∧
      EqOn g f ({x | 0 ≤ ℓ x} ∩ closedBall 0 (R/4)) := by
  have hF := contDiff_mooreChartResidual hBg hJ hT hl
  apply exists_C4_halfball_representative (mooreChartResidual Bg J T load) hF ℓ ν hν hR hf ht htt
  · intro x hx
    exact sub_eq_zero.mpr (he x hx)
  · intro x hx
    have hℓ : ℓ ≠ 0 := by
      intro hz
      simp [hz] at hν
    exact (mooreChartResidual_normal_pos (nonlinearTwoJet f x) ℓ hℓ (honto x hx)
      (hpos x hx) (hF.differentiable (by norm_num) _)).ne'
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace Rp.Dir
open Rp.Quat Rp.Moore
variable {m n : ℕ}
local instance physicalBootstrapFirstGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
local instance physicalBootstrapFirstSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
local instance physicalBootstrapSecondGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance
local instance physicalBootstrapSecondSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance
theorem mooreChartMatrix_of_local_inverse
    {ψ : (CoordinateSpace n 4) → ℝ} {G : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4)} {P : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin m))} {x : (EuclideanSpace ℝ (Fin m))}
    (hψ : ContDiffAt ℝ 2 ψ (G x)) (hG : ContDiffAt ℝ 2 G x)
    (hP : ContDiffAt ℝ 2 P (G x)) (hPG : P (G x) = x)
    (hGP : (fun y ↦ G (P y)) =ᶠ[𝓝 (G x)] id) :
    mooreChartMatrix 0 (fderiv ℝ P (G x)) (fderiv ℝ (fderiv ℝ P) (G x))
      (fderiv ℝ (ψ ∘ G) x) (fderiv ℝ (fderiv ℝ (ψ ∘ G)) x) =
        quaternionHessian Rp.Quat.fourSlots ψ (G x) := by
  have hf : ContDiffAt ℝ 2 (ψ ∘ G) (P (G x)) := by
    rw [hPG]
    exact hψ.comp x hG
  have hmat := mooreChartMatrix_eq_quaternionHessian
    (u₀ := fun _ : (CoordinateSpace n 4) ↦ (0 : ℝ)) contDiffAt_const hf hP
  have hz : fderiv ℝ (fderiv ℝ (fun _ : (CoordinateSpace n 4) ↦ (0 : ℝ))) (G x) = 0 := by
    simp
  rw [hz,hPG] at hmat
  refine hmat.trans (quaternionHessian_congr_germ Rp.Quat.fourSlots ?_)
  filter_upwards [hGP] with y hy
  change 0 + ψ (G (P y)) = ψ y
  simp only [zero_add,hy,id_eq]
theorem exists_C4_moore_chart_representative
    {ψ : (CoordinateSpace n 4) → ℝ} (hψ : ContDiff ℝ 2 ψ) (G : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4)) (P : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin m)))
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1) {R : ℝ} (hR : 0 < R)
    (hPG : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ P (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ G (P y)) =ᶠ[𝓝 (G x)] id)
    (ht : ∀ v, ℓ v = 0 → ContDiffOn ℝ 2 (constantDirectional (ψ ∘ G) v)
      ({x | 0 ≤ ℓ x} ∩ ball 0 R))
    (htt : ∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 →
      ContDiffOn ℝ 2 (constantDirectional (constantDirectional (ψ ∘ G) v) w)
        ({x | 0 ≤ ℓ x} ∩ ball 0 R))
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ (G x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ (G x)) = load (G x)) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 g ∧
      EqOn g (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ closedBall 0 (R/4)) := by
  let J : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m)) := fun x ↦ fderiv ℝ P (G x)
  let T : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m)) := fun x ↦ fderiv ℝ (fderiv ℝ P) (G x)
  have hJ : ContDiff ℝ 2 J := ((hP.of_le (show (3 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).fderiv_right (m := 2) (by norm_num)).comp (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
  have hT : ContDiff ℝ 2 T := (((hP.of_le (show (4 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).fderiv_right (m := 3) (by norm_num)).fderiv_right
    (m := 2) (by norm_num)).comp (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
  have hm (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R)) :
      mooreChartMatrix 0 (J x) (T x) (fderiv ℝ (ψ ∘ G) x)
        (fderiv ℝ (fderiv ℝ (ψ ∘ G)) x) = quaternionHessian Rp.Quat.fourSlots ψ (G x) :=
    mooreChartMatrix_of_local_inverse hψ.contDiffAt (hG.contDiffAt.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      (hP.contDiffAt.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hPG x hx).eq_of_nhds (hGP x hx)
  apply exists_C4_halfball_moore_representative (fun _ ↦ 0) J T (load ∘ G)
    contDiff_const hJ hT ((hl.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).comp (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))))
    ℓ ν hν hR (hψ.comp (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))) ht htt
  · intro x hx
    exact fderiv_left_inverse_surjective (hG.differentiable (by simp) x)
      (hP.differentiable (by simp) (G x)) (hPG x hx)
  · intro x hx
    rw [hm x hx]
    exact hpos x hx
  · intro x hx
    rw [hm x hx]
    exact he x hx
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem exists_common_tangent_neighborhood
    {ι : Type*} [Fintype ι] (ℓ : E →L[ℝ] ℝ) (b : Basis ι ℝ ℓ.ker)
    {S : Set E} {a : E} {f : E → ℝ} (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (hlocal : ∀ v, ℓ v = 0 → ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      ContDiffOn ℝ 2 (constantDirectional f v) (S ∩ O) ∧
      ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ f) x v v) (S ∩ O)) :
    ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      (∀ v, ℓ v = 0 → ContDiffOn ℝ 2 (constantDirectional f v) (S ∩ O)) ∧
      (∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 →
        ContDiffOn ℝ 2 (constantDirectional (constantDirectional f v) w) (S ∩ O)) := by
  classical
  obtain ⟨O₁,hO₁,ha₁,h₁⟩ := exists_common_contDiffOn_neighborhood
    (S := S) (x := a) (fun i : ι ↦ constantDirectional f (b i)) (by
      intro i
      obtain ⟨O,hO,ha,hfirst,hsecond⟩ := hlocal (b i) (b i).property
      exact ⟨O,hO,ha,hfirst⟩)
  obtain ⟨O₂,hO₂,ha₂,h₂⟩ := exists_common_contDiffOn_neighborhood
    (S := S) (x := a) (fun i : ι ↦ fun x ↦ fderiv ℝ (fderiv ℝ f) x (b i) (b i)) (by
      intro i
      obtain ⟨O,hO,ha,hfirst,hsecond⟩ := hlocal (b i) (b i).property
      exact ⟨O,hO,ha,hsecond⟩)
  obtain ⟨O₃,hO₃,ha₃,h₃⟩ := exists_common_contDiffOn_neighborhood
    (S := S) (x := a) (fun ij : ι × ι ↦ fun x ↦
      fderiv ℝ (fderiv ℝ f) x ((b ij.1 : E) + b ij.2) ((b ij.1 : E) + b ij.2)) (by
      intro ij
      have hz : ℓ ((b ij.1 : E) + b ij.2) = 0 := by
        have hleft : ℓ (b ij.1) = 0 := (b ij.1).property
        have hright : ℓ (b ij.2) = 0 := (b ij.2).property
        rw [map_add,hleft,hright,add_zero]
      obtain ⟨O,hO,ha,hfirst,hsecond⟩ := hlocal _ hz
      exact ⟨O,hO,ha,hsecond⟩)
  refine ⟨O₁ ∩ O₂ ∩ O₃,(hO₁.inter hO₂).inter hO₃,⟨⟨ha₁,ha₂⟩,ha₃⟩,?_,?_⟩
  · apply contDiffOn_tangents_of_basis ℓ b f
    intro i
    exact (h₁ i).mono (fun x hx ↦ ⟨hx.1,hx.2.1.1⟩)
  · apply contDiffOn_second_tangents_of_diagonal_basis ℓ b
      (fun x hx ↦ hf x hx.1)
    · intro i
      exact (h₂ i).mono (fun x hx ↦ ⟨hx.1,hx.2.1.2⟩)
    · intro i j
      exact (h₃ (i,j)).mono (fun x hx ↦ ⟨hx.1,hx.2.2⟩)
theorem exists_common_tangent_halfball
    {ι : Type*} [Fintype ι] (ℓ : E →L[ℝ] ℝ) (b : Basis ι ℝ ℓ.ker)
    {R : ℝ} (hR : 0 < R) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hlocal : ∀ v, ℓ v = 0 → ∃ O : Set E, IsOpen O ∧ (0 : E) ∈ O ∧
      ContDiffOn ℝ 2 (constantDirectional f v) (({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O) ∧
      ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ f) x v v)
        (({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧
      (∀ v, ℓ v = 0 → ContDiffOn ℝ 2 (constantDirectional f v)
        ({x | 0 ≤ ℓ x} ∩ ball 0 ρ)) ∧
      (∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 →
        ContDiffOn ℝ 2 (constantDirectional (constantDirectional f v) w)
          ({x | 0 ≤ ℓ x} ∩ ball 0 ρ)) := by
  obtain ⟨O,hO,hzero,hfirst,hsecond⟩ := exists_common_tangent_neighborhood
    ℓ b (fun _ _ ↦ hf.contDiffAt) hlocal
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hO 0 hzero
  let ρ := min R ε
  have hρ : 0 < ρ := lt_min hR hε
  have hsub : ({x | 0 ≤ ℓ x} ∩ ball 0 ρ) ⊆ ({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O := by
    intro x hx
    exact ⟨⟨hx.1,lt_of_lt_of_le hx.2 (min_le_left R ε)⟩,
      hball (lt_of_lt_of_le hx.2 (min_le_right R ε))⟩
  exact ⟨ρ,hρ,min_le_left _ _,fun v hv ↦ (hfirst v hv).mono hsub,
    fun v hv w hw ↦ (hsecond v hv w hw).mono hsub⟩
section Physical
open Rp.Quat Rp.Moore
variable {m n : ℕ}
theorem exists_C4_moore_chart_of_local_tangents
    {ψ : (CoordinateSpace n 4) → ℝ} (hψ : ContDiff ℝ 2 ψ) (G : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4)) (P : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin m)))
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1) {R : ℝ} (hR : 0 < R)
    (hPG : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ P (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ G (P y)) =ᶠ[𝓝 (G x)] id)
    (hlocal : ∀ v, ℓ v = 0 → ∃ O : Set (EuclideanSpace ℝ (Fin m)), IsOpen O ∧ (0 : (EuclideanSpace ℝ (Fin m))) ∈ O ∧
      ContDiffOn ℝ 2 (constantDirectional (ψ ∘ G) v)
        (({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O) ∧
      ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ (ψ ∘ G)) x v v)
        (({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O))
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ (G x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ (G x)) = load (G x)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 g ∧
      EqOn g (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ closedBall 0 ρ) := by
  obtain ⟨ρ,hρ,hρR,hfirst,hsecond⟩ := exists_common_tangent_halfball ℓ
    (Module.finBasis ℝ ℓ.ker) hR (hψ.comp (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))) hlocal
  have hsub : ({x | 0 ≤ ℓ x} ∩ ball 0 ρ) ⊆ {x | 0 ≤ ℓ x} ∩ ball 0 R := by
    intro x hx
    exact ⟨hx.1,lt_of_lt_of_le hx.2 hρR⟩
  obtain ⟨g,hg,heq⟩ := exists_C4_moore_chart_representative hψ G P hG hP load hl
    ℓ ν hν hρ (fun x hx ↦ hPG x (hsub hx)) (fun x hx ↦ hGP x (hsub hx))
    hfirst hsecond (fun x hx ↦ hpos x (hsub hx)) (fun x hx ↦ he x (hsub hx))
  exact ⟨ρ/4,by positivity,(by linarith),g,hg,heq⟩
end Physical
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Rp.Dir
open Rp.Hld
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {r : E → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
local instance curveTangentsFirstGroup (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
local instance curveTangentsFirstSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance
local instance curveTangentsSecondGroup (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance curveTangentsSecondSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance curveTangentsHolderGroup : NormedAddCommGroup (Rp.Hld.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance curveTangentsHolderSpace : NormedSpace ℝ (Rp.Hld.C2Holder (F := ℝ) hΩD α) := inferInstance
omit [Nontrivial E] in
theorem local_tangents_of_parameter_curves
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {S : Set V} {G : V → E} (hG : ContDiffOn ℝ 2 G S) (hGS : MapsTo G S {x | r x ≤ 0})
    {f : V → ℝ} (hf : ∀ z ∈ S, ContDiffAt ℝ 2 f z) (ℓ : V →L[ℝ] ℝ)
    (hcurves : ∀ v, ℓ v = 0 → ∃ O : Set V, IsOpen O ∧ (0 : V) ∈ O ∧
      ∃ U : ℝ → Rp.Hld.C2Holder (F := ℝ) hΩD α, ContDiffAt ℝ 2 U 0 ∧
        ∀ z (hz : z ∈ S ∩ O),
          (fun t ↦ Rp.Hld.C2Holder.value (U t) ⟨G z,hGS hz.1⟩) =ᶠ[𝓝 0]
            fun t ↦ f (z + t • v)) :
    ∀ v, ℓ v = 0 → ∃ O : Set V, IsOpen O ∧ (0 : V) ∈ O ∧
      ContDiffOn ℝ 2 (constantDirectional f v) (S ∩ O) ∧
      ContDiffOn ℝ 2 (fun z ↦ fderiv ℝ (fderiv ℝ f) z v v) (S ∩ O) := by
  intro v hv
  obtain ⟨O,hO,hzero,U,hU,he⟩ := hcurves v hv
  refine ⟨O,hO,hzero,?_,?_⟩
  · exact first_tangent_contDiffOn_of_parameter_curve hr hreg
      (hU.differentiableAt (by norm_num)) (hG.mono inter_subset_left)
      (fun z hz ↦ hGS hz.1) v (fun z hz ↦ (hf z hz.1).differentiableAt (by norm_num)) he
  · exact diagonal_tangent_contDiffOn_of_parameter_curve hr hreg hU
      (hG.mono inter_subset_left) (fun z hz ↦ hGS hz.1) v (fun z hz ↦ hf z hz.1) he
theorem tangent_regularities_add_smooth
    {S : Set V} {f b : V → ℝ} (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (hb : ContDiff ℝ 4 b) (v : V)
    (ht : ContDiffOn ℝ 2 (constantDirectional f v) S)
    (htt : ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ f) x v v) S) :
    ContDiffOn ℝ 2 (constantDirectional (fun x ↦ f x + b x) v) S ∧
      ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ (fun y ↦ f y + b y)) x v v) S := by
  have hb1 : ContDiff ℝ 2 (constantDirectional b v) :=
    (hb.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hb2 : ContDiff ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ b) x v v) :=
    (((hb.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)).clm_apply
      contDiff_const).clm_apply contDiff_const
  constructor
  · apply (ht.add hb1.contDiffOn).congr
    intro x hx
    simp only [constantDirectional]
    change fderiv ℝ (f + b) x v = _
    rw [fderiv_add ((hf x hx).differentiableAt (by norm_num))
      (hb.differentiable (by norm_num) x)]
    rfl
  · apply (htt.add hb2.contDiffOn).congr
    intro x hx
    rw [Rp.Sch.second_fderiv_add_at (hf x hx) (hb.contDiffAt.of_le (by norm_num))]
    rfl
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace Rp.Dir
open Rp.Hld Rp.Quat Rp.Moore
variable {m n : ℕ}
local instance curveMooreFirstGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance curveMooreFirstSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance curveMooreSecondGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance curveMooreSecondSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem exists_C4_moore_chart_of_parameter_curves
    [Nontrivial (CoordinateSpace n 4)] {r : (CoordinateSpace n 4) → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {ψ B₀ : (CoordinateSpace n 4) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hB₀ : ContDiff ℝ ∞ B₀)
    (G : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4)) (P : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1) {R : ℝ} (hR : 0 < R)
    (hGS : MapsTo G ({x | 0 ≤ ℓ x} ∩ ball 0 R) {x | r x ≤ 0})
    (hPG : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ P (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ G (P y)) =ᶠ[𝓝 (G x)] id)
    (hcurves : ∀ v, ℓ v = 0 → ∃ O : Set (EuclideanSpace ℝ (Fin m)), IsOpen O ∧ (0 : (EuclideanSpace ℝ (Fin m))) ∈ O ∧
      ∃ U : ℝ → Rp.Hld.C2Holder (F := ℝ) hΩD α, ContDiffAt ℝ 2 U 0 ∧
        ∀ z (hz : z ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O),
          (fun t ↦ Rp.Hld.C2Holder.value (U t) ⟨G z,hGS hz.1⟩) =ᶠ[𝓝 0]
            fun t ↦ ψ (G (z + t • v)) - B₀ (G (z + t • v)))
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ (G x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ (G x)) = load (G x)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 g ∧
      EqOn g (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ closedBall 0 ρ) := by
  let f : (EuclideanSpace ℝ (Fin m)) → ℝ := fun x ↦ ψ (G x) - B₀ (G x)
  let b : (EuclideanSpace ℝ (Fin m)) → ℝ := B₀ ∘ G
  have hf : ContDiff ℝ 2 f := (hψ.sub (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))).comp (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
  have hb : ContDiff ℝ 4 b := (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).comp (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
  have hsum : (fun x ↦ f x + b x) = ψ ∘ G := by
    funext x
    dsimp [f,b]
    ring
  have hlocal := local_tangents_of_parameter_curves hr hreg
    (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).contDiffOn hGS (fun _ _ ↦ hf.contDiffAt) ℓ hcurves
  apply exists_C4_moore_chart_of_local_tangents hψ G P hG hP load hl ℓ ν hν hR hPG hGP
    _ hpos he
  intro v hv
  obtain ⟨O,hO,hzero,ht,htt⟩ := hlocal v hv
  refine ⟨O,hO,hzero,?_⟩
  have hadd := tangent_regularities_add_smooth (fun _ _ ↦ hf.contDiffAt) hb v ht htt
  simpa only [hsum] using hadd
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Rp.Dir
open OAI.Analysis.Calculus.SmoothExtension
variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [AddCommGroup T]
omit [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem mem_iff_of_injective_eq_self_off {F : E → E} (hi : Function.Injective F)
    {S : Set E} (hoff : ∀ x ∉ S, F x = x) (x : E) : F x ∈ S ↔ x ∈ S := by
  constructor
  · intro hx
    by_contra hn
    exact hn (by simpa only [hoff x hn] using hx)
  · intro hx
    exact mapsTo_of_injective_eq_self_off hi hoff hx
theorem exists_periodic_interior_shift
    (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (S : Set E) (hS : IsOpen S) (hSp : ∀ x z, x + L z ∈ S ↔ x ∈ S)
    {a : E} (ha : a ∈ S) (v : E) :
    ∃ Φ : ℝ × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0,x) = x) ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (fun x ↦ Φ (t,x))) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ Function.invFun (fun x ↦ Φ (p.1,x)) p.2)
        {p | |p.1| < d} ∧
      (∀ t x z, Φ (t,x + L z) = Φ (t,x) + L z) ∧
      (∀ t x, x ∉ S → Φ (t,x) = x) ∧
      (∀ t : ℝ, |t| < d → ∀ x, Φ (t,x) ∈ S ↔ x ∈ S) ∧
      ((fun p : ℝ × E ↦ Φ p) =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + p.1 • v)) := by
  classical
  obtain ⟨ε,hε,hεS⟩ := Metric.isOpen_iff.mp hS a ha
  obtain ⟨gap,hgap,hgapL⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_positive_period_gap L hLi hL
  let R : ℝ := min (ε/2) (gap/4)
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hRε : R < ε := (min_le_left _ _).trans_lt (by linarith)
  have hRg : 2 * R < gap := by have := min_le_right (ε/2) (gap/4); dsimp [R]; linarith
  let K : Set E := closedBall a R
  have hK : IsCompact K := isCompact_closedBall a R
  have hKS : K ⊆ S := by
    intro x hx
    exact hεS (lt_of_le_of_lt hx hRε)
  have hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w :=
    disjoint_period_translates_of_radius L hgapL hRg a
  let b : ContDiffBump a := ⟨R/2,R,by positivity,by linarith⟩
  let h : ℝ × E → E := fun p ↦ p.1 • (b p.2 • v)
  have hh : ContDiff ℝ ∞ h := contDiff_fst.smul ((b.contDiff.comp contDiff_snd).smul contDiff_const)
  have hs (t : ℝ) (x : E) (hx : x ∉ K) : h (t,x) = 0 := by
    have hxb : b x = 0 := b.zero_of_le_dist (le_of_not_ge hx)
    simp only [h,hxb,zero_smul,smul_zero]
  have hz (x : E) : h (0,x) = 0 := by simp [h]
  obtain ⟨d,hd,hbij,hi⟩ := exists_smooth_periodic_deformation_inverse L hL hK hdis h hh hs hz
  let Φ : ℝ × E → E := fun p ↦ periodicPerturbation L (fun x ↦ h (p.1,x)) p.2
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_snd.add (contDiff_parametricPeriodization L hL hK h hs hh)
  have hoff (t : ℝ) (x : E) (hx : x ∉ S) : Φ (t,x) = x := by
    apply periodicPerturbation_eq_self L _ (hs t) x
    intro z hz
    exact hx ((hSp x z).mp (hKS hz))
  refine ⟨Φ,d,hd,hΦ,?_,hbij,hi,?_,hoff,?_,?_⟩
  · intro x
    change x + (∑' z, h (0,x + L z)) = x
    simp only [hz,tsum_zero,add_zero]
  · intro t x z
    exact periodicPerturbation_add L _ z x
  · intro t ht x
    exact mem_iff_of_injective_eq_self_off (hbij t ht).injective (hoff t) x
  · have hb : closedBall a (R/2) ∈ 𝓝 a := closedBall_mem_nhds a (by positivity)
    filter_upwards [(continuous_snd.tendsto ((0 : ℝ),a)).eventually hb] with p hp
    have hpK : p.2 ∈ K := le_trans hp (by linarith)
    have he := periodicPerturbation_at L (fun x ↦ h (p.1,x)) (hs p.1) hdis p.2 0
      (by simpa only [map_zero,add_zero] using hpK)
    change periodicPerturbation L (fun x ↦ h (p.1,x)) p.2 = _
    rw [he]
    simp only [map_zero,add_zero,h,b.one_of_mem_closedBall hp,one_smul]
theorem exists_periodic_sublevel_interior_shift
    (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (r : E → ℝ) (hr : Continuous r) (hrp : ∀ x z, r (x + L z) = r x)
    {a : E} (ha : r a < 0) (v : E) :
    ∃ Φ : ℝ × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0,x) = x) ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (fun x ↦ Φ (t,x))) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ Function.invFun (fun x ↦ Φ (p.1,x)) p.2)
        {p | |p.1| < d} ∧
      (∀ t x z, Φ (t,x + L z) = Φ (t,x) + L z) ∧
      (∀ t x, 0 ≤ r x → Φ (t,x) = x) ∧
      (∀ t : ℝ, |t| < d → ∀ x,
        (r (Φ (t,x)) < 0 ↔ r x < 0) ∧ (r (Φ (t,x)) ≤ 0 ↔ r x ≤ 0)) ∧
      ((fun p : ℝ × E ↦ Φ p) =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + p.1 • v)) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hoff,hdom,hgerm⟩ :=
    exists_periodic_interior_shift L hLi hL {x | r x < 0}
      (isOpen_lt hr continuous_const) (by intro x z; simp only [Set.mem_ofPred_eq,hrp x z]) ha v
  refine ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,?_,?_,hgerm⟩
  · intro t x hx
    exact hoff t x (not_lt.mpr hx)
  · intro t ht x
    have hlt : r (Φ (t,x)) < 0 ↔ r x < 0 := hdom t ht x
    refine ⟨hlt,?_⟩
    by_cases hx : r x < 0
    · exact ⟨fun _ ↦ hx.le,fun _ ↦ (hlt.mpr hx).le⟩
    · rw [hoff t x hx]
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Rp.Dir
open Rp.Hld
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance interiorRegularityFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance interiorRegularityFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance interiorRegularitySecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance interiorRegularitySecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem contDiffAt_four_of_diagonal_hessian
    {f : E → ℝ} {a : E} (hf : ContDiffAt ℝ 2 f a)
    (hd : ∀ v : E, ContDiffAt ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ f) x v v) a) :
    ContDiffAt ℝ 4 f a := by
  have hm (v w : E) : ContDiffAt ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ f) x v w) a := by
    have hc : ContDiffAt ℝ 2 (fun x ↦ (1/2 : ℝ) *
        ((fderiv ℝ (fderiv ℝ f) x (v+w) (v+w) - fderiv ℝ (fderiv ℝ f) x v v) -
          fderiv ℝ (fderiv ℝ f) x w w)) a :=
      contDiffAt_const.mul (((hd (v+w)).sub (hd v)).sub (hd w))
    apply hc.congr_of_eventuallyEq
    filter_upwards [hf.eventually (by norm_num)] with x hx
    have hs := (hx.isSymmSndFDerivAt (by norm_num)).eq v w
    simp only [map_add,add_apply]
    linarith
  have hD : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) a :=
    contDiffAt_clm_apply_fd1 fun v => contDiffAt_clm_apply_fd1 fun w => hm v w
  exact contDiffAt_of_hessian_field (k := 2) hf hD
variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance interiorRegularityHolderGroup : NormedAddCommGroup (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance interiorRegularityHolderSpace : NormedSpace ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
theorem contDiffAt_four_of_interior_parameter_curves
    (hΩ : IsOpen Ω) {a : E} (ha : a ∈ Ω)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hcurves : ∀ v : E, ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      ∃ U : ℝ → Rp.Hld.C2Holder (F := ℝ) hΩK α, ContDiffAt ℝ 2 U 0 ∧
        ∀ x (hx : x ∈ Ω ∩ O),
          (fun t ↦ Rp.Hld.C2Holder.value (U t) ⟨x,hΩK hx.1⟩) =ᶠ[𝓝 0]
            fun t ↦ f (x + t • v)) :
    ContDiffAt ℝ 4 f a := by
  apply contDiffAt_four_of_diagonal_hessian hf.contDiffAt
  intro v
  obtain ⟨O,hO,haO,U,hU,he⟩ := hcurves v
  obtain ⟨W,hW⟩ := exists_second_tangent_jet_of_parameter_curve hU id
    (fun x hx ↦ hΩK hx.1) f v (fun _ _ ↦ hf.contDiffAt) he
  have hd := second_tangent_contDiffOn_of_jet hΩ (hΩ.inter hO)
    (G := id) contDiffOn_id (fun x hx ↦ hx.1) v v W hW
  exact (hd a ⟨ha,haO⟩).contDiffAt ((hΩ.inter hO).mem_nhds ⟨ha,haO⟩)
theorem contDiffAt_four_of_interior_geometric_curves
    (hΩ : IsOpen Ω) {a : E} (ha : a ∈ Ω)
    {ψ B : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ 4 B)
    (hcurves : ∀ v : E, ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      ∃ U : ℝ → Rp.Hld.C2Holder (F := ℝ) hΩK α, ContDiffAt ℝ 2 U 0 ∧
        ∀ x (hx : x ∈ Ω ∩ O),
          (fun t ↦ Rp.Hld.C2Holder.value (U t) ⟨x,hΩK hx.1⟩) =ᶠ[𝓝 0]
            fun t ↦ ψ (x + t • v) - B (x + t • v)) :
    ContDiffAt ℝ 4 ψ a := by
  have hf := contDiffAt_four_of_interior_parameter_curves hΩ ha
    (hψ.sub (hB.of_le (by norm_num))) hcurves
  have hs := hf.add hB.contDiffAt
  simpa only [sub_add_cancel] using hs
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff
namespace Rp.Dir
open Rp.Hld OAI.Analysis.Calculus.SmoothExtension
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance geometricCurvesFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance geometricCurvesFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance geometricCurvesSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance geometricCurvesSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance geometricCurvesHolderGroup {Ω K : Set E} (h : Ω ⊆ K) (α : ℝ) :
    NormedAddCommGroup (Rp.Hld.C2Holder (F := ℝ) h α) := inferInstance
local instance geometricCurvesHolderSpace {Ω K : Set E} (h : Ω ⊆ K) (α : ℝ) :
    NormedSpace ℝ (Rp.Hld.C2Holder (F := ℝ) h α) := inferInstance
public structure PeriodicDomainDeformation (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r : E → ℝ) where
  map : ℝ × E → E
  radius : ℝ
  radius_pos : 0 < radius
  smooth : ContDiff ℝ ∞ map
  at_zero : ∀ x, map (0,x) = x
  bijective : ∀ t : ℝ, |t| < radius → Function.Bijective (fun x ↦ map (t,x))
  inverse_smooth : ContDiffOn ℝ ∞
    (fun p : ℝ × E ↦ inverseFamily map p.1 p.2) {p | |p.1| < radius}
  equivariant : ∀ t (l : Submodule.span ℤ (Set.range b)) x,
    map (t,x+e.symm ((l:P),0)) = map (t,x)+e.symm ((l:P),0)
  open_domain : ∀ t : ℝ, |t| < radius → ∀ x, r (map (t,x)) < 0 ↔ r x < 0
  closed_domain : ∀ t : ℝ, |t| < radius → ∀ x, r (map (t,x)) ≤ 0 ↔ r x ≤ 0
public def HasGeometricSolutionCurves
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r ψ B : E → ℝ)
    (hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α : ℝ) : Prop :=
  ∀ D : PeriodicDomainDeformation e b r,
    ∃ U : ℝ → Rp.Hld.C2Holder (F := ℝ) hΩD α, ContDiffAt ℝ 2 U 0 ∧
      ∀ᶠ t in 𝓝 0, ∀ x : {x | r x ≤ 0},
        Rp.Hld.C2Holder.value (U t) x = ψ (D.map (t,x)) - B (D.map (t,x))
omit [Fintype ι] in
theorem latticeShiftHom_injective (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Function.Injective (OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b) := by
  intro z w h
  apply Subtype.ext
  have he := congrArg (fun x : E ↦ (e x).1) h
  simpa only [OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    ContinuousLinearEquiv.apply_symm_apply] using he
omit [Fintype ι] in
theorem latticePeriodic_add_shift {F : Type*}
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {f : E → F}
    (hf : LatticePeriodic e b f) (x : E) (z : Submodule.span ℤ (Set.range b)) :
    f (x + OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b z) = f x := by
  have hshift : x + OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b z = e.symm ((e x).1 + (z : P),(e x).2) := by
    change x + e.symm ((z : P),0) = _
    simpa only [add_comm] using (lattice_translate_eq e x (z : P)).symm
  rw [hshift,hf x z]
section Geometry
variable [FiniteDimensional ℝ E] [Nontrivial E]
theorem exists_interior_periodicDomainDeformation
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (r : E → ℝ) (hr : Continuous r) (hrp : LatticePeriodic e b r)
    {a : E} (ha : r a < 0) (v : E) :
    ∃ D : PeriodicDomainDeformation e b r,
      D.map =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + p.1 • v) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hoff,hdom,hgerm⟩ :=
    exists_periodic_sublevel_interior_shift (OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b)
      (latticeShiftHom_injective e b) (OAI.Analysis.Calculus.SmoothExtension.finite_latticeShiftHom_norm e b)
      r hr (latticePeriodic_add_shift e b hrp) ha v
  exact ⟨⟨Φ,d,hd,hΦ,hzero,hbij,hi,(fun t l x ↦ hper t x l),
    (fun t ht x ↦ (hdom t ht x).1),(fun t ht x ↦ (hdom t ht x).2)⟩,hgerm⟩
theorem exists_boundary_periodicDomainDeformation
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X ≃ₗᵢ[ℝ] E) (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (r : E → ℝ) (hrp : LatticePeriodic e b r)
    {G : X → E} {P' : E → X} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    {a : E} (hG0 : G 0 = a)
    (hinv : (fun z ↦ P' (G z)) =ᶠ[𝓝 (0 : X)] id)
    (ℓ : X →L[ℝ] ℝ) (c : ℝ)
    (hlevel : ∀ z ∈ ball (0 : X) 1, r (G z) = c + ℓ z)
    (v : X) (hv : ℓ v = 0) :
    ∃ D : PeriodicDomainDeformation e b r,
      (fun p : ℝ × X ↦ D.map (p.1,G p.2)) =ᶠ[𝓝 (0,(0 : X))]
        (fun p ↦ G (p.2 + p.1 • v)) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hlevel',hgerm⟩ :=
    exists_periodic_chart_shift_isometry j (OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b)
      (latticeShiftHom_injective e b) (OAI.Analysis.Calculus.SmoothExtension.finite_latticeShiftHom_norm e b)
      r (latticePeriodic_add_shift e b hrp) hG hP hG0 hinv ℓ c hlevel v hv
  refine ⟨⟨Φ,d,hd,hΦ,hzero,hbij,hi,(fun t l x ↦ hper t x l),?_,?_⟩,hgerm⟩
  · intro t ht x
    rw [hlevel' t ht x]
  · intro t ht x
    rw [hlevel' t ht x]
theorem HasGeometricSolutionCurves.contDiffAt_four_interior
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : E → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : HasGeometricSolutionCurves e b r ψ B hΩD α)
    (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ 4 B) {a : E} (ha : r a < 0) :
    ContDiffAt ℝ 4 ψ a := by
  apply contDiffAt_four_of_interior_geometric_curves (hΩK := hΩD) (α := α)
    (isOpen_lt hr continuous_const) ha hψ hB
  intro v
  obtain ⟨D,hD⟩ := exists_interior_periodicDomainDeformation e b r hr hrp ha v
  obtain ⟨U,hU,he⟩ := hc D
  obtain ⟨O,hO,haO,hgerm⟩ := translation_curve_germs
    (G := id) (S := {x | r x < 0}) (fun x hx ↦ hΩD hx) he hD
  exact ⟨O,hO,haO,U,hU,hgerm⟩
end Geometry
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace Rp.Dir
open Rp.Hld Rp.Quat Rp.Moore
variable {m n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem HasGeometricSolutionCurves.exists_C4_chart_representative
    [Nontrivial (CoordinateSpace n 4)] (j : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (CoordinateSpace n 4))
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : (CoordinateSpace n 4) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : HasGeometricSolutionCurves e b r ψ B hΩD α)
    (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ ∞ B)
    (G : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4)) (P' : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1) {R : ℝ} (hR : 0 < R)
    (hGS : MapsTo G ({x | 0 ≤ ℓ x} ∩ ball 0 R) {x | r x ≤ 0})
    (hPG : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ P' (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ G (P' y)) =ᶠ[𝓝 (G x)] id)
    (c : ℝ) (hlevel : ∀ z ∈ ball (0 : (EuclideanSpace ℝ (Fin m))) 1, r (G z) = -c * ℓ z)
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ (G x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ (G x)) = load (G x)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 g ∧
      EqOn g (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ closedBall 0 ρ) := by
  apply exists_C4_moore_chart_of_parameter_curves (hΩD := hΩD) (α := α) hr hreg hψ hB G P' hG hP load hl
    ℓ ν hν hR hGS hPG hGP _ hpos he
  intro v hv
  have hzero : (0 : (EuclideanSpace ℝ (Fin m))) ∈ {x | 0 ≤ ℓ x} ∩ ball 0 R := by
    simp only [mem_inter_iff,Set.mem_ofPred_eq,map_zero,le_refl,true_and,mem_ball,dist_self]
    exact hR
  obtain ⟨D,hD⟩ := exists_boundary_periodicDomainDeformation j e b r hrp hG hP rfl
    (hPG 0 hzero) ((-c) • ℓ) 0 (by
      intro z hz
      simpa only [zero_add,smul_apply,smul_eq_mul] using hlevel z hz) v
    (by simp only [smul_apply,hv,smul_zero])
  obtain ⟨U,hU,hvalue⟩ := hc D
  obtain ⟨O,hO,hzeroO,hgerm⟩ := translation_curve_germs hGS hvalue hD
  exact ⟨O,hO,hzeroO,U,hU,hgerm⟩
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace Rp.Dir
open Rp.Hld Rp.Quat Rp.Moore Rp.Ell
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem HasGeometricSolutionCurves.exists_C4_boundary_representative
    [Nontrivial (CoordinateSpace n 4)] (hn : 1 ≤ n)
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : (CoordinateSpace n 4) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : HasGeometricSolutionCurves e b r ψ B hΩD α)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ ∞ B)
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (hpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef)
    (he : ∀ x, r x ≤ 0 → Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ x) = load x)
    {a : (CoordinateSpace n 4)} (ha : r a = 0) :
    ∃ O : Set (CoordinateSpace n 4), IsOpen O ∧ a ∈ O ∧ ∃ g : (CoordinateSpace n 4) → ℝ, ContDiff ℝ 4 g ∧
      ∀ x ∈ O, r x ≤ 0 → g x = ψ x := by
  let j : (EuclideanSpace ℝ (Fin (n*4))) ≃ₗᵢ[ℝ] (CoordinateSpace n 4) := (flattenFourSlots n).symm
  let r' : (EuclideanSpace ℝ (Fin (n*4))) → ℝ := r ∘ j
  let a' : (EuclideanSpace ℝ (Fin (n*4))) := j.symm a
  let k : Fin (n*4) := ⟨0,by omega⟩
  have hr' : ContDiff ℝ ∞ r' := hr.comp j.toContinuousLinearEquiv.contDiff
  have ha' : r' a' = 0 := by simpa [r',a'] using ha
  have hreg' := regular_level_comp_equiv j.toContinuousLinearEquiv
    (hr.differentiable (by simp)) hreg
  obtain ⟨c,C,G₀,P₀,hcpos,hC,hG₀,hP₀,hGzero,hchart⟩ :=
    Rp.Ell.exists_smooth_bounded_coordinate_chart k hr' a' (hreg' a' ha') isOpen_univ (mem_univ a')
  have hinv := (hchart 0 (mem_closedBall_self (by norm_num))).2.1
  obtain ⟨hPa,RV,hRV,W,hW,haW,hballW,hGP₀,hPW⟩ :=
    Rp.Ell.exists_inverse_chart_neighborhood (hP₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hG₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      hGzero hinv (show (0 : ℝ) < 1 by norm_num)
  have hpre : IsOpen (G₀ ⁻¹' W) := hW.preimage hG₀.continuous
  have hzero : (0 : (EuclideanSpace ℝ (Fin (n*4)))) ∈ G₀ ⁻¹' W := by simpa only [mem_preimage,hGzero] using haW
  obtain ⟨ε,hε,hεW⟩ := Metric.isOpen_iff.mp hpre 0 hzero
  let R : ℝ := min 1 ε
  have hR : 0 < R := lt_min zero_lt_one hε
  have hR1 : R ≤ 1 := min_le_left _ _
  have hRε : R ≤ ε := min_le_right _ _
  let G : (EuclideanSpace ℝ (Fin (n*4))) → (CoordinateSpace n 4) := j ∘ G₀
  let P' : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin (n*4))) := P₀ ∘ j.symm
  have hG : ContDiff ℝ ∞ G := j.toContinuousLinearEquiv.contDiff.comp hG₀
  have hP : ContDiff ℝ ∞ P' := hP₀.comp j.symm.toContinuousLinearEquiv.contDiff
  have hG0 : G 0 = a := by simp [G,hGzero,a']
  have hlevel (z : (EuclideanSpace ℝ (Fin (n*4)))) (hz : z ∈ ball 0 1) : r (G z) = -c * z k := by
    have hb : z ∈ closedBall 0 2 := ball_subset_closedBall (ball_subset_ball (by norm_num) hz)
    have hh := (hchart z hb).2.2.1
    simpa only [ha',sub_zero,r',G,Function.comp_apply] using hh
  have hside (z : (EuclideanSpace ℝ (Fin (n*4)))) (hz : z ∈ ({z | 0 ≤ z k} ∩ ball 0 R)) : r (G z) ≤ 0 := by
    rw [hlevel z (ball_subset_ball hR1 hz.2)]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcpos.le) hz.1
  have hPG (z : (EuclideanSpace ℝ (Fin (n*4)))) (hz : z ∈ ({z | 0 ≤ z k} ∩ ball 0 R)) :
      (fun y ↦ P' (G y)) =ᶠ[𝓝 z] id := by
    have hb : z ∈ closedBall 0 2 :=
      ball_subset_closedBall (ball_subset_ball (hR1.trans (by norm_num)) hz.2)
    simpa only [G,P',Function.comp_apply,j.symm_apply_apply] using (hchart z hb).2.1
  have hGP (z : (EuclideanSpace ℝ (Fin (n*4)))) (hz : z ∈ ({z | 0 ≤ z k} ∩ ball 0 R)) :
      (fun y ↦ G (P' y)) =ᶠ[𝓝 (G z)] id := by
    have hzW : G₀ z ∈ W := hεW (ball_subset_ball hRε hz.2)
    have hw : G z ∈ j.symm ⁻¹' W := by simpa [G] using hzW
    filter_upwards [(hW.preimage j.symm.continuous).mem_nhds hw] with y hy
    change j (G₀ (P₀ (j.symm y))) = y
    rw [hGP₀ _ hy,j.apply_symm_apply]
  obtain ⟨ρ,hρ,hρR,g,hg,hgeq⟩ := hc.exists_C4_chart_representative j
    (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hrp hreg hψ hB G P' hG hP load hl
    (EuclideanSpace.proj k) (EuclideanSpace.single k 1) (by simp) hR
    hside hPG hGP c hlevel (fun z hz ↦ hpos _ (hside z hz)) (fun z hz ↦ he _ (hside z hz))
  let O : Set (Rp.Dir.CoordinateSpace n 4) := (j.symm ⁻¹' W) ∩ P' ⁻¹' ball 0 ρ
  have hO : IsOpen O := (hW.preimage j.symm.continuous).inter (isOpen_ball.preimage hP.continuous)
  have haO : a ∈ O := by
    refine ⟨haW,?_⟩
    change dist (P₀ (j.symm a)) 0 < ρ
    rw [show P₀ (j.symm a) = 0 from hPa,dist_self]
    exact hρ
  refine ⟨O,hO,haO,fun x ↦ g (P' x),hg.comp (hP.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))),?_⟩
  intro x hx hxr
  have hGPx : G (P' x) = x := by
    change j (G₀ (P₀ (j.symm x))) = x
    rw [hGP₀ _ hx.1,j.apply_symm_apply]
  have hPx1 : P' x ∈ ball 0 1 := ball_subset_ball (hρR.trans hR1) hx.2
  have hsign : 0 ≤ (P' x) k := by
    have hh := hlevel (P' x) hPx1
    rw [hGPx] at hh
    nlinarith
  exact (hgeq ⟨hsign,ball_subset_closedBall hx.2⟩).trans (congrArg ψ hGPx)
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace Rp.Dir
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_periodic_representative_of_local_regularities
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {C : Set V} (hC : IsCompact C)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    {q : ℕ} (f : E → ℝ) (hfp : LatticePeriodic e b f)
    (hint : ∀ x, r x < 0 → ContDiffAt ℝ q f x)
    (hbd : ∀ a, r a = 0 → ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      ∃ g : E → ℝ, ContDiffOn ℝ q g O ∧ ∀ x ∈ O, r x ≤ 0 → g x = f x) :
    ∃ g : E → ℝ, ContDiff ℝ q g ∧ LatticePeriodic e b g ∧
      ∀ x, r x ≤ 0 → g x = f x := by
  apply OAI.Analysis.Calculus.SmoothExtension.exists_latticePeriodic_contDiff_sublevel_extension_on
    e b hC hr hrp hbounded q f hfp
  intro x hx
  by_cases hi : r x < 0
  · refine ⟨{x | r x < 0},isOpen_lt hr continuous_const,hi,f,?_,?_⟩
    · intro y hy
      exact (hint y hy).contDiffWithinAt
    · intro y hy hyr
      rfl
  · exact hbd x (le_antisymm hx (le_of_not_gt hi))
section Jets
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance roughGlobalFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance roughGlobalFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance roughGlobalSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance roughGlobalSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
omit [FiniteDimensional ℝ E] in
theorem first_second_eqOn_of_eqOn_dense_interior
    {Ω D : Set E} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D) (hDΩ : D ⊆ closure Ω)
    {f g : E → F} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (he : EqOn f g D) :
    EqOn (fderiv ℝ f) (fderiv ℝ g) D ∧
      EqOn (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ g)) D := by
  have hlocal (x : E) (hx : x ∈ Ω) : f =ᶠ[𝓝 x] g := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact he (hΩD hy)
  have hfirst : EqOn (fderiv ℝ f) (fderiv ℝ g) Ω := fun x hx ↦ (hlocal x hx).fderiv_eq
  have hsecond : EqOn (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ g)) Ω :=
    fun x hx ↦ (hlocal x hx).fderiv.fderiv_eq
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hf2 : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := hf1.fderiv_right (by norm_num)
  have hg2 : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ g)) := hg1.fderiv_right (by norm_num)
  exact ⟨hfirst.of_subset_closure hf1.continuous.continuousOn hg1.continuous.continuousOn hΩD hDΩ,
    hsecond.of_subset_closure hf2.continuous.continuousOn hg2.continuous.continuousOn hΩD hDΩ⟩
end Jets
end Rp.Dir
end
end
section
noncomputable section
open Set Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace Rp.Dir
open Rp.Hld Rp.Quat Rp.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem HasGeometricSolutionCurves.exists_periodic_C4_representative
    [Nontrivial (CoordinateSpace n 4)] (hn : 1 ≤ n)
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {K : Set V} (hK : IsCompact K)
    {r ψ B : (CoordinateSpace n 4) → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : HasGeometricSolutionCurves e b r ψ B hΩD α)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hψp : LatticePeriodic e b ψ) (hB : ContDiff ℝ ∞ B)
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (hpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef)
    (he : ∀ x, r x ≤ 0 → Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ x) = load x) :
    ∃ g : (CoordinateSpace n 4) → ℝ, ContDiff ℝ 4 g ∧ LatticePeriodic e b g ∧
      (∀ x, r x ≤ 0 → g x = ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ g x = fderiv ℝ ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ ψ) x) := by
  obtain ⟨g,hg,hgp,hgeq⟩ := exists_periodic_representative_of_local_regularities
    e b hK hr.continuous hrp hbounded ψ hψp
    (fun x hx ↦ hc.contDiffAt_four_interior hr.continuous hrp hψ (hB.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hx)
    (by
      intro a ha
      obtain ⟨O,hO,haO,v,hv,heq⟩ := hc.exists_C4_boundary_representative hn
        hr hrp hreg hψ hB load hl hpos he ha
      exact ⟨O,hO,haO,v,hv.contDiffOn,heq⟩)
  have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [Rp.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hreg]
  obtain ⟨hfirst,hsecond⟩ := first_second_eqOn_of_eqOn_dense_interior
    (isOpen_lt hr.continuous continuous_const) hΩD hclosure
    (hg.of_le (by norm_num)) hψ (fun x hx ↦ hgeq x hx)
  exact ⟨g,hg,hgp,hgeq,(fun x hx ↦ hfirst hx),(fun x hx ↦ hsecond hx)⟩
end Rp.Dir
end
end

open Rp.Hld

open Rp.Dir
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
theorem OMA.solution : OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro n P V ι _ _ _ _ _
  dsimp only
  intro e b K r B f ψ hd
  obtain ⟨hn,hK,hr,hrp,hbounded,hreg,hψ,hψp,hB,hf,hpos,heq,α,H,hH,J,hJ,hc⟩ :=
    ((curveData e b).exists.choose_spec _).mp hd
  letI : NeZero n := ⟨by omega⟩
  let hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0} := fun x hx => (show r x < 0 from hx).le
  let Y := CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ
  letI : NormedAddCommGroup Y := inferInstance
  letI : NormedSpace ℝ Y := inferInstance
  letI : NormedAddCommGroup (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
  have hH' : H = holderGraph {x | r x ≤ 0} Y α := SetLike.ext hH
  subst H
  have hJ' : J = secondJetGraph (F := ℝ) hΩD α := SetLike.ext hJ
  subst J
  have hc' : HasGeometricSolutionCurves e b r ψ B hΩD α := fun D =>
    hc D.map D.radius D.radius_pos D.smooth D.at_zero D.bijective D.inverse_smooth
      D.equivariant D.open_domain D.closed_domain
  obtain ⟨g,hg⟩ := hc'.exists_periodic_C4_representative hn hK hr hrp hbounded hreg hψ hψp hB f hf hpos heq
  exact ⟨g, ((fourReps e b r ψ).exists.choose_spec g).mpr hg⟩
