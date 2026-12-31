import OMAReductions.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1_H3_R1
/-
改编自 OpenAI 的 Local smoothing for the Euclidean wave equation
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI
及 @laurilehtinen 的 Lean 4.33.1 移植 https://github.com/lefttosolve2/open-math-agents/pull/383245
Apache-2.0。按内核依赖重组，改写方程与估计之间的接口。
-/
open OMA.R_wpc_restriction_conjecture_R3_H1_R1 OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1 OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1 OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1_H3_R1
section
open Module Set
open scoped ContDiff Topology
def HypPath : Prop :=
  ∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι],
    let E := EuclideanSpace ℝ (Fin (n+1) × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r B F : E → ℝ),
    (K,r,B,F) ∈ (dirichletData e b).exists.choose → {x | r x ≤ 0}.Nonempty →
    (pathBounds e b r B F).exists.choose.Nonempty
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
namespace Rp.Quat
open scoped Matrix
variable {m s : Type*} [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]
public def hessianLinearMap (e : s → Q) :
    Matrix (m × s) (m × s) ℝ →ₗ[ℝ] Matrix m m Q where
  toFun := hessianMap e
  map_add' := hessianMap_add e
  map_smul' c A := hessianMap_smul e A c
end Rp.Quat
end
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
theorem realHessian_add_smul {m s : ℕ} {f g : CoordinateSpace m s → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (c : ℝ) (x : CoordinateSpace m s) :
    realHessian (fun y ↦ f y + c • g y) x = realHessian f x + c • realHessian g x := by
  have hf₁ := hf.differentiable (by norm_num)
  have hg₁ := hg.differentiable (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg₂ := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : fderiv ℝ (fun y ↦ f y + c • g y) =
      fun y ↦ fderiv ℝ f y + c • fderiv ℝ g y := by
    funext y
    exact ((hf₁ y).hasFDerivAt.add ((hg₁ y).hasFDerivAt.const_smul c)).fderiv
  have hD₂ : fderiv ℝ (fun y ↦ fderiv ℝ f y + c • fderiv ℝ g y) x =
      fderiv ℝ (fderiv ℝ f) x + c • fderiv ℝ (fderiv ℝ g) x :=
    ((hf₂ x).hasFDerivAt.add ((hg₂ x).hasFDerivAt.const_smul c)).fderiv
  apply Matrix.ext
  intro i j
  simp only [realHessian]
  rw [hD, hD₂]
  simp only [realHessian, add_apply, smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
theorem quaternionHessian_add_smul {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f g : CoordinateSpace m s → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (c : ℝ) (x : CoordinateSpace m s) :
    quaternionHessian e (fun y ↦ f y + c • g y) x =
      quaternionHessian e f x + c • quaternionHessian e g x := by
  simp only [quaternionHessian, realHessian_add_smul hf hg, Rp.Quat.hessianMap_add, Rp.Quat.hessianMap_smul]
theorem hessian_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x v w : E) :
    (fderiv ℝ (fderiv ℝ (fun y ↦ f y * g y)) x v) w =
      f x * (fderiv ℝ (fderiv ℝ g) x v) w +
      g x * (fderiv ℝ (fderiv ℝ f) x v) w +
      fderiv ℝ f x v * fderiv ℝ g x w + fderiv ℝ g x v * fderiv ℝ f x w := by
  have hf₁ := hf.differentiable (by norm_num)
  have hg₁ := hg.differentiable (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg₂ := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : fderiv ℝ (fun y ↦ f y * g y) =
      fun y ↦ f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    funext y
    exact fderiv_fun_mul (hf₁ y) (hg₁ y)
  have hD₂ := ((hf₁ x).hasFDerivAt.smul (hg₂ x).hasFDerivAt).add
    ((hg₁ x).hasFDerivAt.smul (hf₂ x).hasFDerivAt)
  have hD₂' := hD₂.fderiv
  simp only [Pi.add_def, Pi.smul_apply'] at hD₂'
  rw [hD, hD₂']
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring
end Rp.Dir
end
end
section
noncomputable section
namespace Rp.Quat
open Rp.Dir
open scoped Matrix Matrix.Norms.Elementwise
section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
theorem fderiv_second_apply (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) y v w) x u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply (hH.clm_apply (differentiableAt_const v))
    (differentiableAt_const w), fderiv_clm_apply hH (differentiableAt_const v)]
  simp
end General
end Rp.Quat
end
end
section
noncomputable section
namespace Rp.Quat
open scoped Matrix Matrix.Norms.Elementwise
variable {E m s : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]
public def hessianCLM (e : s → Q) :
    Matrix (m × s) (m × s) ℝ →L[ℝ] Matrix m m Q :=
  (hessianLinearMap e).toContinuousLinearMap
end Rp.Quat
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
theorem skewComplexify_add {I : Type*} (A B : Matrix I I (Quaternion ℝ)) :
    skewComplexify (A + B) = skewComplexify A + skewComplexify B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change ((quaternionMatrix (A i j + B i j)) * symplecticUnit) a b = _
  rw [quaternionMatrix_add, Matrix.add_mul]
  rfl
theorem skewComplexify_real_smul {I : Type*} (A : Matrix I I (Quaternion ℝ)) (s : ℝ) :
    skewComplexify (s • A) = (s : ℂ) • skewComplexify A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (skewQuaternion_smul s (A i j))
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
theorem pfaffianDifferential_add (n : ℕ)
    (M N P : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffianDifferential n M (N + P) =
      pfaffianDifferential n M N + pfaffianDifferential n M P := by
  simp [pfaffianDifferential, mul_add, Finset.sum_add_distrib]
theorem pfaffianDifferential_smul (n : ℕ) (c : ℂ)
    (M N : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffianDifferential n M (c • N) = c * pfaffianDifferential n M N := by
  have hg (a : ℂ) (f g : Fin n → ℂ) :
      a * (∑ i, f i * (c * g i)) = c * (a * ∑ i, f i * g i) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [pfaffianDifferential, Matrix.smul_apply, smul_eq_mul]
  rw [mul_left_comm c]
  congr 1
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  exact hg _ _ _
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
theorem mooreDifferential_add (n : ℕ)
    (A D E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDifferential n A (D + E) = mooreDifferential n A D + mooreDifferential n A E := by
  simp only [mooreDifferential, skewComplexify_add, pfaffianDifferential_add, Complex.add_re]
theorem mooreDifferential_smul (n : ℕ) (c : ℝ)
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDifferential n A (c • D) = c * mooreDifferential n A D := by
  simp only [mooreDifferential, skewComplexify_real_smul, pfaffianDifferential_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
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
open Matrix Set Filter
open scoped MatrixOrder ComplexOrder Topology
theorem continuous_skewComplexify_entry {n : ℕ} (i j : Fin n × Fin 2) :
    Continuous (fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ skewComplexify A i j) := by
  exact (skewQuaternionEntryCLM i.2 j.2).continuous.comp
    ((continuous_apply j.1).comp (continuous_apply i.1))
theorem continuous_mooreDet (n : ℕ) : Continuous (mooreDet n) := by
  unfold mooreDet pfaffian
  apply Complex.continuous_re.comp
  apply continuous_const.mul
  apply continuous_finsetSum
  intro σ _
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  exact continuous_skewComplexify_entry (σ (i, 0)) (σ (i, 1))
end Rp.Moore
end
end
section
noncomputable section
namespace Rp.Moore
open Matrix Rp.Dir Rp.Quat
open scoped MatrixOrder ComplexOrder
public def mooreDifferentialLinear (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] ℝ where
  toFun := mooreDifferential n A
  map_add' := mooreDifferential_add n A
  map_smul' := fun c D ↦ mooreDifferential_smul n c A D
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
theorem contDiff_mooreDifferential_left (n : ℕ) (k : ℕ∞ω)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    ContDiff ℝ k (fun A ↦ mooreDifferential n A D) := by
  change ContDiff ℝ k (Complex.reCLM ∘ fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    pfaffianDifferential n (skewComplexify A) (skewComplexify D))
  apply (Complex.reCLM.contDiff : ContDiff ℝ k Complex.reCLM).comp
  unfold pfaffianDifferential
  apply contDiff_const.mul
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply ContDiff.sum
  intro i _
  apply ContDiff.mul _ contDiff_const
  apply contDiff_prod
  intro j _
  exact contDiff_skewComplexify_entry k (σ (j, 0)) (σ (j, 1))
end Rp.Moore
end
end
section
noncomputable section
namespace Rp.Quat
open _root_.MeasureTheory
open scoped Topology
variable {E F α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α]
  {μ : Measure α} [IsFiniteMeasure μ]
omit [NormedSpace ℝ E] [ProperSpace E] [NormedSpace ℝ F] [CompleteSpace F] [CompactSpace α] [T2Space α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] in
theorem continuous_section_of_continuousOn {O : Set E} (A : E → α → F)
    (hA : ContinuousOn (Function.uncurry A) (O ×ˢ Set.univ)) {x : E} (hx : x ∈ O) :
    Continuous (A x) := by
  rw [← continuousOn_univ]
  exact hA.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨hx, Set.mem_univ _⟩)
omit [CompleteSpace F] in
theorem hasFDerivAt_integral_compact {O : Set E} (ho : IsOpen O)
    (A : E → α → F) {x : E} (hx : x ∈ O)
    (hA : ContinuousOn (Function.uncurry A) (O ×ˢ Set.univ))
    (hDf : ContinuousOn (fun p : E × α => fderiv ℝ (fun y => A y p.2) p.1)
      (O ×ˢ Set.univ))
    (hD : ∀ y ∈ O, ∀ t, DifferentiableAt ℝ (fun z => A z t) y) :
    HasFDerivAt (fun y => ∫ t, A y t ∂μ) (∫ t, fderiv ℝ (fun y => A y t) x ∂μ) x := by
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have hK : IsCompact (Metric.closedBall x ε ×ˢ (Set.univ : Set α)) :=
    (isCompact_closedBall x ε).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hDf.mono (fun p hp => ⟨hsub hp.1, hp.2⟩))
  have hAc (y : E) (hy : y ∈ O) : Continuous (A y) :=
    continuous_section_of_continuousOn A hA hy
  have hDc : Continuous (fun t => fderiv ℝ (fun y => A y t) x) :=
    continuous_section_of_continuousOn (fun y t => fderiv ℝ (fun z => A z t) y) hDf hx
  have hAi : Integrable (A x) μ := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      (hAc x hx).continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y t => fderiv ℝ (fun z => A z t) y)
    (Metric.closedBall_mem_nhds x hε) ?_ hAi hDc.aestronglyMeasurable
      (bound := fun _ => C) ?_ (integrable_const C) ?_
  · filter_upwards [ho.mem_nhds hx] with y hy
    exact (hAc y hy).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t y hy => hC (y, t) ⟨hy, Set.mem_univ _⟩
  · exact Filter.Eventually.of_forall fun t y hy => (hD y (hsub hy) t).hasFDerivAt
end Rp.Quat
end
end
section
open Filter Set
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
public def mooreLinearization {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (f : CoordinateSpace n 4 → ℝ) (x : CoordinateSpace n 4) : ℝ :=
  Rp.Moore.mooreDifferential n (A x) (quaternionHessian Rp.Quat.fourSlots f x)
end Rp.Dir
end
end
section
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem continuous_realHessian {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (realHessian f) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := h1.fderiv_right (by norm_num)
  unfold realHessian
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (h2.continuous.clm_apply continuous_const).clm_apply continuous_const
theorem continuous_quaternionHessian {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (quaternionHessian e f) := by
  have hH := continuous_realHessian hf
  unfold quaternionHessian Rp.Quat.hessianMap
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  apply continuous_finsetSum
  intro α _
  apply continuous_finsetSum
  intro β _
  exact (((continuous_apply (b, β)).comp ((continuous_apply (a, α)).comp hH))).smul continuous_const
theorem continuous_mooreHessian {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun x ↦ Rp.Moore.mooreDet n (quaternionHessian e f x)) :=
  (Rp.Moore.continuous_mooreDet n).comp (continuous_quaternionHessian e hf)
end Rp.Dir
end
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
section Directional
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def directionalDerivative (f : E → F) (v : E) (x : E) : F := fderiv ℝ f x v
theorem contDiff_directionalDerivative {f : E → F} {m n : WithTop ENat}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (v : E) :
    ContDiff ℝ m (directionalDerivative f v) :=
  (hf.fderiv_right hmn).clm_apply contDiff_const
theorem directionalDerivative_twice {f : E → F} (hf : ContDiff ℝ 2 f) (v w x : E) :
    directionalDerivative (directionalDerivative f w) v x =
      fderiv ℝ (fderiv ℝ f) x v w := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  unfold directionalDerivative
  rw [fderiv_clm_apply (hD x) (differentiableAt_const w)]
  simp
theorem directionalDerivative_comm {f : E → F} (hf : ContDiff ℝ 2 f) (v w x : E) :
    directionalDerivative (directionalDerivative f w) v x =
      directionalDerivative (directionalDerivative f v) w x := by
  rw [directionalDerivative_twice hf, directionalDerivative_twice hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w
theorem directionalDerivative_triple_comm {f : E → F} (hf : ContDiff ℝ 3 f) (v i j x : E) :
    directionalDerivative (directionalDerivative (directionalDerivative f j) i) v x =
      directionalDerivative (directionalDerivative (directionalDerivative f v) j) i x := by
  have hj : ContDiff ℝ 2 (directionalDerivative f j) := contDiff_directionalDerivative hf (by norm_num) j
  rw [directionalDerivative_comm hj]
  have heq : directionalDerivative (directionalDerivative f j) v =
      directionalDerivative (directionalDerivative f v) j := by
    funext y
    exact directionalDerivative_comm (hf.of_le (by norm_num)) v j y
  rw [heq]
theorem hasDerivAt_directional_path {f : E → F} (hf : Differentiable ℝ f) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (directionalDerivative f v (x + t • v)) t := by
  have hl : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using (((hasDerivAt_id t).smul_const v).const_add x)
  exact (hf (x + t • v)).hasFDerivAt.comp_hasDerivAt t hl
end Directional
theorem realHessian_eq_directional {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 2 f) (x : CoordinateSpace n s) (i j : Fin n × Fin s) :
    realHessian f x i j = directionalDerivative
      (directionalDerivative f (coordinateVector j)) (coordinateVector i) x :=
  (directionalDerivative_twice hf _ _ _).symm
theorem hasDerivAt_realHessian_path {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 3 f) (x v : CoordinateSpace n s) (t : ℝ) (i j : Fin n × Fin s) :
    HasDerivAt (fun a : ℝ ↦ realHessian f (x + a • v) i j)
      (realHessian (directionalDerivative f v) (x + t • v) i j) t := by
  have hj : ContDiff ℝ 2 (directionalDerivative f (coordinateVector j)) :=
    contDiff_directionalDerivative hf (by norm_num) _
  have hji : ContDiff ℝ 1 (directionalDerivative (directionalDerivative f (coordinateVector j)) (coordinateVector i)) :=
    contDiff_directionalDerivative hj (by norm_num) _
  have hpath := hasDerivAt_directional_path (hji.differentiable (by norm_num)) x v t
  rw [directionalDerivative_triple_comm hf] at hpath
  have hv : ContDiff ℝ 2 (directionalDerivative f v) := contDiff_directionalDerivative hf (by norm_num) v
  simpa only [realHessian_eq_directional (hf.of_le (by norm_num)), realHessian_eq_directional hv] using hpath
theorem hasDerivAt_quaternionHessian_path {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 3 f) (x v : CoordinateSpace n s)
    (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun a : ℝ ↦ quaternionHessian e f (x + a • v) i j)
      (quaternionHessian e (directionalDerivative f v) (x + t • v) i j) t := by
  unfold quaternionHessian Rp.Quat.hessianMap
  exact HasDerivAt.fun_sum
    (u := Finset.univ) (fun α _ ↦ HasDerivAt.fun_sum (u := Finset.univ)
      (fun β _ ↦ (hasDerivAt_realHessian_path hf x v t (i, α) (j, β)).smul_const (e α * star (e β))))
theorem hasDerivAt_mooreHessian_path {n : ℕ} {f : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) (x v : CoordinateSpace n 4) (t : ℝ) :
    HasDerivAt (fun a : ℝ ↦ Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots f (x + a • v)))
      (mooreLinearization (quaternionHessian Rp.Quat.fourSlots f) (directionalDerivative f v) (x + t • v)) t :=
  Rp.Moore.hasDerivAt_mooreDet_path n _ _ t (hasDerivAt_quaternionHessian_path Rp.Quat.fourSlots hf x v t)
theorem mooreLinearization_directional_eq {n : ℕ} {f F : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) {x : CoordinateSpace n 4} (v : CoordinateSpace n 4)
    (hF : DifferentiableAt ℝ F x)
    (heq : (fun y ↦ Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots f y)) =ᶠ[𝓝 x] F) :
    mooreLinearization (quaternionHessian Rp.Quat.fourSlots f) (directionalDerivative f v) x =
      directionalDerivative F v x := by
  have hc : Continuous (fun a : ℝ ↦ x + a • v) := by fun_prop
  have ht : Tendsto (fun a : ℝ ↦ x + a • v) (𝓝 0) (𝓝 x) := by
    simpa using hc.tendsto 0
  have hD := (hasDerivAt_mooreHessian_path hf x v 0).congr_of_eventuallyEq (heq.comp_tendsto ht).symm
  have hFx : DifferentiableAt ℝ F (x + (0 : ℝ) • v) := by simpa using hF
  have hl : HasDerivAt (fun a : ℝ ↦ x + a • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hFD := hFx.hasFDerivAt.comp_hasDerivAt 0 hl
  simpa only [zero_smul, add_zero, directionalDerivative] using hD.unique hFD
end Rp.Dir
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
noncomputable section
namespace Rp.Dir
section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def affineDerivative (f : E → ℝ) (e : E) (A : E →L[ℝ] E) (x : E) : ℝ :=
  fderiv ℝ f x (e + A x)
theorem contDiff_affineDerivative {f : E → ℝ} {m n : WithTop ENat}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (e : E) (A : E →L[ℝ] E) :
    ContDiff ℝ m (affineDerivative f e A) :=
  (hf.fderiv_right hmn).clm_apply (contDiff_const.add A.contDiff)
theorem directionalDerivative_affineDerivative {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (e : E) (A : E →L[ℝ] E) (v x : E) :
    directionalDerivative (affineDerivative f e A) v x =
      fderiv ℝ f x (A v) + (fderiv ℝ (fderiv ℝ f) x v) (e + A x) := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hX : Differentiable ℝ (fun y : E ↦ e + A y) := (differentiable_const e).add A.differentiable
  unfold directionalDerivative affineDerivative
  rw [fderiv_clm_apply (hD x) (hX x)]
  simp only [fderiv_const_add, ContinuousLinearMap.fderiv, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
theorem hessian_affineDerivative {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    (e : E) (A : E →L[ℝ] E) (v w x : E) :
    (fderiv ℝ (fderiv ℝ (affineDerivative f e A)) x v) w =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v w) (e + A x) +
        (fderiv ℝ (fderiv ℝ f) x v) (A w) +
        (fderiv ℝ (fderiv ℝ f) x w) (A v) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hXf : ContDiff ℝ 2 (affineDerivative f e A) := contDiff_affineDerivative hf (by norm_num) e A
  have hD1 := (hf.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hD2 := ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  have hP : Differentiable ℝ (fun y ↦ fderiv ℝ (fderiv ℝ f) y w) :=
    hD2.clm_apply (differentiable_const w)
  have hQ : Differentiable ℝ (fun y ↦ fderiv ℝ f y (A w)) :=
    hD1.clm_apply (differentiable_const (A w))
  have hX : Differentiable ℝ (fun y : E ↦ e + A y) := (differentiable_const e).add A.differentiable
  have hfirst : directionalDerivative (affineDerivative f e A) w =
      fun y ↦ fderiv ℝ f y (A w) + (fderiv ℝ (fderiv ℝ f) y w) (e + A y) := by
    funext y
    exact directionalDerivative_affineDerivative hf2 e A w y
  rw [← directionalDerivative_twice hXf v w x, hfirst]
  unfold directionalDerivative
  have hadd : fderiv ℝ (fun y ↦ fderiv ℝ f y (A w) +
      (fderiv ℝ (fderiv ℝ f) y w) (e + A y)) x =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (A w)) x +
        fderiv ℝ (fun y ↦ (fderiv ℝ (fderiv ℝ f) y w) (e + A y)) x :=
    ((hQ x).hasFDerivAt.add ((hP x).clm_apply (hX x)).hasFDerivAt).fderiv
  rw [hadd,
    fderiv_clm_apply (hD1 x) (differentiableAt_const (A w)),
    fderiv_clm_apply (hP x) (hX x),
    fderiv_clm_apply (hD2 x) (differentiableAt_const w)]
  simp only [fderiv_const_add, ContinuousLinearMap.fderiv,
    add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  simp [add_comm, add_left_comm]
theorem hessian_directionalDerivative {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    (e v w x : E) :
    (fderiv ℝ (fderiv ℝ (directionalDerivative f e)) x v) w =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v w) e := by
  have heq : affineDerivative f e 0 = directionalDerivative f e := by
    funext y
    simp [affineDerivative, directionalDerivative]
  have h := hessian_affineDerivative hf e 0 v w x
  rw [heq] at h
  simpa using h
end Calculus
end Rp.Dir
end
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem linear_form_factor_of_kernel (f g : E →L[ℝ] ℝ) (hg : g ≠ 0)
    (hker : ∀ v, g v = 0 → f v = 0) : ∃ a : ℝ, f = a • g := by
  have he : ∃ w, g w ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    ext w
    exact h w
  obtain ⟨w, hw⟩ := he
  refine ⟨f w / g w, ?_⟩
  ext v
  have hz : g (v - (g v / g w) • w) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw, sub_self]
  have hfz := hker _ hz
  simp only [map_sub, map_smul, smul_eq_mul] at hfz
  change f v = (f w / g w) * g v
  calc
    f v = (g v / g w) * f w := sub_eq_zero.mp hfz
    _ = _ := by ring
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
theorem level_set_derivative_zero [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} {r' : E →L[ℝ] ℝ} {f : E → F} {f' : E →L[ℝ] F} {x v : E}
    (hr : HasStrictFDerivAt r r' x) (hrne : r' ≠ 0)
    (hf : HasFDerivAt f f' x)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → f y = 0) (hv : r' v = 0) : f' v = 0 := by
  let hsurj := real_linear_form_range_top r' hrne
  let I : r'.ker → E := hr.implicitFunction r r' hsurj (r x)
  have hIx : I 0 = x := hr.implicitFunction_apply_image hsurj
  have hI : HasFDerivAt I r'.ker.subtypeL 0 := (hr.to_implicitFunction hsurj).hasFDerivAt
  have hIt : Tendsto I (𝓝 0) (𝓝 x) := hIx ▸ hI.continuousAt.tendsto
  have hp : Tendsto (fun z : r'.ker ↦ (r x, z)) (𝓝 0) (𝓝 (r x, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hlevel : ∀ᶠ z : r'.ker in 𝓝 0, r (I z) = r x :=
    hp.eventually (hr.map_implicitFunction_eq hsurj)
  have heq : (fun z : r'.ker ↦ f (I z)) =ᶠ[𝓝 0] (fun _ ↦ (0 : F)) := by
    filter_upwards [hIt.eventually hzero, hlevel] with z hz hl
    exact hz hl
  have hfI : HasFDerivAt f f' (I 0) := by simpa only [hIx] using hf
  have hcomp : HasFDerivAt (fun z ↦ f (I z)) (f'.comp r'.ker.subtypeL) 0 := hfI.comp 0 hI
  have hder : f'.comp r'.ker.subtypeL = 0 := by
    rw [← hcomp.fderiv, heq.fderiv_eq]
    simp
  have heval := congrArg (fun L : r'.ker →L[ℝ] F ↦ L ⟨v, hv⟩) hder
  simpa using heval
theorem level_set_gradient_factor [CompleteSpace E]
    {r u : E → ℝ} {x : E}
    (hr : HasStrictFDerivAt r (fderiv ℝ r x) x) (hrne : fderiv ℝ r x ≠ 0)
    (hu : DifferentiableAt ℝ u x)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0) :
    ∃ a : ℝ, fderiv ℝ u x = a • fderiv ℝ r x := by
  apply linear_form_factor_of_kernel _ _ hrne
  intro v hv
  exact level_set_derivative_zero hr hrne hu.hasFDerivAt hzero hv
theorem level_set_tangent_hessian [CompleteSpace E]
    {r u : E → ℝ} {x v z : E} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (hv : fderiv ℝ r x v = 0) (hz : fderiv ℝ r x z = 0) :
    fderiv ℝ (fderiv ℝ u) x v z = a * fderiv ℝ (fderiv ℝ r) x v z := by
  obtain ⟨w, hw⟩ := linear_form_exists_negative (fderiv ℝ r x) hrne
  have hDr (q : E) : ContDiff ℝ 1 (directionalDerivative r q) :=
    contDiff_directionalDerivative hr (by norm_num) q
  have hDu (q : E) : ContDiff ℝ 1 (directionalDerivative u q) :=
    contDiff_directionalDerivative hu (by norm_num) q
  have hlocal : ∀ᶠ y in 𝓝 x, ∀ᶠ p in 𝓝 y, r p = r x → u p = 0 := by
    obtain ⟨U, hU, hUopen, hxU⟩ := mem_nhds_iff.mp hzero
    filter_upwards [hUopen.mem_nhds hxU] with y hy
    exact Filter.mem_of_superset (hUopen.mem_nhds hy) hU
  have hnonzero : ∀ᶠ y in 𝓝 x, directionalDerivative r w y ≠ 0 :=
    ((hDr w).continuous.tendsto x).eventually (eventually_ne_nhds hw.ne)
  have hcross : ∀ᶠ y in 𝓝 x, r y = r x →
      directionalDerivative r w y * directionalDerivative u z y -
        directionalDerivative u w y * directionalDerivative r z y = 0 := by
    filter_upwards [hlocal, hnonzero] with y hy hyn
    intro hry
    have hyrne : fderiv ℝ r y ≠ 0 := by
      intro heq
      exact hyn (by simp [directionalDerivative, heq])
    have hzy : ∀ᶠ p in 𝓝 y, r p = r y → u p = 0 := by
      simpa only [hry] using hy
    obtain ⟨c, hc⟩ := level_set_gradient_factor (hr.hasStrictFDerivAt (by norm_num))
      hyrne ((hu.differentiable (by norm_num)) y) hzy
    simp only [directionalDerivative, hc, smul_apply, smul_eq_mul]
    ring
  have hprod := (((hDr w).differentiable (by norm_num) x).hasFDerivAt.mul
    ((hDu z).differentiable (by norm_num) x).hasFDerivAt).sub
    (((hDu w).differentiable (by norm_num) x).hasFDerivAt.mul
      ((hDr z).differentiable (by norm_num) x).hasFDerivAt)
  have hd := level_set_derivative_zero (hr.hasStrictFDerivAt (by norm_num))
    hrne hprod hcross hv
  have hrr (p q : E) : fderiv ℝ (directionalDerivative r q) x p =
      fderiv ℝ (fderiv ℝ r) x p q := directionalDerivative_twice hr p q x
  have huu (p q : E) : fderiv ℝ (directionalDerivative u q) x p =
      fderiv ℝ (fderiv ℝ u) x p q := directionalDerivative_twice hu p q x
  have huz : directionalDerivative u z x = 0 := by
    simp only [directionalDerivative, hfactor, smul_apply, smul_eq_mul, hz, mul_zero]
  have huw : directionalDerivative u w x = a * fderiv ℝ r x w := by
    simp only [directionalDerivative, hfactor, smul_apply, smul_eq_mul]
  simp only [sub_apply, add_apply, smul_apply,
    smul_eq_mul, hrr, huu] at hd
  rw [huz, huw] at hd
  simp only [directionalDerivative, hz, zero_mul, add_zero] at hd
  have heq : fderiv ℝ r x w * (fderiv ℝ (fderiv ℝ u) x v z -
      a * fderiv ℝ (fderiv ℝ r) x v z) = 0 := by nlinarith [hd]
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hw.ne)
end Rp.Dir
end
end
section
noncomputable section
namespace Rp.Green
open _root_.MeasureTheory Rp.Quat
open scoped ContDiff Topology
universe u v
variable {E A F : Type u} {α : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]
public def partialFirstDerivative (f : E × A → F) (p : E × A) : E →L[ℝ] F :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E A)
omit [ProperSpace E] [CompleteSpace F] in
theorem contDiffOn_partialFirstDerivative {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    {f : E × A → F} (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (partialFirstDerivative f) Ω := by
  exact ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mp hf).2.clm_comp contDiffOn_const
omit [ProperSpace E] [CompleteSpace F] in
theorem hasFDerivAt_first_section {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    {f : E × A → F} (hf : ContDiffOn ℝ ∞ f Ω)
    (x : E) (a : A) (hxa : (x, a) ∈ Ω) :
    HasFDerivAt (fun y => f (y, a)) (partialFirstDerivative f (x, a)) x := by
  have hpair : HasFDerivAt (fun y : E => (y, a)) (ContinuousLinearMap.inl ℝ E A) x := by
    simpa using ((ContinuousLinearMap.inl ℝ E A).hasFDerivAt (x := x)).add_const ((0 : E), a)
  exact ((hf.differentiableOn (by simp) _ hxa).differentiableAt
    (hΩ.mem_nhds hxa)).hasFDerivAt.comp x hpair
end Rp.Green
end
end
section
noncomputable section
namespace Rp.Green
open Set Matrix _root_.MeasureTheory Rp.Quat Rp.Dir Rp.Moore
open scoped ContDiff Matrix.Norms.Elementwise
theorem contDiff_quaternionHessian_infty {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : Rp.Dir.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (Rp.Dir.quaternionHessian e ψ) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have hH : ContDiff ℝ ∞ (Rp.Dir.realHessian ψ) := by
    apply contDiff_pi.mpr
    intro p
    apply contDiff_pi.mpr
    intro q
    exact (hD.clm_apply contDiff_const).clm_apply contDiff_const
  exact (Rp.Quat.hessianCLM e).contDiff.comp hH
end Rp.Green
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
omit [Fintype ι] in
theorem LatticePeriodic.add {f g : E → ℝ} (hf : LatticePeriodic e b f)
    (hg : LatticePeriodic e b g) : LatticePeriodic e b (fun x ↦ f x + g x) := by
  intro x l
  exact congrArg₂ (· + ·) (hf x l) (hg x l)
theorem lattice_translate_eq (e : E ≃L[ℝ] P × V) (x : E) (l : P) :
    e.symm ((e x).1 + l, (e x).2) = e.symm (l, 0) + x := by
  apply e.injective
  simp only [e.apply_symm_apply, map_add]
  exact Prod.ext (add_comm _ _) (zero_add _).symm
omit [Fintype ι] in
theorem LatticePeriodic.fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : LatticePeriodic e b f) : LatticePeriodic e b (_root_.fderiv ℝ f) := by
  intro x l
  let t : E := e.symm ((l : P), 0)
  have htranslate : (fun z ↦ f (t + z)) = f := by
    funext z
    rw [show t + z = e.symm ((e z).1 + (l : P), (e z).2) from
      (lattice_translate_eq e z (l : P)).symm]
    exact hf z l
  rw [lattice_translate_eq]
  change _root_.fderiv ℝ f (t + x) = _root_.fderiv ℝ f x
  calc
    _ = _root_.fderiv ℝ (fun z ↦ f (t + z)) x := (fderiv_comp_add_left t).symm
    _ = _ := by rw [htranslate]
omit [Fintype ι] in
theorem LatticePeriodic.quaternionHessian {n s : ℕ}
    {e : CoordinateSpace n s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {f : CoordinateSpace n s → ℝ} (hf : LatticePeriodic e b f)
    (slots : Fin s → Quaternion ℝ) :
    LatticePeriodic e b (Rp.Dir.quaternionHessian slots f) := by
  intro x l
  unfold Rp.Dir.quaternionHessian Rp.Dir.realHessian
  rw [hf.fderiv.fderiv x l]
end Rp.Dir
end
end
section
open Set InnerProductSpace
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem inner_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v w : E) :
    inner ℝ (fderiv ℝ (gradient f) x v) w = fderiv ℝ (fderiv ℝ f) x v w := by
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hd : fderiv ℝ (gradient f) x =
      (toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
    exact ((toDual ℝ E).symm.hasFDerivAt.comp x (hf₂ x).hasFDerivAt).fderiv
  rw [hd]
  change ((toDual ℝ E) ((toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x v))) w = _
  rw [LinearIsometryEquiv.apply_symm_apply]
theorem fderiv_gradient_isSymmetric {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    (fderiv ℝ (gradient f) x).toLinearMap.IsSymmetric := by
  intro v w
  change inner ℝ (fderiv ℝ (gradient f) x v) w = inner ℝ v (fderiv ℝ (gradient f) x w)
  rw [real_inner_comm (fderiv ℝ (gradient f) x w) v,
    inner_fderiv_gradient hf, inner_fderiv_gradient hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w
end Rp.Ell
end
end
section
open InnerProductSpace
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def ellipticTrace (A : E → E →L[ℝ] E) (f : E → ℝ) (x : E) : ℝ :=
  LinearMap.trace ℝ E ((A x).comp (fderiv ℝ (gradient f) x)).toLinearMap
end Rp.Ell
end
end
section
open InnerProductSpace
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem differentiable_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (gradient f) :=
  (toDual ℝ E).symm.differentiable.comp
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
theorem gradient_add_smul {f g : E → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (c : ℝ) (x : E) :
    gradient (fun y ↦ f y + c • g y) x = gradient f x + c • gradient g x := by
  have hD : fderiv ℝ (fun y ↦ f y + c • g y) x =
      fderiv ℝ f x + c • fderiv ℝ g x :=
    ((hf x).hasFDerivAt.add ((hg x).hasFDerivAt.const_smul c)).fderiv
  simp only [gradient, hD, map_add, map_smul]
theorem ellipticTrace_add_smul (A : E → E →L[ℝ] E) {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (c : ℝ) (x : E) :
    ellipticTrace A (fun y ↦ f y + c • g y) x =
      ellipticTrace A f x + c * ellipticTrace A g x := by
  have hgrad : gradient (fun y ↦ f y + c • g y) =
      fun y ↦ gradient f y + c • gradient g y :=
    funext (gradient_add_smul (hf.differentiable (by norm_num))
      (hg.differentiable (by norm_num)) c)
  have hD : fderiv ℝ (gradient (fun y ↦ f y + c • g y)) x =
      fderiv ℝ (gradient f) x + c • fderiv ℝ (gradient g) x := by
    rw [hgrad]
    exact ((differentiable_gradient hf x).hasFDerivAt.add
      ((differentiable_gradient hg x).hasFDerivAt.const_smul c)).fderiv
  unfold ellipticTrace
  rw [hD, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul]
  rfl
end Rp.Ell
end
end
section
open InnerProductSpace
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem operator_rankOne_basis {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E) :
    A = ∑ j, rankOne ℝ (A (b j)) (b j) := by
  ext x
  simp only [sum_apply, rankOne_apply]
  calc
    A x = A (∑ j, inner ℝ (b j) x • b j) := by rw [b.sum_repr']
    _ = ∑ j, inner ℝ (b j) x • A (b j) := by simp only [map_sum, map_smul]
omit [FiniteDimensional ℝ E] in
theorem operator_rankOne_double_basis {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E) :
    A = ∑ j, ∑ i, inner ℝ (b i) (A (b j)) • rankOne ℝ (b i) (b j) := by
  ext x
  simp only [sum_apply, smul_apply, rankOne_apply]
  calc
    A x = ∑ j, inner ℝ (b j) x • A (b j) := by
      have h := congrArg (fun T : E →L[ℝ] E ↦ T x) (operator_rankOne_basis b A)
      simpa only [sum_apply, rankOne_apply] using h
    _ = ∑ j, ∑ i, inner ℝ (b i) (A (b j)) • (inner ℝ (b j) x • b i) := by
      apply Finset.sum_congr rfl
      intro j _
      conv_lhs => rw [← b.sum_repr' (A (b j))]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, smul_smul, mul_comm]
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
theorem ellipticTrace_congr_germ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E → E →L[ℝ] E) {f g : E → ℝ} {x : E}
    (hfg : f =ᶠ[𝓝 x] g) : ellipticTrace A f x = ellipticTrace A g x := by
  have hgrad : gradient f =ᶠ[𝓝 x] gradient g := by
    filter_upwards [hfg.eventuallyEq_nhds] with y hy
    exact congrArg ((toDual ℝ E).symm) (hy.fderiv_eq (𝕜 := ℝ))
  simp only [ellipticTrace, hgrad.fderiv_eq (𝕜 := ℝ)]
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
theorem exists_contDiff_extension_near_point {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {k : ℕ} {x : E} (hf : ContDiffAt ℝ k f x) :
    ∃ g : E → ℝ, ContDiff ℝ k g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨g, hg, heq⟩ := Rp.Ell.exists_contDiff_extension_near_compact
    (K := {x}) isCompact_singleton (fun y hy ↦ by
      have hyx : y = x := mem_singleton_iff.mp hy
      simpa only [hyx] using hf)
  exact ⟨g, hg, heq x (mem_singleton x)⟩
end Rp.Dir
end
end
section
open Set Filter
open scoped Topology ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem mem_interior_sublevel_of_neg {E : Type*} [TopologicalSpace E]
    {r : E → ℝ} (hr : Continuous r) {x : E} (hx : r x < 0) :
    x ∈ interior {y | r y ≤ 0} := by
  apply mem_interior.mpr
  exact ⟨{y | r y < 0}, fun y (hy : r y < 0) ↦ hy.le, isOpen_lt hr continuous_const, hx⟩
theorem sublevel_subset_closure_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E → ℝ} (hr : ContDiff ℝ 1 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    {x | r x ≤ 0} ⊆ closure (interior {x | r x ≤ 0}) := by
  intro x hx
  by_cases hz : r x = 0
  · obtain ⟨v, hv⟩ := linear_form_exists_negative (fderiv ℝ r x) (hreg x hz)
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
    have hr' : DifferentiableAt ℝ r (x + (0 : ℝ) • v) := by
      simpa using hr.differentiable (by norm_num) x
    have hslope : Tendsto (fun t : ℝ ↦ r (x + t • v) / t) (𝓝[>] 0)
        (𝓝 (fderiv ℝ r x v)) := by
      simpa [hz, div_eq_inv_mul] using
        (hr'.hasFDerivAt.comp_hasDerivAt 0 hline).tendsto_slope_zero_right
    have hpoint : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
      simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ interior {x | r x ≤ 0} := by
      filter_upwards [hslope.eventually (eventually_lt_nhds hv), self_mem_nhdsWithin] with t ht htp
      apply mem_interior_sublevel_of_neg hr.continuous
      simpa using (div_lt_iff₀ (show 0 < t from htp)).mp ht
    exact mem_closure_of_tendsto hpoint hnear
  · exact subset_closure (mem_interior_sublevel_of_neg hr.continuous (lt_of_le_of_ne hx hz))
theorem equality_on_regular_sublevel_of_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r f g : E → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ x ∈ interior {x | r x ≤ 0}, f x = g x) :
    ∀ x, r x ≤ 0 → f x = g x := by
  intro x hx
  exact closure_minimal heq (isClosed_eq hf hg) (sublevel_subset_closure_interior hr hreg hx)
end Rp.Dir
end
end
section
open Set Filter
open scoped Topology
noncomputable section
namespace Rp.Dir
theorem neg_of_mem_interior_regular_sublevel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E → ℝ}
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) {x : E}
    (hx : x ∈ interior {y | r y ≤ 0}) : r x < 0 := by
  have hle : r x ≤ 0 := interior_subset (s := {y | r y ≤ 0}) hx
  by_contra hn
  have hz : r x = 0 := le_antisymm hle (le_of_not_gt hn)
  have hmax : IsLocalMax r x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    simpa only [hz] using hy
  exact hreg x hz hmax.fderiv_eq_zero
end Rp.Dir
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
open InnerProductSpace
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def traceRight (H : E →L[ℝ] E) : (E →L[ℝ] E) →ₗ[ℝ] ℝ where
  toFun T := LinearMap.trace ℝ E (T.comp H).toLinearMap
  map_add' T U := by
    change LinearMap.trace ℝ E
      (T.toLinearMap.comp H.toLinearMap + U.toLinearMap.comp H.toLinearMap) = _
    exact map_add _ _ _
  map_smul' c T := by
    change LinearMap.trace ℝ E (c • T.toLinearMap.comp H.toLinearMap) = _
    exact map_smul _ _ _
theorem traceRight_rankOne (H : E →L[ℝ] E) (u v : E) :
    traceRight H (rankOne ℝ u v) = inner ℝ v (H u) := by
  change LinearMap.trace ℝ E ((rankOne ℝ u v).toLinearMap * H.toLinearMap) = _
  rw [LinearMap.trace_mul_comm]
  have heq : H.comp (rankOne ℝ u v) = rankOne ℝ (H u) v := by
    ext x
    simp [rankOne_apply]
  change LinearMap.trace ℝ E (H.comp (rankOne ℝ u v)).toLinearMap = _
  rw [heq, trace_rankOne]
public def symmetricTraceDual {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) : E →L[ℝ] E :=
  ∑ j, ∑ i, (L (rankOne ℝ (b i) (b j)) / 2) •
    (rankOne ℝ (b j) (b i) + rankOne ℝ (b i) (b j))
omit [FiniteDimensional ℝ E] in
theorem symmetricTraceDual_isSymmetric {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) :
    (symmetricTraceDual b L).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (symmetricTraceDual b L x) y =
    inner ℝ x (symmetricTraceDual b L y)
  simp only [symmetricTraceDual, sum_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_apply, add_apply,
    rankOne_apply, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, starRingEnd_apply, star_trivial]
  rw [real_inner_comm x (b j), real_inner_comm x (b i)]
  ring
theorem symmetricTraceDual_represents {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ)
    (H : E →L[ℝ] E) (hH : H.toLinearMap.IsSymmetric) :
    traceRight H (symmetricTraceDual b L) = L H := by
  conv_rhs => rw [operator_rankOne_double_basis b H]
  simp only [symmetricTraceDual, map_sum, map_smul, map_add,
    traceRight_rankOne, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have hs : inner ℝ (b j) (H (b i)) = inner ℝ (b i) (H (b j)) := by
    exact (hH (b j) (b i)).symm.trans (real_inner_comm _ _)
  rw [hs]
  ring
theorem symmetricTraceDual_symbol {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) (v : E) :
    inner ℝ v (symmetricTraceDual b L v) = L (rankOne ℝ v v) := by
  have hr : (rankOne ℝ v v).toLinearMap.IsSymmetric := by
    intro x y
    simp only [ContinuousLinearMap.coe_coe, rankOne_apply,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    rw [real_inner_comm x v]
    ring
  have h := symmetricTraceDual_represents b L (rankOne ℝ v v) hr
  have hc : traceRight (rankOne ℝ v v) (symmetricTraceDual b L) =
      traceRight (symmetricTraceDual b L) (rankOne ℝ v v) := by
    change LinearMap.trace ℝ E
      ((symmetricTraceDual b L).toLinearMap * (rankOne ℝ v v).toLinearMap) =
      LinearMap.trace ℝ E
        ((rankOne ℝ v v).toLinearMap * (symmetricTraceDual b L).toLinearMap)
    rw [LinearMap.trace_mul_comm]
  rw [hc, traceRight_rankOne] at h
  exact h
end Rp.Ell
end
end
section
open InnerProductSpace
open scoped Matrix
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore Rp.Ell
public def operatorCoordinateMatrix {n s : ℕ} :
    (CoordinateSpace n s →L[ℝ] CoordinateSpace n s) →ₗ[ℝ]
      Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ where
  toFun H i j := inner ℝ (H (coordinateVector i)) (coordinateVector j)
  map_add' H K := by
    ext i j
    change inner ℝ ((H + K) (coordinateVector i)) (coordinateVector j) =
      inner ℝ (H (coordinateVector i)) (coordinateVector j) +
        inner ℝ (K (coordinateVector i)) (coordinateVector j)
    simp only [add_apply, inner_add_left]
  map_smul' c H := by
    ext i j
    change inner ℝ ((c • H) (coordinateVector i)) (coordinateVector j) =
      c * inner ℝ (H (coordinateVector i)) (coordinateVector j)
    simp only [smul_apply, inner_smul_left, starRingEnd_apply, star_trivial]
theorem operatorCoordinateMatrix_fderiv_gradient {n s : ℕ}
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) (x : CoordinateSpace n s) :
    operatorCoordinateMatrix (fderiv ℝ (gradient f) x) = realHessian f x := by
  ext i j
  exact Rp.Ell.inner_fderiv_gradient hf x (coordinateVector i) (coordinateVector j)
theorem operatorCoordinateMatrix_rankOne {n s : ℕ} (v : CoordinateSpace n s) :
    operatorCoordinateMatrix (rankOne ℝ v v) = fun i j ↦ v i * v j := by
  ext i j
  change inner ℝ (rankOne ℝ v v (coordinateVector i)) (coordinateVector j) = v i * v j
  simp [rankOne_apply, coordinateVector,
    EuclideanSpace.inner_single_right]
public def logOperatorFunctional {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) →ₗ[ℝ] ℝ :=
  (Rp.Moore.mooreDet n A)⁻¹ • (Rp.Moore.mooreDifferentialLinear n A).comp
    ((hessianMatrixLinear Rp.Quat.fourSlots).comp operatorCoordinateMatrix)
theorem logOperatorFunctional_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) :
    logOperatorFunctional A H =
      Rp.Moore.mooreDifferential n A (Rp.Quat.hessianMap Rp.Quat.fourSlots (operatorCoordinateMatrix H)) /
        Rp.Moore.mooreDet n A := by
  change (Rp.Moore.mooreDet n A)⁻¹ *
    Rp.Moore.mooreDifferential n A (Rp.Quat.hessianMap Rp.Quat.fourSlots (operatorCoordinateMatrix H)) = _
  ring
public def logRealOperator {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
  Rp.Ell.symmetricTraceDual (EuclideanSpace.basisFun (Fin n × Fin 4) ℝ)
    (logOperatorFunctional A)
theorem logRealOperator_isSymmetric {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (logRealOperator A).toLinearMap.IsSymmetric :=
  Rp.Ell.symmetricTraceDual_isSymmetric _ _
theorem logRealOperator_linearization {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    {f : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 2 f) (x : CoordinateSpace n 4) :
    Rp.Ell.ellipticTrace (fun y ↦ logRealOperator (A y)) f x =
      mooreLinearization A f x / Rp.Moore.mooreDet n (A x) := by
  change Rp.Ell.traceRight (fderiv ℝ (gradient f) x)
    (Rp.Ell.symmetricTraceDual _ (logOperatorFunctional (A x))) = _
  rw [Rp.Ell.symmetricTraceDual_represents _ _ _ (Rp.Ell.fderiv_gradient_isSymmetric hf x),
    logOperatorFunctional_apply, operatorCoordinateMatrix_fderiv_gradient hf]
  rfl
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
public def boundedEvaluation (x : X) : (X →ᵇ F) →L[ℝ] F :=
  BoundedContinuousFunction.evalCLM ℝ x
theorem isClosed_holderGraph (α : ℝ) :
    IsClosed (holderGraph X F α : Set ((X →ᵇ F) × (DistinctPairs X →ᵇ F))) := by
  change IsClosed {p : (X →ᵇ F) × (DistinctPairs X →ᵇ F) | ∀ q : DistinctPairs X,
    (dist q.val.1 q.val.2) ^ α • p.2 q = p.1 q.val.1 - p.1 q.val.2}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro q
  exact isClosed_eq
    (((boundedEvaluation q).continuous.comp continuous_snd).const_smul _)
    (((boundedEvaluation q.val.1).continuous.comp continuous_fst).sub
      ((boundedEvaluation q.val.2).continuous.comp continuous_fst))
public instance {α : ℝ} [CompleteSpace F] : CompleteSpace (HolderMap X F α) :=
  (isClosed_holderGraph (X := X) (F := F) α).isComplete.completeSpace_coe
namespace HolderMap
variable {α : ℝ}
public def value (f : HolderMap X F α) : X →ᵇ F := f.val.1
theorem value_norm_le (f : HolderMap X F α) : ‖HolderMap.value f‖ ≤ ‖f‖ :=
  le_max_left _ _
theorem norm_value_le (f : HolderMap X F α) (x : X) : ‖HolderMap.value f x‖ ≤ ‖f‖ :=
  ((HolderMap.value f).norm_coe_le_norm x).trans (HolderMap.value_norm_le f)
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
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Rp.Hld
variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
public def differenceQuotient (α : ℝ) (f : X → F) (q : DistinctPairs X) : F :=
  ((dist q.val.1 q.val.2) ^ α)⁻¹ • (f q.val.1 - f q.val.2)
theorem continuous_differenceQuotient {α : ℝ} (hα : 0 ≤ α) {f : X → F}
    (hf : Continuous f) : Continuous (differenceQuotient α f) := by
  have hd : Continuous (fun q : DistinctPairs X ↦ dist q.val.1 q.val.2) :=
    continuous_subtype_val.fst.dist continuous_subtype_val.snd
  have hw : Continuous (fun q : DistinctPairs X ↦ ((dist q.val.1 q.val.2) ^ α)⁻¹) :=
    ((Real.continuous_rpow_const hα).comp hd).inv₀
      (fun q ↦ (Real.rpow_pos_of_pos (dist_pos.mpr q.property) α).ne')
  exact hw.smul ((hf.comp continuous_subtype_val.fst).sub
    (hf.comp continuous_subtype_val.snd))
theorem norm_differenceQuotient_le {α C : ℝ} {f : X → F}
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) (q : DistinctPairs X) :
    ‖differenceQuotient α f q‖ ≤ C := by
  have hw : 0 < (dist q.val.1 q.val.2) ^ α :=
    Real.rpow_pos_of_pos (dist_pos.mpr q.property) α
  unfold differenceQuotient
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw)]
  calc
    _ ≤ ((dist q.val.1 q.val.2) ^ α)⁻¹ * (C * (dist q.val.1 q.val.2) ^ α) :=
      mul_le_mul_of_nonneg_left (hf _ _) (inv_nonneg.mpr hw.le)
    _ = C := by field_simp
namespace HolderMap
public def ofBounded {α : ℝ} (hα : 0 ≤ α) (f : X →ᵇ F) {C : ℝ}
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) : HolderMap X F α := by
  let q : DistinctPairs X →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (differenceQuotient α f) (continuous_differenceQuotient hα f.continuous) C
    (norm_differenceQuotient_le hf)
  refine ⟨(f, q), ?_⟩
  intro p
  change (dist p.val.1 p.val.2) ^ α •
      (((dist p.val.1 p.val.2) ^ α)⁻¹ • (f p.val.1 - f p.val.2)) = _
  rw [smul_smul, mul_inv_cancel₀ (Real.rpow_pos_of_pos (dist_pos.mpr p.property) α).ne', one_smul]
theorem norm_ofBounded_le {α : ℝ} (hα : 0 ≤ α) (f : X →ᵇ F) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) :
    ‖HolderMap.ofBounded hα f hf‖ ≤ max ‖f‖ C := by
  change max ‖f‖ ‖BoundedContinuousFunction.ofNormedAddCommGroup
    (differenceQuotient α f) (continuous_differenceQuotient hα f.continuous) C
    (norm_differenceQuotient_le hf)‖ ≤ max ‖f‖ C
  apply max_le_max le_rfl
  exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hC
    (norm_differenceQuotient_le hf)
theorem value_injective {α : ℝ} : Function.Injective (HolderMap.value (X := X) (F := F) (α := α)) := by
  intro f g hfg
  apply Subtype.ext
  apply Prod.ext
  · exact hfg
  · apply BoundedContinuousFunction.ext
    intro q
    have heval (x) : f.val.1 x = g.val.1 x := congrArg (fun h : X →ᵇ F ↦ h x) hfg
    have h : (dist q.val.1 q.val.2) ^ α • f.val.2 q =
        (dist q.val.1 q.val.2) ^ α • g.val.2 q := by
      rw [f.property q, g.property q, heval, heval]
    have hw : (dist q.val.1 q.val.2) ^ α ≠ 0 :=
      (Real.rpow_pos_of_pos (dist_pos.mpr q.property) α).ne'
    have hi := congrArg (fun z : F ↦ ((dist q.val.1 q.val.2) ^ α)⁻¹ • z) h
    simpa only [smul_smul, inv_mul_cancel₀ hw, one_smul] using hi
end HolderMap
end Rp.Hld
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Rp.Hld.HolderMap
theorem norm_le_of_bounds {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (f : HolderMap X F α)
    (hv : ∀ x, ‖HolderMap.value f x‖ ≤ C)
    (hh : ∀ x y, ‖HolderMap.value f x - HolderMap.value f y‖ ≤ C * (dist x y) ^ α) : ‖f‖ ≤ C := by
  have heq : f = HolderMap.ofBounded hα (HolderMap.value f) hh := HolderMap.value_injective rfl
  have hb := HolderMap.norm_ofBounded_le hα (HolderMap.value f) hC hh
  rw [← heq] at hb
  exact hb.trans (max_le ((BoundedContinuousFunction.norm_le hC).mpr hv) le_rfl)
end Rp.Hld.HolderMap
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
theorem uniform_limit_zeroExtend {E Y : Type*} [UniformSpace Y] [Zero Y]
    {K : Set E} {u : ℕ → E → Y} {v : K → Y}
    (h : TendstoUniformly (fun k (x : K) ↦ u k x) v atTop) :
    TendstoUniformlyOn u (zeroExtend v) atTop K := by
  intro U hU
  filter_upwards [h U hU] with k hk
  intro x hx
  simpa only [zeroExtend_apply v hx] using hk ⟨x, hx⟩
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
theorem isClosed_derivativeGraph {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) :
    IsClosed (derivativeGraph (F := F) hΩK : Set ((K →ᵇ F) × (K →ᵇ (E →L[ℝ] F)))) := by
  let : MetricSpace (K →ᵇ F) := BoundedContinuousFunction.instMetricSpace
  let : MetricSpace (K →ᵇ (E →L[ℝ] F)) := BoundedContinuousFunction.instMetricSpace
  apply IsSeqClosed.isClosed
  intro p q hp hq
  have hf : TendstoUniformly (fun k x ↦ (p k).1 x) q.1 atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      ((continuous_fst.tendsto q).comp hq)
  have hD : TendstoUniformly (fun k x ↦ (p k).2 x) q.2 atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      ((continuous_snd.tendsto q).comp hq)
  have hf' : TendstoUniformly (fun k (x : K) ↦ boundedZeroExtension (p k).1 x)
      (fun x ↦ q.1 x) atTop := by
    have heq : (fun k (x : K) ↦ boundedZeroExtension (p k).1 x) =
        fun k (x : K) ↦ (p k).1 x := by
      funext k x
      exact boundedZeroExtension_apply _ x.property
    rw [heq]
    exact hf
  have hD' : TendstoUniformly (fun k (x : K) ↦ boundedZeroExtension (p k).2 x)
      (fun x ↦ q.2 x) atTop := by
    have heq : (fun k (x : K) ↦ boundedZeroExtension (p k).2 x) =
        fun k (x : K) ↦ (p k).2 x := by
      funext k x
      exact boundedZeroExtension_apply _ x.property
    rw [heq]
    exact hD
  have hflim : TendstoUniformlyOn (fun k ↦ boundedZeroExtension (p k).1)
      (boundedZeroExtension q.1) atTop Ω := (Rp.Dir.uniform_limit_zeroExtend hf').mono hΩK
  have hDlim : TendstoLocallyUniformlyOn (fun k ↦ boundedZeroExtension (p k).2)
      (boundedZeroExtension q.2) atTop Ω :=
    ((Rp.Dir.uniform_limit_zeroExtend hD').mono hΩK).tendstoLocallyUniformlyOn
  intro x hx
  have hh := hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hDlim
    (fun k y hy ↦ by
      rw [boundedZeroExtension_apply _ (hΩK hy)]
      exact hp k y hy)
    (fun y hy ↦ hflim.tendsto_at hy) hx
  rwa [boundedZeroExtension_apply _ (hΩK hx)] at hh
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
theorem isClosed_secondJetGraph {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (α : ℝ) :
    IsClosed (secondJetGraph (F := F) hΩK α : Set (SecondJetAmbient (F := F) K α)) := by
  exact ((isClosed_derivativeGraph (F := F) hΩ hΩK).preimage
    (valueGradientMap K α).continuous).inter
    ((isClosed_derivativeGraph (F := E →L[ℝ] F) hΩ hΩK).preimage
      (gradientHessianMap K α).continuous)
public instance {Ω K : Set E} [Fact (IsOpen Ω)] (hΩK : Ω ⊆ K) (α : ℝ) [CompleteSpace F] :
    CompleteSpace (C2Holder (F := F) hΩK α) := by
  let : CompleteSpace (E →L[ℝ] F) := inferInstance
  let : CompleteSpace (E →L[ℝ] E →L[ℝ] F) := inferInstance
  let : CompleteSpace (K →ᵇ F) := inferInstance
  let : CompleteSpace (K →ᵇ (E →L[ℝ] F)) := inferInstance
  let : CompleteSpace (HolderMap K (E →L[ℝ] E →L[ℝ] F) α) := inferInstance
  let : CompleteSpace ((K →ᵇ (E →L[ℝ] F)) ×
      HolderMap K (E →L[ℝ] E →L[ℝ] F) α) := inferInstance
  let : CompleteSpace (SecondJetAmbient (F := F) K α) := inferInstance
  exact (isClosed_secondJetGraph (F := F) Fact.out hΩK α).isComplete.completeSpace_coe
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
theorem norm_value_le (f : C2Holder (F := F) hΩK α) : ‖C2Holder.value f‖ ≤ ‖f‖ := le_max_left _ _
theorem norm_firstDerivative_le (f : C2Holder (F := F) hΩK α) :
    ‖C2Holder.firstDerivative f‖ ≤ ‖f‖ := (le_max_left _ _).trans (le_max_right _ _)
theorem secondDerivative_holder (f : C2Holder (F := F) hΩK α) (x y : K) :
    ‖C2Holder.secondDerivative f x - C2Holder.secondDerivative f y‖ ≤ ‖f‖ * (dist x y) ^ α := by
  have hh := Rp.Hld.HolderMap.norm_sub_le f.val.2.2 x y
  exact hh.trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg dist_nonneg _))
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
theorem genuine_derivatives (hΩ : IsOpen Ω) (f : C2Holder (F := F) hΩK α)
    {x : E} (hx : x ∈ Ω) :
    fderiv ℝ (boundedZeroExtension (C2Holder.value f)) x = C2Holder.firstDerivative f ⟨x, hΩK hx⟩ ∧
    fderiv ℝ (fderiv ℝ (boundedZeroExtension (C2Holder.value f))) x =
      C2Holder.secondDerivative f ⟨x, hΩK hx⟩ := by
  refine ⟨(C2Holder.hasFDerivAt_value f hx).fderiv, ?_⟩
  have heq : fderiv ℝ (boundedZeroExtension (C2Holder.value f)) =ᶠ[𝓝 x]
      boundedZeroExtension (C2Holder.firstDerivative f) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact (C2Holder.hasFDerivAt_value_extension f hy).fderiv
  exact heq.fderiv_eq.trans (C2Holder.hasFDerivAt_firstDerivative f hx).fderiv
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
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Rp.Hld
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def boundedRestriction {K : Set E} (f : E → F) (hf : ContinuousOn f K) (C : ℝ)
    (hC : ∀ x ∈ K, ‖f x‖ ≤ C) : K →ᵇ F :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : K ↦ f x)
    (continuousOn_iff_continuous_domRestrict.mp hf) C (fun x ↦ hC x x.property)
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem boundedRestriction_germ {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (f : E → F) (hf : ContinuousOn f K) (C : ℝ) (hC : ∀ x ∈ K, ‖f x‖ ≤ C)
    {x : E} (hx : x ∈ Ω) :
    boundedZeroExtension (boundedRestriction f hf C hC) =ᶠ[𝓝 x] f := by
  filter_upwards [hΩ.mem_nhds hx] with y hy
  rw [boundedZeroExtension_apply _ (hΩK hy)]
  rfl
namespace C2Holder
public def ofContDiff {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) {α : ℝ} (hα : 0 ≤ α)
    (f : E → F) (hf : ContDiff ℝ 2 f) {M₀ M₁ M₂ H : ℝ}
    (h₀ : ∀ x ∈ K, ‖f x‖ ≤ M₀)
    (h₁ : ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ M₁)
    (h₂ : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂)
    (hh : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ H * (dist x y) ^ α) :
    C2Holder (F := F) hΩK α := by
  have hf₁ : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := hf₁.fderiv_right (by norm_num)
  let v := boundedRestriction f hf.continuous.continuousOn M₀ h₀
  let G := boundedRestriction (fderiv ℝ f) hf₁.continuous.continuousOn M₁ h₁
  let B := boundedRestriction (fderiv ℝ (fderiv ℝ f)) hf₂.continuous.continuousOn M₂ h₂
  let J := Rp.Hld.HolderMap.ofBounded hα B (fun x y ↦ hh x x.property y y.property)
  refine ⟨(v, G, J), ?_, ?_⟩
  · intro x hx
    change HasFDerivAt (boundedZeroExtension v) (fderiv ℝ f x) x
    exact ((hf.differentiable (by norm_num) x).hasFDerivAt).congr_of_eventuallyEq
      (boundedRestriction_germ hΩ hΩK f hf.continuous.continuousOn M₀ h₀ hx)
  · intro x hx
    change HasFDerivAt (boundedZeroExtension G) (fderiv ℝ (fderiv ℝ f) x) x
    exact ((hf₁.differentiable (by norm_num) x).hasFDerivAt).congr_of_eventuallyEq
      (boundedRestriction_germ hΩ hΩK (fderiv ℝ f) hf₁.continuous.continuousOn M₁ h₁ hx)
section Evaluation
variable {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) {α : ℝ} (hα : 0 ≤ α)
  (f : E → F) (hf : ContDiff ℝ 2 f) {M₀ M₁ M₂ H : ℝ}
  (h₀ : ∀ x ∈ K, ‖f x‖ ≤ M₀)
  (h₁ : ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ M₁)
  (h₂ : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂)
  (hh : ∀ x ∈ K, ∀ y ∈ K,
    ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ H * (dist x y) ^ α)
@[simp] theorem value_ofContDiff (x : K) :
    C2Holder.value (C2Holder.ofContDiff hΩ hΩK hα f hf h₀ h₁ h₂ hh) x = f x := rfl
@[simp] theorem firstDerivative_ofContDiff (x : K) :
    C2Holder.firstDerivative (C2Holder.ofContDiff hΩ hΩK hα f hf h₀ h₁ h₂ hh) x = fderiv ℝ f x := rfl
@[simp] theorem secondDerivative_ofContDiff (x : K) :
    C2Holder.secondDerivative (C2Holder.ofContDiff hΩ hΩK hα f hf h₀ h₁ h₂ hh) x =
      fderiv ℝ (fderiv ℝ f) x := rfl
end Evaluation
end C2Holder
end Rp.Hld
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Rp.Hld
namespace C2Holder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance normFirstDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance normFirstDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance normSecondDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance normSecondDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
@[simp] theorem value_sub (f g : C2Holder (F := F) hΩK α) :
    C2Holder.value (f - g) = C2Holder.value f - C2Holder.value g := rfl
@[simp] theorem firstDerivative_sub (f g : C2Holder (F := F) hΩK α) :
    C2Holder.firstDerivative (f - g) = C2Holder.firstDerivative f - C2Holder.firstDerivative g := rfl
@[simp] theorem secondDerivative_sub (f g : C2Holder (F := F) hΩK α) :
    C2Holder.secondDerivative (f - g) = C2Holder.secondDerivative f - C2Holder.secondDerivative g := rfl
theorem norm_le_of_bounds (hα : 0 ≤ α) {C : ℝ} (hC : 0 ≤ C)
    (f : C2Holder (F := F) hΩK α)
    (h₀ : ∀ x, ‖C2Holder.value f x‖ ≤ C)
    (h₁ : ∀ x, ‖C2Holder.firstDerivative f x‖ ≤ C)
    (h₂ : ∀ x, ‖C2Holder.secondDerivative f x‖ ≤ C)
    (hh : ∀ x y, ‖C2Holder.secondDerivative f x - C2Holder.secondDerivative f y‖ ≤ C * (dist x y) ^ α) :
    ‖f‖ ≤ C := by
  have hb₀ : ‖f.val.1‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr h₀
  have hb₁ : ‖f.val.2.1‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr h₁
  have hb₂ : ‖f.val.2.2‖ ≤ C := Rp.Hld.HolderMap.norm_le_of_bounds hα hC _ h₂ hh
  exact max_le hb₀ (max_le hb₁ hb₂)
end C2Holder
end Rp.Hld
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Pointwise
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def rieszBallMass (μ : Measure E) (α : ℝ) : ℝ :=
  ∫ y in ball (0 : E) 1, ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ)) ∂μ
omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem rieszBallMass_nonneg (μ : Measure E) (α : ℝ) : 0 ≤ rieszBallMass μ α :=
  integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg y) _
theorem integrableOn_riesz_majorant (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 1 ≤ Module.finrank ℝ E) {α : ℝ} (hα : 0 < α) (R : ℝ) :
    IntegrableOn (fun y : E => ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ))) (ball 0 R) μ := by
  apply integrableOn_ball_of_norm_le_rpow hd (C := 1)
    (α := (Module.finrank ℝ E : ℝ) - α) (by linarith)
  · filter_upwards with y
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _),
      neg_sub, one_mul]
    exact le_rfl
  · exact (by fun_prop : Measurable (fun y : E => ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ)))).aestronglyMeasurable
theorem integral_riesz_majorant_ball (μ : Measure E) [μ.IsAddHaarMeasure]
    (α : ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ y in ball (0 : E) R, ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ)) ∂μ) =
      R ^ α * rieszBallMass μ α := by
  have he := μ.setIntegral_comp_smul_of_pos
    (fun y : E => ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ))) (ball (0 : E) 1) hR
  have himage : R • ball (0 : E) 1 = ball 0 R := by
    rw [_root_.smul_ball hR.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hR, mul_one]
  have hf (y : E) : ‖R • y‖ ^ (α - (Module.finrank ℝ E : ℝ)) =
      R ^ (α - (Module.finrank ℝ E : ℝ)) * ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, Real.mul_rpow hR.le (norm_nonneg y)]
  simp only [himage, hf, integral_const_mul, smul_eq_mul] at he
  have hp : R ^ Module.finrank ℝ E * R ^ (α - (Module.finrank ℝ E : ℝ)) = R ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR]
    congr 1
    ring
  have hh := congrArg (fun t : ℝ => R ^ Module.finrank ℝ E * t) he
  rw [← mul_assoc, hp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul] at hh
  exact hh.symm
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Pointwise
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def rieszTailMass (μ : Measure E) (α : ℝ) : ℝ :=
  ∫ y in {y : E | 1 < ‖y‖}, ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1) ∂μ
omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem rieszTailMass_nonneg (μ : Measure E) (α : ℝ) : 0 ≤ rieszTailMass μ α :=
  integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg y) _
theorem integrableOn_riesz_tail (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 1 ≤ Module.finrank ℝ E) {α R : ℝ} (hα : α < 1) (hR : 0 < R) :
    IntegrableOn (fun y : E => ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1))
      {y : E | R < ‖y‖} μ := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let g : ℝ → ℝ := (Ioi R).indicator (fun r => r ^ (α - (Module.finrank ℝ E : ℝ) - 1))
  have hscalar : IntegrableOn
      (fun r : ℝ => r ^ (Module.finrank ℝ E - 1) * r ^ (α - (Module.finrank ℝ E : ℝ) - 1))
      (Ioi R) := by
    apply (integrableOn_Ioi_rpow_of_lt (show α - 2 < -1 by linarith) hR).congr_fun _ measurableSet_Ioi
    intro r hr
    have hr0 : 0 < r := hR.trans hr
    dsimp only
    rw [← Real.rpow_natCast, ← Real.rpow_add hr0]
    congr 1
    rw [Nat.cast_sub hd]
    push_cast
    ring
  have hwhole := hscalar.integrable_indicator measurableSet_Ioi
  have heq (r : ℝ) : r ^ (Module.finrank ℝ E - 1) • g r =
      (Ioi R).indicator
        (fun r : ℝ => r ^ (Module.finrank ℝ E - 1) * r ^ (α - (Module.finrank ℝ E : ℝ) - 1)) r := by
    by_cases hr : R < r <;> simp [g, hr, smul_eq_mul]
  have hnorm : Integrable (fun y : E => g ‖y‖) μ := by
    apply (integrable_fun_norm_addHaar μ).mpr
    simpa only [heq, IntegrableOn] using! hwhole.restrict (s := Ioi (0 : ℝ))
  rw [← integrable_indicator_iff (measurableSet_lt measurable_const continuous_norm.measurable)]
  simpa [g, Set.indicator] using! hnorm
theorem integral_riesz_tail (μ : Measure E) [μ.IsAddHaarMeasure]
    (α : ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ y in {y : E | R < ‖y‖}, ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1) ∂μ) =
      R ^ (α - 1) * rieszTailMass μ α := by
  have he := μ.setIntegral_comp_smul_of_pos
    (fun y : E => ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1)) {y : E | 1 < ‖y‖} hR
  have himage : R • {y : E | 1 < ‖y‖} = {y : E | R < ‖y‖} := by
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne']
    simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
    rw [← div_eq_inv_mul, lt_div_iff₀ hR, one_mul]
  have hf (y : E) : ‖R • y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1) =
      R ^ (α - (Module.finrank ℝ E : ℝ) - 1) * ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, Real.mul_rpow hR.le (norm_nonneg y)]
  simp only [himage, hf, integral_const_mul, smul_eq_mul] at he
  have hp : R ^ Module.finrank ℝ E * R ^ (α - (Module.finrank ℝ E : ℝ) - 1) = R ^ (α - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR]
    congr 1
    ring
  have hh := congrArg (fun t : ℝ => R ^ Module.finrank ℝ E * t) he
  rw [← mul_assoc, hp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul] at hh
  exact hh.symm
end Rp.Sch
end
end
section
noncomputable section
open scoped RealInnerProductSpace Topology
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def radialPower (p : ℝ) (x : E) : ℝ := (‖x‖ ^ 2) ^ p
public def radialPowerGradient (p : ℝ) (x : E) : E →L[ℝ] ℝ :=
  (2 * p * (‖x‖ ^ 2) ^ (p - 1)) • innerSL ℝ x
public def realInnerBilinear : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
@[simp] theorem realInnerBilinear_apply (v w : E) :
    realInnerBilinear v w = ⟪v, w⟫ := rfl
public def radialPowerHessian (p : ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (2 * p * (‖x‖ ^ 2) ^ (p - 1)) • realInnerBilinear +
    (4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2)) •
      (innerSL ℝ x).smulRight (innerSL ℝ x)
theorem contDiffAt_radialPower (p : ℝ) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (radialPower p) x :=
  (contDiff_norm_sq ℝ).contDiffAt.rpow_const_of_ne (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
theorem hasFDerivAt_radialPower (p : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (radialPower p) (radialPowerGradient p x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p := p) (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)))
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at h
  have hc : (p * (‖x‖ ^ 2) ^ (p - 1)) * 2 = 2 * p * (‖x‖ ^ 2) ^ (p - 1) := by ring
  simpa only [radialPower, radialPowerGradient, smul_smul, Nat.cast_ofNat, hc] using! h
theorem radialPowerHessian_apply (p : ℝ) (x v w : E) :
    radialPowerHessian p x v w =
      2 * p * (‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫ +
      4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2) * ⟪x, v⟫ * ⟪x, w⟫ := by
  simp [radialPowerHessian, smul_eq_mul, mul_assoc]
theorem hasFDerivAt_radialPowerGradient (p : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (radialPowerGradient p) (radialPowerHessian p x) x := by
  have hp := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p := p - 1) (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)))
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at hp
  have h := (hp.const_mul (2 * p)).smul (realInnerBilinear (E := E)).hasFDerivAt
  convert! h using 1
  ext v w
  change 2 * p * (‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫ +
      4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2) * (⟪x, v⟫ * ⟪x, w⟫) =
    2 * p * (‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫ +
      (2 * p * (((p - 1) * (‖x‖ ^ 2) ^ (p - 1 - 1) * 2) * ⟪x, v⟫)) * ⟪x, w⟫
  rw [show p - 1 - 1 = p - 2 by ring]
  ring
theorem fderiv_radialPower (p : ℝ) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (radialPower p) x = radialPowerGradient p x :=
  (hasFDerivAt_radialPower p hx).fderiv
theorem second_fderiv_radialPower (p : ℝ) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (fderiv ℝ (radialPower p)) x = radialPowerHessian p x := by
  have hne : ∀ᶠ y in 𝓝 x, y ≠ (0 : E) := (isOpen_compl_singleton.mem_nhds hx)
  have he : fderiv ℝ (radialPower p) =ᶠ[𝓝 x] radialPowerGradient p :=
    hne.mono fun y hy => fderiv_radialPower p hy
  rw [he.fderiv_eq]
  exact (hasFDerivAt_radialPowerGradient p hx).fderiv
end Rp.Sch
end
end
section
noncomputable section
open scoped RealInnerProductSpace Topology
open InnerProductSpace Laplacian
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
omit [InnerProductSpace ℝ E] in
theorem radial_rpow_step (p : ℝ) {x : E} (hx : x ≠ 0) :
    (‖x‖ ^ 2) ^ (p - 2) * ‖x‖ ^ 2 = (‖x‖ ^ 2) ^ (p - 1) := by
  rw [← Real.rpow_add_one (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]
  congr 1
  ring
theorem radialPowerHessian_apply_bound (p : ℝ) (x v w : E) :
    ‖radialPowerHessian p x v w‖ ≤ (|2 * p * (‖x‖ ^ 2) ^ (p - 1)| +
      |4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2)| * ‖x‖ ^ 2) * ‖v‖ * ‖w‖ := by
  let A := 2 * p * (‖x‖ ^ 2) ^ (p - 1)
  let B := 4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2)
  rw [radialPowerHessian_apply, Real.norm_eq_abs]
  change |A * ⟪v, w⟫ + B * ⟪x, v⟫ * ⟪x, w⟫| ≤ (|A| + |B| * ‖x‖ ^ 2) * ‖v‖ * ‖w‖
  calc
    _ ≤ |A * ⟪v, w⟫| + |B * ⟪x, v⟫ * ⟪x, w⟫| := abs_add_le _ _
    _ = |A| * |⟪v, w⟫| + |B| * |⟪x, v⟫| * |⟪x, w⟫| := by simp only [abs_mul]
    _ ≤ |A| * (‖v‖ * ‖w‖) + |B| * (‖x‖ * ‖v‖) * (‖x‖ * ‖w‖) := by
      gcongr <;> exact abs_real_inner_le_norm _ _
    _ = _ := by ring
theorem radialPowerHessian_norm_le_raw (p : ℝ) (x : E) :
    ‖radialPowerHessian p x‖ ≤ |2 * p * (‖x‖ ^ 2) ^ (p - 1)| +
      |4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2)| * ‖x‖ ^ 2 := by
  apply (radialPowerHessian p x).opNorm_le_bound (by positivity)
  intro v
  apply (radialPowerHessian p x v).opNorm_le_bound (by positivity)
  intro w
  exact radialPowerHessian_apply_bound p x v w
theorem radialPowerHessian_norm_le (p : ℝ) {x : E} (hx : x ≠ 0) :
    ‖radialPowerHessian p x‖ ≤
      (|2 * p| + |4 * p * (p - 1)|) * (‖x‖ ^ 2) ^ (p - 1) := by
  have h := radialPowerHessian_norm_le_raw p x
  rw [abs_mul (2 * p), abs_mul (4 * p * (p - 1)),
    abs_of_nonneg (Real.rpow_nonneg (sq_nonneg ‖x‖) (p - 1)),
    abs_of_nonneg (Real.rpow_nonneg (sq_nonneg ‖x‖) (p - 2)),
    mul_assoc _ ((‖x‖ ^ 2) ^ (p - 2)), radial_rpow_step p hx, ← add_mul] at h
  exact h
theorem laplacian_radialPower [FiniteDimensional ℝ E] (p : ℝ) {x : E} (hx : x ≠ 0) :
    (laplacian (radialPower p : E → ℝ) : E → ℝ) x =
      2 * p * ((Module.finrank ℝ E : ℝ) + 2 * (p - 1)) * (‖x‖ ^ 2) ^ (p - 1) := by
  let b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (radialPower p) b]
  have hterm (i : Fin (Module.finrank ℝ E)) :
      iteratedFDeriv ℝ 2 (radialPower p) x ![b i, b i] =
        2 * p * (‖x‖ ^ 2) ^ (p - 1) +
        (4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2)) * ⟪x, b i⟫ ^ 2 := by
    rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
    change (fderiv ℝ (fderiv ℝ (radialPower p)) x) (b i) (b i) = _
    rw [second_fderiv_radialPower p hx]
    rw [radialPowerHessian_apply, b.inner_eq_one]
    ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, b.sum_sq_inner_left]
  rw [mul_assoc _ ((‖x‖ ^ 2) ^ (p - 2)), radial_rpow_step p hx]
  ring
public def newtonianKernel (m : ℕ) (x : E) : ℝ := radialPower (1 - (m : ℝ) / 2) x
omit [InnerProductSpace ℝ E] in
theorem newtonianKernel_eq_norm_rpow (m : ℕ) (x : E) :
    newtonianKernel m x = ‖x‖ ^ (2 - (m : ℝ)) := by
  unfold newtonianKernel radialPower
  rw [← Real.rpow_natCast_mul (norm_nonneg x)]
  congr 1
  push_cast
  ring
theorem laplacian_newtonianKernel [FiniteDimensional ℝ E] {x : E} (hx : x ≠ 0) :
    (laplacian (newtonianKernel (Module.finrank ℝ E) : E → ℝ) : E → ℝ) x = 0 := by
  change (laplacian (radialPower (1 - (Module.finrank ℝ E : ℝ) / 2) : E → ℝ) : E → ℝ) x = 0
  rw [laplacian_radialPower _ hx]
  have he : (Module.finrank ℝ E : ℝ) + 2 * (1 - (Module.finrank ℝ E : ℝ) / 2 - 1) = 0 := by ring
  rw [he, mul_zero, zero_mul]
theorem newtonianKernel_second_fderiv_norm_le (m : ℕ) {x : E} (hx : x ≠ 0) :
    ‖fderiv ℝ (fderiv ℝ (newtonianKernel m)) x‖ ≤
      (|2 - (m : ℝ)| + |(m : ℝ) * ((m : ℝ) - 2)|) * ‖x‖ ^ (-(m : ℝ)) := by
  change ‖fderiv ℝ (fderiv ℝ (radialPower (1 - (m : ℝ) / 2))) x‖ ≤ _
  rw [second_fderiv_radialPower _ hx]
  have hc1 : 2 * (1 - (m : ℝ) / 2) = 2 - (m : ℝ) := by ring
  have hc2 : 4 * (1 - (m : ℝ) / 2) * (1 - (m : ℝ) / 2 - 1) =
      (m : ℝ) * ((m : ℝ) - 2) := by ring
  have hp : (‖x‖ ^ 2) ^ (1 - (m : ℝ) / 2 - 1) = ‖x‖ ^ (-(m : ℝ)) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg x)]
    congr 1
    push_cast
    ring
  simpa only [hc1, hc2, hp] using radialPowerHessian_norm_le (1 - (m : ℝ) / 2) hx
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Topology
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def newtonianSecond (m : ℕ) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (newtonianKernel m)) y
public def compensatedNewtonianEntry (f : E → ℝ) (x v w y : E) : ℝ :=
  (f (x - y) - f x) * newtonianSecond (Module.finrank ℝ E) y v w
public def newtonianSizeConstant (m : ℕ) : ℝ := |2 - (m : ℝ)| + |(m : ℝ) * ((m : ℝ) - 2)|
theorem newtonianSizeConstant_nonneg (m : ℕ) : 0 ≤ newtonianSizeConstant m :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem newtonianEntry_bound (m : ℕ) {y : E} (hy : y ≠ 0) (v w : E) :
    |newtonianSecond m y v w| ≤ newtonianSizeConstant m * ‖y‖ ^ (-(m : ℝ)) * ‖v‖ * ‖w‖ := by
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ‖newtonianSecond m y v‖ * ‖w‖ := (newtonianSecond m y v).le_opNorm w
    _ ≤ (‖newtonianSecond m y‖ * ‖v‖) * ‖w‖ :=
      mul_le_mul_of_nonneg_right ((newtonianSecond m y).le_opNorm v) (norm_nonneg w)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (newtonianKernel_second_fderiv_norm_le m hy) (norm_nonneg v))
      (norm_nonneg w)
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem compensatedNewtonianEntry_bound (f : E → ℝ) (x v w : E) {H α : ℝ}
    (hH : 0 ≤ H) (hf : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α)
    {y : E} (hy : y ≠ 0) :
    ‖compensatedNewtonianEntry f x v w y‖ ≤ H * newtonianSizeConstant (Module.finrank ℝ E) * ‖v‖ * ‖w‖ *
      ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ)) := by
  have hK := newtonianEntry_bound (Module.finrank ℝ E) hy v w
  rw [compensatedNewtonianEntry, Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ (H * ‖y‖ ^ α) *
        (newtonianSizeConstant (Module.finrank ℝ E) * ‖y‖ ^ (-(Module.finrank ℝ E : ℝ)) * ‖v‖ * ‖w‖) :=
      mul_le_mul (hf y) hK (abs_nonneg _) (mul_nonneg hH (Real.rpow_nonneg (norm_nonneg _) _))
    _ = _ := by
      rw [show α - (Module.finrank ℝ E : ℝ) = α + -(Module.finrank ℝ E : ℝ) by ring,
        Real.rpow_add (norm_pos_iff.mpr hy)]
      ring
omit [FiniteDimensional ℝ E] in
theorem measurable_newtonianSecond (m : ℕ) : Measurable (newtonianSecond (E := E) m) :=
  measurable_fderiv ℝ _
theorem measurable_compensatedNewtonianEntry (f : E → ℝ) (hf : Measurable f) (x v w : E) :
    Measurable (compensatedNewtonianEntry f x v w) :=
  ((hf.comp (measurable_const.sub measurable_id)).sub measurable_const).mul
    ((ContinuousLinearMap.measurable_apply w).comp
      ((ContinuousLinearMap.measurable_apply v).comp (measurable_newtonianSecond _)))
theorem locallyIntegrable_compensatedNewtonianEntry (f : E → ℝ) (x v w : E)
    (hd : 1 ≤ Module.finrank ℝ E) (hf : Measurable f) {H α : ℝ}
    (hH : 0 ≤ H) (hα : 0 < α)
    (hholder : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    LocallyIntegrable (compensatedNewtonianEntry f x v w) μ := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  apply locallyIntegrable_of_norm_le_rpow hd
    (α := (Module.finrank ℝ E : ℝ) - α)
    (C := H * newtonianSizeConstant (Module.finrank ℝ E) * ‖v‖ * ‖w‖) (by linarith)
  · have hzero : ∀ᵐ y ∂μ, y ≠ (0 : E) := by rw [ae_iff]; simp
    filter_upwards [hzero] with y hy
    simpa only [neg_sub] using compensatedNewtonianEntry_bound f x v w hH hholder hy
  · exact (measurable_compensatedNewtonianEntry f hf x v w).aestronglyMeasurable
end Rp.Sch
end
end
section
noncomputable section
open scoped RealInnerProductSpace Topology
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def newtonianEntry (m : ℕ) (v w x : E) : ℝ := newtonianSecond m x v w
theorem contDiffAt_newtonianEntry (m : ℕ) (v w : E) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (newtonianEntry m v w) x := by
  have h : ContDiffAt ℝ ⊤ (newtonianKernel m : E → ℝ) x :=
    contDiffAt_radialPower _ hx
  have h1 : ContDiffAt ℝ ⊤ (fderiv ℝ (newtonianKernel m : E → ℝ)) x :=
    h.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ ⊤ (fderiv ℝ (fderiv ℝ (newtonianKernel m : E → ℝ))) x :=
    h1.fderiv_right (by norm_num)
  exact (h2.clm_apply contDiffAt_const).clm_apply contDiffAt_const
theorem newtonianEntry_formula (m : ℕ) (v w : E) {x : E} (hx : x ≠ 0) :
    newtonianEntry m v w x =
      (2 - (m : ℝ)) * ‖x‖ ^ (-(m : ℝ)) * ⟪v, w⟫ +
      (m : ℝ) * ((m : ℝ) - 2) * ‖x‖ ^ (-(m : ℝ) - 2) * ⟪x, v⟫ * ⟪x, w⟫ := by
  change (fderiv ℝ (fderiv ℝ (radialPower (1 - (m : ℝ) / 2))) x) v w = _
  rw [second_fderiv_radialPower _ hx, radialPowerHessian_apply]
  have hc1 : 2 * (1 - (m : ℝ) / 2) = 2 - (m : ℝ) := by ring
  have hc2 : 4 * (1 - (m : ℝ) / 2) * (1 - (m : ℝ) / 2 - 1) =
      (m : ℝ) * ((m : ℝ) - 2) := by ring
  have hp1 : (‖x‖ ^ 2) ^ (1 - (m : ℝ) / 2 - 1) = ‖x‖ ^ (-(m : ℝ)) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg x)]
    congr 1
    push_cast
    ring
  have hp2 : (‖x‖ ^ 2) ^ (1 - (m : ℝ) / 2 - 2) = ‖x‖ ^ (-(m : ℝ) - 2) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg x)]
    congr 1
    push_cast
    ring
  rw [hc1, hc2, hp1, hp2]
theorem newtonianEntry_smul (m : ℕ) (v w : E) {x : E} (hx : x ≠ 0)
    {c : ℝ} (hc : 0 < c) :
    newtonianEntry m v w (c • x) = c ^ (-(m : ℝ)) * newtonianEntry m v w x := by
  have hcx : c • x ≠ 0 := smul_ne_zero hc.ne' hx
  rw [newtonianEntry_formula m v w hcx, newtonianEntry_formula m v w hx,
    norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  simp only [Real.mul_rpow hc.le (norm_nonneg x), real_inner_smul_left]
  have hp : c ^ (-(m : ℝ) - 2) * c ^ 2 = c ^ (-(m : ℝ)) := by
    rw [← Real.rpow_two, ← Real.rpow_add hc]
    congr 1
    ring
  calc
    _ = c ^ (-(m : ℝ)) * ((2 - (m : ℝ)) * ‖x‖ ^ (-(m : ℝ)) * ⟪v, w⟫) +
        (c ^ (-(m : ℝ) - 2) * c ^ 2) *
          ((m : ℝ) * ((m : ℝ) - 2) * ‖x‖ ^ (-(m : ℝ) - 2) * ⟪x, v⟫ * ⟪x, w⟫) := by ring
    _ = _ := by rw [hp]; ring
end Rp.Sch
end
end
section
noncomputable section
open scoped Topology
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private theorem fderiv_smul_of_eventual_scaling (f : E → ℝ) (c a : ℝ) (x : E)
    (hc : c ≠ 0) (hf : DifferentiableAt ℝ f x)
    (hfc : DifferentiableAt ℝ f (c • x))
    (hh : ∀ᶠ y in 𝓝 x, f (c • y) = a * f y) :
    fderiv ℝ f (c • x) = (a / c) • fderiv ℝ f x := by
  have hl := hfc.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
  have hr : HasFDerivAt (fun y => f (c • y)) (a • fderiv ℝ f x) x :=
    (hf.hasFDerivAt.const_mul a).congr_of_eventuallyEq hh
  have he := hl.unique hr
  ext v
  have hev := congrArg (fun L : E →L[ℝ] ℝ => L v) he
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul] at hev
  change (fderiv ℝ f (c • x)) v = (a / c) * (fderiv ℝ f x) v
  apply (mul_left_cancel₀ hc)
  calc
    c * (fderiv ℝ f (c • x)) v = a * (fderiv ℝ f x) v := hev
    _ = c * ((a / c) * (fderiv ℝ f x) v) := by field_simp
theorem fderiv_newtonianEntry_smul (m : ℕ) (v w : E) {x : E} (hx : x ≠ 0)
    {c : ℝ} (hc : 0 < c) :
    fderiv ℝ (newtonianEntry m v w) (c • x) =
      c ^ (-(m : ℝ) - 1) • fderiv ℝ (newtonianEntry m v w) x := by
  have hh : ∀ᶠ y in 𝓝 x,
      newtonianEntry m v w (c • y) = c ^ (-(m : ℝ)) * newtonianEntry m v w y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact newtonianEntry_smul m v w hy hc
  have h := fderiv_smul_of_eventual_scaling (newtonianEntry m v w) c (c ^ (-(m : ℝ))) x
    hc.ne' ((contDiffAt_newtonianEntry m v w hx).differentiableAt (by norm_num))
    ((contDiffAt_newtonianEntry m v w (smul_ne_zero hc.ne' hx)).differentiableAt (by norm_num)) hh
  rwa [← Real.rpow_sub_one hc.ne'] at h
theorem newtonianEntry_fderiv_decay [FiniteDimensional ℝ E] (m : ℕ) (v w : E) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, x ≠ 0 →
      ‖fderiv ℝ (newtonianEntry m v w) x‖ ≤ C * ‖x‖ ^ (-(m : ℝ) - 1) := by
  have hc : ContinuousOn (fun x => ‖fderiv ℝ (newtonianEntry m v w) x‖)
      (Metric.sphere (0 : E) 1) := by
    intro x hx
    have hx0 : x ≠ 0 := by intro he; simp [he] at hx
    exact ((contDiffAt_newtonianEntry m v w hx0).continuousAt_fderiv (by norm_num)).norm.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hc
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro x hx
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let q := ‖x‖⁻¹ • x
  have hq : q ∈ Metric.sphere (0 : E) 1 := by
    simp [q, norm_smul, hn.ne']
  have hq0 : q ≠ 0 := by intro he; simp [he] at hq
  have hs := fderiv_newtonianEntry_smul m v w hq0 hn
  have he : ‖x‖ • q = x := smul_inv_smul₀ hn.ne' x
  rw [he] at hs
  have hb : ‖fderiv ℝ (newtonianEntry m v w) q‖ ≤ |B| + 1 := by
    have hb' := hB q hq
    simp only [Real.norm_eq_abs, abs_norm] at hb'
    exact hb'.trans (by linarith [le_abs_self B])
  rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn _)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hb
    (Real.rpow_nonneg hn.le (-(m : ℝ) - 1))
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BigOperators
namespace Rp.Sch
public def radialMoment {m : ℕ} (ρ : ℝ → ℝ) (i j : Fin m) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin m), ρ ‖y‖ * y i * y j
theorem radialMoment_offDiagonal {m : ℕ} (ρ : ℝ → ℝ) (i j : Fin m) (hij : i ≠ j) :
    radialMoment ρ i j = 0 := by
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun k =>
      if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  have hei (y : EuclideanSpace ℝ (Fin m)) : e y i = -y i := by simp [e]
  have hej (y : EuclideanSpace ℝ (Fin m)) : e y j = y j := by simp [e, hij.symm]
  have he := MeasureTheory.integral_comp e
    (fun y : EuclideanSpace ℝ (Fin m) => ρ ‖y‖ * y i * y j)
  simp only [e.norm_map, hei, hej] at he
  have hf : (fun y : EuclideanSpace ℝ (Fin m) => ρ ‖y‖ * -y i * y j) =
      fun y => -(ρ ‖y‖ * y i * y j) := by funext y; ring
  rw [hf, integral_neg] at he
  dsimp [radialMoment]
  linarith
theorem radialMoment_diagonal_eq {m : ℕ} (ρ : ℝ → ℝ) (i j : Fin m) :
    radialMoment ρ i i = radialMoment ρ j j := by
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have hei (y : EuclideanSpace ℝ (Fin m)) : e y i = y j := by
    simp [e, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  have he := MeasureTheory.integral_comp e
    (fun y : EuclideanSpace ℝ (Fin m) => ρ ‖y‖ * y i * y i)
  simp only [e.norm_map, hei] at he
  exact he.symm
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BigOperators
namespace Rp.Sch
theorem newtonianEntry_coordinate {m : ℕ} (i j : Fin m)
    (y : EuclideanSpace ℝ (Fin m)) (hy : y ≠ 0) :
    newtonianEntry m (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y =
      (2 - (m : ℝ)) * ‖y‖ ^ (-(m : ℝ)) * (if i = j then 1 else 0) +
        (m : ℝ) * (m - 2) * ‖y‖ ^ (-(m : ℝ) - 2) * y i * y j := by
  rw [newtonianEntry_formula m _ _ hy]
  by_cases hij : i = j
  · subst j
    simp [EuclideanSpace.inner_single_right]
  · simp [EuclideanSpace.inner_single_right, hij, Ne.symm hij]
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem integrableOn_compensatedNewtonianEntry (f : E → ℝ) (x v w : E)
    (hd : 1 ≤ Module.finrank ℝ E) (hf : Measurable f) {H α : ℝ}
    (hH : 0 ≤ H) (hα : 0 < α)
    (hholder : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α)
    (μ : Measure E) [μ.IsAddHaarMeasure] (R : ℝ) :
    IntegrableOn (compensatedNewtonianEntry f x v w) (ball 0 R) μ :=
  ((locallyIntegrable_compensatedNewtonianEntry f x v w hd hf hH hα hholder μ).integrableOn_isCompact
    (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory
open scoped Convolution
namespace Rp.Sch
theorem locallyIntegrable_newtonianKernel {m : ℕ} (hm : 1 ≤ m) :
    LocallyIntegrable (newtonianKernel (E := EuclideanSpace ℝ (Fin m)) m) := by
  apply locallyIntegrable_of_norm_le_rpow (by simpa using hm)
    (α := (m : ℝ) - 2) (C := 1) (by simp only [finrank_euclideanSpace_fin]; linarith)
  · filter_upwards [] with y
    rw [newtonianKernel_eq_norm_rpow, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), one_mul]
    simp only [neg_sub]
    exact le_rfl
  · have he : newtonianKernel (E := EuclideanSpace ℝ (Fin m)) m =
        fun y => ‖y‖ ^ (2 - (m : ℝ)) := funext (newtonianKernel_eq_norm_rpow m)
    rw [he]
    exact (measurable_norm.pow_const _).aestronglyMeasurable
public def newtonianPotential {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ y, newtonianKernel m y * f (x - y)
theorem newtonianPotential_eq_convolution {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    newtonianPotential f =
      newtonianKernel m ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f := rfl
theorem newtonianPotential_integrable {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun y => newtonianKernel m y * f (x - y)) :=
  hfc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
    (locallyIntegrable_newtonianKernel hm) hf x
theorem contDiff_newtonianPotential {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) {k : ℕ∞} (hf : ContDiff ℝ k f)
    (hfc : HasCompactSupport f) : ContDiff ℝ k (newtonianPotential f) := by
  rw [newtonianPotential_eq_convolution]
  exact hfc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (locallyIntegrable_newtonianKernel hm) hf
theorem hasFDerivAt_newtonianPotential {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (newtonianPotential f)
      ((newtonianKernel m ⋆[(ContinuousLinearMap.mul ℝ ℝ).precompR
        (EuclideanSpace ℝ (Fin m)), volume] fderiv ℝ f) x) x := by
  rw [newtonianPotential_eq_convolution]
  exact hfc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (locallyIntegrable_newtonianKernel hm) hf x
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory
open scoped Convolution
namespace Rp.Sch
theorem fderiv_newtonianPotential_apply {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (newtonianPotential f) x v = newtonianPotential (fun y => fderiv ℝ f y v) x := by
  have hi := (hfc.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℝ).precompR (EuclideanSpace ℝ (Fin m)))
    (locallyIntegrable_newtonianKernel hm) (hf.continuous_fderiv one_ne_zero) x
  rw [(hasFDerivAt_newtonianPotential hm f hf hfc x).fderiv]
  change (∫ y, (ContinuousLinearMap.mul ℝ ℝ).precompR (EuclideanSpace ℝ (Fin m))
    (newtonianKernel m y) (fderiv ℝ f (x - y))) v = _
  rw [ContinuousLinearMap.integral_apply hi]
  rfl
theorem fderiv_apply_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → E →L[ℝ] F) (x v w : E) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => g y v) x w = fderiv ℝ g x w v := by
  rw [fderiv_clm_apply hg (differentiableAt_const v)]
  simp
theorem second_fderiv_newtonianPotential_apply {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x v w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (newtonianPotential f)) x v w =
      newtonianPotential (fun y => fderiv ℝ (fderiv ℝ f) y v w) x := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hg : ContDiff ℝ 1 (fun y => fderiv ℝ f y w) := hDf.clm_apply contDiff_const
  have hU : ContDiff ℝ 2 (newtonianPotential f) := contDiff_newtonianPotential hm f hf hfc
  have hDU : ContDiff ℝ 1 (fderiv ℝ (newtonianPotential f)) := hU.fderiv_right (by norm_num)
  have he : (fun y => fderiv ℝ (newtonianPotential f) y w) =
      newtonianPotential (fun y => fderiv ℝ f y w) :=
    funext (fun y => fderiv_newtonianPotential_apply hm f hf1 hfc y w)
  rw [← fderiv_apply_const _ x w v (hDU.differentiable one_ne_zero x), he,
    fderiv_newtonianPotential_apply hm _ hg (hfc.fderiv_apply ℝ w)]
  congr 1
  funext y
  exact fderiv_apply_const _ y w v (hDf.differentiable one_ne_zero y)
end Rp.Sch
end
end
section
noncomputable section
open scoped RealInnerProductSpace Topology
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def shiftedRadialPower (p s : ℝ) (x : E) : ℝ := (s + ‖x‖ ^ 2) ^ p
public def shiftedRadialGradient (p s : ℝ) (x : E) : E →L[ℝ] ℝ :=
  (2 * p * (s + ‖x‖ ^ 2) ^ (p - 1)) • innerSL ℝ x
public def shiftedRadialHessian (p s : ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (2 * p * (s + ‖x‖ ^ 2) ^ (p - 1)) • realInnerBilinear +
    (4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2)) •
      (innerSL ℝ x).smulRight (innerSL ℝ x)
theorem contDiff_shiftedRadialPower (p : ℝ) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ ⊤ (shiftedRadialPower (E := E) p s) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((contDiff_const.add (contDiff_norm_sq ℝ)).contDiffAt).rpow_const_of_ne
    (ne_of_gt (add_pos_of_pos_of_nonneg hs (sq_nonneg ‖x‖)))
theorem hasFDerivAt_shiftedRadialPower (p : ℝ) {s : ℝ} (hs : 0 < s) (x : E) :
    HasFDerivAt (shiftedRadialPower p s) (shiftedRadialGradient p s x) x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add s).rpow_const
    (p := p) (Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hs (sq_nonneg ‖x‖))))
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at h
  have hc : (p * (s + ‖x‖ ^ 2) ^ (p - 1)) * 2 = 2 * p * (s + ‖x‖ ^ 2) ^ (p - 1) := by ring
  simpa only [shiftedRadialPower, shiftedRadialGradient, smul_smul, Nat.cast_ofNat, hc] using! h
theorem shiftedRadialHessian_apply (p s : ℝ) (x v w : E) :
    shiftedRadialHessian p s x v w =
      2 * p * (s + ‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫ +
      4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2) * ⟪x, v⟫ * ⟪x, w⟫ := by
  simp [shiftedRadialHessian, smul_eq_mul, mul_assoc]
theorem hasFDerivAt_shiftedRadialGradient (p : ℝ) {s : ℝ} (hs : 0 < s) (x : E) :
    HasFDerivAt (shiftedRadialGradient p s) (shiftedRadialHessian p s x) x := by
  have hp := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add s).rpow_const
    (p := p - 1) (Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hs (sq_nonneg ‖x‖))))
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at hp
  have h := (hp.const_mul (2 * p)).smul (realInnerBilinear (E := E)).hasFDerivAt
  convert! h using 1
  ext v w
  change 2 * p * (s + ‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫ +
      4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2) * (⟪x, v⟫ * ⟪x, w⟫) =
    2 * p * (s + ‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫ +
      (2 * p * (((p - 1) * (s + ‖x‖ ^ 2) ^ (p - 1 - 1) * 2) * ⟪x, v⟫)) * ⟪x, w⟫
  rw [show p - 1 - 1 = p - 2 by ring]
  ring
theorem fderiv_shiftedRadialPower (p : ℝ) {s : ℝ} (hs : 0 < s) (x : E) :
    fderiv ℝ (shiftedRadialPower p s) x = shiftedRadialGradient p s x :=
  (hasFDerivAt_shiftedRadialPower p hs x).fderiv
theorem second_fderiv_shiftedRadialPower (p : ℝ) {s : ℝ} (hs : 0 < s) (x : E) :
    fderiv ℝ (fderiv ℝ (shiftedRadialPower p s)) x = shiftedRadialHessian p s x := by
  have he : fderiv ℝ (shiftedRadialPower (E := E) p s) = shiftedRadialGradient p s :=
    funext (fderiv_shiftedRadialPower p hs)
  rw [he]
  exact (hasFDerivAt_shiftedRadialGradient p hs x).fderiv
end Rp.Sch
end
end
section
noncomputable section
open scoped RealInnerProductSpace Topology
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem shiftedRadialHessian_apply_bound (p s : ℝ) (x v w : E) :
    ‖shiftedRadialHessian p s x v w‖ ≤ (|2 * p * (s + ‖x‖ ^ 2) ^ (p - 1)| +
      |4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2)| * ‖x‖ ^ 2) * ‖v‖ * ‖w‖ := by
  rw [shiftedRadialHessian_apply, Real.norm_eq_abs]
  calc
    _ ≤ |2 * p * (s + ‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫| +
        |4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2) * ⟪x, v⟫ * ⟪x, w⟫| := abs_add_le _ _
    _ = |2 * p * (s + ‖x‖ ^ 2) ^ (p - 1)| * |⟪v, w⟫| +
        |4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2)| * |⟪x, v⟫| * |⟪x, w⟫| := by
      simp only [abs_mul]
    _ ≤ |2 * p * (s + ‖x‖ ^ 2) ^ (p - 1)| * (‖v‖ * ‖w‖) +
        |4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2)| * (‖x‖ * ‖v‖) * (‖x‖ * ‖w‖) := by
      gcongr <;> exact abs_real_inner_le_norm _ _
    _ = _ := by ring
theorem shiftedRadialHessian_apply_le_singular {p s : ℝ} (hp : p ≤ 1) (hs : 0 ≤ s)
    {x : E} (hx : x ≠ 0) (v w : E) :
    ‖shiftedRadialHessian p s x v w‖ ≤
      (|2 * p| + |4 * p * (p - 1)|) * (‖x‖ ^ 2) ^ (p - 1) * ‖v‖ * ‖w‖ := by
  have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hsx : 0 < s + ‖x‖ ^ 2 := add_pos_of_nonneg_of_pos hs hx2
  have hrad : (s + ‖x‖ ^ 2) ^ (p - 2) * ‖x‖ ^ 2 ≤ (s + ‖x‖ ^ 2) ^ (p - 1) := by
    calc
      _ ≤ (s + ‖x‖ ^ 2) ^ (p - 2) * (s + ‖x‖ ^ 2) := by gcongr; linarith
      _ = _ := by rw [← Real.rpow_add_one hsx.ne']; congr 1; ring
  have hpow : (s + ‖x‖ ^ 2) ^ (p - 1) ≤ (‖x‖ ^ 2) ^ (p - 1) :=
    Real.rpow_le_rpow_of_nonpos hx2 (by linarith) (by linarith)
  have hc : |2 * p * (s + ‖x‖ ^ 2) ^ (p - 1)| +
      |4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2)| * ‖x‖ ^ 2 ≤
        (|2 * p| + |4 * p * (p - 1)|) * (‖x‖ ^ 2) ^ (p - 1) := by
    rw [abs_mul (2 * p), abs_mul (4 * p * (p - 1)),
      abs_of_nonneg (Real.rpow_nonneg hsx.le _), abs_of_nonneg (Real.rpow_nonneg hsx.le _)]
    have h1 := mul_le_mul_of_nonneg_left hrad (abs_nonneg (4 * p * (p - 1)))
    have h2 := mul_le_mul_of_nonneg_left hpow (add_nonneg (abs_nonneg (2 * p)) (abs_nonneg (4 * p * (p - 1))))
    nlinarith
  exact (shiftedRadialHessian_apply_bound p s x v w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg v)) (norm_nonneg w))
theorem shiftedNewtonianHessian_bound (m : ℕ) {s : ℝ} (hs : 0 ≤ s)
    {x : E} (hx : x ≠ 0) (v w : E) :
    ‖shiftedRadialHessian (1 - (m : ℝ) / 2) s x v w‖ ≤
      newtonianSizeConstant m * ‖x‖ ^ (-(m : ℝ)) * ‖v‖ * ‖w‖ := by
  have h := shiftedRadialHessian_apply_le_singular (p := 1 - (m : ℝ) / 2)
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) hs hx v w
  have hc1 : 2 * (1 - (m : ℝ) / 2) = 2 - (m : ℝ) := by ring
  have hc2 : 4 * (1 - (m : ℝ) / 2) * (1 - (m : ℝ) / 2 - 1) = (m : ℝ) * (m - 2) := by ring
  have hp : (‖x‖ ^ 2) ^ (1 - (m : ℝ) / 2 - 1) = ‖x‖ ^ (-(m : ℝ)) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg x)]
    congr 1
    norm_num
    ring
  simpa only [hc1, hc2, hp, newtonianSizeConstant] using h
theorem tendsto_shiftedRadialHessian (p : ℝ) {x : E} (hx : x ≠ 0) (v w : E) :
    Filter.Tendsto (fun s : ℝ => shiftedRadialHessian p s x v w) (𝓝 0)
      (𝓝 (radialPowerHessian p x v w)) := by
  have hbase : ContinuousAt (fun s : ℝ => s + ‖x‖ ^ 2) 0 := by fun_prop
  have hne : (0 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have h1 := hbase.rpow_const (p := p - 1) (Or.inl hne)
  have h2 := hbase.rpow_const (p := p - 2) (Or.inl hne)
  have ht : ContinuousAt (fun s : ℝ =>
      2 * p * (s + ‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫ +
      4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2) * ⟪x, v⟫ * ⟪x, w⟫) 0 :=
    ((continuousAt_const.mul h1).mul continuousAt_const).add
      (((continuousAt_const.mul h2).mul continuousAt_const).mul continuousAt_const)
  simpa only [shiftedRadialHessian_apply, radialPowerHessian_apply, zero_add] using ht.tendsto
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace Rp.Sch
theorem integral_ball_radial {m : ℕ} (hm : 1 ≤ m) (g : ℝ → ℝ) (R : ℝ) :
    (∫ y in ball (0 : EuclideanSpace ℝ (Fin m)) R, g ‖y‖) =
      (m : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) *
        ∫ t in Ioo (0 : ℝ) R, t ^ (m - 1) * g t := by
  let E := EuclideanSpace ℝ (Fin m)
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    change 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin m))
    simpa using (show 0 < m by omega))
  have he := integral_fun_norm_addHaar (volume : Measure E) ((Iio R).indicator g)
  have hspace : (fun y : E => (Iio R).indicator g ‖y‖) = (ball (0 : E) R).indicator (fun y => g ‖y‖) := by
    funext y
    by_cases hy : ‖y‖ < R <;> simp [hy]
  have hscalar (t : ℝ) : t ^ (m - 1) • (Iio R).indicator g t =
      (Iio R).indicator (fun t => t ^ (m - 1) * g t) t := by
    by_cases ht : t < R <;> simp [ht, smul_eq_mul]
  rw [hspace, integral_indicator measurableSet_ball] at he
  simp only [E, finrank_euclideanSpace_fin, hscalar, nsmul_eq_mul, smul_eq_mul] at he
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio] at he
  simpa only [mul_assoc] using he
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set
namespace Rp.Sch
public def radialFlux (m : ℕ) (p s t : ℝ) : ℝ :=
  2 * p * t ^ m * (s + t ^ 2) ^ (p - 1)
public def radialTrace (m : ℕ) (p s t : ℝ) : ℝ :=
  2 * p * (m : ℝ) * (s + t ^ 2) ^ (p - 1) +
    4 * p * (p - 1) * (s + t ^ 2) ^ (p - 2) * t ^ 2
theorem hasDerivAt_radialFlux {m : ℕ} (hm : 1 ≤ m) (p : ℝ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    HasDerivAt (radialFlux m p s) (t ^ (m - 1) * radialTrace m p s t) t := by
  have hb := (((hasDerivAt_id t).pow 2).const_add s).rpow_const
    (p := p - 1) (Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hs (sq_nonneg t))))
  have h := (((hasDerivAt_id t).pow m).mul hb).const_mul (2 * p)
  exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
    dsimp [radialFlux]; ring)).congr_deriv (by
    have ht : t ^ m = t ^ (m - 1) * t := by rw [← pow_succ, Nat.sub_add_cancel hm]
    dsimp [radialTrace]; rw [ht, show p - 1 - 1 = p - 2 by ring]; ring)
theorem continuous_radialTrace (m : ℕ) (p : ℝ) {s : ℝ} (hs : 0 < s) :
    Continuous (radialTrace m p s) := by
  have hb : Continuous (fun t : ℝ => s + t ^ 2) := by fun_prop
  have hn (t : ℝ) : s + t ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hs (sq_nonneg t))
  have h1 : Continuous (fun t : ℝ => (s + t ^ 2) ^ (p - 1)) := hb.rpow_const (fun t => Or.inl (hn t))
  have h2 : Continuous (fun t : ℝ => (s + t ^ 2) ^ (p - 2)) := hb.rpow_const (fun t => Or.inl (hn t))
  exact ((continuous_const.mul h1).add ((continuous_const.mul h2).mul (continuous_id.pow 2)))
theorem integral_radialTrace {m : ℕ} (hm : 1 ≤ m) (p : ℝ) {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R) :
    (∫ t in Ioo (0 : ℝ) R, t ^ (m - 1) * radialTrace m p s t) =
      2 * p * R ^ m * (s + R ^ 2) ^ (p - 1) := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (m - 1) * radialTrace m p s t) volume 0 R :=
    ((continuous_id.pow _).mul (continuous_radialTrace m p hs)).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_radialFlux hm p hs t) hi
  rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo] at he
  simpa [radialFlux, show m ≠ 0 by omega] using he
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace Rp.Sch
public def ballWeight (ρ : ℝ → ℝ) (R t : ℝ) : ℝ := (Iio R).indicator ρ t
variable {m : ℕ}
theorem ballWeight_integral (ρ : ℝ → ℝ) (R : ℝ) (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    (∫ y, ballWeight ρ R ‖y‖ * f y) = ∫ y in ball 0 R, ρ ‖y‖ * f y := by
  rw [← integral_indicator measurableSet_ball]
  congr 1
  funext y
  by_cases hy : ‖y‖ < R <;> simp [ballWeight, hy]
theorem ballMoment_offDiagonal (ρ : ℝ → ℝ) (R : ℝ) (i j : Fin m) (hij : i ≠ j) :
    (∫ y in ball 0 R, ρ ‖y‖ * (y : EuclideanSpace ℝ (Fin m)) i * y j) = 0 := by
  have h := radialMoment_offDiagonal (ballWeight ρ R) i j hij
  simpa only [radialMoment, mul_assoc, ballWeight_integral] using h
theorem ballMoment_diagonal_eq (ρ : ℝ → ℝ) (R : ℝ) (i j : Fin m) :
    (∫ y in ball 0 R, ρ ‖y‖ * (y : EuclideanSpace ℝ (Fin m)) i * y i) =
      ∫ y in ball 0 R, ρ ‖y‖ * (y : EuclideanSpace ℝ (Fin m)) j * y j := by
  have h := radialMoment_diagonal_eq (ballWeight ρ R) i j
  simpa only [radialMoment, mul_assoc, ballWeight_integral] using h
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped RealInnerProductSpace BigOperators
namespace Rp.Sch
theorem continuous_shiftedRadialHessian_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : ℝ) {s : ℝ} (hs : 0 < s) (v w : E) :
    Continuous (fun x => shiftedRadialHessian p s x v w) := by
  have h1 := (contDiff_shiftedRadialPower (E := E) (p - 1) hs).continuous
  have h2 := (contDiff_shiftedRadialPower (E := E) (p - 2) hs).continuous
  have he : (fun x => shiftedRadialHessian p s x v w) = fun x =>
      2 * p * shiftedRadialPower (p - 1) s x * ⟪v, w⟫ +
      4 * p * (p - 1) * shiftedRadialPower (p - 2) s x * ⟪x, v⟫ * ⟪x, w⟫ := by
    funext x
    exact shiftedRadialHessian_apply p s x v w
  rw [he]
  exact ((continuous_const.mul h1).mul continuous_const).add
    (((continuous_const.mul h2).mul (continuous_id.inner continuous_const)).mul
      (continuous_id.inner continuous_const))
theorem integrableOn_continuous_ball {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : Continuous f) (R : ℝ) : IntegrableOn f (ball 0 R) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
theorem shiftedRadialHessian_coordinate {m : ℕ} (p s : ℝ) (i j : Fin m)
    (y : EuclideanSpace ℝ (Fin m)) :
    shiftedRadialHessian p s y (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      2 * p * (s + ‖y‖ ^ 2) ^ (p - 1) * (if i = j then 1 else 0) +
      4 * p * (p - 1) * (s + ‖y‖ ^ 2) ^ (p - 2) * y i * y j := by
  rw [shiftedRadialHessian_apply]
  by_cases hij : i = j
  · subst j
    simp [EuclideanSpace.inner_single_right]
  · simp [EuclideanSpace.inner_single_right, hij, Ne.symm hij]
theorem shiftedRadialHessian_ball_diag_eq {m : ℕ} (p : ℝ) {s : ℝ} (hs : 0 < s)
    (R : ℝ) (i j : Fin m) :
    (∫ y in ball 0 R, shiftedRadialHessian p s y (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))) =
    ∫ y in ball 0 R, shiftedRadialHessian p s y (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) := by
  have hA := integrableOn_continuous_ball
    (fun y : EuclideanSpace ℝ (Fin m) => 2 * p * (s + ‖y‖ ^ 2) ^ (p - 1))
    ((contDiff_shiftedRadialPower (p - 1) hs).continuous.const_mul _) R
  have hB (i : Fin m) := integrableOn_continuous_ball
    (fun y : EuclideanSpace ℝ (Fin m) => 4 * p * (p - 1) * (s + ‖y‖ ^ 2) ^ (p - 2) * y i * y i)
    ((((contDiff_shiftedRadialPower (p - 2) hs).continuous.const_mul _).mul
      (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i)).mul
        (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i)) R
  simp_rw [shiftedRadialHessian_coordinate, ite_true, mul_one]
  rw [integral_add hA (hB i), integral_add hA (hB j)]
  congr 1
  exact ballMoment_diagonal_eq (fun t => 4 * p * (p - 1) * (s + t ^ 2) ^ (p - 2)) R i j
theorem shiftedRadialHessian_ball_offDiagonal {m : ℕ} (p s R : ℝ) (i j : Fin m) (hij : i ≠ j) :
    (∫ y in ball 0 R, shiftedRadialHessian p s y (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ))) = 0 := by
  simp_rw [shiftedRadialHessian_coordinate, if_neg hij, mul_zero, zero_add]
  exact ballMoment_offDiagonal (fun t => 4 * p * (p - 1) * (s + t ^ 2) ^ (p - 2)) R i j hij
theorem shiftedRadialHessian_trace {m : ℕ} (p s : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    (∑ i : Fin m, shiftedRadialHessian p s y (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))) = radialTrace m p s ‖y‖ := by
  simp_rw [shiftedRadialHessian_coordinate, ite_true, mul_one]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have he : (∑ i : Fin m, 4 * p * (p - 1) * (s + ‖y‖ ^ 2) ^ (p - 2) * y i * y i) =
      4 * p * (p - 1) * (s + ‖y‖ ^ 2) ^ (p - 2) * ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  dsimp [radialTrace]
  ring
theorem shiftedRadialHessian_ball_mass {m : ℕ} (hm : 1 ≤ m) (p : ℝ) {s R : ℝ}
    (hs : 0 < s) (hR : 0 ≤ R) (i : Fin m) :
    (∫ y in ball 0 R, shiftedRadialHessian p s y (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))) =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) *
        (2 * p * R ^ m * (s + R ^ 2) ^ (p - 1)) := by
  apply mul_left_cancel₀ (show (m : ℝ) ≠ 0 by exact_mod_cast (show m ≠ 0 by omega))
  calc
    _ = ∑ j : Fin m, ∫ y in ball 0 R, shiftedRadialHessian p s y
        (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
      simp_rw [shiftedRadialHessian_ball_diag_eq p hs R _ i]
      simp
    _ = ∫ y in ball 0 R, ∑ j : Fin m, shiftedRadialHessian p s y
        (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
      exact (MeasureTheory.integral_finsetSum Finset.univ fun j _ =>
        integrableOn_continuous_ball _ (continuous_shiftedRadialHessian_apply p hs _ _) R).symm
    _ = ∫ y in ball (0 : EuclideanSpace ℝ (Fin m)) R, radialTrace m p s ‖y‖ := by
      simp only [shiftedRadialHessian_trace]
    _ = _ := by rw [integral_ball_radial hm, integral_radialTrace hm p hs hR]; ring
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory
namespace Rp.Sch
theorem integral_mul_fderiv_compact {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : ContDiff ℝ 1 K) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (v : EuclideanSpace ℝ (Fin m)) :
    (∫ y, K y * fderiv ℝ f y v) = -∫ y, fderiv ℝ K y v * f y := by
  have hDK : Continuous (fun y => fderiv ℝ K y v) :=
    (hK.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDf : Continuous (fun y => fderiv ℝ f y v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hDK.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left)
    ((hK.continuous.mul hDf).integrable_of_hasCompactSupport (hfc.fderiv_apply ℝ v).mul_left)
    ((hK.continuous.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left)
    (fun y _ => hK.differentiable one_ne_zero y) (fun y _ => hf.differentiable one_ne_zero y)
theorem integral_mul_second_fderiv_compact {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : ContDiff ℝ 2 K) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (v w : EuclideanSpace ℝ (Fin m)) :
    (∫ y, K y * fderiv ℝ (fderiv ℝ f) y v w) =
      ∫ y, fderiv ℝ (fderiv ℝ K) y w v * f y := by
  have hDK : ContDiff ℝ 1 (fderiv ℝ K) := hK.fderiv_right (by norm_num)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hKv : ContDiff ℝ 1 (fun y => fderiv ℝ K y v) := hDK.clm_apply contDiff_const
  have hfw : ContDiff ℝ 1 (fun y => fderiv ℝ f y w) := hDf.clm_apply contDiff_const
  calc
    _ = ∫ y, K y * fderiv ℝ (fun z => fderiv ℝ f z w) y v := by
      congr 1
      funext y
      rw [fderiv_apply_const _ y w v (hDf.differentiable one_ne_zero y)]
    _ = -∫ y, fderiv ℝ K y v * fderiv ℝ f y w :=
      integral_mul_fderiv_compact K _ (hK.of_le (by norm_num)) hfw (hfc.fderiv_apply ℝ w) v
    _ = ∫ y, fderiv ℝ (fun z => fderiv ℝ K z v) y w * f y := by
      rw [integral_mul_fderiv_compact _ f hKv (hf.of_le (by norm_num)) hfc w, neg_neg]
    _ = _ := by
      congr 1
      funext y
      rw [fderiv_apply_const _ y v w (hDK.differentiable one_ne_zero y)]
theorem shiftedRadialHessian_green {m : ℕ} (p : ℝ) {s : ℝ} (hs : 0 < s)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (v w : EuclideanSpace ℝ (Fin m)) :
    (∫ y, shiftedRadialPower p s y * fderiv ℝ (fderiv ℝ f) y v w) =
      ∫ y, shiftedRadialHessian p s y v w * f y := by
  rw [integral_mul_second_fderiv_compact _ f
    ((contDiff_shiftedRadialPower p hs).of_le (by norm_num)) hf hfc v w]
  congr 1
  funext y
  rw [second_fderiv_shiftedRadialPower p hs y]
  congr 1
  simp only [shiftedRadialHessian_apply, real_inner_comm w v]
  ring
end Rp.Sch
end
end
section
noncomputable section
namespace Rp.Sch
theorem fderiv_reflect_translate {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (hf : Differentiable ℝ f) (x y : E) :
    fderiv ℝ (fun z => f (x - z)) y = -fderiv ℝ f (x - y) := by
  have hg : HasFDerivAt (fun z : E => x - z) (-ContinuousLinearMap.id ℝ E) y := by
    simpa using! (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
  simpa using! ((hf (x - y)).hasFDerivAt.comp y hg).fderiv
theorem second_fderiv_reflect_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x y v w : E) :
    fderiv ℝ (fderiv ℝ (fun z => f (x - z))) y v w =
      fderiv ℝ (fderiv ℝ f) (x - y) v w := by
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have he : fderiv ℝ (fun z => f (x - z)) = fun z => -fderiv ℝ f (x - z) := by
    funext z
    exact fderiv_reflect_translate f (hf.differentiable (by norm_num)) x z
  rw [he]
  change (fderiv ℝ (-(fun z => fderiv ℝ f (x - z))) y) v w = _
  rw [fderiv_neg, fderiv_reflect_translate (fderiv ℝ f) (hDf.differentiable one_ne_zero) x y, neg_neg]
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Topology
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def radialCutoff (r : ℝ) (y : E) : ℝ :=
  Real.smoothTransition ((4 - ‖r⁻¹ • y‖ ^ 2) / 3)
theorem contDiff_radialCutoff (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radialCutoff (E := E) r) := by
  unfold radialCutoff
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => r⁻¹ • y) := contDiff_id.const_smul _
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => ‖r⁻¹ • y‖ ^ 2) := (contDiff_norm_sq ℝ).comp hlin
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => (4 - ‖r⁻¹ • y‖ ^ 2) / 3) :=
    (contDiff_const.sub hsq).div_const 3
  exact Real.smoothTransition.contDiff.comp harg
theorem radialCutoff_nonneg (r : ℝ) (y : E) : 0 ≤ radialCutoff r y := Real.smoothTransition.nonneg _
theorem radialCutoff_le_one (r : ℝ) (y : E) : radialCutoff r y ≤ 1 := Real.smoothTransition.le_one _
theorem radialCutoff_neg (r : ℝ) (y : E) : radialCutoff r (-y) = radialCutoff r y := by
  simp [radialCutoff]
theorem radialCutoff_one {r : ℝ} (hr : 0 < r) {y : E} (hy : ‖y‖ ≤ r) : radialCutoff r y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have he : ‖r⁻¹ • y‖ = ‖y‖ / r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    ring
  rw [he]
  have hq : ‖y‖ / r ≤ 1 := (div_le_one hr).mpr hy
  have hq0 : 0 ≤ ‖y‖ / r := div_nonneg (norm_nonneg _) hr.le
  nlinarith
theorem radialCutoff_zero {r : ℝ} (hr : 0 < r) {y : E} (hy : 2 * r ≤ ‖y‖) : radialCutoff r y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have he : ‖r⁻¹ • y‖ = ‖y‖ / r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    ring
  rw [he]
  have hq : 2 ≤ ‖y‖ / r := (le_div_iff₀ hr).mpr hy
  nlinarith
theorem radialCutoff_unit_rescale (r : ℝ) (y : E) : radialCutoff r y = radialCutoff 1 (r⁻¹ • y) := by
  simp [radialCutoff]
theorem hasCompactSupport_radialCutoff [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (radialCutoff (E := E) r) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * r))
  intro y hy
  have hn : radialCutoff r y ≠ 0 := hy
  simp only [mem_closedBall, dist_zero_right]
  by_contra hh
  exact hn (radialCutoff_zero hr (le_of_lt (lt_of_not_ge hh)))
theorem radialCutoff_fderiv_zero_outside {r : ℝ} (hr : 0 < r) {y : E} (hy : 2 * r < ‖y‖) :
    fderiv ℝ (radialCutoff (E := E) r) y = 0 := by
  have he : radialCutoff (E := E) r =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [((isOpen_lt continuous_const continuous_norm).mem_nhds hy)] with z hz
    exact radialCutoff_zero hr hz.le
  rw [he.fderiv_eq]
  simp
theorem radialCutoff_fderiv_scale {r : ℝ} (y : E) :
    fderiv ℝ (radialCutoff (E := E) r) y =
      (fderiv ℝ (radialCutoff (E := E) 1) (r⁻¹ • y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E) := by
  have hlin : HasFDerivAt (fun z : E => r⁻¹ • z) (r⁻¹ • ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).const_smul _
  have h := ((contDiff_radialCutoff (E := E) 1).differentiable (by simp) (r⁻¹ • y)).hasFDerivAt.comp y hlin
  have he : radialCutoff (E := E) r = (radialCutoff (E := E) 1) ∘ (fun z : E => r⁻¹ • z) :=
    funext (radialCutoff_unit_rescale r)
  rw [he]
  exact h.fderiv
theorem radialCutoff_fderiv_bound [FiniteDimensional ℝ E] :
    ∃ C > 0, ∀ (r : ℝ), 0 < r → ∀ y : E, ‖fderiv ℝ (radialCutoff r) y‖ ≤ C / r := by
  obtain ⟨C, hC⟩ := ((hasCompactSupport_radialCutoff (E := E) zero_lt_one).fderiv ℝ).exists_bound_of_continuous
    ((contDiff_radialCutoff 1).continuous_fderiv (by simp))
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro r hr y
  rw [radialCutoff_fderiv_scale]
  calc
    _ ≤ ‖fderiv ℝ (radialCutoff 1) (r⁻¹ • y)‖ * ‖r⁻¹ • ContinuousLinearMap.id ℝ E‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (max C 0 + 1) * (r⁻¹ * 1) := by
      apply mul_le_mul (le_trans (hC _) (by linarith [le_max_left C 0]))
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
        exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_nonneg.mpr hr.le)
      · positivity
      · positivity
    _ = _ := by ring
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem newtonianEntry_neg (m : ℕ) (v w y : E) : newtonianEntry m v w (-y) = newtonianEntry m v w y := by
  by_cases hy : y = 0
  · simp [hy]
  · rw [newtonianEntry_formula m v w (neg_ne_zero.mpr hy), newtonianEntry_formula m v w hy]
    simp
public def truncatedNewtonianEntry (m : ℕ) (v w : E) (r : ℝ) (y : E) : ℝ :=
  (1 - radialCutoff r y) * newtonianEntry m v w y
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem truncatedNewtonianEntry_zero (m : ℕ) (v w : E) {r : ℝ} (hr : 0 < r)
    {y : E} (hy : ‖y‖ ≤ r) : truncatedNewtonianEntry m v w r y = 0 := by
  simp [truncatedNewtonianEntry, radialCutoff_one hr hy]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem truncatedNewtonianEntry_eventually_zero (m : ℕ) (v w : E) {r : ℝ} (hr : 0 < r)
    {y : E} (hy : ‖y‖ < r) : truncatedNewtonianEntry m v w r =ᶠ[𝓝 y] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
  exact truncatedNewtonianEntry_zero m v w hr hz.le
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contDiff_truncatedNewtonianEntry (m : ℕ) (v w : E) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (truncatedNewtonianEntry m v w r) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst y
    exact contDiffAt_const.congr_of_eventuallyEq
      (truncatedNewtonianEntry_eventually_zero m v w hr (by simpa using hr))
  · exact (contDiffAt_const.sub (contDiff_radialCutoff r).contDiffAt).mul
      ((contDiffAt_newtonianEntry m v w hy).of_le le_top)
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem truncatedNewtonianEntry_neg (m : ℕ) (v w y : E) (r : ℝ) :
    truncatedNewtonianEntry m v w r (-y) = truncatedNewtonianEntry m v w r y := by
  simp only [truncatedNewtonianEntry, radialCutoff_neg, newtonianEntry_neg]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem truncatedNewtonianEntry_fderiv_neg (m : ℕ) (v w y : E) {r : ℝ} (hr : 0 < r) :
    fderiv ℝ (truncatedNewtonianEntry m v w r) (-y) =
      -fderiv ℝ (truncatedNewtonianEntry m v w r) y := by
  have hdiff := (contDiff_truncatedNewtonianEntry m v w hr).differentiable (by simp)
  have h := fderiv_reflect_translate (truncatedNewtonianEntry m v w r) hdiff 0 y
  have he : (fun z : E => truncatedNewtonianEntry m v w r (0 - z)) = truncatedNewtonianEntry m v w r := by
    funext z
    simp only [zero_sub, truncatedNewtonianEntry_neg]
  rw [he, zero_sub] at h
  exact (neg_eq_iff_eq_neg.mpr h).symm
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem truncatedNewtonianEntry_fderiv_zero (m : ℕ) (v w : E) {r : ℝ} (hr : 0 < r)
    {y : E} (hy : ‖y‖ < r) : fderiv ℝ (truncatedNewtonianEntry m v w r) y = 0 := by
  rw [(truncatedNewtonianEntry_eventually_zero m v w hr hy).fderiv_eq]
  simp
theorem truncatedNewtonianEntry_fderiv_integral_zero (m : ℕ) (v w u : E) {r : ℝ} (hr : 0 < r)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    (∫ y, fderiv ℝ (truncatedNewtonianEntry m v w r) y u ∂μ) = 0 := by
  have h := integral_neg_eq_self (fun y : E => fderiv ℝ (truncatedNewtonianEntry m v w r) y u) μ
  simp only [truncatedNewtonianEntry_fderiv_neg m v w _ hr, neg_apply, integral_neg] at h
  linarith
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [MeasurableSpace E] [BorelSpace E] in
theorem radialCutoff_fderiv_weighted_bound :
    ∃ C > 0, ∀ (r : ℝ), 0 < r → ∀ y : E, y ≠ 0 → ‖fderiv ℝ (radialCutoff r) y‖ ≤ C / ‖y‖ := by
  obtain ⟨C, hC, hbound⟩ := radialCutoff_fderiv_bound (E := E)
  refine ⟨2 * C, by positivity, ?_⟩
  intro r hr y hy
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  by_cases hh : ‖y‖ ≤ 2 * r
  · exact (hbound r hr y).trans ((div_le_div_iff₀ hr hn).mpr (by nlinarith))
  · rw [radialCutoff_fderiv_zero_outside hr (lt_of_not_ge hh), norm_zero]
    positivity
omit [MeasurableSpace E] [BorelSpace E] in
theorem truncatedNewtonianEntry_fderiv_bound (m : ℕ) (v w : E) :
    ∃ C > 0, ∀ (r : ℝ), 0 < r → ∀ y : E, y ≠ 0 →
      ‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖ ≤ C * ‖y‖ ^ (-(m : ℝ) - 1) := by
  obtain ⟨C, hC, hK⟩ := newtonianEntry_fderiv_decay m v w
  obtain ⟨B, hB, hcut⟩ := radialCutoff_fderiv_weighted_bound (E := E)
  let A : ℝ := newtonianSizeConstant m * ‖v‖ * ‖w‖
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (newtonianSizeConstant_nonneg m) (norm_nonneg _)) (norm_nonneg _)
  refine ⟨C + A * B, by positivity, ?_⟩
  intro r hr y hy
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hφ := (contDiff_radialCutoff (E := E) r).differentiable (by simp) y
  have h1φ : DifferentiableAt ℝ (fun z : E => 1 - radialCutoff r z) y := by
    simpa using! (differentiableAt_const (1 : ℝ)).sub hφ
  have hk := (contDiffAt_newtonianEntry m v w hy).differentiableAt (by simp)
  have hentry : ‖newtonianEntry m v w y‖ ≤ A * ‖y‖ ^ (-(m : ℝ)) := by
    have h := newtonianEntry_bound m hy v w
    simpa only [newtonianEntry, Real.norm_eq_abs, A, mul_assoc, mul_left_comm, mul_comm] using h
  have hφsize : ‖1 - radialCutoff r y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (radialCutoff_le_one r y))]
    linarith [radialCutoff_nonneg r y]
  change ‖fderiv ℝ (fun z => (1 - radialCutoff r z) * newtonianEntry m v w z) y‖ ≤ _
  rw [fderiv_fun_mul h1φ hk, fderiv_const_sub]
  calc
    _ ≤ ‖(1 - radialCutoff r y) • fderiv ℝ (newtonianEntry m v w) y‖ +
        ‖newtonianEntry m v w y • -fderiv ℝ (radialCutoff r) y‖ := norm_add_le _ _
    _ = ‖1 - radialCutoff r y‖ * ‖fderiv ℝ (newtonianEntry m v w) y‖ +
        ‖newtonianEntry m v w y‖ * ‖fderiv ℝ (radialCutoff r) y‖ := by rw [norm_smul, norm_smul, norm_neg]
    _ ≤ 1 * (C * ‖y‖ ^ (-(m : ℝ) - 1)) + (A * ‖y‖ ^ (-(m : ℝ))) * (B / ‖y‖) :=
      add_le_add (mul_le_mul hφsize (hK y hy) (norm_nonneg _) zero_le_one)
        (mul_le_mul hentry (hcut r hr y hy) (norm_nonneg _) (by positivity))
    _ = _ := by rw [Real.rpow_sub hn, Real.rpow_one]; ring
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem truncatedNewtonianEntry_weighted_fderiv (v w : E) :
    ∃ C > 0, ∀ (r α : ℝ) (μ : Measure E), μ.IsAddHaarMeasure →
      1 ≤ Module.finrank ℝ E → 0 < r → α < 1 →
      Integrable (fun y => ‖fderiv ℝ (truncatedNewtonianEntry (Module.finrank ℝ E) v w r) y‖ * ‖y‖ ^ α) μ ∧
      (∫ y, ‖fderiv ℝ (truncatedNewtonianEntry (Module.finrank ℝ E) v w r) y‖ * ‖y‖ ^ α ∂μ) ≤
        C * (r / 2) ^ (α - 1) * rieszTailMass μ α := by
  obtain ⟨C, hC, hbound⟩ := truncatedNewtonianEntry_fderiv_bound (Module.finrank ℝ E) v w
  refine ⟨C, hC, ?_⟩
  intro r α μ hμ hd hr hα
  let := hμ
  let S : Set E := {y | r / 2 < ‖y‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  let M : E → ℝ := S.indicator (fun y => C * ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1))
  have hM : Integrable M μ := by
    exact (integrable_indicator_iff hS).mpr
      ((integrableOn_riesz_tail μ hd hα (by positivity : 0 < r / 2)).const_mul C)
  let F : E → ℝ := fun y => ‖fderiv ℝ (truncatedNewtonianEntry (Module.finrank ℝ E) v w r) y‖ * ‖y‖ ^ α
  have hFmeas : Measurable F := by
    dsimp [F]
    fun_prop
  have hFpos (y : E) : 0 ≤ F y := by dsimp [F]; positivity
  have hFM (y : E) : F y ≤ M y := by
    by_cases hy : y ∈ S
    · have hn : 0 < ‖y‖ := lt_trans (by positivity : 0 < r / 2) hy
      have hy0 := norm_pos_iff.mp hn
      simp only [M, Set.indicator_of_mem hy]
      calc
        F y ≤ (C * ‖y‖ ^ (-(Module.finrank ℝ E : ℝ) - 1)) * ‖y‖ ^ α :=
          mul_le_mul_of_nonneg_right (hbound r hr y hy0) (Real.rpow_nonneg (norm_nonneg _) _)
        _ = _ := by
          rw [show α - (Module.finrank ℝ E : ℝ) - 1 = (-(Module.finrank ℝ E : ℝ) - 1) + α by ring,
            Real.rpow_add hn]
          ring
    · have hn : ‖y‖ < r := by
        have : ‖y‖ ≤ r / 2 := le_of_not_gt hy
        linarith
      simp [F, M, hy, truncatedNewtonianEntry_fderiv_zero _ v w hr hn]
  have hi : Integrable F μ := hM.mono' hFmeas.aestronglyMeasurable (by
    filter_upwards [] with y
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hFpos y)] using hFM y)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ y, M y ∂μ := integral_mono_ae hi hM (Filter.Eventually.of_forall hFM)
    _ = _ := by
      rw [show M = S.indicator (fun y => C * ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1)) from rfl,
        integral_indicator hS, integral_const_mul, integral_riesz_tail μ α (by positivity : 0 < r / 2)]
      ring
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory
open scoped Convolution
namespace Rp.Sch
public def scalarConvolution {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ := ∫ y, K y * f (x - y)
theorem contDiff_scalarConvolution {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : LocallyIntegrable K) {k : ℕ∞} (hf : ContDiff ℝ k f) (hfc : HasCompactSupport f) :
    ContDiff ℝ k (scalarConvolution K f) :=
  hfc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hK hf
theorem fderiv_scalarConvolution_data {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : LocallyIntegrable K) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x u : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (scalarConvolution K f) x u = ∫ y, K y * fderiv ℝ f (x - y) u := by
  have hi := (hfc.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℝ).precompR (EuclideanSpace ℝ (Fin m)))
    hK (hf.continuous_fderiv one_ne_zero) x
  change fderiv ℝ (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) x u = _
  rw [(hfc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hK hf x).fderiv]
  change (∫ y, (ContinuousLinearMap.mul ℝ ℝ).precompR (EuclideanSpace ℝ (Fin m))
    (K y) (fderiv ℝ f (x - y))) u = _
  rw [ContinuousLinearMap.integral_apply hi]
  rfl
theorem integral_convolution_fderiv_transfer {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : ContDiff ℝ 1 K) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x u : EuclideanSpace ℝ (Fin m)) :
    (∫ y, K y * fderiv ℝ f (x - y) u) = ∫ y, fderiv ℝ K y u * f (x - y) := by
  have hg : ContDiff ℝ 1 (fun y => f (x - y)) := hf.comp (contDiff_const.sub contDiff_id)
  have hgc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  have h := integral_mul_fderiv_compact K (fun y => f (x - y)) hK hg hgc u
  simp only [fderiv_reflect_translate f (hf.differentiable one_ne_zero),
    neg_apply, mul_neg, integral_neg] at h
  linarith
theorem fderiv_scalarConvolution_kernel {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : ContDiff ℝ 1 K) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x u : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (scalarConvolution K f) x u = ∫ y, fderiv ℝ K y u * f (x - y) := by
  rw [fderiv_scalarConvolution_data K f hK.continuous.locallyIntegrable hf hfc x u,
    integral_convolution_fderiv_transfer K f hK hf hfc x u]
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace Rp.Sch
public def nearSingularPart {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (v w : EuclideanSpace ℝ (Fin m)) (r : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ y, radialCutoff r y * compensatedNewtonianEntry f x v w y
theorem integrable_nearSingularPart {m : ℕ} (hm : 1 ≤ m) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : Measurable f) (x v w : EuclideanSpace ℝ (Fin m)) {r H α : ℝ}
    (hr : 0 < r) (hH : 0 ≤ H) (hα : 0 < α) (hh : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α) :
    Integrable (fun y => radialCutoff r y * compensatedNewtonianEntry f x v w y) := by
  have hloc := locallyIntegrable_compensatedNewtonianEntry f x v w (by simpa using hm) hf hH hα hh volume
  simpa only [smul_eq_mul] using hloc.integrable_smul_left_of_hasCompactSupport
    (contDiff_radialCutoff r).continuous (hasCompactSupport_radialCutoff hr)
theorem nearSingularPart_bound {m : ℕ} (hm : 1 ≤ m) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin m)) {r H α : ℝ}
    (hr : 0 < r) (hH : 0 ≤ H) (hα : 0 < α) (hh : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α) :
    |nearSingularPart f v w r x| ≤ H * newtonianSizeConstant m *
      rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α * (3 * r) ^ α * ‖v‖ * ‖w‖ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have he : nearSingularPart f v w r x =
      ∫ y in ball 0 (3 * r), radialCutoff r y * compensatedNewtonianEntry f x v w y := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hn : 2 * r ≤ ‖y‖ := by
      have : 3 * r ≤ ‖y‖ := le_of_not_gt (by simpa using hy)
      linarith
    rw [radialCutoff_zero hr hn, zero_mul]
  rw [he, ← Real.norm_eq_abs]
  have hi := (integrableOn_riesz_majorant (volume : Measure (EuclideanSpace ℝ (Fin m)))
    (by simpa using hm) hα (3 * r)).const_mul
    (H * newtonianSizeConstant m * ‖v‖ * ‖w‖)
  have hz : ∀ᵐ y : EuclideanSpace ℝ (Fin m) ∂volume.restrict (ball 0 (3 * r)), y ≠ 0 := by
    apply ae_restrict_of_ae
    rw [ae_iff]; simp
  have hb : ∀ᵐ y : EuclideanSpace ℝ (Fin m) ∂volume.restrict (ball 0 (3 * r)),
      ‖radialCutoff r y * compensatedNewtonianEntry f x v w y‖ ≤
      (H * newtonianSizeConstant m * ‖v‖ * ‖w‖) * ‖y‖ ^ (α - (m : ℝ)) := by
    filter_upwards [hz] with y hy
    calc
      _ = radialCutoff r y * ‖compensatedNewtonianEntry f x v w y‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (radialCutoff_nonneg r y)]
      _ ≤ 1 * ‖compensatedNewtonianEntry f x v w y‖ :=
        mul_le_mul_of_nonneg_right (radialCutoff_le_one r y) (norm_nonneg _)
      _ ≤ _ := by simpa using compensatedNewtonianEntry_bound f x v w hH hh hy
  have h := norm_integral_le_of_norm_le hi (by simpa only [finrank_euclideanSpace_fin] using hb)
  rw [integral_const_mul, integral_riesz_majorant_ball volume α (by positivity : 0 < 3 * r)] at h
  simpa only [finrank_euclideanSpace_fin, mul_assoc, mul_comm, mul_left_comm] using h
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace Rp.Sch
theorem tendsto_shiftedNewtonian_integral {m : ℕ} (hm : 2 ≤ m)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun s : ℝ => ∫ y, shiftedRadialPower (1 - (m : ℝ) / 2) s y * g y)
      (𝓝[>] 0) (𝓝 (∫ y, newtonianKernel m y * g y)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hzero : ∀ᵐ y : EuclideanSpace ℝ (Fin m), y ≠ 0 := by rw [ae_iff]; simp
  have hi : Integrable (fun y => newtonianKernel m y * ‖g y‖) := by
    simpa only [smul_eq_mul] using
      (locallyIntegrable_newtonianKernel (show 1 ≤ m by omega)).integrable_smul_right_of_hasCompactSupport
        hg.norm hgc.norm
  apply tendsto_integral_filter_of_dominated_convergence (fun y => newtonianKernel m y * ‖g y‖)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (((contDiff_shiftedRadialPower _ hs).continuous).mul hg).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [hzero] with y hy
    have hs' : 0 < s := hs
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hp : 1 - (m : ℝ) / 2 ≤ 0 := by linarith
    have hn : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [shiftedRadialPower, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_rpow_of_nonpos hn (by linarith) hp
  · exact hi
  · filter_upwards [hzero] with y hy
    have hn : ‖y‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hy))
    have ht : ContinuousAt (fun s : ℝ => (s + ‖y‖ ^ 2) ^ (1 - (m : ℝ) / 2)) 0 :=
      (continuousAt_id.add continuousAt_const).rpow_const (Or.inl (by simpa using hn))
    simpa only [shiftedRadialPower, newtonianKernel, radialPower, zero_add] using
      (ht.tendsto.mono_left nhdsWithin_le_nhds).mul_const (g y)
theorem shiftedNewtonian_compensated_bound {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin m)) {H α s : ℝ} (hH : 0 ≤ H) (hs : 0 ≤ s)
    (hf : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α) {y : EuclideanSpace ℝ (Fin m)} (hy : y ≠ 0) :
    ‖(f (x - y) - f x) * shiftedRadialHessian (1 - (m : ℝ) / 2) s y v w‖ ≤
      H * newtonianSizeConstant m * ‖v‖ * ‖w‖ * ‖y‖ ^ (α - (m : ℝ)) := by
  rw [norm_mul, Real.norm_eq_abs (f (x - y) - f x)]
  calc
    _ ≤ (H * ‖y‖ ^ α) * (newtonianSizeConstant m * ‖y‖ ^ (-(m : ℝ)) * ‖v‖ * ‖w‖) :=
      mul_le_mul (hf y) (shiftedNewtonianHessian_bound m hs hy v w) (norm_nonneg _)
        (mul_nonneg hH (Real.rpow_nonneg (norm_nonneg _) _))
    _ = _ := by
      rw [show α - (m : ℝ) = α + -(m : ℝ) by ring, Real.rpow_add (norm_pos_iff.mpr hy)]
      ring
theorem tendsto_shiftedNewtonian_compensated {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Measurable f)
    (x v w : EuclideanSpace ℝ (Fin m)) {H α : ℝ} (hH : 0 ≤ H) (hα : 0 < α)
    (hholder : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α) (R : ℝ) :
    Tendsto (fun s : ℝ => ∫ y in ball 0 R,
      (f (x - y) - f x) * shiftedRadialHessian (1 - (m : ℝ) / 2) s y v w)
      (𝓝[>] 0) (𝓝 (∫ y in ball 0 R, compensatedNewtonianEntry f x v w y)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hd : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by simpa using hm
  have hzero : ∀ᵐ y : EuclideanSpace ℝ (Fin m) ∂volume.restrict (ball 0 R), y ≠ 0 := by
    apply ae_restrict_of_ae
    rw [ae_iff]; simp
  apply tendsto_integral_filter_of_dominated_convergence
    (fun y => H * newtonianSizeConstant m * ‖v‖ * ‖w‖ * ‖y‖ ^ (α - (m : ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (((hf.comp (measurable_const.sub measurable_id)).sub measurable_const).mul
      (continuous_shiftedRadialHessian_apply _ hs v w).measurable).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [hzero] with y hy
    exact shiftedNewtonian_compensated_bound f x v w hH (le_of_lt hs) hholder hy
  · simpa only [finrank_euclideanSpace_fin] using
      (integrableOn_riesz_majorant volume hd hα R).const_mul
        (H * newtonianSizeConstant m * ‖v‖ * ‖w‖)
  · filter_upwards [hzero] with y hy
    have ht := (tendsto_shiftedRadialHessian (1 - (m : ℝ) / 2) hy v w).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have he : newtonianSecond m y = radialPowerHessian (1 - (m : ℝ) / 2) y := by
      exact second_fderiv_radialPower _ hy
    simpa only [compensatedNewtonianEntry, finrank_euclideanSpace_fin, he] using
      ht.const_mul (f (x - y) - f x)
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace Rp.Sch
theorem newtonian_radial_flux_at_zero (m : ℕ) {R : ℝ} (hR : 0 < R) :
    2 * (1 - (m : ℝ) / 2) * R ^ m * (R ^ 2) ^ ((1 - (m : ℝ) / 2) - 1) = 2 - m := by
  have he : (R ^ 2) ^ ((1 - (m : ℝ) / 2) - 1) = R ^ (-(m : ℝ)) := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]
    congr 1
    push_cast
    ring
  rw [he, ← Real.rpow_natCast R m]
  calc
    _ = 2 * (1 - (m : ℝ) / 2) * (R ^ (m : ℝ) * R ^ (-(m : ℝ))) := by ring
    _ = 2 * (1 - (m : ℝ) / 2) * 1 := by
      rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]
    _ = _ := by ring
theorem tendsto_shiftedNewtonian_mass {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (i j : Fin m) :
    Tendsto (fun s : ℝ => ∫ y in ball 0 R,
      shiftedRadialHessian (1 - (m : ℝ) / 2) s y
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) (𝓝[>] 0)
      (𝓝 (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0)) := by
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    have hp : ContinuousAt (fun s : ℝ => (s + R ^ 2) ^ ((1 - (m : ℝ) / 2) - 1)) 0 :=
      (continuousAt_id.add continuousAt_const).rpow_const
        (Or.inl (by simpa using (sq_pos_of_pos hR).ne'))
    have hc : ContinuousAt (fun s : ℝ => volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) *
        (2 * (1 - (m : ℝ) / 2) * R ^ m * (s + R ^ 2) ^ ((1 - (m : ℝ) / 2) - 1))) 0 :=
      continuousAt_const.mul (continuousAt_const.mul hp)
    have ht := hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have ht' : Tendsto (fun s : ℝ => volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) *
        (2 * (1 - (m : ℝ) / 2) * R ^ m * (s + R ^ 2) ^ ((1 - (m : ℝ) / 2) - 1)))
        (𝓝[>] 0) (𝓝 (volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m))) := by
      simpa only [zero_add, newtonian_radial_flux_at_zero m hR] using ht
    apply ht'.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (shiftedRadialHessian_ball_mass hm _ hs hR.le i).symm
  · simp only [if_neg hij]
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun s => (shiftedRadialHessian_ball_offDiagonal _ s R i j hij).symm
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace Rp.Sch
theorem shiftedRadialHessian_test_split {m : ℕ} (p : ℝ) {s : ℝ} (hs : 0 < s)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (R : ℝ)
    (hsp : Function.support f ⊆ ball 0 R) (v w : EuclideanSpace ℝ (Fin m)) :
    (∫ y, shiftedRadialHessian p s y v w * f y) =
      (∫ y in ball 0 R, (f y - f 0) * shiftedRadialHessian p s y v w) +
        f 0 * ∫ y in ball 0 R, shiftedRadialHessian p s y v w := by
  have hK := continuous_shiftedRadialHessian_apply p hs v w
  have hi1 : IntegrableOn (fun y => (f y - f 0) * shiftedRadialHessian p s y v w) (ball 0 R) :=
    integrableOn_continuous_ball _ ((hf.sub continuous_const).mul hK) R
  have hi2 : IntegrableOn (fun y => f 0 * shiftedRadialHessian p s y v w) (ball 0 R) :=
    integrableOn_continuous_ball _ (continuous_const.mul hK) R
  calc
    _ = ∫ y in ball 0 R, shiftedRadialHessian p s y v w * f y := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hz : f y = 0 := by contrapose! hy; exact hsp hy
      simp [hz]
    _ = ∫ y in ball 0 R, (f y - f 0) * shiftedRadialHessian p s y v w +
        f 0 * shiftedRadialHessian p s y v w := by
      congr 1
      funext y
      ring
    _ = _ := by rw [integral_add hi1 hi2, integral_const_mul]
theorem tendsto_shiftedNewtonian_test {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Measurable f)
    (v w : EuclideanSpace ℝ (Fin m)) {H α : ℝ} (hH : 0 ≤ H) (hα : 0 < α)
    (hholder : ∀ y, |f y - f 0| ≤ H * ‖y‖ ^ α) (R : ℝ) :
    Tendsto (fun s : ℝ => ∫ y in ball 0 R,
      (f y - f 0) * shiftedRadialHessian (1 - (m : ℝ) / 2) s y v w)
      (𝓝[>] 0) (𝓝 (∫ y in ball 0 R, (f y - f 0) * newtonianEntry m v w y)) := by
  have hh : ∀ y, |(fun z => f (-z)) (0 - y) - (fun z => f (-z)) 0| ≤ H * ‖y‖ ^ α := by
    simpa using hholder
  simpa only [zero_sub, neg_neg, neg_zero, compensatedNewtonianEntry,
    finrank_euclideanSpace_fin, newtonianEntry] using
      tendsto_shiftedNewtonian_compensated hm (fun z => f (-z))
        (hf.comp measurable_neg) 0 v w hH hα hh R
theorem tendsto_shiftedNewtonian_hessian_test {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f)
    {H α R : ℝ} (hH : 0 ≤ H) (hα : 0 < α) (hR : 0 < R)
    (hholder : ∀ y, |f y - f 0| ≤ H * ‖y‖ ^ α) (hsp : Function.support f ⊆ ball 0 R)
    (i j : Fin m) :
    Tendsto (fun s : ℝ => ∫ y, shiftedRadialHessian (1 - (m : ℝ) / 2) s y
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) * f y) (𝓝[>] 0)
      (𝓝 ((∫ y in ball 0 R, (f y - f 0) * newtonianEntry m
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y) +
      f 0 * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0))) := by
  have hT := tendsto_shiftedNewtonian_test hm f hf.measurable
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) hH hα hholder R
  have hM := (tendsto_shiftedNewtonian_mass hm hR i j).const_mul (f 0)
  apply (hT.add hM).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (shiftedRadialHessian_test_split _ hs f hf R hsp _ _).symm
theorem newtonian_distribution_hessian_of_holder {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    {H α R : ℝ} (hH : 0 ≤ H) (hα : 0 < α) (hR : 0 < R)
    (hholder : ∀ y, |f y - f 0| ≤ H * ‖y‖ ^ α) (hsp : Function.support f ⊆ ball 0 R)
    (i j : Fin m) :
    (∫ y, newtonianKernel m y * fderiv ℝ (fderiv ℝ f) y
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) =
      (∫ y in ball 0 R, (f y - f 0) * newtonianEntry m
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y) +
      f 0 * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0) := by
  let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j (1 : ℝ)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hc : Continuous (fun y => fderiv ℝ (fderiv ℝ f) y v w) :=
    ((hDf.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const
  have hcompact : HasCompactSupport (fun y => fderiv ℝ (fderiv ℝ f) y v w) :=
    ((hfc.fderiv ℝ).fderiv_apply ℝ v).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => L w) (by simp)
  have hL := tendsto_shiftedNewtonian_integral hm (fun y => fderiv ℝ (fderiv ℝ f) y v w) hc hcompact
  have hR' := tendsto_shiftedNewtonian_hessian_test (show 1 ≤ m by omega) f hf.continuous
    hH hα hR hholder hsp i j
  apply tendsto_nhds_unique hL
  apply hR'.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (shiftedRadialHessian_green _ hs f hf hfc v w).symm
theorem newtonian_distribution_hessian {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    {R : ℝ} (hR : 0 < R) (hsp : Function.support f ⊆ ball 0 R) (i j : Fin m) :
    (∫ y, newtonianKernel m y * fderiv ℝ (fderiv ℝ f) y
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) =
      (∫ y in ball 0 R, (f y - f 0) * newtonianEntry m
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y) +
      f 0 * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0) := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf (by norm_num)
  apply newtonian_distribution_hessian_of_holder hm f hf hfc C.coe_nonneg zero_lt_one hR ?_ hsp i j
  intro y
  simpa [Real.rpow_one, dist_eq_norm] using hC.dist_le_mul y 0
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace Rp.Sch
theorem newtonianPotential_hessian {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) {R : ℝ} (hR : 0 < R)
    (hsp : Function.support (fun y => f (x - y)) ⊆ ball 0 R) (i j : Fin m) :
    fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      (∫ y in ball 0 R, compensatedNewtonianEntry f x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y) +
      f x * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0) := by
  have hg : ContDiff ℝ 2 (fun y => f (x - y)) := hf.comp (contDiff_const.sub contDiff_id)
  have hgc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  have h := newtonian_distribution_hessian hm (fun y => f (x - y)) hg hgc hR hsp i j
  rw [second_fderiv_newtonianPotential_apply (show 1 ≤ m by omega) f hf hfc]
  simpa only [newtonianPotential, second_fderiv_reflect_translate f hf,
    compensatedNewtonianEntry, finrank_euclideanSpace_fin, newtonianEntry, sub_zero] using h
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped BigOperators
namespace Rp.Sch
theorem laplacian_coordinate {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (laplacian f : EuclideanSpace ℝ (Fin m) → ℝ) x =
      ∑ i : Fin m, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin m) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
  simp only [EuclideanSpace.basisFun_apply]
  rfl
theorem newtonianEntry_trace {m : ℕ} {y : EuclideanSpace ℝ (Fin m)} (hy : y ≠ 0) :
    (∑ i : Fin m, newtonianEntry m (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) y) = 0 := by
  have h := laplacian_newtonianKernel hy
  simpa only [finrank_euclideanSpace_fin, laplacian_coordinate, newtonianEntry, newtonianSecond] using h
theorem laplacian_newtonianPotential {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) :
    (laplacian (newtonianPotential f) : EuclideanSpace ℝ (Fin m) → ℝ) x =
      (m : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) * f x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hgc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  obtain ⟨R, hR, hsp⟩ := hgc.isCompact.isBounded.subset_ball_lt 0 0
  have hsp' : Function.support (fun y => f (x - y)) ⊆ ball 0 R := subset_closure.trans hsp
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf (by norm_num)
  have hh : ∀ y, |f (x - y) - f x| ≤ (C : ℝ) * ‖y‖ ^ (1 : ℝ) := by
    intro y
    have he : x - y - x = -y := by abel
    simpa [dist_eq_norm, he] using hC.dist_le_mul (x - y) x
  have hi (i : Fin m) : IntegrableOn (compensatedNewtonianEntry f x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) (ball 0 R) :=
    integrableOn_compensatedNewtonianEntry f x _ _ (by simpa using (show 1 ≤ m by omega))
      hf.continuous.measurable C.coe_nonneg zero_lt_one hh volume R
  have hz : (∫ y in ball 0 R, ∑ i : Fin m, compensatedNewtonianEntry f x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) y) = 0 := by
    apply integral_eq_zero_of_ae
    have hzero : ∀ᵐ y : EuclideanSpace ℝ (Fin m) ∂volume.restrict (ball 0 R), y ≠ 0 := by
      apply ae_restrict_of_ae
      rw [ae_iff]; simp
    filter_upwards [hzero] with y hy
    simp only [compensatedNewtonianEntry, finrank_euclideanSpace_fin, ← Finset.mul_sum]
    change (f (x - y) - f x) * (∑ i : Fin m, newtonianEntry m
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) y) = 0
    rw [newtonianEntry_trace hy, mul_zero]
  rw [laplacian_coordinate]
  simp_rw [newtonianPotential_hessian hm f hf hfc x hR hsp', ite_true]
  rw [Finset.sum_add_distrib, ← MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hi i), hz]
  simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BigOperators
namespace Rp.Sch
theorem radialCutoff_eq_of_norm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) {x y : E} (h : ‖x‖ = ‖y‖) : radialCutoff r x = radialCutoff r y := by
  simp only [radialCutoff, norm_smul, h]
theorem truncatedNewtonianEntry_coordinate {m : ℕ} (i j : Fin m) {r : ℝ} (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin m)) :
    truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) r y =
      (1 - radialCutoff r y) * ((2 - (m : ℝ)) * ‖y‖ ^ (-(m : ℝ)) * (if i = j then 1 else 0) +
        (m : ℝ) * (m - 2) * ‖y‖ ^ (-(m : ℝ) - 2) * y i * y j) := by
  by_cases hy : y = 0
  · subst y
    simp [truncatedNewtonianEntry,
      radialCutoff_one hr (by simpa using hr.le : ‖(0 : EuclideanSpace ℝ (Fin m))‖ ≤ r)]
  · rw [truncatedNewtonianEntry, newtonianEntry_coordinate i j y hy]
theorem truncatedNewtonianEntry_ball_offDiagonal {m : ℕ} (i j : Fin m) (hij : i ≠ j)
    {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (∫ y in ball 0 R, truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) r y) = 0 := by
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun k =>
      if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  let K := truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) r
  have hei (y : EuclideanSpace ℝ (Fin m)) : e y i = -y i := by simp [e]
  have hej (y : EuclideanSpace ℝ (Fin m)) : e y j = y j := by simp [e, Ne.symm hij]
  have hK (y : EuclideanSpace ℝ (Fin m)) : K (e y) = -K y := by
    dsimp [K]
    rw [truncatedNewtonianEntry_coordinate i j hr, truncatedNewtonianEntry_coordinate i j hr,
      radialCutoff_eq_of_norm_eq r (e.norm_map y), e.norm_map, hei, hej, if_neg hij]
    ring
  have he := MeasureTheory.integral_comp e ((ball 0 R).indicator K)
  have heq : (fun y => (ball 0 R).indicator K (e y)) = fun y => -((ball 0 R).indicator K y) := by
    funext y
    by_cases hy : ‖y‖ < R <;> simp [Set.indicator, e.norm_map, hy, hK]
  rw [heq, integral_neg, integral_indicator measurableSet_ball] at he
  change (∫ y in ball 0 R, K y) = 0
  linarith
theorem truncatedNewtonianEntry_ball_diag_eq {m : ℕ} (i j : Fin m) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (∫ y in ball 0 R, truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) r y) =
    ∫ y in ball 0 R, truncatedNewtonianEntry m (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) r y := by
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  let K (i : Fin m) := truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) r
  have hei (y : EuclideanSpace ℝ (Fin m)) : e y i = y j := by
    simp [e, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  have hK (y : EuclideanSpace ℝ (Fin m)) : K i (e y) = K j y := by
    dsimp [K]
    rw [truncatedNewtonianEntry_coordinate i i hr, truncatedNewtonianEntry_coordinate j j hr,
      radialCutoff_eq_of_norm_eq r (e.norm_map y), e.norm_map, hei]
    simp only [ite_true]
  have he := MeasureTheory.integral_comp e ((ball 0 R).indicator (K i))
  have heq : (fun y => (ball 0 R).indicator (K i) (e y)) = (ball 0 R).indicator (K j) := by
    funext y
    by_cases hy : ‖y‖ < R <;> simp [Set.indicator, e.norm_map, hy, hK]
  rw [heq, integral_indicator measurableSet_ball, integral_indicator measurableSet_ball] at he
  exact he.symm
theorem truncatedNewtonianEntry_ball {m : ℕ} (i j : Fin m) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (∫ y in ball 0 R, truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) r y) = 0 := by
  by_cases hij : i = j
  · subst j
    let K (j : Fin m) := truncatedNewtonianEntry m (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) r
    have hi (j : Fin m) : IntegrableOn (K j) (ball 0 R) :=
      integrableOn_continuous_ball _ (contDiff_truncatedNewtonianEntry m _ _ hr).continuous R
    have htrace (y : EuclideanSpace ℝ (Fin m)) : ∑ j, K j y = 0 := by
      by_cases hy : y = 0
      · subst y
        simp [K, truncatedNewtonianEntry,
          radialCutoff_one hr (by simpa using hr.le : ‖(0 : EuclideanSpace ℝ (Fin m))‖ ≤ r)]
      · dsimp [K, truncatedNewtonianEntry]
        rw [← Finset.mul_sum, newtonianEntry_trace hy, mul_zero]
    have hsum : (m : ℝ) * (∫ y in ball 0 R, K i y) = 0 := by
      calc
        _ = ∑ j : Fin m, ∫ y in ball 0 R, K j y := by
          dsimp [K]
          simp_rw [truncatedNewtonianEntry_ball_diag_eq _ i hr R]
          simp
        _ = ∫ y in ball 0 R, ∑ j : Fin m, K j y :=
          (MeasureTheory.integral_finsetSum Finset.univ fun j _ => hi j).symm
        _ = 0 := by simp [htrace]
    exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast (show m ≠ 0 by have := i.isLt; omega))
  · exact truncatedNewtonianEntry_ball_offDiagonal i j hij hr R
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace Rp.Sch
theorem compensated_ball_split {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) {r R : ℝ} (hr : 0 < r) (hR : 2 * r ≤ R)
    (hsp : Function.support (fun y => f (x - y)) ⊆ ball 0 R) :
    (∫ y in ball 0 R, compensatedNewtonianEntry f x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y) =
      nearSingularPart f (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) r x +
      scalarConvolution (truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) r) f x := by
  let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j (1 : ℝ)
  let N := fun y => radialCutoff r y * compensatedNewtonianEntry f x v w y
  let K := truncatedNewtonianEntry m v w r
  let F := fun y => K y * f (x - y)
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf one_ne_zero
  have hh : ∀ y, |f (x - y) - f x| ≤ (C : ℝ) * ‖y‖ ^ (1 : ℝ) := by
    intro y
    have he : x - y - x = -y := by abel
    simpa [dist_eq_norm, he] using hC.dist_le_mul (x - y) x
  have hN : Integrable N := integrable_nearSingularPart hm f hf.continuous.measurable x v w hr C.coe_nonneg zero_lt_one hh
  have hK : Continuous K := (contDiff_truncatedNewtonianEntry m v w hr).continuous
  have hFc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  have hF : Integrable F := (hK.mul (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hFc.mul_left
  have hKi : IntegrableOn K (ball 0 R) := integrableOn_continuous_ball K hK R
  have he : compensatedNewtonianEntry f x v w = fun y => N y + F y - f x * K y := by
    funext y
    simp only [N, F, K, truncatedNewtonianEntry, compensatedNewtonianEntry,
      finrank_euclideanSpace_fin, newtonianEntry]
    ring
  have hNball : (∫ y in ball 0 R, N y) = nearSingularPart f v w r x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hn : 2 * r ≤ ‖y‖ := hR.trans (le_of_not_gt (by simpa using hy))
    simp only [N, radialCutoff_zero hr hn, zero_mul]
  have hFball : (∫ y in ball 0 R, F y) = scalarConvolution K f x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hz : f (x - y) = 0 := by contrapose! hy; exact hsp hy
    simp [F, hz]
  change (∫ y in ball 0 R, compensatedNewtonianEntry f x v w y) = _
  have hNF : IntegrableOn (fun y => N y + F y) (ball 0 R) := hN.integrableOn.add hF.integrableOn
  have hconst : IntegrableOn (fun y => f x * K y) (ball 0 R) := hKi.const_mul _
  rw [he, integral_sub hNF hconst,
    integral_add hN.integrableOn hF.integrableOn, integral_const_mul, hNball, hFball]
  have hz : (∫ y in ball 0 R, K y) = 0 := truncatedNewtonianEntry_ball i j hr R
  rw [hz, mul_zero, sub_zero]
theorem newtonianPotential_hessian_near_far {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) {r : ℝ} (hr : 0 < r) :
    fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      nearSingularPart f (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) r x +
      scalarConvolution (truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) r) f x +
      f x * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0) := by
  have hgc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  obtain ⟨R, hR, hsp⟩ := hgc.isCompact.isBounded.subset_ball_lt (2 * r) 0
  have hsp' : Function.support (fun y => f (x - y)) ⊆ ball 0 R := subset_closure.trans hsp
  rw [newtonianPotential_hessian hm f hf hfc x (by linarith) hsp',
    compensated_ball_split (show 1 ≤ m by omega) f (hf.of_le (by norm_num)) hfc x i j hr hR.le hsp']
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory
namespace Rp.Sch
theorem integrable_truncated_fderiv {m : ℕ} (hm : 1 ≤ m)
    (v w u : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    Integrable (fun y => fderiv ℝ (truncatedNewtonianEntry m v w r) y u) := by
  obtain ⟨C, hC, hbound⟩ := truncatedNewtonianEntry_weighted_fderiv v w
  have hi : Integrable (fun y => ‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖) := by
    simpa using (hbound r 0 volume inferInstance (by simpa using hm) hr zero_lt_one).1
  have hc : Continuous (fun y => fderiv ℝ (truncatedNewtonianEntry m v w r) y u) :=
    ((contDiff_truncatedNewtonianEntry m v w hr).continuous_fderiv (by simp)).clm_apply continuous_const
  exact (hi.mul_const ‖u‖).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => (fderiv ℝ (truncatedNewtonianEntry m v w r) y).le_opNorm u)
theorem fderiv_farConvolution_compensated {m : ℕ} (hm : 1 ≤ m)
    (v w : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x u : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (scalarConvolution (truncatedNewtonianEntry m v w r) f) x u =
      ∫ y, fderiv ℝ (truncatedNewtonianEntry m v w r) y u * (f (x - y) - f x) := by
  have hK : ContDiff ℝ 1 (truncatedNewtonianEntry m v w r) :=
    (contDiff_truncatedNewtonianEntry m v w hr).of_le (by norm_cast)
  have hc : Continuous (fun y => fderiv ℝ (truncatedNewtonianEntry m v w r) y u) :=
    (hK.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  have hi1 : Integrable (fun y => fderiv ℝ (truncatedNewtonianEntry m v w r) y u * f (x - y)) :=
    (hc.mul (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hgc.mul_left
  have hi2 := (integrable_truncated_fderiv hm v w u hr).mul_const (f x)
  rw [fderiv_scalarConvolution_kernel _ f hK hf hfc x u]
  simp_rw [mul_sub]
  rw [integral_sub hi1 hi2, integral_mul_const, truncatedNewtonianEntry_fderiv_integral_zero m v w u hr volume,
    zero_mul, sub_zero]
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory
namespace Rp.Sch
theorem farConvolution_fderiv_bound {m : ℕ} (hm : 1 ≤ m) (v w : EuclideanSpace ℝ (Fin m)) :
    ∃ C > 0, ∀ (r α H : ℝ), 0 < r → α < 1 → 0 ≤ H →
      ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 1 f → HasCompactSupport f →
      ∀ x, (∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α) →
      ‖fderiv ℝ (scalarConvolution (truncatedNewtonianEntry m v w r) f) x‖ ≤
        H * C * (r / 2) ^ (α - 1) * rieszTailMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α := by
  obtain ⟨C, hC, hbound⟩ := truncatedNewtonianEntry_weighted_fderiv v w
  refine ⟨C, hC, ?_⟩
  intro r α H hr hα hH f hf hfc x hh
  have hi0 := hbound r α volume inferInstance (by simpa using hm) hr hα
  simp only [finrank_euclideanSpace_fin] at hi0
  have hT := rieszTailMass_nonneg (volume : Measure (EuclideanSpace ℝ (Fin m))) α
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [fderiv_farConvolution_compensated hm v w hr f hf hfc x u]
  have hb : ∀ y, ‖fderiv ℝ (truncatedNewtonianEntry m v w r) y u * (f (x - y) - f x)‖ ≤
      (H * ‖u‖) * (‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖ * ‖y‖ ^ α) := by
    intro y
    rw [norm_mul, Real.norm_eq_abs (f (x - y) - f x)]
    calc
      _ ≤ (‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖ * ‖u‖) * (H * ‖y‖ ^ α) :=
        mul_le_mul ((fderiv ℝ (truncatedNewtonianEntry m v w r) y).le_opNorm u)
          (hh y) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∫ y, (H * ‖u‖) * (‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖ * ‖y‖ ^ α) :=
      norm_integral_le_of_norm_le (hi0.1.const_mul _) (Filter.Eventually.of_forall hb)
    _ = (H * ‖u‖) * ∫ y, ‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖ * ‖y‖ ^ α :=
      integral_const_mul _ _
    _ ≤ (H * ‖u‖) * (C * (r / 2) ^ (α - 1) * rieszTailMass volume α) :=
      mul_le_mul_of_nonneg_left hi0.2 (by positivity)
    _ = _ := by ring
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set
namespace Rp.Sch
theorem farConvolution_difference_bound {m : ℕ} (hm : 1 ≤ m) (v w : EuclideanSpace ℝ (Fin m)) :
    ∃ C > 0, ∀ (r α H : ℝ), 0 < r → α < 1 → 0 ≤ H →
      ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 1 f → HasCompactSupport f →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      |scalarConvolution (truncatedNewtonianEntry m v w r) f z -
        scalarConvolution (truncatedNewtonianEntry m v w r) f x| ≤
        (H * C * (r / 2) ^ (α - 1) * rieszTailMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α) * ‖z - x‖ := by
  obtain ⟨C, hC, hbound⟩ := farConvolution_fderiv_bound hm v w
  refine ⟨C, hC, ?_⟩
  intro r α H hr hα hH f hf hfc hh x z
  have hF : ContDiff ℝ 1 (scalarConvolution (truncatedNewtonianEntry m v w r) f) :=
    contDiff_scalarConvolution _ f (contDiff_truncatedNewtonianEntry m v w hr).continuous.locallyIntegrable hf hfc
  have hb (a : EuclideanSpace ℝ (Fin m)) (_ha : a ∈ (univ : Set (EuclideanSpace ℝ (Fin m)))) :
      ‖fderiv ℝ (scalarConvolution (truncatedNewtonianEntry m v w r) f) a‖ ≤
        H * C * (r / 2) ^ (α - 1) * rieszTailMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α := by
    apply hbound r α H hr hα hH f hf hfc a
    intro y
    have he : a - y - a = -y := by abel
    simpa only [he, norm_neg] using hh (a - y) a
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun a _ => hF.differentiable one_ne_zero a) hb (convex_univ : Convex ℝ (univ : Set (EuclideanSpace ℝ (Fin m))))
    (mem_univ x) (mem_univ z)
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace Rp.Sch
theorem schauder_scale_identity {r : ℝ} (hr : 0 < r) (α : ℝ) :
    (r / 2) ^ (α - 1) * r = (1 / 2 : ℝ) ^ (α - 1) * r ^ α := by
  rw [show r / 2 = (1 / 2 : ℝ) * r by ring,
    Real.mul_rpow (by positivity) hr.le, mul_assoc,
    ← Real.rpow_add_one hr.ne', sub_add_cancel]
theorem newtonianPotential_hessian_entry_holder {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (i j : Fin m) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f → ∀ H, 0 ≤ H →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      |fderiv ℝ (fderiv ℝ (newtonianPotential f)) z
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) -
        fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤
        C * H * ‖z - x‖ ^ α := by
  let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j (1 : ℝ)
  obtain ⟨B, hB, hfar⟩ := farConvolution_difference_bound (show 1 ≤ m by omega) v w
  let N : ℝ := newtonianSizeConstant m *
    rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α * (3 : ℝ) ^ α
  let F : ℝ := B * (1 / 2 : ℝ) ^ (α - 1) *
    rieszTailMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α
  let D : ℝ := if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0
  have hN : 0 ≤ N := mul_nonneg (mul_nonneg (newtonianSizeConstant_nonneg m)
    (rieszBallMass_nonneg _ _)) (Real.rpow_nonneg (by norm_num) _)
  have hF : 0 ≤ F := mul_nonneg (mul_nonneg hB.le (Real.rpow_nonneg (by norm_num) _))
    (rieszTailMass_nonneg _ _)
  refine ⟨2 * N + F + |D| + 1, by positivity, ?_⟩
  intro f hf hfc H hH hh x z
  by_cases hxz : z = x
  · simp [hxz, Real.zero_rpow hα.ne']
  have hr : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  let r := ‖z - x‖
  have hinc (a : EuclideanSpace ℝ (Fin m)) : ∀ y, |f (a - y) - f a| ≤ H * ‖y‖ ^ α := by
    intro y
    have he : a - y - a = -y := by abel
    simpa only [he, norm_neg] using hh (a - y) a
  have hnear (a : EuclideanSpace ℝ (Fin m)) : |nearSingularPart f v w r a| ≤ N * H * r ^ α := by
    have hn := nearSingularPart_bound (show 1 ≤ m by omega) f a v w hr hH hα (hinc a)
    have hv : ‖v‖ = 1 := by simp [v]
    have hw : ‖w‖ = 1 := by simp [w]
    rw [hv, hw, mul_one, mul_one, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr.le] at hn
    simpa only [N, mul_assoc, mul_comm, mul_left_comm] using hn
  have hfd : |scalarConvolution (truncatedNewtonianEntry m v w r) f z -
      scalarConvolution (truncatedNewtonianEntry m v w r) f x| ≤ F * H * r ^ α := by
    have ht := hfar r α H hr hα1 hH f (hf.of_le (by norm_num)) hfc hh x z
    have he : (H * B * (r / 2) ^ (α - 1) * rieszTailMass
        (volume : Measure (EuclideanSpace ℝ (Fin m))) α) * r = F * H * r ^ α := by
      calc
        _ = H * B * rieszTailMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α *
            ((r / 2) ^ (α - 1) * r) := by ring
        _ = _ := by rw [schauder_scale_identity hr]; dsimp [F]; ring
    exact he ▸ ht
  have hd : |(f z - f x) * D| ≤ |D| * H * r ^ α := by
    rw [abs_mul]
    calc
      _ ≤ (H * r ^ α) * |D| := mul_le_mul_of_nonneg_right (hh z x) (abs_nonneg D)
      _ = _ := by ring
  change |fderiv ℝ (fderiv ℝ (newtonianPotential f)) z v w -
    fderiv ℝ (fderiv ℝ (newtonianPotential f)) x v w| ≤ _
  rw [newtonianPotential_hessian_near_far hm f hf hfc z i j hr,
    newtonianPotential_hessian_near_far hm f hf hfc x i j hr]
  change |nearSingularPart f v w r z + scalarConvolution (truncatedNewtonianEntry m v w r) f z + f z * D -
    (nearSingularPart f v w r x + scalarConvolution (truncatedNewtonianEntry m v w r) f x + f x * D)| ≤ _
  calc
    _ = |(nearSingularPart f v w r z - nearSingularPart f v w r x) +
        (scalarConvolution (truncatedNewtonianEntry m v w r) f z -
          scalarConvolution (truncatedNewtonianEntry m v w r) f x) + (f z - f x) * D| := by congr 1; ring
    _ ≤ (|nearSingularPart f v w r z| + |nearSingularPart f v w r x|) +
        |scalarConvolution (truncatedNewtonianEntry m v w r) f z -
          scalarConvolution (truncatedNewtonianEntry m v w r) f x| + |(f z - f x) * D| := by
      have h1 := abs_add_le
        (nearSingularPart f v w r z - nearSingularPart f v w r x +
          (scalarConvolution (truncatedNewtonianEntry m v w r) f z -
            scalarConvolution (truncatedNewtonianEntry m v w r) f x)) ((f z - f x) * D)
      have h2 := abs_add_le (nearSingularPart f v w r z - nearSingularPart f v w r x)
        (scalarConvolution (truncatedNewtonianEntry m v w r) f z -
          scalarConvolution (truncatedNewtonianEntry m v w r) f x)
      have h3 := abs_sub (nearSingularPart f v w r z) (nearSingularPart f v w r x)
      linarith only [h1, h2, h3]
    _ ≤ (2 * N + F + |D|) * H * r ^ α := by linarith [hnear z, hnear x]
    _ ≤ (2 * N + F + |D| + 1) * H * ‖z - x‖ ^ α := by
      dsimp [r]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hH)
        (Real.rpow_nonneg (norm_nonneg _) _)
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace Rp.Sch
theorem euclidean_bilinear_entry_le_norm {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (i j : Fin m) :
    |A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤ ‖A‖ := by
  have h := (A (EuclideanSpace.single i (1 : ℝ))).le_opNorm (EuclideanSpace.single j (1 : ℝ))
  have h' := A.le_opNorm (EuclideanSpace.single i (1 : ℝ))
  simpa using h.trans (mul_le_mul_of_nonneg_right h' (norm_nonneg _))
theorem euclidean_bilinear_expansion {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (v w : EuclideanSpace ℝ (Fin m)) :
    A v w = ∑ i : Fin m, ∑ j : Fin m, (v i * w j) *
      A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
  have hv : (∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v
  have hw : (∑ j : Fin m, w j • EuclideanSpace.single j (1 : ℝ)) = w := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr w
  calc
    _ = A (∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ))
        (∑ j : Fin m, w j • EuclideanSpace.single j (1 : ℝ)) := by rw [hv, hw]
    _ = _ := by
      simp only [map_sum, map_smul, sum_apply,
        smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
theorem euclidean_bilinear_norm_le_sum {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
    ‖A‖ ≤ ∑ i : Fin m, ∑ j : Fin m,
      |A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [euclidean_bilinear_expansion, Real.norm_eq_abs]
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m,
        |(v i * w j) * A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin m, ∑ j : Fin m,
        |A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| * ‖v‖ * ‖w‖ := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_mul]
      have hv : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      have hw : |w j| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w j
      nlinarith [mul_le_mul hv hw (abs_nonneg (w j)) (norm_nonneg v),
        abs_nonneg (A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))]
    _ = _ := by simp only [Finset.sum_mul]
theorem newtonianPotential_hessian_holder {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f → ∀ H, 0 ≤ H →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) z -
        fderiv ℝ (fderiv ℝ (newtonianPotential f)) x‖ ≤ C * H * ‖z - x‖ ^ α := by
  choose C hC hbound using newtonianPotential_hessian_entry_holder hm hα hα1
  have hsum : 0 ≤ ∑ i, ∑ j, C i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hC i j).le
  refine ⟨(∑ i, ∑ j, C i j) + 1, by linarith, ?_⟩
  intro f hf hfc H hH hh x z
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m,
        |(fderiv ℝ (fderiv ℝ (newtonianPotential f)) z -
          fderiv ℝ (fderiv ℝ (newtonianPotential f)) x)
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| :=
      euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, C i j * H * ‖z - x‖ ^ α := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      simpa using hbound i j f hf hfc H hH hh x z
    _ = (∑ i, ∑ j, C i j) * H * ‖z - x‖ ^ α := by simp only [Finset.sum_mul]
    _ ≤ ((∑ i, ∑ j, C i j) + 1) * H * ‖z - x‖ ^ α := by
      gcongr
      linarith
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Convolution
namespace Rp.Sch
public def smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) : EuclideanSpace ℝ (Fin m) → ℝ :=
  scalarConvolution (φ.normed volume) f
theorem contDiff_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothData φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    φ.contDiff_normed hf.locallyIntegrable
theorem hasCompactSupport_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hfc : HasCompactSupport f) :
    HasCompactSupport (smoothData φ f) :=
  φ.hasCompactSupport_normed.convolution (ContinuousLinearMap.mul ℝ ℝ) hfc
theorem smoothData_holder {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) {H α : ℝ}
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) (x z : EuclideanSpace ℝ (Fin m)) :
    |smoothData φ f x - smoothData φ f z| ≤ H * ‖x - z‖ ^ α := by
  have hi (a : EuclideanSpace ℝ (Fin m)) : Integrable (fun y => φ.normed volume y * f (a - y)) :=
    φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
      φ.continuous_normed hf.locallyIntegrable a
  change |(∫ y, φ.normed volume y * f (x - y)) - (∫ y, φ.normed volume y * f (z - y))| ≤ _
  rw [← integral_sub (hi x) (hi z), ← Real.norm_eq_abs]
  have hbound : ∀ᵐ y, ‖φ.normed volume y * f (x - y) - φ.normed volume y * f (z - y)‖ ≤
      φ.normed volume y * (H * ‖x - z‖ ^ α) := by
    filter_upwards with y
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed y), Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed y)
    have he : x - y - (z - y) = x - z := by abel
    simpa only [he] using hh (x - y) (z - y)
  have hb := norm_integral_le_of_norm_le (φ.integrable_normed.mul_const (H * ‖x - z‖ ^ α)) hbound
  simpa only [integral_mul_const, φ.integral_normed, one_mul] using hb
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology Convolution
namespace Rp.Sch
public def standardMollifier (m k : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) :=
  ⟨(1 / 2 : ℝ) ^ k / 2, (1 / 2 : ℝ) ^ k,
    half_pos (pow_pos (by norm_num) k), half_lt_self (pow_pos (by norm_num) k)⟩
theorem standardMollifier_radius_tendsto (m : ℕ) :
    Tendsto (fun k => (standardMollifier m k).rOut) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
theorem fderiv_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (smoothData φ f) x v = smoothData φ (fun y => fderiv ℝ f y v) x :=
  fderiv_scalarConvolution_data _ f φ.continuous_normed.locallyIntegrable hf hfc x v
theorem second_fderiv_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x v w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (smoothData φ f)) x v w =
      smoothData φ (fun y => fderiv ℝ (fderiv ℝ f) y v w) x := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hg : ContDiff ℝ 1 (fun y => fderiv ℝ f y w) := hDf.clm_apply contDiff_const
  have hDU : ContDiff ℝ 1 (fderiv ℝ (smoothData φ f)) :=
    (contDiff_smoothData φ f hf.continuous).fderiv_right (by norm_cast)
  have he : (fun y => fderiv ℝ (smoothData φ f) y w) = smoothData φ (fun y => fderiv ℝ f y w) :=
    funext (fun y => fderiv_smoothData φ f hf1 hfc y w)
  rw [← fderiv_apply_const _ x w v (hDU.differentiable one_ne_zero x), he,
    fderiv_smoothData φ _ hg (hfc.fderiv_apply ℝ w)]
  congr 1
  funext y
  exact fderiv_apply_const _ y w v (hDf.differentiable one_ne_zero y)
theorem smoothData_tendsto {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f)
    (x : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun k => smoothData (standardMollifier m k) f x) atTop (𝓝 (f x)) := by
  exact ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
    (standardMollifier_radius_tendsto m) hf x
theorem second_fderiv_smoothData_tendsto {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x v w : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun k => fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) f)) x v w)
      atTop (𝓝 (fderiv ℝ (fderiv ℝ f) x v w)) := by
  simp_rw [second_fderiv_smoothData _ f hf hfc]
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact smoothData_tendsto _ ((hDf.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.clm_apply continuous_const) x
end Rp.Sch
end
end
section
open Set Metric
open scoped BoundedContinuousFunction
noncomputable section
namespace Rp.Hld.HolderMap
variable {X F G : Type*} [MetricSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}
theorem exists_compose_contDiff_bound {f : F → G} (hf : ContDiff ℝ 1 f)
    (hα : 0 ≤ α) {R : ℝ} (_ : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : HolderMap X F α, ‖a‖ ≤ R →
      ∃ b : HolderMap X G α,
        (∀ x, HolderMap.value b x = f (HolderMap.value a x)) ∧ ‖b‖ ≤ C * (1 + ‖a‖) := by
  obtain ⟨L, hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : F) R) (isCompact_closedBall (0 : F) R)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : F) R).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  let C : ℝ := max M 0 + L
  have hC : 0 ≤ C := add_nonneg (le_max_right _ _) L.coe_nonneg
  refine ⟨C, hC, ?_⟩
  intro a ha
  have haR (x : X) : HolderMap.value a x ∈ closedBall (0 : F) R := by
    rw [mem_closedBall, dist_zero_right]
    exact (HolderMap.norm_value_le a x).trans ha
  let v : X →ᵇ G := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ f (HolderMap.value a x)) (hf.continuous.comp (HolderMap.value a).continuous) (max M 0)
    (fun x ↦ (hM _ (haR x)).trans (le_max_left _ _))
  have hv (x y : X) : ‖v x - v y‖ ≤ ((L : ℝ) * ‖a‖) * (dist x y) ^ α := by
    calc
      ‖v x - v y‖ = dist (f (HolderMap.value a x)) (f (HolderMap.value a y)) := (dist_eq_norm _ _).symm
      _ ≤ L * dist (HolderMap.value a x) (HolderMap.value a y) := hL.dist_le_mul _ (haR x) _ (haR y)
      _ ≤ L * (‖a‖ * (dist x y) ^ α) := by
        rw [dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (HolderMap.norm_sub_le a x y) L.coe_nonneg
      _ = _ := by ring
  let b : HolderMap X G α := HolderMap.ofBounded hα v hv
  refine ⟨b, fun _ ↦ rfl, ?_⟩
  apply HolderMap.norm_le_of_bounds hα (mul_nonneg hC (by positivity))
  · intro x
    have hx : ‖HolderMap.value b x‖ ≤ max M 0 := (hM _ (haR x)).trans (le_max_left _ _)
    have hMC : max M 0 ≤ C := le_add_of_nonneg_right L.coe_nonneg
    exact hx.trans (hMC.trans (le_mul_of_one_le_right hC (by linarith [norm_nonneg a])))
  · intro x y
    have hLC : (L : ℝ) ≤ C := le_add_of_nonneg_left (le_max_right _ _)
    have hnorm : (L : ℝ) * ‖a‖ ≤ C * (1 + ‖a‖) :=
      (mul_le_mul_of_nonneg_right hLC (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by linarith) hC)
    exact (hv x y).trans (mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg dist_nonneg _))
end Rp.Hld.HolderMap
end
end
section
open Set Module Metric
noncomputable section
namespace Rp.Dir
theorem lattice_holder_of_thickened_cell {E P V F J ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (g : J → E → F) (hg : ∀ p, LatticePeriodic e b (g p))
    {α C M : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hnorm : ∀ p x, r x ≤ 0 → ‖g p x‖ ≤ M)
    (hholder : ∀ p x, x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} →
      ∀ y, y ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} →
        ‖g p x - g p y‖ ≤ C * (dist x y) ^ α) :
    ∀ p x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖g p x - g p y‖ ≤ (C + 2 * M) * (dist x y) ^ α := by
  intro p x hx y hy
  by_cases hxy : dist x y ≤ 1
  · let l : Submodule.span ℤ (Set.range b) := -ZSpan.floor b (e x).1
    let t : E := e.symm ((l : P), 0)
    have hrep : t + x = latticeRepresentative e b x := by
      change e.symm ((l : P), 0) + x = _
      rw [← lattice_translate_eq]
      simp only [l, latticeRepresentative, ZSpan.fract_apply, Submodule.coe_neg, sub_eq_add_neg]
    have hcell : t + x ∈ latticeSublevelCell e b K r := by
      rw [hrep]
      exact latticeRepresentative_mem_sublevelCell e b hr hbounded hx
    have hshift (z : E) : g p (t + z) = g p z := by
      simpa only [lattice_translate_eq, t] using hg p z l
    have hrshift (z : E) : r (t + z) = r z := by
      simpa only [lattice_translate_eq, t] using hr z l
    have hball : closedBall (t + x) 1 ⊆ cthickening 1 (latticeSublevelCell e b K r) :=
      (closedBall_subset_cthickening_singleton _ _).trans
        (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hcell))
    have hx' : t + x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} :=
      ⟨hball (by simp), by change r (t + x) ≤ 0; rwa [hrshift]⟩
    have hy' : t + y ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} := by
      refine ⟨hball ?_, by change r (t + y) ≤ 0; rwa [hrshift]⟩
      simpa only [mem_closedBall, dist_add_left, dist_comm y x] using hxy
    have hh := hholder p (t + x) hx' (t + y) hy'
    rw [hshift, hshift, dist_add_left] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))
  · have hdist : 1 ≤ (dist x y) ^ α := Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) hα
    calc
      ‖g p x - g p y‖ ≤ ‖g p x‖ + ‖g p y‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hnorm p x hx, hnorm p y hy]
      _ ≤ C + 2 * M := by linarith
      _ ≤ (C + 2 * M) * (dist x y) ^ α := le_mul_of_one_le_right (by positivity) hdist
end Rp.Dir
end
end
section
open Set Filter Metric Module
open scoped Topology
noncomputable section
namespace Rp.Coef
open Rp.Dir
variable {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [Fintype ι]
theorem periodic_global_bound_holder_of_compact_bounds
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hK : IsCompact K) (hr : Continuous r) (hrp : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : ℕ → E → F) (hu : ∀ j, Rp.Dir.LatticePeriodic e b (u j))
    {α : ℝ} (hα : 0 ≤ α)
    (hb : ∀ S : Set E, IsCompact S → ∃ C : ℝ, 0 < C ∧
      (∀ j x, x ∈ S → ‖u j x‖ ≤ C) ∧
      (∀ j x, x ∈ S → ∀ y, y ∈ S → ‖u j x-u j y‖ ≤ C*dist x y^α)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ j x, r x ≤ 0 → ‖u j x‖ ≤ C) ∧
      (∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖u j x-u j y‖ ≤ C*dist x y^α) := by
  let S := Rp.Dir.latticeSublevelCell e b K r
  have hS : IsCompact S := Rp.Dir.isCompact_latticeSublevelCell e b hK hr
  obtain ⟨C,hC,hCB,hCH⟩ := hb (cthickening 1 S) hS.cthickening
  have hsub : S ⊆ cthickening 1 S := by
    intro x hx
    exact ((closedBall_subset_cthickening_singleton x 1).trans
      (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hx))) (by simp)
  have hB j x (hx : r x ≤ 0) : ‖u j x‖ ≤ C := by
    rw [← (hu j).representative x]
    exact hCB j _ (hsub (Rp.Dir.latticeRepresentative_mem_sublevelCell e b hrp hbounded hx))
  have hH := Rp.Dir.lattice_holder_of_thickened_cell e b hrp hbounded u hu hα hC.le hC.le hB
    (fun j x hx y hy ↦ hCH j x hx.1 y hy.1)
  refine ⟨C+2*C,by positivity,?_,hH⟩
  intro j x hx
  exact (hB j x hx).trans (by linarith)
end Rp.Coef
end
end
section
open Set Module
noncomputable section
namespace Rp.Dir
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_lattice_norm_bound {W : Type*} [SeminormedAddCommGroup W]
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    {f : E → W} (hf : ContinuousOn f {x | r x ≤ 0}) (hfper : LatticePeriodic e lat f) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, r x ≤ 0 → ‖f x‖ ≤ M := by
  let K := latticeSublevelCell e lat C r
  have hK : IsCompact K := isCompact_latticeSublevelCell e lat hC hr
  have hKD : K ⊆ {x | r x ≤ 0} := inter_subset_right
  obtain ⟨M, hM⟩ := hK.bddAbove_image (hf.mono hKD).norm
  refine ⟨max M 0 + 1, by positivity, ?_⟩
  intro x hx
  have hrep : latticeRepresentative e lat x ∈ K :=
    latticeRepresentative_mem_sublevelCell e lat hrper hbounded hx
  have hm : ‖f (latticeRepresentative e lat x)‖ ≤ M := hM (mem_image_of_mem _ hrep)
  rw [hfper.representative] at hm
  exact hm.trans (by linarith [le_max_left M 0])
theorem exists_lattice_positive_lower
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C) (hne : {x | r x ≤ 0}.Nonempty)
    {f : E → ℝ} (hf : ContinuousOn f {x | r x ≤ 0}) (hfper : LatticePeriodic e lat f)
    (hpos : ∀ x, r x ≤ 0 → 0 < f x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, r x ≤ 0 → m ≤ f x := by
  let K := latticeSublevelCell e lat C r
  have hK : IsCompact K := isCompact_latticeSublevelCell e lat hC hr
  have hKD : K ⊆ {x | r x ≤ 0} := inter_subset_right
  have hrep (x) (hx : r x ≤ 0) : latticeRepresentative e lat x ∈ K :=
    latticeRepresentative_mem_sublevelCell e lat hrper hbounded hx
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, hrep x hx⟩
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hKne (hf.mono hKD)
  refine ⟨f y, hpos y (hKD hy), ?_⟩
  intro x hx
  have hm : f y ≤ f (latticeRepresentative e lat x) := hmin (hrep x hx)
  rwa [hfper.representative] at hm
end Rp.Dir
end
end
section
open Set Filter Module Metric
open scoped Topology ContDiff
noncomputable section
namespace Rp.Dir
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem smooth_jet_compact_holder_bound
    (f : E → F) (hf : ContDiff ℝ 1 f) {K : Set E} (hK : IsCompact K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ (∀ x ∈ K, ‖f x‖ ≤ C) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖f x-f y‖ ≤ C*dist x y^α := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  have hsub : K ⊆ closedBall (0 : E) R := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right,id_eq] using hR x hx
  obtain ⟨L,hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : E) R) (isCompact_closedBall (0 : E) R)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  let U := max M 0
  have hU : 0 ≤ U := le_max_right _ _
  have hU' x (hx : x ∈ K) : ‖f x‖ ≤ U := (hM x hx).trans (le_max_left _ _)
  refine ⟨(L : ℝ)+2*U+1,by positivity,?_,?_⟩
  · intro x hx
    exact (hU' x hx).trans (by nlinarith [L.coe_nonneg])
  · intro x hx y hy
    by_cases hd : dist x y ≤ 1
    · have hp := Real.self_le_rpow_of_le_one dist_nonneg hd hα1
      have hxy : ‖f x-f y‖ ≤ (L : ℝ)*dist x y := by
        simpa only [dist_eq_norm] using hL.dist_le_mul x (hsub hx) y (hsub hy)
      exact hxy.trans ((mul_le_mul_of_nonneg_left hp L.coe_nonneg).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg dist_nonneg α)))
    · have hp : 1 ≤ dist x y^α := Real.one_le_rpow (le_of_not_ge hd) hα
      have hb : ‖f x-f y‖ ≤ 2*U := (norm_sub_le _ _).trans (by linarith [hU' x hx,hU' y hy])
      calc
        _ ≤ 2*U := hb
        _ ≤ 2*U*(dist x y)^α := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [L.coe_nonneg]) (Real.rpow_nonneg dist_nonneg α)
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem periodic_smooth_jet_holder_bound
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : E → F) (hf : ContDiff ℝ 1 f) (hfp : LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ (∀ x, r x ≤ 0 → ‖f x‖ ≤ C) ∧
      ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖f x-f y‖ ≤ C*dist x y^α := by
  obtain ⟨C,hC,hCB,hCH⟩ := Rp.Coef.periodic_global_bound_holder_of_compact_bounds
    e b hK hr hrp hbounded (fun _ : ℕ ↦ f) (fun _ ↦ hfp) hα (by
      intro S hS
      obtain ⟨M,hM,hMB,hMH⟩ := smooth_jet_compact_holder_bound f hf hS hα hα1
      exact ⟨M,hM,fun _ ↦ hMB,fun _ ↦ hMH⟩)
  exact ⟨C,hC,hCB 0,hCH 0⟩
end Rp.Dir
end
end
section
open scoped BoundedContinuousFunction
noncomputable section
namespace Rp.Hld.HolderMap
variable {X F G : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}
public def map (L : F →L[ℝ] G) (f : HolderMap X F α) : HolderMap X G α := by
  refine ⟨(L.compLeftContinuousBounded X f.val.1,
    L.compLeftContinuousBounded (DistinctPairs X) f.val.2), ?_⟩
  intro q
  change (dist q.val.1 q.val.2) ^ α • L (f.val.2 q) =
    L (f.val.1 q.val.1) - L (f.val.1 q.val.2)
  rw [← map_smul, f.property q, map_sub]
@[simp] theorem value_map (L : F →L[ℝ] G) (f : HolderMap X F α) (x : X) :
    HolderMap.value (HolderMap.map L f) x = L (HolderMap.value f x) := rfl
theorem norm_map_le (L : F →L[ℝ] G) (f : HolderMap X F α) : ‖HolderMap.map L f‖ ≤ ‖L‖ * ‖f‖ := by
  change max ‖L.compLeftContinuousBounded X f.val.1‖
    ‖L.compLeftContinuousBounded (DistinctPairs X) f.val.2‖ ≤ _
  apply max_le
  · apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg L) (norm_nonneg f))).mpr
    intro x
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (HolderMap.norm_value_le f x) (norm_nonneg L))
  · apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg L) (norm_nonneg f))).mpr
    intro q
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((f.val.2.norm_coe_le_norm q).trans (le_max_right _ _)) (norm_nonneg L))
public def mapLinear (L : F →L[ℝ] G) : HolderMap X F α →ₗ[ℝ] HolderMap X G α where
  toFun := HolderMap.map L
  map_add' f g := by
    apply HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    exact map_add L _ _
  map_smul' c f := by
    apply HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    exact map_smul L _ _
public def mapCLM (L : F →L[ℝ] G) : HolderMap X F α →L[ℝ] HolderMap X G α :=
  (HolderMap.mapLinear L).mkContinuous ‖L‖ (HolderMap.norm_map_le L)
@[simp] theorem value_mapCLM (L : F →L[ℝ] G) (f : HolderMap X F α) (x : X) :
    HolderMap.value (HolderMap.mapCLM L f) x = L (HolderMap.value f x) := rfl
end Rp.Hld.HolderMap
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Rp.Hld.HolderMap
variable {X F G : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}
local instance operatorNormedGroup : NormedAddCommGroup (F →L[ℝ] G) := inferInstance
local instance operatorNormedSpace : NormedSpace ℝ (F →L[ℝ] G) := inferInstance
public def actionValue (a : HolderMap X (F →L[ℝ] G) α) (f : HolderMap X F α) : X →ᵇ G :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ HolderMap.value a x (HolderMap.value f x))
    ((HolderMap.value a).continuous.clm_apply (HolderMap.value f).continuous) (‖a‖ * ‖f‖)
    (fun x ↦ ((HolderMap.value a x).le_opNorm (HolderMap.value f x)).trans
      (mul_le_mul (HolderMap.norm_value_le a x) (HolderMap.norm_value_le f x)
        (norm_nonneg _) (norm_nonneg _)))
theorem action_holder (a : HolderMap X (F →L[ℝ] G) α) (f : HolderMap X F α) (x y : X) :
    ‖HolderMap.actionValue a f x - HolderMap.actionValue a f y‖ ≤ (2 * ‖a‖ * ‖f‖) * (dist x y) ^ α := by
  have heq : HolderMap.value a x (HolderMap.value f x) - HolderMap.value a y (HolderMap.value f y) =
      (HolderMap.value a x - HolderMap.value a y) (HolderMap.value f x) + HolderMap.value a y (HolderMap.value f x - HolderMap.value f y) := by
    simp only [sub_apply, map_sub]
    abel
  change ‖HolderMap.value a x (HolderMap.value f x) - HolderMap.value a y (HolderMap.value f y)‖ ≤ _
  rw [heq]
  calc
    _ ≤ ‖(HolderMap.value a x - HolderMap.value a y) (HolderMap.value f x)‖ +
        ‖HolderMap.value a y (HolderMap.value f x - HolderMap.value f y)‖ := norm_add_le _ _
    _ ≤ ‖HolderMap.value a x - HolderMap.value a y‖ * ‖HolderMap.value f x‖ +
        ‖HolderMap.value a y‖ * ‖HolderMap.value f x - HolderMap.value f y‖ :=
      add_le_add ((HolderMap.value a x - HolderMap.value a y).le_opNorm _) ((HolderMap.value a y).le_opNorm _)
    _ ≤ (‖a‖ * (dist x y) ^ α) * ‖f‖ + ‖a‖ * (‖f‖ * (dist x y) ^ α) := by
      apply add_le_add
      · exact mul_le_mul (HolderMap.norm_sub_le a x y) (HolderMap.norm_value_le f x)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _))
      · exact mul_le_mul (HolderMap.norm_value_le a y) (HolderMap.norm_sub_le f x y)
          (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring
public def action (hα : 0 ≤ α) (a : HolderMap X (F →L[ℝ] G) α) (f : HolderMap X F α) :
    HolderMap X G α := HolderMap.ofBounded hα (HolderMap.actionValue a f) (HolderMap.action_holder a f)
@[simp] theorem value_action (hα : 0 ≤ α) (a : HolderMap X (F →L[ℝ] G) α)
    (f : HolderMap X F α) (x : X) : HolderMap.value (HolderMap.action hα a f) x = HolderMap.value a x (HolderMap.value f x) := rfl
theorem norm_action_le (hα : 0 ≤ α) (a : HolderMap X (F →L[ℝ] G) α)
    (f : HolderMap X F α) : ‖HolderMap.action hα a f‖ ≤ 2 * ‖a‖ * ‖f‖ := by
  apply HolderMap.norm_le_of_bounds hα (by positivity)
  · intro x
    change ‖HolderMap.value a x (HolderMap.value f x)‖ ≤ _
    calc
      _ ≤ ‖HolderMap.value a x‖ * ‖HolderMap.value f x‖ := (HolderMap.value a x).le_opNorm _
      _ ≤ ‖a‖ * ‖f‖ := mul_le_mul (HolderMap.norm_value_le a x) (HolderMap.norm_value_le f x)
        (norm_nonneg _) (norm_nonneg _)
      _ ≤ _ := by nlinarith [norm_nonneg a, norm_nonneg f, mul_nonneg (norm_nonneg a) (norm_nonneg f)]
  · exact HolderMap.action_holder a f
public def actionLinear (hα : 0 ≤ α) (a : HolderMap X (F →L[ℝ] G) α) :
    HolderMap X F α →ₗ[ℝ] HolderMap X G α where
  toFun := HolderMap.action hα a
  map_add' f g := by
    apply HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    change HolderMap.value a x (HolderMap.value f x + HolderMap.value g x) = HolderMap.value a x (HolderMap.value f x) + HolderMap.value a x (HolderMap.value g x)
    exact map_add _ _ _
  map_smul' c f := by
    apply HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    change HolderMap.value a x (c • HolderMap.value f x) = c • HolderMap.value a x (HolderMap.value f x)
    exact map_smul _ _ _
public def actionCLM (hα : 0 ≤ α) (a : HolderMap X (F →L[ℝ] G) α) :
    HolderMap X F α →L[ℝ] HolderMap X G α :=
  (HolderMap.actionLinear hα a).mkContinuous (2 * ‖a‖) (HolderMap.norm_action_le hα a)
@[simp] theorem value_actionCLM (hα : 0 ≤ α) (a : HolderMap X (F →L[ℝ] G) α)
    (f : HolderMap X F α) (x : X) : HolderMap.value (HolderMap.actionCLM hα a f) x = HolderMap.value a x (HolderMap.value f x) := rfl
end Rp.Hld.HolderMap
end
end
section
open scoped BoundedContinuousFunction ContDiff
noncomputable section
namespace Rp.Hld.HolderMap
variable {X F G H : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {α : ℝ}
local instance bilinearOperatorNormedGroup : NormedAddCommGroup (G →L[ℝ] H) := inferInstance
local instance bilinearOperatorNormedSpace : NormedSpace ℝ (G →L[ℝ] H) := inferInstance
public def bilinear (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H)
    (f : HolderMap X F α) (g : HolderMap X G α) : HolderMap X H α :=
  HolderMap.action hα (HolderMap.map L f) g
@[simp] theorem value_bilinear (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H)
    (f : HolderMap X F α) (g : HolderMap X G α) (x : X) :
    HolderMap.value (HolderMap.bilinear hα L f g) x = L (HolderMap.value f x) (HolderMap.value g x) := rfl
theorem norm_bilinear_le (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H)
    (f : HolderMap X F α) (g : HolderMap X G α) :
    ‖HolderMap.bilinear hα L f g‖ ≤ (2 * ‖L‖) * ‖f‖ * ‖g‖ := by
  calc
    _ ≤ 2 * ‖HolderMap.map L f‖ * ‖g‖ := HolderMap.norm_action_le hα _ _
    _ ≤ 2 * (‖L‖ * ‖f‖) * ‖g‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (HolderMap.norm_map_le L f) (by norm_num))
        (norm_nonneg g)
    _ = _ := by ring
public def bilinearLinear (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H) :
    HolderMap X F α →ₗ[ℝ] HolderMap X G α →ₗ[ℝ] HolderMap X H α where
  toFun f := HolderMap.actionLinear hα (HolderMap.map L f)
  map_add' f g := by
    apply LinearMap.ext
    intro h
    apply HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    change L (HolderMap.value f x + HolderMap.value g x) (HolderMap.value h x) =
      L (HolderMap.value f x) (HolderMap.value h x) + L (HolderMap.value g x) (HolderMap.value h x)
    rw [map_add]
    rfl
  map_smul' c f := by
    apply LinearMap.ext
    intro h
    apply HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    change L (c • HolderMap.value f x) (HolderMap.value h x) = c • L (HolderMap.value f x) (HolderMap.value h x)
    rw [map_smul]
    rfl
public def bilinearCLM (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H) :
    HolderMap X F α →L[ℝ] HolderMap X G α →L[ℝ] HolderMap X H α :=
  (HolderMap.bilinearLinear hα L).mkContinuous₂ (2 * ‖L‖) (HolderMap.norm_bilinear_le hα L)
@[simp] theorem value_bilinearCLM (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H)
    (f : HolderMap X F α) (g : HolderMap X G α) (x : X) :
    HolderMap.value (HolderMap.bilinearCLM hα L f g) x = L (HolderMap.value f x) (HolderMap.value g x) := rfl
end Rp.Hld.HolderMap
end
end
section
open scoped BoundedContinuousFunction ContDiff
noncomputable section
namespace Rp.Hld.HolderMap
variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α : ℝ}
public def constant (c : F) : HolderMap X F α := by
  refine ⟨(BoundedContinuousFunction.const X c, 0), ?_⟩
  intro q
  change (dist q.val.1 q.val.2) ^ α • (0 : F) = c - c
  simp
@[simp] theorem value_constant (c : F) (x : X) :
    HolderMap.value (HolderMap.constant (α := α) c) x = c := rfl
@[simp] theorem value_sum {ι : Type*} (s : Finset ι) (f : ι → HolderMap X F α) (x : X) :
    HolderMap.value (∑ i ∈ s, f i) x = ∑ i ∈ s, HolderMap.value (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, HolderMap.value_add, BoundedContinuousFunction.add_apply, ih,
      Finset.sum_insert hi]
section ComplexProducts
variable {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
public def listProduct (hα : 0 ≤ α) (l : List ι) (f : ι → HolderMap X ℂ α) : HolderMap X ℂ α :=
  l.foldr (fun i g ↦ HolderMap.bilinear hα (ContinuousLinearMap.mul ℝ ℂ) (f i) g) (HolderMap.constant 1)
@[simp] theorem value_listProduct (hα : 0 ≤ α) (l : List ι)
    (f : ι → HolderMap X ℂ α) (x : X) :
    HolderMap.value (HolderMap.listProduct hα l f) x = (l.map (fun i ↦ HolderMap.value (f i) x)).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change HolderMap.value (f i) x * HolderMap.value (HolderMap.listProduct hα l f) x = _
    rw [ih]
    rfl
end ComplexProducts
end Rp.Hld.HolderMap
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Rp.Hld.C2Holder
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance operatorFirstDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance operatorFirstDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance operatorSecondDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance operatorSecondDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance coefficientNormedGroup :
    NormedAddCommGroup ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) := inferInstance
local instance coefficientNormedSpace :
    NormedSpace ℝ ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) := inferInstance
public def hessianCLM : C2Holder (F := F) hΩK α →L[ℝ] HolderMap K (E →L[ℝ] E →L[ℝ] F) α where
  toFun f := f.val.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_snd.snd.comp continuous_subtype_val
theorem norm_hessianCLM_apply_le (f : C2Holder (F := F) hΩK α) :
    ‖C2Holder.hessianCLM f‖ ≤ ‖f‖ := (le_max_right _ _).trans (le_max_right _ _)
public def secondOrderCLM (hα : 0 ≤ α)
    (a : HolderMap K ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) α) :
    C2Holder (F := F) hΩK α →L[ℝ] HolderMap K G α :=
  (Rp.Hld.HolderMap.actionCLM hα a).comp C2Holder.hessianCLM
@[simp] theorem secondOrderCLM_apply (hα : 0 ≤ α)
    (a : HolderMap K ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) α)
    (f : C2Holder (F := F) hΩK α) (x : K) :
    Rp.Hld.HolderMap.value (C2Holder.secondOrderCLM hα a f) x = Rp.Hld.HolderMap.value a x (C2Holder.secondDerivative f x) := rfl
end Rp.Hld.C2Holder
end
end
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Hld
public def secondJetToRealMatrixLinear {m s : ℕ} :
    (CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ) →ₗ[ℝ]
      Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ where
  toFun D := fun i j ↦ D (coordinateVector i) (coordinateVector j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
public def secondJetToRealMatrixCLM {m s : ℕ} :
    (CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ) →L[ℝ]
      Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ where
  toLinearMap := secondJetToRealMatrixLinear
  cont := by
    change Continuous (fun D : CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ ↦
      fun i j ↦ D (coordinateVector i) (coordinateVector j))
    fun_prop
public def secondJetToQuaternionCLM {m s : ℕ} (e : Fin s → Q) :
    (CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ) →L[ℝ]
      Matrix (Fin m) (Fin m) Q :=
  (hessianMatrixCLM e).comp secondJetToRealMatrixCLM
public def quaternionHessianField {m s : ℕ} {Ω K : Set (CoordinateSpace m s)}
    (hΩK : Ω ⊆ K) (α : ℝ) (e : Fin s → Q) :
    Rp.Hld.C2Holder (F := ℝ) hΩK α →L[ℝ] Rp.Hld.HolderMap K (Matrix (Fin m) (Fin m) Q) α :=
  (Rp.Hld.HolderMap.mapCLM (secondJetToQuaternionCLM e)).comp Rp.Hld.C2Holder.hessianCLM
end Rp.Dir
end
end
section
open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Rp.Dir
open Rp.Hld
variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
theorem exists_periodic_holder_field
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : E → F) (hf : ContDiff ℝ 1 f) (hfp : LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ T : Rp.Hld.HolderMap {x | r x ≤ 0} F α,
      ∀ x : {x | r x ≤ 0}, Rp.Hld.HolderMap.value T x = f x := by
  obtain ⟨C, _, hn, hh⟩ := periodic_smooth_jet_holder_bound e b hK hr hrp hbounded f hf hfp hα hα1
  let f₀ : {x | r x ≤ 0} →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x) (hf.continuous.comp continuous_subtype_val) C (fun x => hn x x.property)
  have hholder : ∀ x y, ‖f₀ x-f₀ y‖ ≤ C*dist x y^α :=
    fun x y => hh x x.property y y.property
  exact ⟨Rp.Hld.HolderMap.ofBounded hα f₀ hholder, fun _ => rfl⟩
local instance periodicThirdFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance periodicThirdFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance periodicThirdSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance periodicThirdSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance periodicThirdThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance periodicThirdThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
end Rp.Dir
end
end
section
open Set Module
noncomputable section
namespace Rp.Dir
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def densityPath (F₀ F₁ : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  (1 - t) * F₀ x + t * F₁ x
theorem contDiff_densityPath {F₀ F₁ : E → ℝ}
    (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁) (t : ℝ) :
    ContDiff ℝ 2 (densityPath F₀ F₁ t) :=
  (contDiff_const.mul h₀).add (contDiff_const.mul h₁)
theorem densityPath_uniform_bounds_lattice
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : E → ℝ} (hr : Continuous r)
    (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    {F₀ F₁ : E → ℝ} (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ m U L : ℝ, 0 < m ∧ 0 < U ∧ 0 < L ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, r x ≤ 0 →
      m ≤ densityPath F₀ F₁ t x ∧ densityPath F₀ F₁ t x ≤ U ∧
      ‖fderiv ℝ (densityPath F₀ F₁ t) x‖ ≤ L := by
  obtain ⟨m₀, hm₀, hmin₀⟩ := exists_lattice_positive_lower e lat hK hr hrper hbounded hne
    h₀.continuous.continuousOn hp₀ hpos₀
  obtain ⟨m₁, hm₁, hmin₁⟩ := exists_lattice_positive_lower e lat hK hr hrper hbounded hne
    h₁.continuous.continuousOn hp₁ hpos₁
  obtain ⟨U₀, hU₀, hmax₀⟩ := exists_lattice_norm_bound e lat hK hr hrper hbounded
    h₀.continuous.continuousOn hp₀
  obtain ⟨U₁, hU₁, hmax₁⟩ := exists_lattice_norm_bound e lat hK hr hrper hbounded
    h₁.continuous.continuousOn hp₁
  obtain ⟨L₀, hL₀, hD₀⟩ := exists_lattice_norm_bound e lat hK hr hrper hbounded
    (h₀.fderiv_right (m := 1) (by norm_num)).continuous.continuousOn hp₀.fderiv
  obtain ⟨L₁, hL₁, hD₁⟩ := exists_lattice_norm_bound e lat hK hr hrper hbounded
    (h₁.fderiv_right (m := 1) (by norm_num)).continuous.continuousOn hp₁.fderiv
  refine ⟨min m₀ m₁, U₀ + U₁, L₀ + L₁, lt_min hm₀ hm₁, by positivity, by positivity, ?_⟩
  intro t ht x hx
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hl₀ := (min_le_left m₀ m₁).trans (hmin₀ x hx)
  have hl₁ := (min_le_right m₀ m₁).trans (hmin₁ x hx)
  have hu₀ : F₀ x ≤ U₀ := (le_abs_self _).trans (hmax₀ x hx)
  have hu₁ : F₁ x ≤ U₁ := (le_abs_self _).trans (hmax₁ x hx)
  refine ⟨?_, ?_, ?_⟩
  · dsimp [densityPath]
    nlinarith [mul_le_mul_of_nonneg_left hl₀ ht', mul_le_mul_of_nonneg_left hl₁ ht.1]
  · dsimp [densityPath]
    nlinarith [mul_le_mul_of_nonneg_left hu₀ ht', mul_le_mul_of_nonneg_left hu₁ ht.1,
      mul_nonneg ht.1 hU₀.le, mul_nonneg ht' hU₁.le]
  · have hd := (((h₀.differentiable (by norm_num) x).hasFDerivAt.const_smul (1 - t)).add
        ((h₁.differentiable (by norm_num) x).hasFDerivAt.const_smul t)).fderiv
    change fderiv ℝ (densityPath F₀ F₁ t) x = _ at hd
    rw [hd]
    calc
      _ ≤ ‖(1 - t) • fderiv ℝ F₀ x‖ + ‖t • fderiv ℝ F₁ x‖ := norm_add_le _ _
      _ = (1 - t) * ‖fderiv ℝ F₀ x‖ + t * ‖fderiv ℝ F₁ x‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht', abs_of_nonneg ht.1]
      _ ≤ (1 - t) * L₀ + t * L₁ := add_le_add
        (mul_le_mul_of_nonneg_left (hD₀ x hx) ht') (mul_le_mul_of_nonneg_left (hD₁ x hx) ht.1)
      _ ≤ L₀ + L₁ := by nlinarith [mul_nonneg ht.1 hL₀.le, mul_nonneg ht' hL₁.le]
end Rp.Dir
end
end
section
open Set Module
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
public def initialDensity {n : ℕ} (B₀ r : CoordinateSpace n 4 → ℝ) (x : CoordinateSpace n 4) : ℝ :=
  Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + r y) x)
theorem initialDensity_pos {n : ℕ} {B₀ r : CoordinateSpace n 4 → ℝ}
    (hB : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r) {x : CoordinateSpace n 4}
    (hbase : (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots B₀ x)).PosSemidef)
    (hconvex : (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef) :
    0 < initialDensity B₀ r x := by
  apply Rp.Moore.mooreDet_pos_of_complexify_posDef
  have hadd := quaternionHessian_add_smul Rp.Quat.fourSlots hB hr (1 : ℝ) x
  simp only [one_smul] at hadd
  rw [hadd, Rp.Moore.complexify_add]
  exact Matrix.PosDef.posSemidef_add hbase hconvex
theorem initialDensity_periodic {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {B₀ r : CoordinateSpace n 4 → ℝ}
    (hB : LatticePeriodic e lat B₀) (hr : LatticePeriodic e lat r) :
    LatticePeriodic e lat (initialDensity B₀ r) :=
  ((hB.add hr).quaternionHessian Rp.Quat.fourSlots).comp (Rp.Moore.mooreDet n)
end Rp.Dir
end
end
section
open Set Module
open scoped ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
public structure SmoothPathSolution {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : CoordinateSpace n 4 → ℝ) where
  t : ℝ
  parameter : t ∈ Icc (0 : ℝ) 1
  u : CoordinateSpace n 4 → ℝ
  smooth : ContDiff ℝ 4 u
  periodic : LatticePeriodic e lat u
  zero : ∀ x, r x = 0 → u x = 0
  positive : ∀ x, r x < 0 →
    (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef
  equation : ∀ x, r x < 0 →
    Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x) = densityPath F₀ F₁ t x
end Rp.Dir
end
end
section
noncomputable section
open _root_.MeasureTheory Metric InnerProductSpace Laplacian
namespace Rp.Sch
public def poissonNormalization (m : ℕ) : ℝ :=
  (m : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m)
theorem poissonNormalization_ne_zero {m : ℕ} (hm : 3 ≤ m) : poissonNormalization m ≠ 0 := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hV : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  exact mul_ne_zero (mul_ne_zero (by linarith) hV.ne') (by linarith)
public def poissonPotential {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) : EuclideanSpace ℝ (Fin m) → ℝ :=
  (poissonNormalization m)⁻¹ • newtonianPotential f
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace Rp.Sch
theorem second_fderiv_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (c : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (c • f)) x = c • fderiv ℝ (fderiv ℝ f) x := by
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have he : fderiv ℝ (c • f) = c • fderiv ℝ f := by
    funext y
    exact fderiv_const_smul (hf.differentiable (by norm_num) y) c
  rw [he]
  exact fderiv_const_smul (hDf.differentiable one_ne_zero x) c
theorem poissonPotential_hessian_holder {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f → ∀ H, 0 ≤ H →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      ‖fderiv ℝ (fderiv ℝ (poissonPotential f)) z -
        fderiv ℝ (fderiv ℝ (poissonPotential f)) x‖ ≤ C * H * ‖z - x‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := newtonianPotential_hessian_holder (show 2 ≤ m by omega) hα hα1
  have hn : 0 < |(poissonNormalization m)⁻¹| := abs_pos.mpr (inv_ne_zero (poissonNormalization_ne_zero hm))
  refine ⟨|(poissonNormalization m)⁻¹| * C, mul_pos hn hC, ?_⟩
  intro f hf hfc H hH hh x z
  have hu := contDiff_newtonianPotential (show 1 ≤ m by omega) f hf hfc
  simp only [poissonPotential, second_fderiv_const_smul _ hu]
  have h := mul_le_mul_of_nonneg_left (hb f hf hfc H hH hh x z) hn.le
  have hs (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
      ‖(poissonNormalization m)⁻¹ • A‖ ≤ |(poissonNormalization m)⁻¹| * ‖A‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    change ‖(poissonNormalization m)⁻¹ * A v w‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs]
    calc
      _ ≤ |(poissonNormalization m)⁻¹| * (‖A v‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left ((A v).le_opNorm w) (abs_nonneg _)
      _ ≤ |(poissonNormalization m)⁻¹| * ((‖A‖ * ‖v‖) * ‖w‖) := by
        gcongr
        exact A.le_opNorm v
      _ = _ := by ring
  have hsub (A B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
      (poissonNormalization m)⁻¹ • A - (poissonNormalization m)⁻¹ • B =
        (poissonNormalization m)⁻¹ • (A - B) := by
    ext v w
    change (poissonNormalization m)⁻¹ * A v w - (poissonNormalization m)⁻¹ * B v w =
      (poissonNormalization m)⁻¹ * (A v w - B v w)
    ring
  rw [hsub]
  exact (hs _).trans (by simpa only [mul_assoc] using h)
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace Rp.Sch
theorem newtonianPotential_laplacian {m : ℕ} (hm : 2 ≤ m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (x : EuclideanSpace ℝ (Fin m)) :
    newtonianPotential (laplacian u) x = poissonNormalization m * u x := by
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDD : Continuous (fderiv ℝ (fderiv ℝ u)) := hD.continuous_fderiv one_ne_zero
  have hi (i : Fin m) : Integrable (fun y => newtonianKernel m y *
      fderiv ℝ (fderiv ℝ u) (x - y) (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ))) := by
    apply newtonianPotential_integrable (show 1 ≤ m by omega)
      (fun y => fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ))) _ _ x
    · exact (hDD.clm_apply continuous_const).clm_apply continuous_const
    · exact ((huc.fderiv ℝ).fderiv_apply ℝ (EuclideanSpace.single i (1 : ℝ))).comp_left
        (g := fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => L (EuclideanSpace.single i (1 : ℝ))) (by simp)
  calc
    _ = ∫ y, ∑ i : Fin m, newtonianKernel m y *
        fderiv ℝ (fderiv ℝ u) (x - y) (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) := by
      simp only [newtonianPotential, laplacian_coordinate, Finset.mul_sum]
    _ = ∑ i : Fin m, newtonianPotential (fun y => fderiv ℝ (fderiv ℝ u) y
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) x :=
      integral_finsetSum _ (fun i _ => hi i)
    _ = laplacian (newtonianPotential u) x := by
      rw [laplacian_coordinate]
      apply Finset.sum_congr rfl
      intro i hi
      exact (second_fderiv_newtonianPotential_apply (show 1 ≤ m by omega) u hu huc x _ _).symm
    _ = _ := laplacian_newtonianPotential hm u hu huc x
theorem poissonPotential_laplacian {m : ℕ} (hm : 3 ≤ m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    poissonPotential (laplacian u) = u := by
  funext x
  change (poissonNormalization m)⁻¹ * newtonianPotential (laplacian u) x = u x
  rw [newtonianPotential_laplacian (show 2 ≤ m by omega) u hu huc,
    ← mul_assoc, inv_mul_cancel₀ (poissonNormalization_ne_zero hm), one_mul]
theorem contDiff_laplacian_of_four {m : ℕ} (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hu : ContDiff ℝ 4 u) : ContDiff ℝ 2 (laplacian u) := by
  have hD : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDD : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := hD.fderiv_right (by norm_num)
  have he : laplacian u = fun x => ∑ i : Fin m, fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := funext (laplacian_coordinate u)
  rw [he]
  exact ContDiff.sum fun i _ => (hDD.clm_apply contDiff_const).clm_apply contDiff_const
theorem hasCompactSupport_laplacian {m : ℕ} (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (huc : HasCompactSupport u) : HasCompactSupport (laplacian u) := by
  have he : laplacian u = fun x => ∑ i : Fin m, fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := funext (laplacian_coordinate u)
  rw [he]
  exact ((huc.fderiv ℝ).fderiv ℝ).comp_left
    (g := fun A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ =>
      ∑ i : Fin m, A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) (by simp)
theorem compact_schauder_estimate {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 4 u → HasCompactSupport u → ∀ H, 0 ≤ H →
      (∀ x y, |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x‖ ≤ C * H * ‖z - x‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := poissonPotential_hessian_holder hm hα hα1
  refine ⟨C, hC, ?_⟩
  intro u hu huc H hH hh x z
  have h := hb (laplacian u) (contDiff_laplacian_of_four u hu) (hasCompactSupport_laplacian u huc) H hH hh x z
  rw [poissonPotential_laplacian hm u (hu.of_le (by norm_num)) huc] at h
  exact h
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter InnerProductSpace Laplacian
open scoped Topology
namespace Rp.Sch
theorem continuous_laplacian_of_two {m : ℕ} (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hu : ContDiff ℝ 2 u) : Continuous (laplacian u) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have he : laplacian u = fun x => ∑ i : Fin m, fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := funext (laplacian_coordinate u)
  rw [he]
  exact continuous_finsetSum _ fun i _ =>
    ((hD.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const
theorem laplacian_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    laplacian (smoothData φ u) = smoothData φ (laplacian u) := by
  funext x
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDD : Continuous (fderiv ℝ (fderiv ℝ u)) := hD.continuous_fderiv one_ne_zero
  have hi (i : Fin m) : Integrable (fun y => φ.normed volume y *
      fderiv ℝ (fderiv ℝ u) (x - y) (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ))) :=
    φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
      φ.continuous_normed ((hDD.clm_apply continuous_const).clm_apply continuous_const).locallyIntegrable x
  rw [laplacian_coordinate]
  simp_rw [second_fderiv_smoothData φ u hu huc]
  simp only [smoothData, scalarConvolution]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [laplacian_coordinate, Finset.mul_sum]
theorem compact_schauder_estimate_C2 {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 u → HasCompactSupport u → ∀ H, 0 ≤ H →
      (∀ x y, |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x‖ ≤ C * H * ‖z - x‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := compact_schauder_estimate hm hα hα1
  refine ⟨(m : ℝ) * m * C + 1, by positivity, ?_⟩
  intro u hu huc H hH hh x z
  have hk (k : ℕ) : ‖fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) u)) z -
      fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) u)) x‖ ≤ C * H * ‖z - x‖ ^ α := by
    apply hb _ ((contDiff_smoothData _ u hu.continuous).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      (hasCompactSupport_smoothData _ u huc) H hH
    intro a b
    rw [laplacian_smoothData _ u hu huc]
    exact smoothData_holder _ _ (continuous_laplacian_of_two u hu) hh a b
  have he (i j : Fin m) : |(fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x)
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤ C * H * ‖z - x‖ ^ α := by
    have ht := ((second_fderiv_smoothData_tendsto u hu huc z
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))).sub
      (second_fderiv_smoothData_tendsto u hu huc x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))).abs
    have hb' (k : ℕ) := (euclidean_bilinear_entry_le_norm
      (fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) u)) z -
       fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) u)) x) i j).trans (hk k)
    simpa using le_of_tendsto ht (Eventually.of_forall fun k => by simpa using hb' k)
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |(fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x)
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, C * H * ‖z - x‖ ^ α :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j
    _ = (m : ℝ) * m * C * H * ‖z - x‖ ^ α := by simp; ring
    _ ≤ ((m : ℝ) * m * C + 1) * H * ‖z - x‖ ^ α := by gcongr; linarith
end Rp.Sch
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
theorem hasFDerivAt_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (x : E) (f' g' : E →L[ℝ] F) (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x)
    (hval : ∀ y, ℓ y = 0 → f y = g y) (hder : ℓ x = 0 → f' = g') :
    HasFDerivAt (levelGlue ℓ f g) (if 0 ≤ ℓ x then f' else g') x := by
  rcases lt_trichotomy 0 (ℓ x) with hx | hx | hx
  · rw [if_pos hx.le]
    apply hf.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const hℓ).mem_nhds hx] with y hy
    exact if_pos (le_of_lt hy)
  · have hx0 : ℓ x = 0 := hx.symm
    rw [if_pos (by linarith)]
    have hp : HasFDerivWithinAt (levelGlue ℓ f g) f' {y | 0 ≤ ℓ y} x := by
      apply hf.hasFDerivWithinAt.congr'
      · intro y hy
        exact if_pos hy
      · exact hx0.ge
    have hm : HasFDerivWithinAt (levelGlue ℓ f g) f' {y | ℓ y ≤ 0} x := by
      rw [hder hx0]
      apply hg.hasFDerivWithinAt.congr'
      · intro y hy
        by_cases hh : 0 ≤ ℓ y
        · exact (if_pos hh).trans (hval y (le_antisymm hy hh))
        · exact if_neg hh
      · exact hx0.le
    have hu : {y | 0 ≤ ℓ y} ∪ {y | ℓ y ≤ 0} = Set.univ := by
      ext y
      simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]
      exact le_total 0 (ℓ y)
    simpa only [hu, hasFDerivWithinAt_univ] using hp.union hm
  · rw [if_neg (not_le.mpr hx)]
    apply hg.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt hℓ continuous_const).mem_nhds hx] with y hy
    exact if_neg (not_le.mpr hy)
theorem contDiff_one_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hval : ∀ y, ℓ y = 0 → f y = g y)
    (hder : ∀ y, ℓ y = 0 → fderiv ℝ f y = fderiv ℝ g y) :
    ContDiff ℝ 1 (levelGlue ℓ f g) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨levelGlue ℓ (fderiv ℝ f) (fderiv ℝ g), ?_, ?_⟩
  · exact (hf.continuous_fderiv one_ne_zero).if_le (hg.continuous_fderiv one_ne_zero)
      continuous_const hℓ (fun x hx => hder x hx.symm)
  · intro x
    exact hasFDerivAt_levelGlue ℓ hℓ f g x _ _
      (hf.differentiable one_ne_zero x).hasFDerivAt
      (hg.differentiable one_ne_zero x).hasFDerivAt hval (hder x)
theorem fderiv_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hval : ∀ y, ℓ y = 0 → f y = g y)
    (hder : ∀ y, ℓ y = 0 → fderiv ℝ f y = fderiv ℝ g y) (x : E) :
    fderiv ℝ (levelGlue ℓ f g) x = levelGlue ℓ (fderiv ℝ f) (fderiv ℝ g) x :=
  (hasFDerivAt_levelGlue ℓ hℓ f g x _ _ (hf x).hasFDerivAt (hg x).hasFDerivAt
    hval (hder x)).fderiv
theorem contDiff_two_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hval : ∀ y, ℓ y = 0 → f y = g y)
    (hder : ∀ y, ℓ y = 0 → fderiv ℝ f y = fderiv ℝ g y)
    (hsec : ∀ y, ℓ y = 0 → fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ g) y) :
    ContDiff ℝ 2 (levelGlue ℓ f g) := by
  change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (levelGlue ℓ f g)
  apply contDiff_succ_iff_fderiv.mpr
  refine ⟨(contDiff_one_levelGlue ℓ hℓ f g (hf.of_le (by norm_num))
    (hg.of_le (by norm_num)) hval hder).differentiable one_ne_zero, ?_, ?_⟩
  · intro h
    norm_num at h
  · have he : fderiv ℝ (levelGlue ℓ f g) = levelGlue ℓ (fderiv ℝ f) (fderiv ℝ g) :=
      funext (fderiv_levelGlue ℓ hℓ f g (hf.differentiable (by norm_num))
        (hg.differentiable (by norm_num)) hval hder)
    rw [he]
    exact contDiff_one_levelGlue ℓ hℓ _ _ (hf.fderiv_right (by norm_num))
      (hg.fderiv_right (by norm_num)) hder hsec
theorem second_fderiv_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hval : ∀ y, ℓ y = 0 → f y = g y)
    (hder : ∀ y, ℓ y = 0 → fderiv ℝ f y = fderiv ℝ g y)
    (hsec : ∀ y, ℓ y = 0 → fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ g) y)
    (x : E) : fderiv ℝ (fderiv ℝ (levelGlue ℓ f g)) x =
      levelGlue ℓ (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ g)) x := by
  have he : fderiv ℝ (levelGlue ℓ f g) = levelGlue ℓ (fderiv ℝ f) (fderiv ℝ g) :=
    funext (fderiv_levelGlue ℓ hℓ f g (hf.differentiable (by norm_num))
      (hg.differentiable (by norm_num)) hval hder)
  rw [he]
  exact fderiv_levelGlue ℓ hℓ _ _ ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) hder hsec x
end Rp.Sch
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
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
public def pullbackEllipticOperator (T A : E →L[ℝ] E) : E →L[ℝ] E :=
  T.comp (A.comp T.adjoint)
theorem pullbackEllipticOperator_form (T A : E →L[ℝ] E) (v : E) :
    inner ℝ v (pullbackEllipticOperator T A v) = inner ℝ (T.adjoint v) (A (T.adjoint v)) := by
  exact (T.adjoint_inner_left (A (T.adjoint v)) v).symm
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
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem inner_fderiv_gradient_at {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    inner ℝ (fderiv ℝ (gradient f) x v) w = fderiv ℝ (fderiv ℝ f) x v w := by
  have hd : fderiv ℝ (gradient f) x =
      (toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
    exact ((toDual ℝ E).symm.hasFDerivAt.comp x
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [hd]
  change ((toDual ℝ E) ((toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x v))) w = _
  rw [LinearIsometryEquiv.apply_symm_apply]
omit [FiniteDimensional ℝ E] in
theorem second_fderiv_linear_comp (L : E →L[ℝ] ℝ) {g : E → E} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => L (g y))) x v w = L (fderiv ℝ (fderiv ℝ g) x v w) := by
  have hL : fderiv ℝ (L : E → ℝ) = fun _ => L := funext (fun _ => L.fderiv)
  have hz : fderiv ℝ (fun _ : E => L) (g x) = 0 := by
    simp
  simpa only [hL, hz, zero_apply, zero_add] using!
    second_fderiv_comp L.contDiff.contDiffAt hg v w
theorem hessianOperator_comp {u : E → ℝ} {g : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (g x)) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (gradient (fun y => u (g y))) x =
      (fderiv ℝ g x).adjoint.comp ((fderiv ℝ (gradient u) (g x)).comp (fderiv ℝ g x)) +
      fderiv ℝ (gradient (fun y => fderiv ℝ u (g x) (g y))) x := by
  have hcomp : ContDiffAt ℝ 2 (fun y => u (g y)) x := hu.comp x hg
  have hlin : ContDiffAt ℝ 2 (fun y => fderiv ℝ u (g x) (g y)) x :=
    (fderiv ℝ u (g x)).contDiff.contDiffAt.comp x hg
  ext v
  apply ext_inner_right ℝ
  intro w
  simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_left]
  rw [inner_fderiv_gradient_at hcomp,
    ContinuousLinearMap.adjoint_inner_left, inner_fderiv_gradient_at hu,
    inner_fderiv_gradient_at hlin,
    second_fderiv_linear_comp _ hg]
  exact second_fderiv_comp hu hg v w
theorem ellipticTrace_comp (A : E → E →L[ℝ] E) {u : E → ℝ} {g : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (g x)) (hg : ContDiffAt ℝ 2 g x) :
    ellipticTrace A (fun y => u (g y)) x =
      ellipticTrace (fun _ => pullbackEllipticOperator (fderiv ℝ g x) (A x)) u (g x) +
      ellipticTrace A (fun y => fderiv ℝ u (g x) (g y)) x := by
  unfold ellipticTrace
  rw [hessianOperator_comp hu hg, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.toLinearMap_add, map_add]
  congr 1
  let a := (A x).toLinearMap
  let t := (fderiv ℝ g x).toLinearMap
  let s := (fderiv ℝ g x).adjoint.toLinearMap
  let h := (fderiv ℝ (gradient u) (g x)).toLinearMap
  change LinearMap.trace ℝ E (a * (s * (h * t))) = LinearMap.trace ℝ E ((t * (a * s)) * h)
  simpa only [mul_assoc] using LinearMap.trace_mul_comm ℝ (a * s * h) t
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem second_fderiv_norm_bound {g : E → E} (x v w : E) :
    ‖fderiv ℝ (fderiv ℝ g) x v w‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖ * ‖w‖ := by
  have hh := (iteratedFDeriv ℝ 2 g x).le_opNorm ![v, w]
  simpa [iteratedFDeriv_two_apply, Fin.prod_univ_two, mul_assoc] using hh
theorem hessian_linear_comp_norm (L : E →L[ℝ] ℝ) {g : E → E} {x : E}
    (hg : ContDiffAt ℝ 2 g x) :
    ‖fderiv ℝ (gradient (fun y => L (g y))) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ 2 g x‖ := by
  let H := fderiv ℝ (gradient (fun y => L (g y))) x
  have hk : ContDiffAt ℝ 2 (fun y => L (g y)) x := L.contDiff.contDiffAt.comp x hg
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  change ‖H v‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖
  by_cases hz : H v = 0
  · rw [hz, norm_zero]; positivity
  have hp : 0 < ‖H v‖ := norm_pos_iff.mpr hz
  have he : ‖H v‖ ^ 2 = L (fderiv ℝ (fderiv ℝ g) x v (H v)) := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (fderiv ℝ (gradient (fun y => L (g y))) x v) (H v) = _
    rw [inner_fderiv_gradient_at hk, second_fderiv_linear_comp L hg]
  have hb := (L.le_opNorm (fderiv ℝ (fderiv ℝ g) x v (H v))).trans
    (mul_le_mul_of_nonneg_left (second_fderiv_norm_bound x v (H v)) (norm_nonneg L))
  rw [Real.norm_eq_abs, ← he, abs_of_nonneg (sq_nonneg _)] at hb
  nlinarith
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
theorem inverse_jacobian_of_local_right_inverse {P F : E → E} {y : E}
    (hP : DifferentiableAt ℝ P (F y)) (hF : DifferentiableAt ℝ F y)
    (hinv : (fun z => P (F z)) =ᶠ[𝓝 y] id) :
    (fderiv ℝ F y).comp (fderiv ℝ P (F y)) = ContinuousLinearMap.id ℝ E := by
  apply clm_left_inverse_comm
  have hcomp := (hP.hasFDerivAt.comp y hF.hasFDerivAt).fderiv
  have he := hinv.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (P ∘ F) y = fderiv ℝ id y at he
  rw [hcomp] at he
  simpa using he
theorem pullbackEllipticOperator_comp (D J A : E →L[ℝ] E) :
    pullbackEllipticOperator D (pullbackEllipticOperator J A) =
      pullbackEllipticOperator (D.comp J) A := by
  ext v
  simp [pullbackEllipticOperator, ContinuousLinearMap.adjoint_comp]
theorem pullbackEllipticOperator_inverse (D J A : E →L[ℝ] E)
    (hDJ : D.comp J = ContinuousLinearMap.id ℝ E) :
    pullbackEllipticOperator D (pullbackEllipticOperator J A) = A := by
  rw [pullbackEllipticOperator_comp, hDJ]
  simp [pullbackEllipticOperator, ContinuousLinearMap.adjoint_id]
theorem ellipticTrace_inverse_pullback (A : E → E →L[ℝ] E) {P F : E → E} {u : E → ℝ} {y : E}
    (hP : DifferentiableAt ℝ P (F y)) (hF : ContDiffAt ℝ 2 F y) (hu : ContDiffAt ℝ 2 u (F y))
    (hinv : (fun z => P (F z)) =ᶠ[𝓝 y] id) :
    ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)))
      (fun z => u (F z)) y =
    ellipticTrace A u (F y) +
      ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)))
        (fun z => fderiv ℝ u (F y) (F z)) y := by
  rw [ellipticTrace_comp _ hu hF]
  rw [pullbackEllipticOperator_inverse _ _ _
    (inverse_jacobian_of_local_right_inverse hP (hF.differentiableAt (by norm_num)) hinv)]
  rfl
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
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace Rp.Sch
public def linearEllipticMatrix {m : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ := fun i j =>
      ∑ k : Fin m, (L (EuclideanSpace.single k (1 : ℝ))) i * (L (EuclideanSpace.single k (1 : ℝ))) j
theorem bilinear_norm_le_pullback {m : ℕ}
    (A B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ∀ v w, A v w = B (L v) (L w)) :
    ‖A‖ ≤ ‖B‖ * ‖L‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [h]
  calc
    _ ≤ ‖B (L v)‖ * ‖L w‖ := (B (L v)).le_opNorm _
    _ ≤ (‖B‖ * ‖L v‖) * ‖L w‖ := mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ ≤ (‖B‖ * (‖L‖ * ‖v‖)) * (‖L‖ * ‖w‖) := by gcongr <;> exact L.le_opNorm _
    _ = _ := by ring
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace Rp.Sch
theorem smoothData_hessian_kernel {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (x v w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (smoothData φ u)) x v w =
      ∫ y, fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v * u (x - y) := by
  rw [second_fderiv_smoothData φ u hu huc]
  have hg : ContDiff ℝ 2 (fun y => u (x - y)) := hu.comp (contDiff_const.sub contDiff_id)
  have hgc := huc.comp_homeomorph (Homeomorph.subLeft x)
  have h := integral_mul_second_fderiv_compact (φ.normed volume) (fun y => u (x - y))
    φ.contDiff_normed hg hgc v w
  simpa only [smoothData, scalarConvolution, second_fderiv_reflect_translate u hu] using h
theorem mollifier_hessian_integrable {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (v w : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun y => fderiv ℝ (fderiv ℝ (φ.normed volume)) y v w) := by
  have hK : ContDiff ℝ 2 (φ.normed volume) := φ.contDiff_normed
  have hD : ContDiff ℝ 1 (fderiv ℝ (φ.normed volume)) := hK.fderiv_right (by norm_num)
  exact ((hD.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.clm_apply continuous_const).integrable_of_hasCompactSupport
    (((φ.hasCompactSupport_normed.fderiv ℝ).fderiv_apply ℝ v).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => L w) (by simp))
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace Rp.Sch
public def nondivergenceOperator {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, A x i j * fderiv ℝ (fderiv ℝ u) x
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
theorem laplacian_sub_nondivergenceOperator {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    laplacian u x - nondivergenceOperator A u x =
      ∑ i : Fin m, ∑ j : Fin m, ((if i = j then 1 else 0) - A x i j) *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  simp [nondivergenceOperator, laplacian_coordinate]
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian Matrix
open scoped MatrixOrder RealInnerProductSpace
namespace Rp.Sch
theorem toEuclideanCLM_single {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single j (1 : ℝ)) i = A i j := by
  change (A *ᵥ Pi.single j 1) i = A i j
  simp
theorem linearEllipticMatrix_toEuclideanCLM {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) :
    linearEllipticMatrix (Matrix.toEuclideanCLM (𝕜 := ℝ) A) = A * A.transpose := by
  ext i j
  simp only [linearEllipticMatrix, toEuclideanCLM_single, Matrix.mul_apply, Matrix.transpose_apply]
theorem exists_elliptic_normalization {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) :
    ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
      linearEllipticMatrix L.toContinuousLinearMap = A ∧
      ∀ x, ‖L x‖ ^ 2 = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫ := by
  let S := CFC.sqrt A
  have hS : S.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hSunit : IsUnit S := (CFC.isUnit_sqrt_iff A hA.posSemidef.nonneg).mpr hA.isUnit
  have hunit : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℝ) S) :=
    hSunit.map (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ))
  obtain ⟨U, hU⟩ := hunit
  let L := ContinuousLinearEquiv.unitsEquiv ℝ (EuclideanSpace ℝ (Fin m)) U
  have hL : L.toContinuousLinearMap = Matrix.toEuclideanCLM (𝕜 := ℝ) S := by
    exact hU
  have hsym : S.transpose = S := by
    have he : S.conjTranspose = S := hS.isHermitian
    simpa using he
  have hsq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  refine ⟨L, ?_, ?_⟩
  · rw [hL, linearEllipticMatrix_toEuclideanCLM, hsym, hsq]
  · intro x
    change ‖L.toContinuousLinearMap x‖ ^ 2 = _
    rw [hL]
    have hadj : (Matrix.toEuclideanCLM (𝕜 := ℝ) S).adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) S := by
      change star (Matrix.toEuclideanCLM (𝕜 := ℝ) S) = Matrix.toEuclideanCLM (𝕜 := ℝ) S
      rw [← map_star]
      congr 1
    have hcomp : (Matrix.toEuclideanCLM (𝕜 := ℝ) S).adjoint.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) S) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
      rw [hadj]
      change Matrix.toEuclideanCLM (𝕜 := ℝ) S * Matrix.toEuclideanCLM (𝕜 := ℝ) S = _
      rw [← map_mul, hsq]
    simpa only [hcomp, RCLike.re_to_real] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) S).apply_norm_sq_eq_inner_adjoint_right x
theorem exists_elliptic_normalization_bounded {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef)
    {ell Λ : ℝ} (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlower : ∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖ ^ 2 ≤ ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫)
    (hupper : ∀ x : EuclideanSpace ℝ (Fin m), ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫ ≤ Λ * ‖x‖ ^ 2) :
    ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
      linearEllipticMatrix L.toContinuousLinearMap = A ∧
      ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ := by
  obtain ⟨L, hL, henergy⟩ := exists_elliptic_normalization A hA
  refine ⟨L, hL, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg Λ)
    intro x
    have he := (henergy x).trans_le (hupper x)
    have hs := Real.sq_sqrt hΛ
    have hx : ‖L x‖ ≤ Real.sqrt Λ * ‖x‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg Λ) (norm_nonneg _))).mp
      nlinarith
    exact hx
  · apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg ell))
    intro x
    have he := hlower (L.symm x)
    rw [← henergy, L.apply_symm_apply] at he
    have hs := Real.sq_sqrt hell.le
    have hsp : 0 < Real.sqrt ell := Real.sqrt_pos.mpr hell
    have hx : Real.sqrt ell * ‖L.symm x‖ ≤ ‖x‖ := by
      apply (sq_le_sq₀ (mul_nonneg hsp.le (norm_nonneg _)) (norm_nonneg _)).mp
      nlinarith
    change ‖L.symm x‖ ≤ _
    calc
      ‖L.symm x‖ ≤ ‖x‖ / Real.sqrt ell := (le_div_iff₀ hsp).mpr (by nlinarith)
      _ = _ := by ring
end Rp.Sch
end
end
section
noncomputable section
open InnerProductSpace Matrix
open scoped RealInnerProductSpace
namespace Rp.Sch
theorem linearEllipticMatrix_eq_inner_adjoint {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    linearEllipticMatrix L i j =
      ⟪L.adjoint (EuclideanSpace.single i 1), L.adjoint (EuclideanSpace.single j 1)⟫ := by
  have he (i k : Fin m) : L.adjoint (EuclideanSpace.single i 1) k =
      L (EuclideanSpace.single k 1) i := by
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using
      L.adjoint_inner_left (EuclideanSpace.single k 1) (EuclideanSpace.single i 1)
  simp [linearEllipticMatrix, PiLp.inner_apply, he, mul_comm]
theorem linearEllipticMatrix_comp_isometry {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    linearEllipticMatrix (L.comp (Q : _ →L[ℝ] _)) = linearEllipticMatrix L := by
  ext i j
  rw [linearEllipticMatrix_eq_inner_adjoint, linearEllipticMatrix_eq_inner_adjoint,
    ContinuousLinearMap.adjoint_comp, Q.adjoint_eq_symm]
  exact Q.symm.inner_map_map _ _
theorem exists_normal_row_isometry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : E ≃L[ℝ] E) (e : E) (he : ‖e‖ = 1) :
    ∃ (Q : E ≃ₗᵢ[ℝ] E) (c : ℝ), 0 < c ∧
      (∀ x, ⟪e, L (Q x)⟫ = c * ⟪e, x⟫) := by
  let w := L.toContinuousLinearMap.adjoint e
  have hw : w ≠ 0 := by
    intro hzero
    have h := L.toContinuousLinearMap.adjoint_inner_left (L.symm e) e
    change ⟪w, L.symm e⟫ = ⟪e, L (L.symm e)⟫ at h
    simp [hzero, he] at h
  have hc : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let v := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, hc.ne']
  let Q := Submodule.reflection (ℝ ∙ (e - v))ᗮ
  have hQ : Q e = v := Submodule.reflection_sub (he.trans hv.symm)
  have hscale : w = ‖w‖ • Q e := by
    rw [hQ]
    simp [v, smul_smul, hc.ne']
  refine ⟨Q, ‖w‖, hc, ?_⟩
  intro x
  calc
    ⟪e, L (Q x)⟫ = ⟪w, Q x⟫ :=
      (L.toContinuousLinearMap.adjoint_inner_left (Q x) e).symm
    _ = ‖w‖ * ⟪Q e, Q x⟫ := by
      conv_lhs => rw [hscale, real_inner_smul_left]
    _ = ‖w‖ * ⟪e, x⟫ := by rw [Q.inner_map_map]
theorem exists_boundary_elliptic_normalization_bounded {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) (k : Fin m)
    {ell Λ : ℝ} (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlower : ∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖ ^ 2 ≤
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫)
    (hupper : ∀ x : EuclideanSpace ℝ (Fin m),
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫ ≤ Λ * ‖x‖ ^ 2) :
    ∃ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) (c : ℝ),
      0 < c ∧ linearEllipticMatrix L.toContinuousLinearMap = A ∧
      (∀ x, L x k = c * x k) ∧
      ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ := by
  obtain ⟨L₀, hL₀, hnorm, hinv⟩ :=
    exists_elliptic_normalization_bounded A hA hell hΛ hlower hupper
  obtain ⟨Q, c, hc, hQ⟩ := exists_normal_row_isometry L₀
    (EuclideanSpace.single k 1) (by simp)
  let L := Q.toContinuousLinearEquiv.trans L₀
  have hL : L.toContinuousLinearMap = L₀.toContinuousLinearMap.comp (Q : _ →L[ℝ] _) := rfl
  refine ⟨L, c, hc, ?_, ?_, ?_, ?_⟩
  · rw [hL, linearEllipticMatrix_comp_isometry, hL₀]
  · intro x
    simpa [L, EuclideanSpace.inner_single_left] using hQ x
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg Λ)
    intro x
    change ‖L₀ (Q x)‖ ≤ _
    calc
      _ ≤ ‖L₀.toContinuousLinearMap‖ * ‖Q x‖ := L₀.toContinuousLinearMap.le_opNorm _
      _ ≤ Real.sqrt Λ * ‖x‖ := by rw [Q.norm_map]; gcongr
  · apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg ell))
    intro x
    change ‖Q.symm (L₀.symm x)‖ ≤ _
    rw [Q.symm.norm_map]
    exact (L₀.symm.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hinv (norm_nonneg x))
end Rp.Sch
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
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Sch
theorem second_fderiv_comp_between {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : F → ℝ) (hu : ContDiff ℝ 2 u) (L : E →L[ℝ] F) (x v w : E) :
    fderiv ℝ (fderiv ℝ (u ∘ L)) x v w =
      fderiv ℝ (fderiv ℝ u) (L x) (L v) (L w) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDcomp : ContDiff ℝ 1 (fderiv ℝ (u ∘ L)) :=
    (hu.comp L.contDiff).fderiv_right (by norm_num)
  have he : (fun y ↦ fderiv ℝ (u ∘ L) y w) = fun y ↦ fderiv ℝ u (L y) (L w) := by
    funext y
    rw [fderiv_comp y (hu.differentiable (by norm_num) _) L.differentiableAt, L.fderiv]
    rfl
  rw [← Rp.Sch.fderiv_apply_const _ x w v (hDcomp.differentiable one_ne_zero x), he]
  have hfun : (fun y ↦ fderiv ℝ u (L y) (L w)) = (fun y ↦ fderiv ℝ u y (L w)) ∘ L := rfl
  rw [hfun, fderiv_comp x ((hD.clm_apply contDiff_const).differentiable one_ne_zero _)
    L.differentiableAt, L.fderiv, ContinuousLinearMap.comp_apply,
    Rp.Sch.fderiv_apply_const _ (L x) (L w) (L v) (hD.differentiable one_ne_zero _)]
public def coordinateReindex {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) :
    EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ J :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
public def indexedNondivergenceOperator {I : Type*} [Fintype I] [DecidableEq I]
    (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (x : EuclideanSpace ℝ I) : ℝ :=
  ∑ i : I, ∑ j : I, A x i j * fderiv ℝ (fderiv ℝ u) x
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
public def flattenFourSlots (n : ℕ) :
    CoordinateSpace n 4 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n * 4)) :=
  coordinateReindex finProdFinEquiv
end Rp.Dir
end
end
section
noncomputable section
open scoped BoundedContinuousFunction
namespace Rp.Sch
open Rp.Hld
variable {X Y F : Type*} [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
public def holderIsometricPullbackValue (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g)
    (f : Rp.Hld.HolderMap Y F α) : Rp.Hld.HolderMap X F α :=
  Rp.Hld.HolderMap.ofBounded hα ((Rp.Hld.HolderMap.value f).compContinuous ⟨g, hg.continuous⟩)
    (fun x y => by
      change ‖Rp.Hld.HolderMap.value f (g x) - Rp.Hld.HolderMap.value f (g y)‖ ≤ ‖f‖ * (dist x y) ^ α
      rw [← hg.dist_eq x y]
      exact Rp.Hld.HolderMap.norm_sub_le f (g x) (g y))
public def holderIsometricPullback (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g) :
    Rp.Hld.HolderMap Y F α →L[ℝ] Rp.Hld.HolderMap X F α :=
  LinearMap.mkContinuous {
    toFun := holderIsometricPullbackValue hα g hg
    map_add' := by
      intro f f'
      apply Rp.Hld.HolderMap.value_injective
      ext x
      rfl
    map_smul' := by
      intro c f
      apply Rp.Hld.HolderMap.value_injective
      ext x
      rfl } 1 (by
    intro f
    simp only [one_mul]
    apply Rp.Hld.HolderMap.norm_le_of_bounds hα (norm_nonneg f)
    · intro x
      exact Rp.Hld.HolderMap.norm_value_le f (g x)
    · intro x y
      change ‖Rp.Hld.HolderMap.value f (g x) - Rp.Hld.HolderMap.value f (g y)‖ ≤ _
      simpa only [hg.dist_eq] using Rp.Hld.HolderMap.norm_sub_le f (g x) (g y))
@[simp] theorem holderIsometricPullback_apply (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g)
    (f : Rp.Hld.HolderMap Y F α) (x : X) :
    Rp.Hld.HolderMap.value (holderIsometricPullback hα g hg f) x = Rp.Hld.HolderMap.value f (g x) := rfl
theorem norm_holderIsometricPullback_le (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g)
    (f : Rp.Hld.HolderMap Y F α) : ‖holderIsometricPullback hα g hg f‖ ≤ ‖f‖ := by
  apply Rp.Hld.HolderMap.norm_le_of_bounds hα (norm_nonneg f)
  · intro x
    exact Rp.Hld.HolderMap.norm_value_le f (g x)
  · intro x y
    change ‖Rp.Hld.HolderMap.value f (g x) - Rp.Hld.HolderMap.value f (g y)‖ ≤ _
    simpa only [hg.dist_eq] using Rp.Hld.HolderMap.norm_sub_le f (g x) (g y)
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace Rp.Sch
theorem second_fderiv_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y - g y)) x =
      fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x := by
  have he : fderiv ℝ (fun y => f y - g y) = fun y => fderiv ℝ f y - fderiv ℝ g y := by
    funext y
    exact ((hf.differentiable (by norm_num) y).hasFDerivAt.sub
      (hg.differentiable (by norm_num) y).hasFDerivAt).fderiv
  rw [he]
  exact (((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt.sub
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt).fderiv
end Rp.Sch
end
end
section
noncomputable section
open Set
namespace Rp.Sch
theorem holder_of_bounded_lipschitz
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) {α U L : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hU : 0 ≤ U) (hL : 0 ≤ L) (hu : ∀ x, ‖f x‖ ≤ U)
    (hl : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) :
    ∀ x y, ‖f x - f y‖ ≤ (L + 2 * U) * ‖x - y‖ ^ α := by
  intro x y
  by_cases hd : ‖x - y‖ ≤ 1
  · have hp := Real.self_le_rpow_of_le_one (norm_nonneg (x - y)) hd hα1
    calc
      _ ≤ L * ‖x - y‖ := hl x y
      _ ≤ L * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_left hp hL
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hp : 1 ≤ ‖x - y‖ ^ α := Real.one_le_rpow (le_of_not_ge hd) hα
    have hb : ‖f x - f y‖ ≤ 2 * U := (norm_sub_le _ _).trans (by linarith [hu x, hu y])
    calc
      _ ≤ 2 * U := hb
      _ ≤ 2 * U * ‖x - y‖ ^ α := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
theorem compact_C1_holder
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, (∀ x, ‖f x‖ ≤ C) ∧ (∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α) := by
  obtain ⟨U, hu⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨L, hl⟩ := (hfc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((hf.fderiv_right (m := 0) (by norm_num)).continuous)
  have hU : 0 ≤ U := (norm_nonneg (f 0)).trans (hu 0)
  have hL : 0 ≤ L := (norm_nonneg (fderiv ℝ f 0)).trans (hl 0)
  have hLip : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖ := by
    intro x y
    exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.differentiable one_ne_zero z) (fun z _ => hl z)
      (mem_univ y) (mem_univ x)
  refine ⟨L + 2 * U + 1, by positivity, ?_, ?_⟩
  · intro x
    exact (hu x).trans (by linarith)
  · intro x y
    exact (holder_of_bounded_lipschitz f hα hα1 hU hL hu hLip x y).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _))
end Rp.Sch
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Rp.Hld.C2Holder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance extFirstDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance extFirstDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance extSecondDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance extSecondDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
theorem value_injective (hKΩ : K ⊆ closure Ω) :
    Function.Injective (C2Holder.value (F := F) (hΩK := hΩK) (α := α)) := by
  intro f g hfg
  have hG : EqOn (boundedZeroExtension (C2Holder.firstDerivative f))
      (boundedZeroExtension (C2Holder.firstDerivative g)) Ω := by
    intro x hx
    rw [← (C2Holder.hasFDerivAt_value_extension f hx).fderiv,
      ← (C2Holder.hasFDerivAt_value_extension g hx).fderiv, hfg]
  have hGK := hG.of_subset_closure
    (continuousOn_boundedZeroExtension (C2Holder.firstDerivative f))
    (continuousOn_boundedZeroExtension (C2Holder.firstDerivative g)) hΩK hKΩ
  have hGval : C2Holder.firstDerivative f = C2Holder.firstDerivative g := by
    apply BoundedContinuousFunction.ext
    intro x
    simpa only [boundedZeroExtension_apply _ x.property] using hGK x.property
  have hH : EqOn (boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative f))
      (boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative g)) Ω := by
    intro x hx
    rw [← (C2Holder.hasFDerivAt_first_extension f hx).fderiv,
      ← (C2Holder.hasFDerivAt_first_extension g hx).fderiv, hGval]
  have hHK := hH.of_subset_closure
    (continuousOn_boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative f))
    (continuousOn_boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative g)) hΩK hKΩ
  have hHval : C2Holder.secondDerivative f = C2Holder.secondDerivative g := by
    apply BoundedContinuousFunction.ext
    intro x
    simpa only [boundedZeroExtension_apply _ x.property] using hHK x.property
  apply Subtype.ext
  apply Prod.ext hfg
  apply Prod.ext hGval
  exact Rp.Hld.HolderMap.value_injective hHval
end Rp.Hld.C2Holder
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BoundedContinuousFunction
namespace Rp.Sch
open Rp.Hld
public def supportedHolderSubmodule (m : ℕ) (α R : ℝ) :
    Submodule ℝ (Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) where
  carrier := {f | ∀ x, x ∉ closedBall 0 R → Rp.Hld.HolderMap.value f x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by intro f g hf hg x hx; simp [hf x hx, hg x hx]
  smul_mem' := by intro c f hf x hx; simp [hf x hx]
public abbrev SupportedHolder (m : ℕ) (α R : ℝ) := ↥(supportedHolderSubmodule m α R)
namespace SupportedHolder
variable {m : ℕ} {α R : ℝ}
public def value (f : SupportedHolder m α R) : EuclideanSpace ℝ (Fin m) → ℝ :=
  Rp.Hld.HolderMap.value f.val
@[simp] theorem value_add (f g : SupportedHolder m α R) : SupportedHolder.value (f + g) = SupportedHolder.value f + SupportedHolder.value g := rfl
@[simp] theorem value_smul (c : ℝ) (f : SupportedHolder m α R) : SupportedHolder.value (c • f) = c • SupportedHolder.value f := rfl
end SupportedHolder
public abbrev GlobalC2Holder (m : ℕ) (α : ℝ) :=
  Rp.Hld.C2Holder (F := ℝ) (show (univ : Set (EuclideanSpace ℝ (Fin m))) ⊆ univ from Subset.rfl) α
public instance instGlobalC2HolderNormedGroup (m : ℕ) (α : ℝ) :
    NormedAddCommGroup (GlobalC2Holder m α) := inferInstance
public instance instGlobalC2HolderNormedSpace (m : ℕ) (α : ℝ) :
    NormedSpace ℝ (GlobalC2Holder m α) := inferInstance
end Rp.Sch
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
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Hld
local instance functionalMatrixNormedGroup (m : ℕ) :
    NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance functionalMatrixNormedSpace (m : ℕ) :
    NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
public def matrixHessianFunctional {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanHessian m →L[ℝ] ℝ :=
  LinearMap.mkContinuous {
    toFun B := ∑ i : Fin m, ∑ j : Fin m,
      A i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    map_add' := by
      intro B C
      simp only [add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c B
      simp only [smul_apply, smul_eq_mul, RingHom.id_apply,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring }
    (∑ i : Fin m, ∑ j : Fin m, |A i j|) (by
      intro B
      change |∑ i : Fin m, ∑ j : Fin m,
        A i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ _
      calc
        _ ≤ ∑ i : Fin m, ∑ j : Fin m,
            |A i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ i : Fin m, ∑ j : Fin m, |A i j| * ‖B‖ := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (euclidean_bilinear_entry_le_norm B i j) (abs_nonneg _)
        _ = _ := by simp only [Finset.sum_mul])
theorem matrixHessianFunctional_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (B : EuclideanHessian m) :
    matrixHessianFunctional A B = ∑ i : Fin m, ∑ j : Fin m,
      A i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl
theorem norm_matrixHessianFunctional_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ‖matrixHessianFunctional A‖ ≤ (m : ℝ) * m * ‖A‖ := by
  have hb : ‖matrixHessianFunctional A‖ ≤ ∑ i : Fin m, ∑ j : Fin m, |A i j| :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  apply hb.trans
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact Matrix.norm_entry_le_entrywise_sup_norm A
    _ = _ := by simp; ring
public def matrixHessianFunctionalCLM (m : ℕ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] (EuclideanHessian m →L[ℝ] ℝ) :=
  LinearMap.mkContinuous {
    toFun := matrixHessianFunctional
    map_add' := by
      intro A B
      ext H
      simp only [matrixHessianFunctional_apply, Matrix.add_apply, add_mul,
        add_apply, Finset.sum_add_distrib]
    map_smul' := by
      intro c A
      ext H
      simp only [matrixHessianFunctional_apply, Matrix.smul_apply, smul_eq_mul,
        RingHom.id_apply, smul_apply, Finset.mul_sum, mul_assoc] }
    ((m : ℝ) * m) norm_matrixHessianFunctional_le
end Rp.Sch
end
end
section
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Hld
public def compactC1Holder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) : Rp.Hld.HolderMap E F α := by
  let C := (compact_C1_holder f hf hfc hα hα1).choose
  have hsup := (compact_C1_holder f hf hfc hα hα1).choose_spec.2.1
  have hholder := (compact_C1_holder f hf hfc hα hα1).choose_spec.2.2
  exact Rp.Hld.HolderMap.ofBounded hα
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous C hsup)
    (by
      intro x y
      change ‖f x - f y‖ ≤ _
      simpa only [dist_eq_norm] using hholder x y)
@[simp] theorem compactC1Holder_value {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (x : E) :
    Rp.Hld.HolderMap.value (compactC1Holder f hf hfc hα hα1) x = f x := by
  rfl
public def cutoffCommutatorEntry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (v w x : E) : ℝ :=
  u x * fderiv ℝ (fderiv ℝ χ) x v w +
  fderiv ℝ χ x v * fderiv ℝ u x w + fderiv ℝ u x v * fderiv ℝ χ x w
theorem cutoff_hessian_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (v w x : E) :
    fderiv ℝ (fderiv ℝ (fun y => χ y * u y)) x v w =
      χ x * fderiv ℝ (fderiv ℝ u) x v w + cutoffCommutatorEntry χ u v w x := by
  rw [Rp.Dir.hessian_mul hχ hu]
  simp only [cutoffCommutatorEntry]
  ring
theorem nondivergence_cutoff {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (χ u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin m)) :
    nondivergenceOperator A (fun y => χ y * u y) x =
      χ x * nondivergenceOperator A u x +
        ∑ i, ∑ j, A x i j * cutoffCommutatorEntry χ u
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) x := by
  unfold nondivergenceOperator
  simp_rw [cutoff_hessian_entry χ u hχ hu, mul_add, Finset.sum_add_distrib]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring
end Rp.Sch
end
end
section
noncomputable section
open Set Metric
open scoped Topology BoundedContinuousFunction
namespace Rp.Sch
open Rp.Hld
theorem cutoff_holder_product {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : E → ℝ) (g : E → F) {α H K M : ℝ}
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχh : ∀ x y, |χ x - χ y| ≤ K * ‖x - y‖ ^ α)
    (hgh : ∀ x y, ‖g x - g y‖ ≤ H * ‖x - y‖ ^ α)
    (hgm : ∀ x, χ x ≠ 0 → ‖g x‖ ≤ M) :
    (∀ x, ‖χ x • g x‖ ≤ M) ∧
    (∀ x y, ‖χ x • g x - χ y • g y‖ ≤ (H + K * M) * ‖x - y‖ ^ α) := by
  have hone (x) : |χ x| ≤ 1 := by rw [abs_of_nonneg (hχ x).1]; exact (hχ x).2
  have hb (x y) (hx : χ x ≠ 0) :
      ‖χ x • g x - χ y • g y‖ ≤ (H + K * M) * ‖x - y‖ ^ α := by
    have he : χ x • g x - χ y • g y =
        χ y • (g x - g y) + (χ x - χ y) • g x := by
      simp only [smul_sub, sub_smul]
      abel
    rw [he]
    calc
      _ ≤ ‖χ y • (g x - g y)‖ + ‖(χ x - χ y) • g x‖ := norm_add_le _ _
      _ = |χ y| * ‖g x - g y‖ + |χ x - χ y| * ‖g x‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (H * ‖x - y‖ ^ α) + (K * ‖x - y‖ ^ α) * M := by
        apply add_le_add
        · exact mul_le_mul (hone y) (hgh x y) (norm_nonneg _) (by norm_num)
        · exact mul_le_mul (hχh x y) (hgm x hx) (norm_nonneg _)
            (mul_nonneg hK (Real.rpow_nonneg (norm_nonneg _) _))
      _ = _ := by ring
  constructor
  · intro x
    by_cases hx : χ x = 0
    · simpa only [hx, zero_smul, norm_zero] using hM
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hone x) (hgm x hx) (norm_nonneg _) (by norm_num)).trans_eq (one_mul M)
  · intro x y
    by_cases hx : χ x = 0
    · by_cases hy : χ y = 0
      · simp only [hx, hy, zero_smul, sub_self, norm_zero]
        positivity
      · simpa only [norm_sub_rev] using hb y x hy
    · exact hb x y hx
public def dilatedDifference {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (f : E → F) (x₀ : E) (r : ℝ) (x : E) : F :=
  f x₀ - f (x₀ + r • x)
theorem dilatedDifference_holder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α r : ℝ}
    (hr : 0 ≤ r) (f : Rp.Hld.HolderMap E F α) (x₀ x y : E) :
    ‖dilatedDifference (Rp.Hld.HolderMap.value f) x₀ r x - dilatedDifference (Rp.Hld.HolderMap.value f) x₀ r y‖ ≤
      (‖f‖ * r ^ α) * ‖x - y‖ ^ α := by
  have he : x₀ + r • x - (x₀ + r • y) = r • (x - y) := by
    rw [smul_sub]
    abel
  have h := Rp.Hld.HolderMap.norm_sub_le f (x₀ + r • x) (x₀ + r • y)
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    Real.mul_rpow hr (norm_nonneg _)] at h
  have he' : dilatedDifference (Rp.Hld.HolderMap.value f) x₀ r x -
      dilatedDifference (Rp.Hld.HolderMap.value f) x₀ r y =
      -(Rp.Hld.HolderMap.value f (x₀ + r • x) - Rp.Hld.HolderMap.value f (x₀ + r • y)) := by
    unfold dilatedDifference
    abel
  rw [he', norm_neg]
  exact h.trans_eq (by ring)
theorem dilatedDifference_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α r : ℝ}
    (hr : 0 ≤ r) (f : Rp.Hld.HolderMap E F α) (x₀ x : E) :
    ‖dilatedDifference (Rp.Hld.HolderMap.value f) x₀ r x‖ ≤ (‖f‖ * r ^ α) * ‖x‖ ^ α := by
  simpa only [dilatedDifference, smul_zero, add_zero, sub_self, sub_zero] using
    dilatedDifference_holder hr f x₀ x 0
theorem exists_localized_difference_holder
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (f : Rp.Hld.HolderMap E F α) (x₀ : E) (r : ℝ), 0 ≤ r →
      ∃ B : Rp.Hld.HolderMap E F α,
        (∀ x, Rp.Hld.HolderMap.value B x = radialCutoff 1 x •
          dilatedDifference (Rp.Hld.HolderMap.value f) x₀ r x) ∧
        ‖B‖ ≤ C * ‖f‖ * r ^ α ∧
        (∀ x, x ∉ closedBall 0 2 → Rp.Hld.HolderMap.value B x = 0) := by
  obtain ⟨K, hK, hχsup, hχholder⟩ := compact_C1_holder (radialCutoff (E := E) 1)
    ((contDiff_radialCutoff 1).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    (hasCompactSupport_radialCutoff zero_lt_one) hα hα1
  let C := (1 + K) * (1 + (2 : ℝ) ^ α)
  have hp : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : (2 : ℝ) ^ α ≤ C := by dsimp [C]; nlinarith
  have hC₂ : 1 + K * (2 : ℝ) ^ α ≤ C := by dsimp [C]; nlinarith
  refine ⟨C, hC, ?_⟩
  intro f x₀ r hr
  let H := ‖f‖ * r ^ α
  have hH : 0 ≤ H := mul_nonneg (norm_nonneg f) (Real.rpow_nonneg hr _)
  let g := dilatedDifference (Rp.Hld.HolderMap.value f) x₀ r
  have hgm : ∀ x, radialCutoff 1 x ≠ 0 → ‖g x‖ ≤ H * (2 : ℝ) ^ α := by
    intro x hx
    have hx2 : ‖x‖ ≤ 2 := by
      by_contra hh
      exact hx (radialCutoff_zero zero_lt_one (by linarith [lt_of_not_ge hh]))
    exact (dilatedDifference_bound hr f x₀ x).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx2 hα) hH)
  have hprod := cutoff_holder_product (radialCutoff (E := E) 1) g hH hK.le
    (mul_nonneg hH hp.le) (fun x => ⟨radialCutoff_nonneg 1 x, radialCutoff_le_one 1 x⟩)
    (by simpa only [Real.norm_eq_abs] using hχholder)
    (dilatedDifference_holder hr f x₀) hgm
  have hsup : ∀ x, ‖radialCutoff 1 x • g x‖ ≤ C * H := by
    intro x
    exact (hprod.1 x).trans (by nlinarith [mul_le_mul_of_nonneg_right hC₁ hH])
  have hholder : ∀ x y, ‖radialCutoff 1 x • g x - radialCutoff 1 y • g y‖ ≤
      (C * H) * (dist x y) ^ α := by
    intro x y
    rw [dist_eq_norm]
    apply (hprod.2 x y).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    nlinarith [mul_le_mul_of_nonneg_right hC₂ hH]
  have hg : Continuous g := by
    exact continuous_const.sub (f.val.1.continuous.comp
      (continuous_const.add (continuous_const.smul continuous_id)))
  let b : E →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => radialCutoff 1 x • g x) ((contDiff_radialCutoff 1).continuous.smul hg) (C * H) hsup
  let B : Rp.Hld.HolderMap E F α := Rp.Hld.HolderMap.ofBounded hα b hholder
  refine ⟨B, (fun x => rfl), ?_, ?_⟩
  · have hb : ‖b‖ ≤ C * H :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (mul_nonneg hC.le hH) hsup
    calc
      ‖B‖ ≤ max ‖b‖ (C * H) := Rp.Hld.HolderMap.norm_ofBounded_le hα b (mul_nonneg hC.le hH) hholder
      _ ≤ C * H := max_le hb le_rfl
      _ = _ := by dsimp [H]; ring
  · intro x hx
    change radialCutoff 1 x • g x = 0
    have hx2 : 2 < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hx
    rw [radialCutoff_zero zero_lt_one (by linarith), zero_smul]
end Rp.Sch
end
end
section
noncomputable section
open Set Metric
open scoped Topology BoundedContinuousFunction
namespace Rp.Sch
open Rp.Hld
theorem second_fderiv_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ 2 u) (L : E →L[ℝ] E) (x₀ x v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => u (x₀ + L y))) x v w =
      fderiv ℝ (fderiv ℝ u) (x₀ + L x) (L v) (L w) := by
  let φ := fun y => x₀ + L y
  have hφ (y) : HasFDerivAt φ L y := by
    simpa only [zero_add] using (L.hasFDerivAt (x := y)).const_add x₀
  have hφc : ContDiff ℝ 2 φ := contDiff_const.add L.contDiff
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDcomp : ContDiff ℝ 1 (fderiv ℝ (u ∘ φ)) := (hu.comp hφc).fderiv_right (by norm_num)
  have he : (fun y => fderiv ℝ (u ∘ φ) y w) = fun y => fderiv ℝ u (φ y) (L w) := by
    funext y
    rw [fderiv_comp y (hu.differentiable (by norm_num) _) (hφ y).differentiableAt, (hφ y).fderiv]
    rfl
  change fderiv ℝ (fderiv ℝ (u ∘ φ)) x v w = _
  rw [← fderiv_apply_const _ x w v (hDcomp.differentiable one_ne_zero x), he]
  have hfun : (fun y => fderiv ℝ u (φ y) (L w)) = (fun y => fderiv ℝ u y (L w)) ∘ φ := rfl
  rw [hfun, fderiv_comp x ((hD.clm_apply contDiff_const).differentiable one_ne_zero _)
    (hφ x).differentiableAt, (hφ x).fderiv, ContinuousLinearMap.comp_apply,
    fderiv_apply_const _ (φ x) (L w) (L v) (hD.differentiable one_ne_zero _)]
theorem nondivergence_dilate {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (x₀ x : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    nondivergenceOperator (fun y => A (x₀ + r • y)) (fun y => u (x₀ + r • y)) x =
      r ^ 2 * nondivergenceOperator A u (x₀ + r • x) := by
  have hD (v w : EuclideanSpace ℝ (Fin m)) :=
    second_fderiv_comp_affine u hu (r • ContinuousLinearMap.id ℝ _) x₀ x v w
  simp only [smul_apply, ContinuousLinearMap.id_apply] at hD
  unfold nondivergenceOperator
  simp_rw [hD]
  simp only [map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring
public def holderAffinePullback {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
    (hα : 0 ≤ α) (f : Rp.Hld.HolderMap E F α) (x₀ : E) (r : ℝ) : Rp.Hld.HolderMap E F α := by
  let φ : C(E, E) := ⟨fun x => x₀ + r • x, continuous_const.add (continuous_const.smul continuous_id)⟩
  let b : E →ᵇ F := (Rp.Hld.HolderMap.value f).compContinuous φ
  refine Rp.Hld.HolderMap.ofBounded hα b (C := ‖f‖ * |r| ^ α) ?_
  intro x y
  change ‖Rp.Hld.HolderMap.value f (x₀ + r • x) - Rp.Hld.HolderMap.value f (x₀ + r • y)‖ ≤ _
  have he : x₀ + r • x - (x₀ + r • y) = r • (x - y) := by rw [smul_sub]; abel
  have h := Rp.Hld.HolderMap.norm_sub_le f (x₀ + r • x) (x₀ + r • y)
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg _) (norm_nonneg _)] at h
  rw [dist_eq_norm]
  exact h.trans_eq (by ring)
@[simp] theorem holderAffinePullback_value {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 ≤ α) (f : Rp.Hld.HolderMap E F α) (x₀ : E) (r : ℝ) (x : E) :
    Rp.Hld.HolderMap.value (holderAffinePullback hα f x₀ r) x = Rp.Hld.HolderMap.value f (x₀ + r • x) := rfl
end Rp.Sch
end
end
section
noncomputable section
namespace Rp.Ell
open Rp.Dir InnerProductSpace
section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def fieldDerivative (u : E → ℝ) (T : E → E) (x : E) : ℝ := fderiv ℝ u x (T x)
theorem contDiff_fieldDerivative {u : E → ℝ} {T : E → E} {m n : WithTop ENat}
    (hu : ContDiff ℝ n u) (hT : ContDiff ℝ m T) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (fieldDerivative u T) :=
  (hu.fderiv_right hmn).clm_apply hT
theorem directionalDerivative_fieldDerivative {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 2 u) (hT : Differentiable ℝ T) (v x : E) :
    Rp.Dir.directionalDerivative (fieldDerivative u T) v x =
      fderiv ℝ u x (fderiv ℝ T x v) + fderiv ℝ (fderiv ℝ u) x v (T x) := by
  unfold Rp.Dir.directionalDerivative fieldDerivative
  rw [fderiv_clm_apply ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x) (hT x)]
  rfl
theorem hessian_fieldDerivative {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (v w x : E) :
    fderiv ℝ (fderiv ℝ (fieldDerivative u T)) x v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v w (T x) +
      fderiv ℝ (fderiv ℝ u) x v (fderiv ℝ T x w) +
      fderiv ℝ (fderiv ℝ u) x w (fderiv ℝ T x v) +
      fderiv ℝ u x (fderiv ℝ (fderiv ℝ T) x v w) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hf : ContDiff ℝ 2 (fieldDerivative u T) := contDiff_fieldDerivative hu hT (by norm_num)
  have hD1 := (hu.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hD2 := ((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  have hDT := (hT.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hP : Differentiable ℝ (fun y => fderiv ℝ (fderiv ℝ u) y w) :=
    hD2.clm_apply (differentiable_const w)
  have hQ : Differentiable ℝ (fun y => fderiv ℝ T y w) :=
    hDT.clm_apply (differentiable_const w)
  have hfirst : Rp.Dir.directionalDerivative (fieldDerivative u T) w =
      fun y => fderiv ℝ u y (fderiv ℝ T y w) + fderiv ℝ (fderiv ℝ u) y w (T y) :=
    funext (directionalDerivative_fieldDerivative hu2 (hT.differentiable (by norm_num)) w)
  have hconst : fderiv ℝ (fun _ : E => w) x = 0 := by
    simp
  rw [← Rp.Dir.directionalDerivative_twice hf v w x, hfirst]
  unfold Rp.Dir.directionalDerivative
  have hadd : fderiv ℝ (fun y => fderiv ℝ u y (fderiv ℝ T y w) +
      fderiv ℝ (fderiv ℝ u) y w (T y)) x =
      fderiv ℝ (fun y => fderiv ℝ u y (fderiv ℝ T y w)) x +
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y w (T y)) x :=
    (((hD1 x).clm_apply (hQ x)).hasFDerivAt.add
      ((hP x).clm_apply (hT.differentiable (by norm_num) x)).hasFDerivAt).fderiv
  rw [hadd,
    fderiv_clm_apply (hD1 x) (hQ x), fderiv_clm_apply (hP x) (hT.differentiable (by norm_num) x),
    fderiv_clm_apply (hDT x) (differentiableAt_const w),
    fderiv_clm_apply (hD2 x) (differentiableAt_const w)]
  simp only [hconst, ContinuousLinearMap.comp_zero, zero_add, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  simp [add_comm, add_left_comm, add_assoc]
end Calculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end Rp.Ell
end
end
section
open InnerProductSpace
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem toDual_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) :
    toDual ℝ E (fderiv ℝ (gradient f) x v) = fderiv ℝ (fderiv ℝ f) x v := by
  ext w
  exact inner_fderiv_gradient hf x v w
theorem norm_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    ‖fderiv ℝ (gradient f) x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  apply ContinuousLinearMap.opNorm_ext
  intro v
  rw [← toDual_fderiv_gradient hf x v]
  exact ((toDual ℝ E).norm_map _).symm
theorem norm_fderiv_gradient_sub {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x y : E) :
    ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ =
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ := by
  apply ContinuousLinearMap.opNorm_ext
  intro v
  simp only [sub_apply]
  rw [← toDual_fderiv_gradient hf x v, ← toDual_fderiv_gradient hf y v, ← map_sub]
  exact ((toDual ℝ E).norm_map _).symm
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
section Norms
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
theorem second_fderiv_norm_le_iterated {g : E → F} (x : E) :
    ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _)
  intro v w
  have hh := (iteratedFDeriv ℝ 2 g x).le_opNorm ![v, w]
  simpa [iteratedFDeriv_two_apply, Fin.prod_univ_two, mul_assoc] using hh
end Norms
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
omit [FiniteDimensional ℝ E] in
theorem operator_norm_le_of_inner_unit (A : E →L[ℝ] E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → |inner ℝ (A v) w| ≤ C) : ‖A‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro v hv
  by_cases hz : A v = 0
  · simpa [hz] using hC
  have hp : 0 < ‖A v‖ := norm_pos_iff.mpr hz
  let w := ‖A v‖⁻¹ • A v
  have hw : ‖w‖ ≤ 1 := by simp [w, norm_smul, hp.ne']
  have hi : inner ℝ (A v) w = ‖A v‖ := by
    simp only [w, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  simpa only [hi, abs_of_nonneg (norm_nonneg _)] using h v w hv.le hw
public def chartCurvature (u : E → ℝ) (G : E → E) (z : E) : E →L[ℝ] E :=
  fderiv ℝ (gradient (fun y => fderiv ℝ u (G z) (G y))) z
theorem chartCurvature_inner {G : E → E} (hG : ContDiff ℝ 2 G)
    (u : E → ℝ) (z v w : E) :
    inner ℝ (chartCurvature u G z v) w =
      fderiv ℝ u (G z) (fderiv ℝ (fderiv ℝ G) z v w) := by
  have hL : ContDiff ℝ 2 (fun y => fderiv ℝ u (G z) (G y)) := (fderiv ℝ u (G z)).contDiff.comp hG
  rw [chartCurvature, inner_fderiv_gradient_at hL.contDiffAt,
    second_fderiv_linear_comp _ hG.contDiffAt]
theorem chartCurvature_difference {G : E → E} (hG : ContDiff ℝ 2 G)
    (u : E → ℝ) (z z' : E) :
    ‖chartCurvature u G z - chartCurvature u G z'‖ ≤
      ‖fderiv ℝ u (G z) - fderiv ℝ u (G z')‖ * ‖fderiv ℝ (fderiv ℝ G) z‖ +
      ‖fderiv ℝ u (G z')‖ * ‖fderiv ℝ (fderiv ℝ G) z - fderiv ℝ (fderiv ℝ G) z'‖ := by
  apply operator_norm_le_of_inner_unit _ (by positivity)
  intro v w hv hw
  simp only [sub_apply, inner_sub_left, chartCurvature_inner hG]
  let L := fderiv ℝ u (G z)
  let L' := fderiv ℝ u (G z')
  let B := fderiv ℝ (fderiv ℝ G) z
  let B' := fderiv ℝ (fderiv ℝ G) z'
  have hid : L (B v w) - L' (B' v w) = (L - L') (B v w) + L' ((B - B') v w) := by
    simp only [sub_apply, map_sub]
    ring
  change |L (B v w) - L' (B' v w)| ≤ _
  rw [hid]
  have hb : ‖B v w‖ ≤ ‖B‖ := by
    exact (B.le_opNorm₂ v w).trans (by nlinarith [norm_nonneg B, mul_le_mul hv hw (norm_nonneg _) zero_le_one])
  have hb' : ‖(B - B') v w‖ ≤ ‖B - B'‖ := by
    exact ((B - B').le_opNorm₂ v w).trans
      (by nlinarith [norm_nonneg (B - B'), mul_le_mul hv hw (norm_nonneg _) zero_le_one])
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact ((L - L').le_opNorm (B v w)).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  · exact (L'.le_opNorm ((B - B') v w)).trans (mul_le_mul_of_nonneg_left hb' (norm_nonneg _))
omit [FiniteDimensional ℝ E] in
theorem third_fderiv_norm_le_iterated {G : E → E} (z : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ G)) z‖ ≤ ‖iteratedFDeriv ℝ 3 G z‖ := by
  have h := second_fderiv_norm_le_iterated (g := fderiv ℝ G) z
  simpa only [norm_iteratedFDeriv_fderiv] using h
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Filter Set InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem ellipticTrace_sub (A : E → E →L[ℝ] E) {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    ellipticTrace A (fun y => f y - g y) x = ellipticTrace A f x - ellipticTrace A g x := by
  simpa only [neg_one_smul, sub_eq_add_neg, neg_one_mul] using ellipticTrace_add_smul A hf hg (-1) x
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
public def chartTangentField (F P : E → E) (e y : E) : E := fderiv ℝ F (P y) e
omit [FiniteDimensional ℝ E] in
theorem contDiff_chartTangentField {F P : E → E}
    (hF : ContDiff ℝ 3 F) (hP : ContDiff ℝ 3 P) (e : E) :
    ContDiff ℝ 2 (chartTangentField F P e) := by
  have hDF : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  exact (hDF.comp (hP.of_le (by norm_num))).clm_apply contDiff_const
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem flat_boundary_first_jet_of_local_zero {u : E → ℝ} {z : E} (hu : DifferentiableAt ℝ u z)
    {v e : E} (hv : ‖v‖ = 1) (hvz : inner ℝ v z = 0) (he : inner ℝ v e = 0)
    (hzero : ∀ᶠ y in 𝓝 z, inner ℝ v y = 0 → u y = 0) :
    fderiv ℝ u z e = 0 := by
  let ell : E →L[ℝ] ℝ := innerSL ℝ v
  have hell : ell ≠ 0 := by
    intro hh
    have hvv := congrArg (fun L : E →L[ℝ] ℝ => L v) hh
    have hn : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    exact one_ne_zero (hn.symm.trans (by simpa [ell] using hvv))
  apply Rp.Dir.level_set_derivative_zero ell.hasStrictFDerivAt hell hu.hasFDerivAt _ he
  filter_upwards [hzero] with y hy hlevel
  exact hy (hlevel.trans hvz)
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Matrix ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
public def hessianCongruence (Q H : E →L[ℝ] E) : E →L[ℝ] E := Q.adjoint.comp (H.comp Q)
theorem hessianCongruence_norm (Q H : E →L[ℝ] E) :
    ‖hessianCongruence Q H‖ ≤ ‖Q‖ ^ 2 * ‖H‖ := by
  apply (Q.adjoint.opNorm_comp_le (H.comp Q)).trans
  rw [ContinuousLinearMap.adjoint.norm_map]
  have hh := mul_le_mul_of_nonneg_left (H.opNorm_comp_le Q) (norm_nonneg Q)
  nlinarith
theorem hessianCongruence_sub (Q H K : E →L[ℝ] E) :
    hessianCongruence Q (H - K) = hessianCongruence Q H - hessianCongruence Q K := by
  ext x; simp [hessianCongruence]
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem hessianCongruence_variation (J K A : E →L[ℝ] E) :
    ‖hessianCongruence J A - hessianCongruence K A‖ ≤
      ‖J - K‖ * ‖A‖ * ‖J‖ + ‖K‖ * ‖A‖ * ‖J - K‖ := by
  have hid : hessianCongruence J A - hessianCongruence K A =
      (J.adjoint - K.adjoint) * A * J + K.adjoint * A * (J - K) := by
    change J.adjoint * (A * J) - K.adjoint * (A * K) = _
    noncomm_ring
  rw [hid]
  have h1 := (norm_mul_le ((J.adjoint - K.adjoint) * A) J).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le (J.adjoint - K.adjoint) A) (norm_nonneg _))
  have h2 := (norm_mul_le (K.adjoint * A) (J - K)).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le K.adjoint A) (norm_nonneg _))
  have hn : ‖J.adjoint - K.adjoint‖ = ‖J - K‖ := by
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
  simpa only [hn, ContinuousLinearMap.adjoint.norm_map] using
    (norm_add_le _ _).trans (add_le_add h1 h2)
end Rp.Ell
end
end
section
open Set Filter InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore Rp.Ell Rp.Hld
public def detOperatorFunctional {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) →ₗ[ℝ] ℝ :=
  (Rp.Moore.mooreDifferentialLinear n A).comp
    ((hessianMatrixLinear Rp.Quat.fourSlots).comp operatorCoordinateMatrix)
public def detRealOperator {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
  Rp.Ell.symmetricTraceDual (EuclideanSpace.basisFun (Fin n × Fin 4) ℝ)
    (detOperatorFunctional A)
theorem contDiff_detRealOperator (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (detRealOperator (n := n)) := by
  unfold detRealOperator Rp.Ell.symmetricTraceDual
  apply ContDiff.sum
  intro j _
  apply ContDiff.sum
  intro i _
  change ContDiff ℝ k (fun A : Matrix (Fin n) (Fin n) Q ↦
    (Rp.Moore.mooreDifferential n A
      (Rp.Quat.hessianMap Rp.Quat.fourSlots (operatorCoordinateMatrix
        (rankOne ℝ ((EuclideanSpace.basisFun (Fin n × Fin 4) ℝ) i)
          ((EuclideanSpace.basisFun (Fin n × Fin 4) ℝ) j)))) / 2) • _)
  exact ((Rp.Moore.contDiff_mooreDifferential_left n k _).div_const 2).smul contDiff_const
theorem detRealOperator_symbol {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) :
    inner ℝ v (detRealOperator A v) =
      Rp.Moore.mooreDifferential n A (Rp.Quat.outer (Rp.Quat.gradientMap Rp.Quat.fourSlots v)) := by
  rw [detRealOperator, Rp.Ell.symmetricTraceDual_symbol]
  change Rp.Moore.mooreDifferential n A (Rp.Quat.hessianMap Rp.Quat.fourSlots
    (operatorCoordinateMatrix (rankOne ℝ v v))) = _
  rw [operatorCoordinateMatrix_rankOne, Rp.Quat.hessianMap_rankOne]
end Rp.Dir
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Rp.Hld
public abbrev FullSpaceC2 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ) :=
  C2Holder (F := ℝ) (show (univ : Set E) ⊆ univ from Subset.rfl) α
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
local instance isometryFirstENormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance isometryFirstENormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance isometrySecondENormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance isometrySecondENormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance isometryFirstFNormedGroup : NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
local instance isometryFirstFNormedSpace : NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance
local instance isometrySecondFNormedGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance isometrySecondFNormedSpace : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
public def fullValue (u : FullSpaceC2 E α) (x : E) : ℝ := Rp.Hld.C2Holder.value u ⟨x, mem_univ x⟩
theorem fullValue_eq_extension (u : FullSpaceC2 E α) :
    fullValue u = boundedZeroExtension (Rp.Hld.C2Holder.value u) := by
  funext x
  exact (boundedZeroExtension_apply _ (mem_univ x)).symm
theorem contDiff_fullValue (u : FullSpaceC2 E α) : ContDiff ℝ 2 (fullValue u) := by
  rw [fullValue_eq_extension]
  exact contDiffOn_univ.mp (Rp.Hld.C2Holder.contDiffOn_value isOpen_univ u)
theorem fullValue_second (u : FullSpaceC2 E α) (x : E) :
    fderiv ℝ (fderiv ℝ (fullValue u)) x = Rp.Hld.C2Holder.secondDerivative u ⟨x, mem_univ x⟩ := by
  rw [fullValue_eq_extension]
  exact (Rp.Hld.C2Holder.genuine_derivatives isOpen_univ u (mem_univ x)).2
theorem fullValue_norm_le (u : FullSpaceC2 E α) (x : E) : ‖fullValue u x‖ ≤ ‖u‖ :=
  ((Rp.Hld.C2Holder.value u).norm_coe_le_norm _).trans (Rp.Hld.C2Holder.norm_value_le u)
theorem fullValue_second_holder (u : FullSpaceC2 E α) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (fullValue u)) x - fderiv ℝ (fderiv ℝ (fullValue u)) y‖ ≤
      ‖u‖ * (dist x y) ^ α := by
  rw [fullValue_second, fullValue_second]
  exact Rp.Hld.C2Holder.secondDerivative_holder u ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩
theorem bilinear_norm_le_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (B : F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w, A v w = B (e v) (e w)) : ‖A‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound A (norm_nonneg B)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  rw [h]
  calc
    _ ≤ ‖B (e v)‖ * ‖e w‖ := (B (e v)).le_opNorm _
    _ ≤ (‖B‖ * ‖e v‖) * ‖e w‖ :=
      mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ = _ := by rw [e.norm_map, e.norm_map]
end Rp.Hld
end
end
section
open Set
open scoped ContDiff BoundedContinuousFunction
noncomputable section
namespace Rp.Dir
open Rp.Hld
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
theorem fderiv_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : Differentiable ℝ u) (x v : E) :
    fderiv ℝ (u ∘ e) x v = fderiv ℝ u (e x) (e v) := by
  have hd := ((hu (e x)).hasFDerivAt.comp x
    e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hd
theorem norm_fderiv_isometry_comp_le (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : Differentiable ℝ u) (x : E) :
    ‖fderiv ℝ (u ∘ e) x‖ ≤ ‖fderiv ℝ u (e x)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [fderiv_isometry_comp e u hu]
  simpa only [e.norm_map] using (fderiv ℝ u (e x)).le_opNorm (e v)
theorem bilinear_norm_eq_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (B : F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w, A v w = B (e v) (e w)) : ‖A‖ = ‖B‖ := by
  apply le_antisymm (Rp.Hld.bilinear_norm_le_isometric_pullback e A B h)
  apply Rp.Hld.bilinear_norm_le_isometric_pullback e.symm B A
  intro v w
  simpa only [LinearIsometryEquiv.apply_symm_apply] using (h (e.symm v) (e.symm w)).symm
theorem norm_fderiv_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : Differentiable ℝ u) (x : E) :
    ‖fderiv ℝ (u ∘ e) x‖ = ‖fderiv ℝ u (e x)‖ := by
  apply le_antisymm (norm_fderiv_isometry_comp_le e u hu x)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have h := (fderiv ℝ (u ∘ e) x).le_opNorm (e.symm v)
  simpa only [fderiv_isometry_comp e u hu, LinearIsometryEquiv.apply_symm_apply,
    e.symm.norm_map] using h
theorem norm_second_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x‖ = ‖fderiv ℝ (fderiv ℝ u) (e x)‖ := by
  apply bilinear_norm_eq_isometric_pullback e
  intro v w
  exact second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w
end Rp.Dir
end
end
section
open Set InnerProductSpace
open scoped ContDiff
noncomputable section
namespace Rp.Dir
open Rp.Ell
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
public def isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) : E →L[ℝ] E :=
  e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp e.toContinuousLinearEquiv.toContinuousLinearMap)
@[simp] theorem isometryConjugate_apply (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) (v : E) :
    isometryConjugate e A v = e.symm (A (e v)) := rfl
theorem norm_isometryConjugate_le (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    ‖isometryConjugate e A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  simpa only [isometryConjugate_apply, e.symm.norm_map, e.norm_map] using A.le_opNorm (e v)
@[simp] theorem isometryConjugate_symm (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    isometryConjugate e.symm (isometryConjugate e A) = A := by
  ext v
  simp only [isometryConjugate_apply, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.apply_symm_apply]
@[simp] theorem norm_isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    ‖isometryConjugate e A‖ = ‖A‖ := by
  apply le_antisymm (norm_isometryConjugate_le e A)
  simpa only [isometryConjugate_symm] using norm_isometryConjugate_le e.symm (isometryConjugate e A)
@[simp] theorem isometryConjugate_sub (e : E ≃ₗᵢ[ℝ] F) (A B : F →L[ℝ] F) :
    isometryConjugate e (A - B) = isometryConjugate e A - isometryConjugate e B := by
  ext v
  simp only [isometryConjugate_apply, sub_apply, map_sub]
theorem inner_isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) (v w : E) :
    inner ℝ (isometryConjugate e A v) w = inner ℝ (A (e v)) (e w) := by
  rw [← e.inner_map_map]
  simp only [isometryConjugate_apply, LinearIsometryEquiv.apply_symm_apply]
theorem isometryConjugate_isSymmetric (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F)
    (hA : A.toLinearMap.IsSymmetric) : (isometryConjugate e A).toLinearMap.IsSymmetric := by
  intro v w
  change inner ℝ (isometryConjugate e A v) w = inner ℝ v (isometryConjugate e A w)
  have hr : inner ℝ v (isometryConjugate e A w) = inner ℝ (e v) (A (e w)) := by
    rw [← e.inner_map_map]
    simp only [isometryConjugate_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [inner_isometryConjugate, hr]
  exact hA (e v) (e w)
section FiniteDimensional
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem hessianOperator_isometry_pullback (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x : E) :
    fderiv ℝ (gradient (u ∘ e)) x =
      isometryConjugate e (fderiv ℝ (gradient u) (e x)) := by
  ext v
  apply ext_inner_right ℝ
  intro w
  rw [inner_isometryConjugate]
  rw [Rp.Ell.inner_fderiv_gradient_at (hu.comp e.contDiff).contDiffAt,
    Rp.Ell.inner_fderiv_gradient_at hu.contDiffAt]
  exact second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem isometryConjugate_comp (e : E ≃ₗᵢ[ℝ] F) (A B : F →L[ℝ] F) :
    (isometryConjugate e A).comp (isometryConjugate e B) = isometryConjugate e (A.comp B) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, isometryConjugate_apply,
    LinearIsometryEquiv.apply_symm_apply]
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem trace_isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    LinearMap.trace ℝ E (isometryConjugate e A).toLinearMap =
      LinearMap.trace ℝ F A.toLinearMap := by
  change LinearMap.trace ℝ E (e.symm.toLinearEquiv.conj A.toLinearMap) = _
  exact LinearMap.trace_conj' _ _
theorem ellipticTrace_isometry_pullback (e : E ≃ₗᵢ[ℝ] F) (A : F → F →L[ℝ] F)
    (u : F → ℝ) (hu : ContDiff ℝ 2 u) (x : E) :
    Rp.Ell.ellipticTrace (fun y ↦ isometryConjugate e (A (e y))) (u ∘ e) x =
      Rp.Ell.ellipticTrace A u (e x) := by
  unfold Rp.Ell.ellipticTrace
  rw [hessianOperator_isometry_pullback e u hu, isometryConjugate_comp,
    trace_isometryConjugate]
end FiniteDimensional
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Dir Rp.Quat Rp.Hld Rp.Moore
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem directional_isometry_comp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ) (hu : Differentiable ℝ u) (v : E) :
    Rp.Dir.directionalDerivative (u ∘ e) v = (Rp.Dir.directionalDerivative u (e v)) ∘ e := by
  funext x
  exact Rp.Dir.fderiv_isometry_comp e u hu x v
end Rp.Sch
end
end
section
noncomputable section
open Set InnerProductSpace
open scoped BoundedContinuousFunction
namespace Rp.Ell
open Rp.Hld
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_nonexpansive_convex_retraction {K : Set E}
    (hne : K.Nonempty) (hc : IsComplete K) (hconv : Convex ℝ K) :
    ∃ p : E → K, LipschitzWith 1 p ∧ ∀ x : K, p x = x := by
  choose p hp hmin using exists_norm_eq_iInf_of_complete_convex hne hc hconv
  have hchar (x : E) : ∀ y ∈ K, inner ℝ (x-p x) (y-p x) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hconv (hp x)).mp (hmin x)
  have hdist (x y : E) : ‖p x-p y‖ ≤ ‖x-y‖ := by
    let d := p x-p y
    have hx := hchar x (p y) (hp y)
    have hy := hchar y (p x) (hp x)
    have hx' : 0 ≤ inner ℝ (x-p x) d := by
      have hd : p y-p x = -d := by dsimp only [d]; abel
      rw [hd, inner_neg_right] at hx
      linarith
    have hy' : inner ℝ (y-p y) d ≤ 0 := hy
    have hid : (x-p x)-(y-p y) = (x-y)-d := by dsimp only [d]; abel
    have hh : ‖d‖^2 ≤ inner ℝ (x-y) d := by
      have hh : 0 ≤ inner ℝ ((x-p x)-(y-p y)) d := by
        rw [inner_sub_left]
        linarith
      rw [hid, inner_sub_left, real_inner_self_eq_norm_sq] at hh
      linarith
    have hCS := real_inner_le_norm (x-y) d
    by_cases hd : ‖d‖ = 0
    · simpa only [d, hd] using norm_nonneg (x-y)
    · have hdp : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
      apply (mul_le_mul_iff_right₀ hdp).mp
      nlinarith
  have hfix (x : K) : p x = (x : E) := by
    have h := hchar x x x.property
    rw [real_inner_self_eq_norm_sq] at h
    have hn : ‖(x:E)-p x‖ = 0 := by nlinarith [norm_nonneg ((x:E)-p x)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
  refine ⟨fun x => ⟨p x, hp x⟩, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Subtype.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] using hdist x y
  · intro x
    exact Subtype.ext (hfix x)
theorem exists_convex_holder_extension {K : Set E}
    (hne : K.Nonempty) (hc : IsComplete K) (hconv : Convex ℝ K)
    {α : ℝ} (hα : 0 ≤ α) (f : Rp.Hld.HolderMap K F α) :
    ∃ g : Rp.Hld.HolderMap E F α,
      (∀ x : K, Rp.Hld.HolderMap.value g x = Rp.Hld.HolderMap.value f x) ∧ ‖g‖ ≤ ‖f‖ := by
  obtain ⟨p, hp, hfix⟩ := exists_nonexpansive_convex_retraction hne hc hconv
  let v : E →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Rp.Hld.HolderMap.value f (p x)) ((Rp.Hld.HolderMap.value f).continuous.comp hp.continuous)
    ‖f‖ (fun x => Rp.Hld.HolderMap.norm_value_le f (p x))
  have hv : ∀ x y, ‖v x-v y‖ ≤ ‖f‖*(dist x y)^α := by
    intro x y
    apply (Rp.Hld.HolderMap.norm_sub_le f (p x) (p y)).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Real.rpow_le_rpow dist_nonneg (by simpa using hp.dist_le_mul x y) hα
  refine ⟨Rp.Hld.HolderMap.ofBounded hα v hv, ?_, ?_⟩
  · intro x
    change Rp.Hld.HolderMap.value f (p x) = Rp.Hld.HolderMap.value f x
    rw [hfix]
  · apply (Rp.Hld.HolderMap.norm_ofBounded_le hα v (norm_nonneg f) hv).trans
    apply max_le
    · exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg f) _
    · exact le_rfl
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Topology Matrix ComplexOrder
theorem pullbackEllipticOperator_norm_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T A : E →L[ℝ] E) :
    ‖pullbackEllipticOperator T A‖ ≤ ‖T‖ ^ 2 * ‖A‖ := by
  simpa only [hessianCongruence, pullbackEllipticOperator, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint.norm_map] using hessianCongruence_norm T.adjoint A
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem pullbackEllipticOperator_variation (J K A B : E →L[ℝ] E) :
    ‖pullbackEllipticOperator J A - pullbackEllipticOperator K B‖ ≤
      ‖J‖^2 * ‖A-B‖ + ‖J-K‖ * ‖B‖ * ‖J‖ + ‖K‖ * ‖B‖ * ‖J-K‖ := by
  have hid : pullbackEllipticOperator J A - pullbackEllipticOperator K B =
      hessianCongruence J.adjoint (A-B) +
        (hessianCongruence J.adjoint B - hessianCongruence K.adjoint B) := by
    rw [hessianCongruence_sub]
    simp only [hessianCongruence, pullbackEllipticOperator, ContinuousLinearMap.adjoint_adjoint]
    abel
  rw [hid]
  have h1 := hessianCongruence_norm J.adjoint (A-B)
  have h2 := hessianCongruence_variation J.adjoint K.adjoint B
  have hJK : ‖J.adjoint-K.adjoint‖ = ‖J-K‖ := by
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
  simp only [ContinuousLinearMap.adjoint.norm_map, hJK] at h1 h2
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
theorem pullback_coefficient_holder_on_unit_diameter
    (A : E → E →L[ℝ] E) (G : E → E) (J : E → E →L[ℝ] E)
    {S : Set E} {L N α : ℝ} (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hAn : ∀ x ∈ S, ‖A (G x)‖ ≤ N)
    (hAh : ∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α)
    (hJn : ∀ x ∈ S, ‖J x‖ ≤ L)
    (hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L * ‖x-y‖)
    (hGh : ∀ x ∈ S, ∀ y ∈ S, ‖G x-G y‖ ≤ L * ‖x-y‖) :
    (∀ x ∈ S, ‖pullbackEllipticOperator (J x) (A (G x))‖ ≤ L^2*N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖pullbackEllipticOperator (J x) (A (G x)) -
        pullbackEllipticOperator (J y) (A (G y))‖ ≤
          (L^2 * L^α + 2*L^2) * N * ‖x-y‖^α) := by
  constructor
  · intro x hx
    apply (pullbackEllipticOperator_norm_bound _ _).trans
    exact mul_le_mul (by nlinarith [norm_nonneg (J x), hJn x hx]) (hAn x hx)
      (norm_nonneg _) (sq_nonneg L)
  · intro x hx y hy
    have hd : ‖x-y‖ ≤ ‖x-y‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam x hx y hy) hα1
    have hJxy : ‖J x-J y‖ ≤ L * ‖x-y‖^α :=
      (hJh x hx y hy).trans (mul_le_mul_of_nonneg_left hd hL)
    have hAxy : ‖A (G x)-A (G y)‖ ≤ N * L^α * ‖x-y‖^α := by
      calc
        _ ≤ N * ‖G x-G y‖^α := hAh x hx y hy
        _ ≤ N * (L * ‖x-y‖)^α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hGh x hx y hy) hα) hN
        _ = N * L^α * ‖x-y‖^α := by rw [Real.mul_rpow hL (norm_nonneg _)]; ring
    calc
      _ ≤ ‖J x‖^2 * ‖A (G x)-A (G y)‖ + ‖J x-J y‖ * ‖A (G y)‖ * ‖J x‖ +
          ‖J y‖ * ‖A (G y)‖ * ‖J x-J y‖ := pullbackEllipticOperator_variation _ _ _ _
      _ ≤ L^2 * (N * L^α * ‖x-y‖^α) + (L * ‖x-y‖^α) * N * L +
          L * N * (L * ‖x-y‖^α) := by
        gcongr
        all_goals first | exact hJn x hx | exact hJn y hy | exact hAn y hy
      _ = (L^2 * L^α + 2*L^2) * N * ‖x-y‖^α := by ring
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem exists_chart_coefficient_holder_constant
    (G P : E → E) (hG : ContDiff ℝ 2 G) (hP : ContDiff ℝ 2 P)
    {S : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : E → E →L[ℝ] E) (N : ℝ), 0 ≤ N →
      (∀ x ∈ S, ‖A (G x)‖ ≤ N) →
      (∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α) →
      (∀ x ∈ S, ‖pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))‖ ≤ C*N) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ‖pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x)) -
          pullbackEllipticOperator (fderiv ℝ P (G y)) (A (G y))‖ ≤ C*N*‖x-y‖^α) := by
  let J := fun x => fderiv ℝ P (G x)
  have hJ : ContDiff ℝ 1 J := (hP.fderiv_right (by norm_num)).comp (hG.of_le (by norm_num))
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hJ.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn
    (hJ.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₂, hM₂⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by norm_num)).continuousOn
  let L := max 1 (max M₀ (max M₁ M₂))
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h₀ : M₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : M₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₂ : M₂ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hJn : ∀ x ∈ S, ‖J x‖ ≤ L := fun x hx => (hM₀ x hx).trans h₀
  have hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hJ.differentiable one_ne_zero z) (fun z hz => (hM₁ z hz).trans h₁) hSc hy hx
  have hGh : ∀ x ∈ S, ∀ y ∈ S, ‖G x-G y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hG.differentiable (by norm_num) z) (fun z hz => (hM₂ z hz).trans h₂) hSc hy hx
  let C := L^2 + (L^2 * L^α + 2*L^2) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hnorm : L^2 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (sq_nonneg L) (Real.rpow_nonneg hL.le α), sq_nonneg L]
  have hhold : L^2 * L^α + 2*L^2 ≤ C := by dsimp [C]; nlinarith [sq_nonneg L]
  refine ⟨C, hC, ?_⟩
  intro A N hN hAn hAh
  obtain ⟨hn, hh⟩ := pullback_coefficient_holder_on_unit_diameter A G J hL.le hN hα hα1
    hdiam hAn hAh hJn hJh hGh
  constructor
  · intro x hx
    exact (hn x hx).trans (mul_le_mul_of_nonneg_right hnorm hN)
  · intro x hx y hy
    exact (hh x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hhold hN) (Real.rpow_nonneg (norm_nonneg _) _))
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
public def chartDrift (A : E → E →L[ℝ] E) (P : E → E) (x : E) : E :=
  ∑ i, fderiv ℝ (fderiv ℝ P) x (A x (stdOrthonormalBasis ℝ E i))
    (stdOrthonormalBasis ℝ E i)
theorem ellipticTrace_linear_chart (A : E → E →L[ℝ] E) (P : E → E)
    (L : E →L[ℝ] ℝ) (x : E) (hP : ContDiffAt ℝ 2 P x) :
    ellipticTrace A (fun y => L (P y)) x = L (chartDrift A P x) := by
  let b := stdOrthonormalBasis ℝ E
  have hLP : ContDiffAt ℝ 2 (fun y => L (P y)) x := L.contDiff.contDiffAt.comp x hP
  change LinearMap.trace ℝ E ((A x).toLinearMap *
    (fderiv ℝ (gradient (fun y => L (P y))) x).toLinearMap) = _
  rw [LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ b]
  simp only [chartDrift, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (b i) (fderiv ℝ (gradient (fun y => L (P y))) x (A x (b i))) = _
  rw [real_inner_comm, inner_fderiv_gradient_at hLP, second_fderiv_linear_comp L hP]
public def inverseChartDrift (A : E → E →L[ℝ] E) (G P : E → E) (y : E) : E :=
  fderiv ℝ P (G y) (chartDrift
    (fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z))) G y)
theorem ellipticTrace_inverse_chart_with_drift
    (A : E → E →L[ℝ] E) {G P : E → E} {u : E → ℝ} {y : E}
    (hP : DifferentiableAt ℝ P (G y)) (hG : ContDiffAt ℝ 2 G y)
    (hu : ContDiffAt ℝ 2 u (G y))
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 y] id) :
    ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z)))
      (fun z => u (G z)) y = ellipticTrace A u (G y) +
        fderiv ℝ (fun z => u (G z)) y (inverseChartDrift A G P y) := by
  rw [ellipticTrace_inverse_pullback A hP hG hu hinv,
    ellipticTrace_linear_chart _ _ _ _ hG]
  congr 1
  have hd := (hu.differentiableAt (by norm_num)).hasFDerivAt.comp y
    (hG.differentiableAt (by norm_num)).hasFDerivAt
  have hde : fderiv ℝ (fun z => u (G z)) y =
      (fderiv ℝ u (G y)).comp (fderiv ℝ G y) := hd.fderiv
  rw [hde]
  simp only [ContinuousLinearMap.comp_apply, inverseChartDrift]
  have hJ := inverse_jacobian_of_local_right_inverse hP (hG.differentiableAt (by norm_num)) hinv
  have he := congrArg (fun T : E →L[ℝ] E => T (chartDrift
    (fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z))) G y)) hJ
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
    congrArg (fderiv ℝ u (G y)) he.symm
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
public def secondTrace (D : E →L[ℝ] E →L[ℝ] E) (A : E →L[ℝ] E) : E :=
  ∑ i, D (A (stdOrthonormalBasis ℝ E i)) (stdOrthonormalBasis ℝ E i)
theorem secondTrace_norm (D : E →L[ℝ] E →L[ℝ] E) (A : E →L[ℝ] E) :
    ‖secondTrace D A‖ ≤ Module.finrank ℝ E * ‖D‖ * ‖A‖ := by
  let b := stdOrthonormalBasis ℝ E
  apply (norm_sum_le _ _).trans
  calc
    (∑ i, ‖D (A (b i)) (b i)‖) ≤
        ∑ _i : Fin (Module.finrank ℝ E), ‖D‖ * ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hn : ‖b i‖ = 1 := b.norm_eq_one i
      have hA := A.le_opNorm (b i)
      have hD := D.le_opNorm (A (b i))
      have hB := (D (A (b i))).le_opNorm (b i)
      rw [hn, mul_one] at hA hB
      exact hB.trans (hD.trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _)))
    _ = Module.finrank ℝ E * ‖D‖ * ‖A‖ := by simp; ring
theorem secondTrace_sub (D H : E →L[ℝ] E →L[ℝ] E) (A B : E →L[ℝ] E) :
    secondTrace D A - secondTrace H B = secondTrace D (A-B) + secondTrace (D-H) B := by
  simp only [secondTrace, sub_apply, map_sub, Finset.sum_sub_distrib]
  abel
theorem secondTrace_variation (D H : E →L[ℝ] E →L[ℝ] E) (A B : E →L[ℝ] E) :
    ‖secondTrace D A - secondTrace H B‖ ≤
      Module.finrank ℝ E * ‖D‖ * ‖A-B‖ + Module.finrank ℝ E * ‖D-H‖ * ‖B‖ := by
  rw [secondTrace_sub]
  exact (norm_add_le _ _).trans (add_le_add (secondTrace_norm _ _) (secondTrace_norm _ _))
theorem composed_secondTrace_variation
    (J K : E →L[ℝ] E) (D H : E →L[ℝ] E →L[ℝ] E) (A B : E →L[ℝ] E) :
    ‖J (secondTrace D A) - K (secondTrace H B)‖ ≤
      ‖J‖ * (Module.finrank ℝ E * ‖D‖ * ‖A-B‖ + Module.finrank ℝ E * ‖D-H‖ * ‖B‖) +
        ‖J-K‖ * (Module.finrank ℝ E * ‖H‖ * ‖B‖) := by
  have hid : J (secondTrace D A) - K (secondTrace H B) =
      J (secondTrace D A - secondTrace H B) + (J-K) (secondTrace H B) := by
    simp only [map_sub, sub_apply]
    abel
  rw [hid]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (J.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (secondTrace_variation D H A B) (norm_nonneg _))
  · exact ((J-K).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (secondTrace_norm H B) (norm_nonneg _))
theorem secondTrace_holder_bound
    (J : E → E →L[ℝ] E) (D : E → E →L[ℝ] E →L[ℝ] E)
    (A : E → E →L[ℝ] E) {S : Set E} {L N α : ℝ}
    (hL : 0 ≤ L) (_ : 0 ≤ N) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hJn : ∀ x ∈ S, ‖J x‖ ≤ L) (hDn : ∀ x ∈ S, ‖D x‖ ≤ L)
    (hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖)
    (hDh : ∀ x ∈ S, ∀ y ∈ S, ‖D x-D y‖ ≤ L*‖x-y‖)
    (hAn : ∀ x ∈ S, ‖A x‖ ≤ N)
    (hAh : ∀ x ∈ S, ∀ y ∈ S, ‖A x-A y‖ ≤ N*‖x-y‖^α) :
    (∀ x ∈ S, ‖J x (secondTrace (D x) (A x))‖ ≤ Module.finrank ℝ E * L^2 * N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖J x (secondTrace (D x) (A x)) - J y (secondTrace (D y) (A y))‖ ≤
        3 * Module.finrank ℝ E * L^2 * N * ‖x-y‖^α) := by
  constructor
  · intro x hx
    have hb := ((J x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (secondTrace_norm (D x) (A x)) (norm_nonneg _))
    calc
      _ ≤ ‖J x‖ * (Module.finrank ℝ E * ‖D x‖ * ‖A x‖) := hb
      _ ≤ L * (Module.finrank ℝ E * L * N) := by gcongr; exacts [hJn x hx, hDn x hx, hAn x hx]
      _ = Module.finrank ℝ E * L^2 * N := by ring
  · intro x hx y hy
    have hd : ‖x-y‖ ≤ ‖x-y‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam x hx y hy) hα1
    have hJxy := (hJh x hx y hy).trans (mul_le_mul_of_nonneg_left hd hL)
    have hDxy := (hDh x hx y hy).trans (mul_le_mul_of_nonneg_left hd hL)
    calc
      _ ≤ ‖J x‖ * (Module.finrank ℝ E * ‖D x‖ * ‖A x-A y‖ +
          Module.finrank ℝ E * ‖D x-D y‖ * ‖A y‖) +
          ‖J x-J y‖ * (Module.finrank ℝ E * ‖D y‖ * ‖A y‖) :=
        composed_secondTrace_variation _ _ _ _ _ _
      _ ≤ L * (Module.finrank ℝ E * L * (N*‖x-y‖^α) +
          Module.finrank ℝ E * (L*‖x-y‖^α) * N) +
          (L*‖x-y‖^α) * (Module.finrank ℝ E * L * N) := by
        gcongr
        all_goals first | exact hJn x hx | exact hDn x hx | exact hDn y hy |
          exact hAn y hy | exact hAh x hx y hy
      _ = 3 * Module.finrank ℝ E * L^2 * N * ‖x-y‖^α := by ring
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance driftHolderSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance driftHolderSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
theorem exists_inverseChartDrift_holder_constant
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : E → E →L[ℝ] E) (N : ℝ), 0 ≤ N →
      (∀ x ∈ S, ‖A (G x)‖ ≤ N) →
      (∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α) →
      (∀ x ∈ S, ‖inverseChartDrift A G P x‖ ≤ C*N) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ‖inverseChartDrift A G P x - inverseChartDrift A G P y‖ ≤ C*N*‖x-y‖^α) := by
  obtain ⟨C₀, hC₀, hcoefficient⟩ := exists_chart_coefficient_holder_constant G P
    (hG.of_le (by norm_num)) hP hS hSc hdiam hα hα1
  let J := fun x => fderiv ℝ P (G x)
  let H := fderiv ℝ (fderiv ℝ G)
  have hJ : ContDiff ℝ 1 J := (hP.fderiv_right (by norm_num)).comp (hG.of_le (by norm_num))
  have hH : ContDiff ℝ 1 H := (hG.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hJ.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn
    (hJ.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₂, hM₂raw⟩ := hS.exists_bound_of_continuousOn hH.continuous.norm.continuousOn
  have hM₂ : ∀ x ∈ S, ‖H x‖ ≤ M₂ := by
    intro x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM₂raw x hx
  obtain ⟨M₃, hM₃⟩ := hS.exists_bound_of_continuousOn
    (hH.continuous_fderiv (by norm_num)).continuousOn
  let L := max 1 (max M₀ (max M₁ (max M₂ M₃)))
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h₀ : M₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : M₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₂ : M₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have h₃ : M₃ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hJn : ∀ x ∈ S, ‖J x‖ ≤ L := fun x hx => (hM₀ x hx).trans h₀
  have hHn : ∀ x ∈ S, ‖H x‖ ≤ L := fun x hx => (hM₂ x hx).trans h₂
  have hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hJ.differentiable one_ne_zero z) (fun z hz => (hM₁ z hz).trans h₁) hSc hy hx
  have hHh : ∀ x ∈ S, ∀ y ∈ S, ‖H x-H y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hH.differentiable one_ne_zero z) (fun z hz => (hM₃ z hz).trans h₃) hSc hy hx
  let C := 3 * Module.finrank ℝ E * L^2 * C₀ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hnorm : Module.finrank ℝ E * L^2 * C₀ ≤ C := by
    have hp : 0 ≤ (Module.finrank ℝ E : ℝ) * L^2 * C₀ := by positivity
    dsimp [C]; nlinarith
  have hhold : 3 * Module.finrank ℝ E * L^2 * C₀ ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro A N hN hAn hAh
  obtain ⟨hBn, hBh⟩ := hcoefficient A N hN hAn hAh
  let B := fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z))
  obtain ⟨hn, hh⟩ := secondTrace_holder_bound J H B hL.le (mul_nonneg hC₀.le hN)
    hα1 hdiam hJn hHn hJh hHh hBn hBh
  constructor
  · intro x hx
    change ‖J x (secondTrace (H x) (B x))‖ ≤ C*N
    exact (hn x hx).trans (by nlinarith [mul_le_mul_of_nonneg_right hnorm hN])
  · intro x hx y hy
    change ‖J x (secondTrace (H x) (B x)) - J y (secondTrace (H y) (B y))‖ ≤ C*N*‖x-y‖^α
    exact (hh x hx y hy).trans (by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhold hN)
        (Real.rpow_nonneg (norm_nonneg (x-y)) α)
      nlinarith)
end Rp.Ell
end
end
section
open Set InnerProductSpace
open scoped BoundedContinuousFunction
noncomputable section
namespace Rp.Ell
open Rp.Hld
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_convex_holder_extension_of_bounds {K : Set E}
    (hne : K.Nonempty) (hc : IsComplete K) (hconv : Convex ℝ K)
    {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M) (f : K → F) (hf : Continuous f)
    (hn : ∀ x, ‖f x‖ ≤ M)
    (hh : ∀ x y, ‖f x - f y‖ ≤ M * dist x y ^ α) :
    ∃ g : Rp.Hld.HolderMap E F α, (∀ x : K, Rp.Hld.HolderMap.value g x = f x) ∧ ‖g‖ ≤ M := by
  let v : K →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hn
  let U := Rp.Hld.HolderMap.ofBounded hα v hh
  obtain ⟨g, hg, hgn⟩ := exists_convex_holder_extension hne hc hconv hα U
  refine ⟨g, hg, hgn.trans ?_⟩
  apply (Rp.Hld.HolderMap.norm_ofBounded_le hα v hM hh).trans
  exact max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hf hM hn) le_rfl
variable [FiniteDimensional ℝ E]
end Rp.Ell
end
end
section
noncomputable section
open Set InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace Rp.Nl
open Rp.Quat Rp.Dir Rp.Ell
theorem trace_comp_eq_coordinate_contraction
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) (A G : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) :
    LinearMap.trace ℝ E (A.comp G).toLinearMap =
      ∑ i, ∑ j, inner ℝ (A (b i)) (b j) * inner ℝ (G (b i)) (b j) := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (b i) (A (G (b i))) = _
  have hs : inner ℝ (A (b i)) (G (b i)) = inner ℝ (b i) (A (G (b i))) :=
    hA (b i) (G (b i))
  rw [← hs]
  have hh := b.sum_inner_mul_inner (A (b i)) (G (b i))
  simpa only [real_inner_comm (b _) (G (b i))] using hh.symm
end Rp.Nl
end
end
section
open InnerProductSpace
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Sch
variable {m : ℕ}
local instance euclideanCoefficientMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance euclideanCoefficientMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
public def euclideanCoefficientMatrix : ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ where
  toFun A i j := inner ℝ (A (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)
  map_add' A B := by
    ext i j
    exact inner_add_left _ _ _
  map_smul' c A := by
    ext i j
    exact real_inner_smul_left _ _ _
theorem euclideanCoefficientMatrix_eq_toMatrix (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (hA : A.toLinearMap.IsSymmetric) :
    euclideanCoefficientMatrix A = A.toLinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis := by
  ext i j
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.basisFun_apply]
  exact hA _ _
theorem euclideanCoefficientMatrix_posDef (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (hA : A.toLinearMap.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ (A x) x) :
    (euclideanCoefficientMatrix A).PosDef := by
  have hn (x) : 0 ≤ inner ℝ (A x) x := by
    by_cases hx : x = 0
    · simp only [hx, map_zero, inner_zero_left]
      exact le_rfl
    · exact (hpos x hx).le
  have hps : (euclideanCoefficientMatrix A).PosSemidef := by
    rw [euclideanCoefficientMatrix_eq_toMatrix A hA]
    exact (LinearMap.posSemidef_toMatrix_iff _).mpr ⟨hA, hn⟩
  apply hps.posDef_iff_isUnit.mpr
  rw [euclideanCoefficientMatrix_eq_toMatrix A hA, LinearMap.isUnit_toMatrix_iff,
    LinearMap.isUnit_iff_ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra hne
  have hp := hpos x hne
  change A x = 0 at hx
  rw [hx, inner_zero_left] at hp
  exact (lt_irrefl 0) hp
theorem ellipticTrace_eq_nondivergenceOperator
    (A : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (u : (EuclideanSpace ℝ (Fin m)) → ℝ) (hu : ContDiff ℝ 2 u) (x : (EuclideanSpace ℝ (Fin m)))
    (hA : (A x).toLinearMap.IsSymmetric) :
    Rp.Ell.ellipticTrace A u x =
      nondivergenceOperator (fun y => euclideanCoefficientMatrix (A y)) u x := by
  rw [Rp.Ell.ellipticTrace, Rp.Nl.trace_comp_eq_coordinate_contraction
    (EuclideanSpace.basisFun _ _) _ _ hA]
  unfold nondivergenceOperator
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [EuclideanSpace.basisFun_apply]
  rw [Rp.Ell.inner_fderiv_gradient hu]
  rfl
end Rp.Sch
end
end
section
open InnerProductSpace Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Sch
open Rp.Hld
variable {m : ℕ}
local instance euclideanHolderMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance euclideanHolderMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
local instance euclideanHolderMatrixMapGroup :
    NormedAddCommGroup (((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) →L[ℝ] (Fin m → Fin m → ℝ)))
theorem norm_euclideanCoefficientMatrix_le (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) :
    ‖euclideanCoefficientMatrix A‖ ≤ ‖A‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg A)).mpr
  intro i j
  change ‖inner ℝ (A (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)‖ ≤ ‖A‖
  calc
    _ ≤ ‖A (EuclideanSpace.single i 1)‖ * ‖(EuclideanSpace.single j 1 : (EuclideanSpace ℝ (Fin m)))‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖A‖ := by simpa using A.le_opNorm (EuclideanSpace.single i 1)
public def euclideanCoefficientMatrixCLM : ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  euclideanCoefficientMatrix.mkContinuous 1 (fun A => by simpa using norm_euclideanCoefficientMatrix_le A)
end Rp.Sch
end
end
section
open InnerProductSpace Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Sch
open Rp.Hld
variable {m : ℕ}
theorem toEuclideanCLM_euclideanCoefficientMatrix (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (hA : A.toLinearMap.IsSymmetric) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (euclideanCoefficientMatrix A) = A := by
  apply ContinuousLinearMap.ext
  intro x
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have hrepr := A.toLinearMap.toMatrix_mulVec_repr b b x
  have hmul : (euclideanCoefficientMatrix A).mulVec (x : Fin m → ℝ) = (A x : Fin m → ℝ) := by
    rw [euclideanCoefficientMatrix_eq_toMatrix A hA]
    exact hrepr
  ext i
  exact (congrFun (Matrix.ofLp_toEuclideanCLM (euclideanCoefficientMatrix A) x) i).trans
    (congrFun hmul i)
theorem pullback_coefficient_isSymmetric (J A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (hA : A.toLinearMap.IsSymmetric) :
    (Rp.Ell.pullbackEllipticOperator J A).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (J (A (J.adjoint x))) y = inner ℝ x (J (A (J.adjoint y)))
  rw [← J.adjoint_inner_right, ← J.adjoint_inner_left]
  exact hA _ _
end Rp.Sch
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance schauderCurvatureSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance schauderCurvatureSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance schauderCurvatureHessianGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance schauderCurvatureHessianSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem chartCurvature_lipschitz_linear
    {u : E → ℝ} {G : E → E} {S : Set E} {L N : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S)
    (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ N)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ N)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ L)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ L)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ L)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    ‖chartCurvature u G z - chartCurvature u G z'‖ ≤ (L^2 + L) * N * ‖z-z'‖ := by
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hD2G : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ G)) := hDG.fderiv_right (by norm_num)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hda (y) : DifferentiableAt ℝ (fun y => fderiv ℝ u (G y)) y :=
    (hDu.differentiable (by norm_num) (G y)).comp y (hG.differentiable (by norm_num) y)
  have hba (y) (hy : y ∈ S) : ‖fderiv ℝ (fun y => fderiv ℝ u (G y)) y‖ ≤ N*L := by
    rw [show fderiv ℝ (fun y => fderiv ℝ u (G y)) y =
        (fderiv ℝ (fderiv ℝ u) (G y)).comp (fderiv ℝ G y) from
        ((hDu.differentiable (by norm_num) (G y)).hasFDerivAt.comp y
          (hG.differentiable (by norm_num) y).hasFDerivAt).fderiv]
    have hh := (fderiv ℝ (fderiv ℝ u) (G y)).opNorm_comp_le (fderiv ℝ G y)
    rw [← norm_fderiv_gradient hu] at hh
    exact hh.trans (mul_le_mul (hu2 y hy) (hG1 y hy) (norm_nonneg _) hN)
  have ha := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y (_ : y ∈ S) => hda y) hba hS hz' hz
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y (_ : y ∈ S) => hD2G.differentiable (by norm_num) y)
    (fun y hy => (third_fderiv_norm_le_iterated y).trans (hG3 y hy)) hS hz' hz
  apply (chartCurvature_difference (hG.of_le (by norm_num)) u z z').trans
  have h1 := mul_le_mul ha ((second_fderiv_norm_le_iterated z).trans (hG2 z hz))
    (norm_nonneg _) (show 0 ≤ N*L*‖z-z'‖ by positivity)
  have h2 := mul_le_mul (hu1 z' hz') hb (norm_nonneg _) hN
  nlinarith
theorem chartCurvature_norm_linear
    {u : E → ℝ} {G : E → E} {z : E} {L N : ℝ}
    (hG : ContDiffAt ℝ 2 G z) (hN : 0 ≤ N)
    (hu1 : ‖fderiv ℝ u (G z)‖ ≤ N) (hG2 : ‖iteratedFDeriv ℝ 2 G z‖ ≤ L) :
    ‖chartCurvature u G z‖ ≤ L*N := by
  exact (hessian_linear_comp_norm _ hG).trans
    ((mul_le_mul hu1 hG2 (norm_nonneg _) hN).trans_eq (mul_comm _ _))
end Rp.Ell
end
end
section
noncomputable section
open Set Metric
open scoped Topology
namespace Rp.Nl
open Rp.Hld Rp.Sch
theorem holder_of_support_separated
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (x₀ : E) {r R α C M : ℝ}
    (hrR : r < R) (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hs : ∀ x, x ∉ closedBall x₀ r → f x = 0)
    (hb : ∀ x, ‖f x‖ ≤ M)
    (hh : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α) :
    ∀ x y, ‖f x - f y‖ ≤ (C + 2 * M / (R - r) ^ α) * ‖x - y‖ ^ α := by
  have hgap : 0 < (R - r) ^ α := Real.rpow_pos_of_pos (sub_pos.mpr hrR) _
  have hcoef : 0 ≤ C + 2 * M / (R - r) ^ α := by positivity
  have hout (x y : E) (hx : x ∉ closedBall x₀ R) :
      ‖f x - f y‖ ≤ (C + 2 * M / (R - r) ^ α) * ‖x - y‖ ^ α := by
    have hxr : x ∉ closedBall x₀ r := fun h => hx (closedBall_subset_closedBall hrR.le h)
    rw [hs x hxr]
    by_cases hy : y ∈ closedBall x₀ r
    · have hd : R - r ≤ ‖x - y‖ := by
        have hx' : R < dist x x₀ := lt_of_not_ge hx
        have ht := dist_triangle x y x₀
        have hy' : dist y x₀ ≤ r := hy
        rw [dist_eq_norm x y] at ht
        linarith only [hx', ht, hy']
      have hp := Real.rpow_le_rpow (sub_nonneg.mpr hrR.le) hd hα
      have hratio : 2 * M ≤ (2 * M / (R - r) ^ α) * ‖x - y‖ ^ α := by
        calc
          _ = (2 * M / (R - r) ^ α) * (R - r) ^ α := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
      simp only [zero_sub, norm_neg]
      calc
        ‖f y‖ ≤ M := hb y
        _ ≤ 2 * M := by linarith only [hM]
        _ ≤ (2 * M / (R - r) ^ α) * ‖x - y‖ ^ α := hratio
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hC])
          (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [hs y hy, sub_zero, norm_zero]
      positivity
  intro x y
  by_cases hx : x ∈ closedBall x₀ R
  · by_cases hy : y ∈ closedBall x₀ R
    · exact (hh x hx y hy).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (Real.rpow_nonneg (norm_nonneg _) _))
    · simpa only [norm_sub_rev] using hout y x hy
  · exact hout x y hx
theorem exists_holder_of_support_separated
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : Continuous f) (hfc : HasCompactSupport f) (x₀ : E)
    {r R α C : ℝ} (hrR : r < R) (hα : 0 ≤ α) (hC : 0 ≤ C)
    (hs : ∀ x, x ∉ closedBall x₀ r → f x = 0)
    (hh : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α) :
    ∃ H : Rp.Hld.HolderMap E F α, ∀ x, Rp.Hld.HolderMap.value H x = f x := by
  obtain ⟨M, hb⟩ := hfc.exists_bound_of_continuous hf
  have hM : 0 ≤ M := (norm_nonneg (f 0)).trans (hb 0)
  let b := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hb
  have hh' : ∀ x y, ‖b x - b y‖ ≤ (C + 2 * M / (R - r) ^ α) * dist x y ^ α := by
    intro x y
    change ‖f x - f y‖ ≤ _
    simpa only [dist_eq_norm] using holder_of_support_separated f x₀ hrR hα hC hM hs hb hh x y
  exact ⟨Rp.Hld.HolderMap.ofBounded hα b hh', fun _ => rfl⟩
end Rp.Nl
end
end
section
noncomputable section
open Set Metric
open scoped Topology
namespace Rp.Nl
open Rp.Hld Rp.Sch
local instance cutoffFirstGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance cutoffFirstSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance cutoffSecondGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance cutoffSecondSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
public def cutoffCommutator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  u x • fderiv ℝ (fderiv ℝ χ) x +
    (fderiv ℝ χ x).smulRight (fderiv ℝ u x) +
    (fderiv ℝ u x).smulRight (fderiv ℝ χ x)
theorem cutoff_hessian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => χ y * u y)) x =
      χ x • fderiv ℝ (fderiv ℝ u) x + cutoffCommutator χ u x := by
  ext v w
  simp only [cutoffCommutator, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rw [Rp.Dir.hessian_mul hχ hu]
  ring
theorem contDiff_cutoffCommutator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (hχ : ContDiff ℝ 3 χ) (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (cutoffCommutator χ u) := by
  have hDχ : ContDiff ℝ 2 (fderiv ℝ χ) := hχ.fderiv_right (by norm_num)
  have hDDχ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ χ)) := hDχ.fderiv_right (by norm_num)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  exact (((hu.of_le (by norm_num)).smul hDDχ).add
    ((hDχ.of_le (by norm_num)).smulRight hDu)).add
    (hDu.smulRight (hDχ.of_le (by norm_num)))
theorem hasCompactSupport_cutoffCommutator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (hχc : HasCompactSupport χ) :
    HasCompactSupport (cutoffCommutator χ u) := by
  apply hχc.mono'
  intro x hx
  by_contra hnot
  apply hx
  ext v w
  have hD : fderiv ℝ χ x = 0 := fderiv_of_notMem_tsupport ℝ hnot
  have hDD : fderiv ℝ (fderiv ℝ χ) x = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun h => hnot (tsupport_fderiv_subset ℝ h))
  simp [cutoffCommutator, hD, hDD]
theorem exists_cutoff_hessian_holder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (χ u : E → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (hu : ContDiff ℝ 2 u) (x₀ : E) {r R α C : ℝ}
    (hrR : r < R) (hR : 0 ≤ R) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hs : ∀ x, x ∉ closedBall x₀ r → χ x = 0)
    (hh : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * ‖x - y‖ ^ α) :
    ∃ H : Rp.Hld.HolderMap E (E →L[ℝ] E →L[ℝ] ℝ) α,
      ∀ x, Rp.Hld.HolderMap.value H x = fderiv ℝ (fderiv ℝ (fun y => χ y * u y)) x := by
  have hDD : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hDD.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ (mem_closedBall_self hR))
  obtain ⟨K, hK, _, hKh⟩ := Rp.Sch.compact_C1_holder χ (hχ.of_le (by norm_num)) hχc hα hα1
  have hprod : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      ‖χ x • fderiv ℝ (fderiv ℝ u) x - χ y • fderiv ℝ (fderiv ℝ u) y‖ ≤
        (C + K * M) * ‖x - y‖ ^ α := by
    intro x hx y hy
    have he : χ x • fderiv ℝ (fderiv ℝ u) x - χ y • fderiv ℝ (fderiv ℝ u) y =
        χ y • (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) +
        (χ x - χ y) • fderiv ℝ (fderiv ℝ u) x := by
      simp only [smul_sub, sub_smul]
      abel
    rw [he]
    calc
      _ ≤ ‖χ y • (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)‖ +
          ‖(χ x - χ y) • fderiv ℝ (fderiv ℝ u) x‖ := norm_add_le _ _
      _ = |χ y| * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ +
          |χ x - χ y| * ‖fderiv ℝ (fderiv ℝ u) x‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (C * ‖x - y‖ ^ α) + (K * ‖x - y‖ ^ α) * M := by
        apply add_le_add
        · apply mul_le_mul _ (hh x hx y hy) (norm_nonneg _) (by norm_num)
          rw [abs_of_nonneg (hχ01 y).1]
          exact (hχ01 y).2
        · exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hKh x y) (hM x hx)
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨H, hH⟩ := exists_holder_of_support_separated
    (fun x => χ x • fderiv ℝ (fderiv ℝ u) x) (hχ.continuous.smul hDD)
    hχc.smul_right x₀ hrR hα (by positivity) (by intro x hx; rw [hs x hx, zero_smul]) hprod
  let B := Rp.Sch.compactC1Holder (cutoffCommutator χ u) (contDiff_cutoffCommutator χ u hχ hu)
    (hasCompactSupport_cutoffCommutator χ u hχc) hα hα1
  refine ⟨H + B, ?_⟩
  intro x
  change Rp.Hld.HolderMap.value H x + cutoffCommutator χ u x = _
  rw [hH x, cutoff_hessian χ u (hχ.of_le (by norm_num)) hu]
end Rp.Nl
end
end
section
open Set
open scoped Topology
noncomputable section
namespace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance localizationFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance localizationFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance localizationSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance localizationSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
public structure C2JetHolderBoundsOn (u : E → ℝ) (S : Set E) (α N : ℝ) : Prop where
  value : ∀ x ∈ S, ‖u x‖ ≤ N
  first : ∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ N
  second : ∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ N
  value_sub : ∀ x ∈ S, ∀ y ∈ S, ‖u x-u y‖ ≤ N*‖x-y‖^α
  first_sub : ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ N*‖x-y‖^α
  second_sub : ∀ x ∈ S, ∀ y ∈ S,
    ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ N*‖x-y‖^α
theorem localization_norm_smul_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : ℝ) (v w : F) :
    ‖a • v-b • w‖ ≤ ‖a‖*‖v-w‖ + ‖a-b‖*‖w‖ := by
  have he : a • v-b • w = a • (v-w)+(a-b) • w := by module
  rw [he]
  simpa only [norm_smul] using norm_add_le (a • (v-w)) ((a-b) • w)
theorem localization_norm_smulRight_sub (a b v w : E →L[ℝ] ℝ) :
    ‖a.smulRight v-b.smulRight w‖ ≤ ‖a‖*‖v-w‖ + ‖a-b‖*‖w‖ := by
  have he : a.smulRight v-b.smulRight w = a.smulRight (v-w)+(a-b).smulRight w := by
    ext x y
    simp only [add_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul]
    ring
  rw [he]
  simpa only [ContinuousLinearMap.norm_smulRight_apply] using
    norm_add_le (a.smulRight (v-w)) ((a-b).smulRight w)
theorem cutoff_hessian_bounds_on
    (η u : E → ℝ) (hη : ContDiff ℝ 2 η) (hu : ContDiff ℝ 2 u)
    {S : Set E} {α A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hηb : C2JetHolderBoundsOn η S α A) (hub : C2JetHolderBoundsOn u S α B) :
    (∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ (fun y ↦ η y*u y)) x‖ ≤ 4*A*B) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ η y*u y)) x-
        fderiv ℝ (fderiv ℝ (fun y ↦ η y*u y)) y‖ ≤ 8*A*B*‖x-y‖^α) := by
  let F₁ x := η x • fderiv ℝ (fderiv ℝ u) x
  let F₂ x := u x • fderiv ℝ (fderiv ℝ η) x
  let F₃ x := (fderiv ℝ η x).smulRight (fderiv ℝ u x)
  let F₄ x := (fderiv ℝ u x).smulRight (fderiv ℝ η x)
  have he x : fderiv ℝ (fderiv ℝ (fun y ↦ η y*u y)) x =
      F₁ x + (F₂ x+F₃ x+F₄ x) :=
    Rp.Nl.cutoff_hessian η u hη hu x
  have hnorm x (hx : x ∈ S) :
      ‖F₁ x‖ ≤ A*B ∧ ‖F₂ x‖ ≤ A*B ∧ ‖F₃ x‖ ≤ A*B ∧ ‖F₄ x‖ ≤ A*B := by
    dsimp [F₁,F₂,F₃,F₄]
    simp only [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
    refine ⟨mul_le_mul (hηb.value x hx) (hub.second x hx) (norm_nonneg _) hA,
      ?_,mul_le_mul (hηb.first x hx) (hub.first x hx) (norm_nonneg _) hA,?_⟩
    · exact (mul_le_mul (hub.value x hx) (hηb.second x hx) (norm_nonneg _) hB).trans_eq (mul_comm B A)
    · exact (mul_le_mul (hub.first x hx) (hηb.first x hx) (norm_nonneg _) hB).trans_eq (mul_comm B A)
  have hdiff x (hx : x ∈ S) y (hy : y ∈ S) :
      ‖F₁ x-F₁ y‖ ≤ 2*A*B*‖x-y‖^α ∧ ‖F₂ x-F₂ y‖ ≤ 2*A*B*‖x-y‖^α ∧
      ‖F₃ x-F₃ y‖ ≤ 2*A*B*‖x-y‖^α ∧ ‖F₄ x-F₄ y‖ ≤ 2*A*B*‖x-y‖^α := by
    have hd : 0 ≤ ‖x-y‖^α := Real.rpow_nonneg (norm_nonneg _) _
    refine ⟨?_,?_,?_,?_⟩
    · dsimp only [F₁]
      apply (localization_norm_smul_sub _ _ _ _).trans
      have h1 := mul_le_mul (hηb.value x hx) (hub.second_sub x hx y hy) (norm_nonneg _) hA
      have h2 := mul_le_mul (hηb.value_sub x hx y hy) (hub.second y hy) (norm_nonneg _) (mul_nonneg hA hd)
      nlinarith
    · dsimp only [F₂]
      apply (localization_norm_smul_sub _ _ _ _).trans
      have h1 := mul_le_mul (hub.value x hx) (hηb.second_sub x hx y hy) (norm_nonneg _) hB
      have h2 := mul_le_mul (hub.value_sub x hx y hy) (hηb.second y hy) (norm_nonneg _) (mul_nonneg hB hd)
      nlinarith
    · apply (localization_norm_smulRight_sub _ _ _ _).trans
      have h1 := mul_le_mul (hηb.first x hx) (hub.first_sub x hx y hy) (norm_nonneg _) hA
      have h2 := mul_le_mul (hηb.first_sub x hx y hy) (hub.first y hy) (norm_nonneg _) (mul_nonneg hA hd)
      nlinarith
    · apply (localization_norm_smulRight_sub _ _ _ _).trans
      have h1 := mul_le_mul (hub.first x hx) (hηb.first_sub x hx y hy) (norm_nonneg _) hB
      have h2 := mul_le_mul (hub.first_sub x hx y hy) (hηb.first y hy) (norm_nonneg _) (mul_nonneg hB hd)
      nlinarith
  constructor
  · intro x hx
    rw [he]
    have hn := hnorm x hx
    have ht := norm_add_le (F₁ x) (F₂ x+F₃ x+F₄ x)
    have ht' := norm_add_le (F₂ x+F₃ x) (F₄ x)
    have ht'' := norm_add_le (F₂ x) (F₃ x)
    linarith
  · intro x hx y hy
    rw [he,he]
    have hid : F₁ x+(F₂ x+F₃ x+F₄ x)-(F₁ y+(F₂ y+F₃ y+F₄ y)) =
        (F₁ x-F₁ y)+((F₂ x-F₂ y)+(F₃ x-F₃ y)+(F₄ x-F₄ y)) := by abel
    rw [hid]
    have hn := hdiff x hx y hy
    have ht := norm_add_le (F₁ x-F₁ y) ((F₂ x-F₂ y)+(F₃ x-F₃ y)+(F₄ x-F₄ y))
    have ht' := norm_add_le ((F₂ x-F₂ y)+(F₃ x-F₃ y)) (F₄ x-F₄ y)
    have ht'' := norm_add_le (F₂ x-F₂ y) (F₃ x-F₃ y)
    linarith
end Rp.Dir
end
end
section
open Set InnerProductSpace
noncomputable section
namespace Rp.Dir
open Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem chart_hessian_holder_bounded
    {u : E → ℝ} {G : E → E} {S : Set E} {L N D α : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S)
    (hL : 0 ≤ L) (hN : 0 ≤ N) (hD : 0 ≤ D) (hα : 0 ≤ α)
    (hscale : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ D*‖x-y‖^α)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ N)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ N)
    (huα : ∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient u) (G x)-fderiv ℝ (gradient u) (G y)‖ ≤ N*‖G x-G y‖^α)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ L)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ L)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ L) :
    (∀ x ∈ S, ‖fderiv ℝ (gradient (fun y ↦ u (G y))) x‖ ≤ (L^2+L)*N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient (fun z ↦ u (G z))) x-
        fderiv ℝ (gradient (fun z ↦ u (G z))) y‖ ≤
          (L^2*L^α+(3*L^2+L)*D)*N*‖x-y‖^α) := by
  let J := fun x ↦ (fderiv ℝ G x).adjoint
  let A := fderiv ℝ (gradient u)
  let B := fun x ↦ Rp.Ell.pullbackEllipticOperator (J x) (A (G x))
  have hJn x (hx : x ∈ S) : ‖J x‖ ≤ L := by
    simpa only [J,ContinuousLinearMap.adjoint.norm_map] using hG1 x hx
  have hJh x (hx : x ∈ S) y (hy : y ∈ S) : ‖J x-J y‖ ≤ L*‖x-y‖ := by
    change ‖(fderiv ℝ G x).adjoint-(fderiv ℝ G y).adjoint‖ ≤ _
    rw [← map_sub,ContinuousLinearMap.adjoint.norm_map]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hG.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) z)
      (fun z hz ↦ (Rp.Ell.second_fderiv_norm_le_iterated z).trans (hG2 z hz)) hS hy hx
  have hGh x (hx : x ∈ S) y (hy : y ∈ S) : ‖G x-G y‖ ≤ L*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hG.differentiable (by norm_num) z) hG1 hS hy hx
  have hBn x (hx : x ∈ S) : ‖B x‖ ≤ L^2*N := by
    apply (Rp.Ell.pullbackEllipticOperator_norm_bound _ _).trans
    exact mul_le_mul (by nlinarith [norm_nonneg (J x),hJn x hx]) (hu2 x hx)
      (norm_nonneg _) (sq_nonneg L)
  have hBh x (hx : x ∈ S) y (hy : y ∈ S) :
      ‖B x-B y‖ ≤ (L^2*L^α+2*L^2*D)*N*‖x-y‖^α := by
    have hJxy : ‖J x-J y‖ ≤ L*D*‖x-y‖^α :=
      (hJh x hx y hy).trans ((mul_le_mul_of_nonneg_left (hscale x hx y hy) hL).trans_eq (by ring))
    have hAxy : ‖A (G x)-A (G y)‖ ≤ N*L^α*‖x-y‖^α := by
      calc
        _ ≤ N*‖G x-G y‖^α := huα x hx y hy
        _ ≤ N*(L*‖x-y‖)^α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hGh x hx y hy) hα) hN
        _ = _ := by rw [Real.mul_rpow hL (norm_nonneg _)]; ring
    calc
      _ ≤ ‖J x‖^2*‖A (G x)-A (G y)‖ + ‖J x-J y‖*‖A (G y)‖*‖J x‖ +
          ‖J y‖*‖A (G y)‖*‖J x-J y‖ := Rp.Ell.pullbackEllipticOperator_variation _ _ _ _
      _ ≤ L^2*(N*L^α*‖x-y‖^α) + (L*D*‖x-y‖^α)*N*L +
          L*N*(L*D*‖x-y‖^α) := by
        gcongr
        all_goals first | exact hJn x hx | exact hJn y hy | exact hu2 y hy
      _ = _ := by ring
  have he x : fderiv ℝ (gradient (fun y ↦ u (G y))) x = B x+Rp.Ell.chartCurvature u G x := by
    simpa only [B,J,A,Rp.Ell.pullbackEllipticOperator,ContinuousLinearMap.adjoint_adjoint,
      Rp.Ell.chartCurvature] using Rp.Ell.hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt
  constructor
  · intro x hx
    rw [he]
    have hc := Rp.Ell.chartCurvature_norm_linear (hG.of_le (by norm_num)).contDiffAt hN (hu1 x hx) (hG2 x hx)
    exact (norm_add_le _ _).trans ((add_le_add (hBn x hx) hc).trans_eq (by ring))
  · intro x hx y hy
    rw [he x,he y]
    have hid : (B x+Rp.Ell.chartCurvature u G x)-(B y+Rp.Ell.chartCurvature u G y) =
        (B x-B y)+(Rp.Ell.chartCurvature u G x-Rp.Ell.chartCurvature u G y) := by abel
    rw [hid]
    have hc := Rp.Ell.chartCurvature_lipschitz_linear hu hG hS hL hN hu1 hu2 hG1 hG2 hG3 hx hy
    have hc' := hc.trans (mul_le_mul_of_nonneg_left (hscale x hx y hy)
      (show 0 ≤ (L^2+L)*N by positivity))
    exact (norm_add_le _ _).trans ((add_le_add (hBh x hx y hy) hc').trans_eq (by ring))
end Rp.Dir
end
end
section
open Set Metric
open scoped Topology ContDiff
noncomputable section
namespace Rp.Dir
open Rp.Ell Rp.Hld
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance chartJetsFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance chartJetsFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance chartJetsSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance chartJetsSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem exists_smooth_jet_holder_bounds
    (η : E → ℝ) (hη : ContDiff ℝ 3 η) {S : Set E} (hS : IsCompact S)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ C2JetHolderBoundsOn η S α A := by
  obtain ⟨A₀,hA₀,ha₀,hh₀⟩ := smooth_jet_compact_holder_bound η (hη.of_le (by norm_num)) hS hα hα1
  have hD : ContDiff ℝ 2 (fderiv ℝ η) := hη.fderiv_right (by norm_num)
  obtain ⟨A₁,hA₁,ha₁,hh₁⟩ := smooth_jet_compact_holder_bound (fderiv ℝ η)
    (hD.of_le (by norm_num)) hS hα hα1
  obtain ⟨A₂,hA₂,ha₂,hh₂⟩ := smooth_jet_compact_holder_bound (fderiv ℝ (fderiv ℝ η))
    (hD.fderiv_right (by norm_num)) hS hα hα1
  refine ⟨A₀+A₁+A₂,by positivity,?_,?_,?_,?_,?_,?_⟩
  · exact fun x hx ↦ (ha₀ x hx).trans (by linarith)
  · exact fun x hx ↦ (ha₁ x hx).trans (by linarith)
  · exact fun x hx ↦ (ha₂ x hx).trans (by linarith)
  · intro x hx y hy
    simp_rw [dist_eq_norm] at hh₀
    exact (hh₀ x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    simp_rw [dist_eq_norm] at hh₁
    exact (hh₁ x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    simp_rw [dist_eq_norm] at hh₂
    exact (hh₂ x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) _))
theorem le_bounded_rpow {d R α : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R) (hdR : d ≤ R)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) : d ≤ (1+R)*d^α := by
  have hp := Real.rpow_nonneg hd α
  by_cases hsmall : d ≤ 1
  · have hh := Real.self_le_rpow_of_le_one hd hsmall hα1
    nlinarith
  · have hh : 1 ≤ d^α := Real.one_le_rpow (by linarith) hα
    nlinarith
omit [FiniteDimensional ℝ E] in
theorem chart_first_derivative_bound {u : E → ℝ} {G : E → E}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) {x : E} {L N : ℝ}
    (hN : 0 ≤ N) (hu1 : ‖fderiv ℝ u (G x)‖ ≤ N)
    (hG1 : ‖fderiv ℝ G x‖ ≤ L) :
    ‖fderiv ℝ (fun z ↦ u (G z)) x‖ ≤ L*N := by
  have heq : fderiv ℝ (fun z ↦ u (G z)) x =
      (fderiv ℝ u (G x)).comp (fderiv ℝ G x) :=
    fderiv_comp x (hu.differentiable (by norm_num) _) (hG.differentiable (by norm_num) _)
  rw [heq]
  exact ((fderiv ℝ u (G x)).opNorm_comp_le (fderiv ℝ G x)).trans
    ((mul_le_mul hu1 hG1 (norm_nonneg _) hN).trans_eq (mul_comm _ _))
public def chartJetConstant (L D α : ℝ) : ℝ :=
  1+L+(L^2+L)+(L^2*L^α+(3*L^2+L)*D)+L*D+(L^2+L)*D
theorem chartJetConstant_pos {L D α : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) :
    0 < chartJetConstant L D α := by unfold chartJetConstant; positivity
theorem chart_jet_holder_bounds_explicit
    {u : E → ℝ} {G : E → E} (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G)
    {S : Set E} (hconv : Convex ℝ S) {L D N α : ℝ}
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hn : 0 ≤ N) (hα : 0 ≤ α)
    (hscale : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ D*‖x-y‖^α)
    (huv : ∀ x ∈ S, ‖u (G x)‖ ≤ N)
    (hu1 : ∀ x ∈ S, ‖fderiv ℝ u (G x)‖ ≤ N)
    (hu2 : ∀ x ∈ S, ‖fderiv ℝ (gradient u) (G x)‖ ≤ N)
    (huα : ∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient u) (G x)-fderiv ℝ (gradient u) (G y)‖ ≤ N*‖G x-G y‖^α)
    (hG1 : ∀ x ∈ S, ‖fderiv ℝ G x‖ ≤ L)
    (hG2 : ∀ x ∈ S, ‖iteratedFDeriv ℝ 2 G x‖ ≤ L)
    (hG3 : ∀ x ∈ S, ‖iteratedFDeriv ℝ 3 G x‖ ≤ L) :
    C2JetHolderBoundsOn (fun x ↦ u (G x)) S α (chartJetConstant L D α*N) := by
  let T := L^2+L
  let H := L^2*L^α+(3*L^2+L)*D
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let B := 1+L+T+H+L*D+T*D
  have hB : 0 < B := by dsimp [B]; positivity
  have hb₀ : 1 ≤ B := by dsimp [B]; nlinarith
  have hb₁ : L ≤ B := by dsimp [B]; nlinarith
  have hb₂ : T ≤ B := by dsimp [B]; nlinarith
  have hbH : H ≤ B := by dsimp [B]; nlinarith
  have hbD₁ : L*D ≤ B := by dsimp [B]; nlinarith
  have hbD₂ : T*D ≤ B := by dsimp [B]; nlinarith
  obtain ⟨hvn,hvh⟩ := chart_hessian_holder_bounded hu hG hconv hL hn hD hα hscale
    hu1 hu2 huα hG1 hG2 hG3
  let v := fun x ↦ u (G x)
  have hv : ContDiff ℝ 2 v := hu.comp (hG.of_le (by norm_num))
  have hv1 x (hx : x ∈ S) : ‖fderiv ℝ v x‖ ≤ L*N :=
    chart_first_derivative_bound hu hG hn (hu1 x hx) (hG1 x hx)
  have hv2 x (hx : x ∈ S) : ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ T*N := by
    rw [← Rp.Ell.norm_fderiv_gradient hv]
    exact hvn x hx
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    apply (huv x hx).trans
    change N ≤ B*N
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb₀ hn
  · exact fun x hx ↦ (hv1 x hx).trans (mul_le_mul_of_nonneg_right hb₁ hn)
  · exact fun x hx ↦ (hv2 x hx).trans (mul_le_mul_of_nonneg_right hb₂ hn)
  · intro x hx y hy
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hv.differentiable (by norm_num) z) hv1 hconv hy hx
    apply h.trans
    calc
      _ ≤ (L*N)*(D*‖x-y‖^α) := mul_le_mul_of_nonneg_left (hscale x hx y hy) (by positivity)
      _ = (L*D)*N*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbD₁ hn)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z) hv2 hconv hy hx
    apply h.trans
    calc
      _ ≤ (T*N)*(D*‖x-y‖^α) := mul_le_mul_of_nonneg_left (hscale x hx y hy) (by positivity)
      _ = (T*D)*N*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbD₂ hn)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    rw [← Rp.Ell.norm_fderiv_gradient_sub hv]
    exact (hvh x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbH hn) (Real.rpow_nonneg (norm_nonneg _) _))
theorem exists_chart_jet_holder_bound
    (G : E → E) (hG : ContDiff ℝ 3 G) {S Ω K : Set E}
    (hS : IsCompact S) (hconv : Convex ℝ S) (himage : MapsTo G S K)
    {hΩK : Ω ⊆ K} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : E → ℝ, ContDiff ℝ 2 u →
      ∀ U : Rp.Hld.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, Rp.Hld.C2Holder.value U x = u x) →
      (∀ x : K, Rp.Hld.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, Rp.Hld.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      C2JetHolderBoundsOn (fun x ↦ u (G x)) S α (B*‖U‖) := by
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  obtain ⟨L₁,hL₁⟩ := hS.exists_bound_of_continuousOn hDG.continuous.continuousOn
  obtain ⟨L₂,hL₂⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_iteratedFDeriv (by norm_num : (2 : ℕ∞ω) ≤ 3)).continuousOn
  obtain ⟨L₃,hL₃⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_iteratedFDeriv (by norm_num : (3 : ℕ∞ω) ≤ 3)).continuousOn
  let L := max L₁ 0+max L₂ 0+max L₃ 0+1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hG1 x (hx : x ∈ S) : ‖fderiv ℝ G x‖ ≤ L := (hL₁ x hx).trans (by dsimp [L]; linarith [le_max_left L₁ 0,le_max_right L₂ 0,le_max_right L₃ 0])
  have hG2 x (hx : x ∈ S) : ‖iteratedFDeriv ℝ 2 G x‖ ≤ L := (hL₂ x hx).trans (by dsimp [L]; linarith [le_max_right L₁ 0,le_max_left L₂ 0,le_max_right L₃ 0])
  have hG3 x (hx : x ∈ S) : ‖iteratedFDeriv ℝ 3 G x‖ ≤ L := (hL₃ x hx).trans (by dsimp [L]; linarith [le_max_right L₁ 0,le_max_right L₂ 0,le_max_left L₃ 0])
  obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn continuous_id.continuousOn
  let D := 1+2*max R 0
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hscale x (hx : x ∈ S) y (hy : y ∈ S) : ‖x-y‖ ≤ D*‖x-y‖^α := by
    apply le_bounded_rpow (norm_nonneg _) (by positivity) _ hα hα1
    exact (norm_sub_le x y).trans (by
      have hx' : ‖x‖ ≤ R := hR x hx
      have hy' : ‖y‖ ≤ R := hR y hy
      linarith [le_max_left R 0])
  refine ⟨chartJetConstant L D α,chartJetConstant_pos hL hD,?_⟩
  intro u hu U hU₀ hU₁ hU₂
  apply chart_jet_holder_bounds_explicit hu hG hconv hL hD (norm_nonneg U) hα hscale
  · intro x hx
    rw [← hU₀ ⟨G x,himage hx⟩]
    exact ((Rp.Hld.C2Holder.value U).norm_coe_le_norm _).trans (Rp.Hld.C2Holder.norm_value_le U)
  · intro x hx
    rw [← hU₁ ⟨G x,himage hx⟩]
    exact ((Rp.Hld.C2Holder.firstDerivative U).norm_coe_le_norm _).trans (Rp.Hld.C2Holder.norm_firstDerivative_le U)
  · intro x hx
    rw [Rp.Ell.norm_fderiv_gradient hu,← hU₂ ⟨G x,himage hx⟩]
    exact (Rp.Hld.HolderMap.norm_value_le (Rp.Hld.C2Holder.hessianCLM U) _).trans (Rp.Hld.C2Holder.norm_hessianCLM_apply_le U)
  · intro x hx y hy
    rw [Rp.Ell.norm_fderiv_gradient_sub hu,← hU₂ ⟨G x,himage hx⟩,← hU₂ ⟨G y,himage hy⟩]
    simpa only [Subtype.dist_eq,dist_eq_norm] using
      Rp.Hld.C2Holder.secondDerivative_holder U ⟨G x,himage hx⟩ ⟨G y,himage hy⟩
  · exact hG1
  · exact hG2
  · exact hG3
end Rp.Dir
end
end
section
open Set Metric
noncomputable section
namespace Rp.Dir
theorem holder_on_of_support_separated
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (T : Set E) (x₀ : E) {r R α C M : ℝ}
    (hrR : r < R) (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hs : ∀ x ∈ T, x ∉ closedBall x₀ r → f x = 0)
    (hb : ∀ x ∈ T, ‖f x‖ ≤ M)
    (hh : ∀ x ∈ T ∩ closedBall x₀ R, ∀ y ∈ T ∩ closedBall x₀ R,
      ‖f x-f y‖ ≤ C*‖x-y‖^α) :
    ∀ x ∈ T, ∀ y ∈ T,
      ‖f x-f y‖ ≤ (C+2*M/(R-r)^α)*‖x-y‖^α := by
  have hgap : 0 < (R-r)^α := Real.rpow_pos_of_pos (sub_pos.mpr hrR) _
  have hcoef : 0 ≤ C+2*M/(R-r)^α := by positivity
  have hout (x y : E) (hxT : x ∈ T) (hyT : y ∈ T) (hx : x ∉ closedBall x₀ R) :
      ‖f x-f y‖ ≤ (C+2*M/(R-r)^α)*‖x-y‖^α := by
    have hxr : x ∉ closedBall x₀ r := fun h ↦ hx (closedBall_subset_closedBall hrR.le h)
    rw [hs x hxT hxr]
    by_cases hy : y ∈ closedBall x₀ r
    · have hd : R-r ≤ ‖x-y‖ := by
        have hx' : R < dist x x₀ := lt_of_not_ge hx
        have ht := dist_triangle x y x₀
        have hy' : dist y x₀ ≤ r := hy
        rw [dist_eq_norm x y] at ht
        linarith only [hx',ht,hy']
      have hp := Real.rpow_le_rpow (sub_nonneg.mpr hrR.le) hd hα
      have hratio : 2*M ≤ (2*M/(R-r)^α)*‖x-y‖^α := by
        calc
          _ = (2*M/(R-r)^α)*(R-r)^α := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
      simp only [zero_sub,norm_neg]
      calc
        ‖f y‖ ≤ M := hb y hyT
        _ ≤ 2*M := by linarith only [hM]
        _ ≤ (2*M/(R-r)^α)*‖x-y‖^α := hratio
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hC])
          (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [hs y hyT hy,sub_zero,norm_zero]
      positivity
  intro x hxT y hyT
  by_cases hx : x ∈ closedBall x₀ R
  · by_cases hy : y ∈ closedBall x₀ R
    · exact (hh x ⟨hxT,hx⟩ y ⟨hyT,hy⟩).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          (Real.rpow_nonneg (norm_nonneg _) _))
    · simpa only [norm_sub_rev] using hout y x hyT hxT hy
  · exact hout x y hxT hyT hx
end Rp.Dir
end
end
section
noncomputable section
open Set Metric InnerProductSpace
open scoped Topology
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def normalReflection (e : E) : E ≃ₗᵢ[ℝ] E := (ℝ ∙ e)ᗮ.reflection
public def normalProjection (e x : E) : E := x - inner ℝ e x • e
omit [FiniteDimensional ℝ E] in
theorem normalReflection_apply (e x : E) (he : ‖e‖ = 1) :
    normalReflection e x = x - (2 * inner ℝ e x) • e := by
  rw [normalReflection, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, he]
  norm_num [← mul_smul, neg_sub]
  simp [two_smul, two_mul, add_smul]
omit [FiniteDimensional ℝ E] in
theorem inner_normalReflection (e x : E) (he : ‖e‖ = 1) :
    inner ℝ e (normalReflection e x) = -inner ℝ e x := by
  rw [normalReflection_apply e x he, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, he]
  ring
omit [FiniteDimensional ℝ E] in
theorem normalReflection_eq_self (e x : E) (he : ‖e‖ = 1)
    (hx : inner ℝ e x = 0) : normalReflection e x = x := by
  simp [normalReflection_apply e x he, hx]
omit [FiniteDimensional ℝ E] in
theorem inner_normalProjection (e x : E) (he : ‖e‖ = 1) :
    inner ℝ e (normalProjection e x) = 0 := by
  simp [normalProjection, inner_sub_right, inner_smul_right, he]
omit [FiniteDimensional ℝ E] in
theorem norm_sub_normalProjection (e x : E) (he : ‖e‖ = 1) :
    ‖x - normalProjection e x‖ = |inner ℝ e x| := by
  simp [normalProjection, norm_smul, he, Real.norm_eq_abs]
public def oddNormalExtension (e : E) (f : E → ℝ) (x : E) : ℝ :=
  if 0 ≤ inner ℝ e x then f x else -f (normalReflection e x)
omit [FiniteDimensional ℝ E] in
theorem halfspace_value_le_height (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {α H : ℝ} (_ : 0 ≤ H)
    (hzero : ∀ x, inner ℝ e x = 0 → f x = 0)
    (hHolder : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α)
    (x : E) (hx : 0 ≤ inner ℝ e x) : |f x| ≤ H * |inner ℝ e x| ^ α := by
  have hz := inner_normalProjection e x he
  simpa only [hzero _ hz, sub_zero, norm_sub_normalProjection e x he] using
    hHolder x hx (normalProjection e x) hz.ge
omit [FiniteDimensional ℝ E] in
theorem oddNormalExtension_abs_le_height (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {α H : ℝ} (hH : 0 ≤ H)
    (hzero : ∀ x, inner ℝ e x = 0 → f x = 0)
    (hHolder : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) (x : E) :
    |oddNormalExtension e f x| ≤ H * |inner ℝ e x| ^ α := by
  by_cases hx : 0 ≤ inner ℝ e x
  · simpa only [oddNormalExtension, if_pos hx] using halfspace_value_le_height e he f hH hzero hHolder x hx
  · have hr : 0 ≤ inner ℝ e (normalReflection e x) := by
      rw [inner_normalReflection e x he]
      linarith
    simpa only [oddNormalExtension, if_neg hx, abs_neg, inner_normalReflection e x he] using
      halfspace_value_le_height e he f hH hzero hHolder (normalReflection e x) hr
omit [FiniteDimensional ℝ E] in
theorem opposite_heights_le_dist (e : E) (he : ‖e‖ = 1) (x y : E)
    (hx : 0 ≤ inner ℝ e x) (hy : inner ℝ e y ≤ 0) :
    |inner ℝ e x| ≤ ‖x - y‖ ∧ |inner ℝ e y| ≤ ‖x - y‖ := by
  have h := abs_real_inner_le_norm e (x - y)
  rw [he, one_mul, inner_sub_right, abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))] at h
  rw [abs_of_nonneg hx, abs_of_nonpos hy]
  constructor <;> linarith
omit [FiniteDimensional ℝ E] in
theorem oddNormalExtension_holder (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hzero : ∀ x, inner ℝ e x = 0 → f x = 0)
    (hHolder : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) (x y : E) :
    |oddNormalExtension e f x - oddNormalExtension e f y| ≤ 2 * H * ‖x - y‖ ^ α := by
  have hcross (a b : E) (ha : 0 ≤ inner ℝ e a) (hb : inner ℝ e b ≤ 0) :
      |oddNormalExtension e f a - oddNormalExtension e f b| ≤ 2 * H * ‖a - b‖ ^ α := by
    obtain ⟨hax, hbx⟩ := opposite_heights_le_dist e he a b ha hb
    have ha' := (oddNormalExtension_abs_le_height e he f hH hzero hHolder a).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hax hα) hH)
    have hb' := (oddNormalExtension_abs_le_height e he f hH hzero hHolder b).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hbx hα) hH)
    have ht := abs_sub (oddNormalExtension e f a) (oddNormalExtension e f b)
    linarith
  by_cases hx : 0 ≤ inner ℝ e x <;> by_cases hy : 0 ≤ inner ℝ e y
  · simp only [oddNormalExtension, if_pos hx, if_pos hy]
    exact (hHolder x hx y hy).trans (by nlinarith [mul_nonneg hH (Real.rpow_nonneg (norm_nonneg (x-y)) α)])
  · exact hcross x y hx (le_of_lt (lt_of_not_ge hy))
  · simpa only [abs_sub_comm, norm_sub_rev] using hcross y x hy (le_of_lt (lt_of_not_ge hx))
  · have hrx : 0 ≤ inner ℝ e (normalReflection e x) := by rw [inner_normalReflection e x he]; linarith
    have hry : 0 ≤ inner ℝ e (normalReflection e y) := by rw [inner_normalReflection e y he]; linarith
    have hh := hHolder (normalReflection e x) hrx (normalReflection e y) hry
    rw [← map_sub, (normalReflection e).norm_map] at hh
    simp only [oddNormalExtension, if_neg hx, if_neg hy, neg_sub_neg, abs_sub_comm]
    exact hh.trans (by nlinarith [mul_nonneg hH (Real.rpow_nonneg (norm_nonneg (x-y)) α)])
end Rp.Sch
end
end
section
noncomputable section
open Set
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem hasCompactSupport_oddNormalExtension (e : E) (u : E → ℝ)
    (hu : HasCompactSupport u) : HasCompactSupport (oddNormalExtension e u) := by
  have hr : HasCompactSupport (u ∘ normalReflection e) := hu.comp_homeomorph (normalReflection e).toHomeomorph
  apply HasCompactSupport.intro' (hu.union hr) ((isClosed_tsupport u).union (isClosed_tsupport (u ∘ normalReflection e)))
  intro x hx
  have hx₁ : x ∉ tsupport u := fun h => hx (Or.inl h)
  have hx₂ : x ∉ tsupport (u ∘ normalReflection e) := fun h => hx (Or.inr h)
  have hu₁ := image_eq_zero_of_notMem_tsupport hx₁
  have hu₂ := image_eq_zero_of_notMem_tsupport hx₂
  simp only [Function.comp_apply] at hu₂
  simp [oddNormalExtension, hu₁, hu₂]
end Rp.Sch
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem flat_boundary_fderiv_eq_normal {u : E → ℝ} {z v : E}
    (hu : DifferentiableAt ℝ u z) (hv : ‖v‖ = 1) (hz : inner ℝ v z = 0)
    (hzero : ∀ᶠ y in 𝓝 z, inner ℝ v y = 0 → u y = 0) :
    fderiv ℝ u z = (fderiv ℝ u z v) • innerSL ℝ v := by
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  ext w
  let e := w - (inner ℝ v w) • v
  have he : inner ℝ v e = 0 := by
    simp only [e, inner_sub_right, real_inner_smul_right, hvv, mul_one, sub_self]
  have hde := flat_boundary_first_jet_of_local_zero hu hv hz he hzero
  change fderiv ℝ u z (w - (inner ℝ v w) • v) = 0 at hde
  rw [map_sub, map_smul] at hde
  change fderiv ℝ u z w = fderiv ℝ u z v * inner ℝ v w
  change fderiv ℝ u z w - inner ℝ v w * fderiv ℝ u z v = 0 at hde
  nlinarith
end Rp.Ell
end
end
section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace Rp.Sch
open Rp.Ell Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem flat_boundary_hessian_zero (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (e x v w : E) (he : ‖e‖ = 1) (hx : inner ℝ e x = 0)
    (hv : inner ℝ e v = 0) (hw : inner ℝ e w = 0)
    (hzero : ∀ y, inner ℝ e y = 0 → u y = 0) :
    fderiv ℝ (fderiv ℝ u) x v w = 0 := by
  let ell : E →L[ℝ] ℝ := innerSL ℝ e
  have hell : ell ≠ 0 := by
    intro hh
    have hee := congrArg (fun L : E →L[ℝ] ℝ => L e) hh
    have hn : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
    exact one_ne_zero (hn.symm.trans (by simpa [ell] using hee))
  have hl : ∀ᶠ y in 𝓝 x, ell y = ell x → u y = 0 := by
    filter_upwards [] with y hy
    exact hzero y (hy.trans hx)
  obtain ⟨a, ha⟩ := Rp.Dir.level_set_gradient_factor
    (by simpa only [ell.hasFDerivAt.fderiv] using ell.hasStrictFDerivAt (x := x))
    (by simpa only [ell.hasFDerivAt.fderiv] using hell) (hu.differentiable (by norm_num) x) hl
  have hder : fderiv ℝ (ell : E → ℝ) = fun _ => ell := funext fun y => ell.hasFDerivAt.fderiv
  have hh := Rp.Dir.level_set_tangent_hessian (x := x) (v := v) (z := w) ell.contDiff hu
    (by simpa only [hder] using hell) hl ha
    (by rw [hder]; exact hv) (by rw [hder]; exact hw)
  simpa [hder] using hh
omit [FiniteDimensional ℝ E] in
theorem boundary_bilinear_reflection (e : E) (he : ‖e‖ = 1)
    (H : E →L[ℝ] E →L[ℝ] ℝ)
    (ht : ∀ v w, inner ℝ e v = 0 → inner ℝ e w = 0 → H v w = 0)
    (hn : H e e = 0) (v w : E) :
    H (normalReflection e v) (normalReflection e w) = -H v w := by
  have hp := ht (normalProjection e v) (normalProjection e w)
    (inner_normalProjection e v he) (inner_normalProjection e w he)
  simp only [normalProjection, map_sub, map_smul, sub_apply,
    smul_apply, smul_eq_mul, hn, mul_zero, sub_zero] at hp
  rw [normalReflection_apply e v he, normalReflection_apply e w he]
  simp only [map_sub, map_smul, sub_apply,
    smul_apply, smul_eq_mul, hn, mul_zero, sub_zero]
  nlinarith only [hp]
theorem boundary_first_reflection (u : E → ℝ) (hu : Differentiable ℝ u)
    (e x : E) (he : ‖e‖ = 1) (hx : inner ℝ e x = 0)
    (hzero : ∀ y, inner ℝ e y = 0 → u y = 0) (v : E) :
    fderiv ℝ u x (normalReflection e v) = -fderiv ℝ u x v := by
  have hf := Rp.Ell.flat_boundary_fderiv_eq_normal (hu x) he hx (Filter.Eventually.of_forall hzero)
  rw [hf]
  change (fderiv ℝ u x e) * inner ℝ e (normalReflection e v) =
    -((fderiv ℝ u x e) * inner ℝ e v)
  rw [inner_normalReflection e v he]
  ring
end Rp.Sch
end
end
section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace Rp.Sch
open Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem second_fderiv_neg_pullback (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (L : E →L[ℝ] E) (x v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => -u (L y))) x v w =
      -fderiv ℝ (fderiv ℝ u) (L x) (L v) (L w) := by
  have hfun : fderiv ℝ (fun y => -u (L y)) = fun y => -fderiv ℝ (u ∘ L) y := by
    funext y
    exact fderiv_neg
  rw [hfun]
  change fderiv ℝ (-(fderiv ℝ (u ∘ L))) x v w = _
  rw [fderiv_neg]
  change -(fderiv ℝ (fderiv ℝ (u ∘ L)) x v w) = _
  rw [Rp.Dir.second_fderiv_comp_between u hu L x v w]
theorem oddNormalExtension_jet_matching (e : E) (he : ‖e‖ = 1)
    (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, inner ℝ e x = 0 → u x = 0)
    (hnormal : ∀ x, inner ℝ e x = 0 → fderiv ℝ (fderiv ℝ u) x e e = 0) :
    (∀ x, inner ℝ e x = 0 → u x = -u (normalReflection e x)) ∧
    (∀ x, inner ℝ e x = 0 → fderiv ℝ u x = fderiv ℝ (fun y => -u (normalReflection e y)) x) ∧
    (∀ x, inner ℝ e x = 0 → fderiv ℝ (fderiv ℝ u) x =
      fderiv ℝ (fderiv ℝ (fun y => -u (normalReflection e y))) x) := by
  let R := normalReflection e
  let g := fun x => -u (R x)
  have hg : ContDiff ℝ 2 g := (hu.comp R.contDiff).neg
  have hd (x) : fderiv ℝ g x = -(fderiv ℝ u (R x)).comp R.toContinuousLinearEquiv.toContinuousLinearMap := by
    exact (((hu.differentiable (by norm_num) (R x)).hasFDerivAt.comp x
      R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).neg).fderiv
  have hv (x) (hx : inner ℝ e x = 0) : u x = g x := by
    dsimp only [g, R]
    rw [normalReflection_eq_self e x he hx, hzero x hx]
    simp
  have hfirst (x) (hx : inner ℝ e x = 0) : fderiv ℝ u x = fderiv ℝ g x := by
    rw [hd]
    ext v
    change fderiv ℝ u x v = -fderiv ℝ u (R x) (R v)
    rw [show R x = x from normalReflection_eq_self e x he hx]
    rw [boundary_first_reflection u (hu.differentiable (by norm_num)) e x he hx hzero v, neg_neg]
  have hsecond (x) (hx : inner ℝ e x = 0) :
      fderiv ℝ (fderiv ℝ u) x = fderiv ℝ (fderiv ℝ g) x := by
    ext v w
    have ht := second_fderiv_neg_pullback u hu R.toContinuousLinearEquiv.toContinuousLinearMap x v w
    change fderiv ℝ (fderiv ℝ g) x v w = _ at ht
    rw [ht]
    change fderiv ℝ (fderiv ℝ u) x v w = -fderiv ℝ (fderiv ℝ u) (R x) (R v) (R w)
    rw [show R x = x from normalReflection_eq_self e x he hx]
    rw [boundary_bilinear_reflection e he _
      (fun a b ha hb => flat_boundary_hessian_zero u hu e x a b he hx ha hb hzero)
      (hnormal x hx) v w, neg_neg]
  exact ⟨hv, hfirst, hsecond⟩
theorem contDiff_oddNormalExtension (e : E) (he : ‖e‖ = 1)
    (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, inner ℝ e x = 0 → u x = 0)
    (hnormal : ∀ x, inner ℝ e x = 0 → fderiv ℝ (fderiv ℝ u) x e e = 0) :
    ContDiff ℝ 2 (oddNormalExtension e u) := by
  obtain ⟨hv, hfirst, hsecond⟩ := oddNormalExtension_jet_matching e he u hu hzero hnormal
  exact contDiff_two_levelGlue (fun x => inner ℝ e x) (innerSL ℝ e).continuous u
    (fun x => -u (normalReflection e x)) hu (hu.comp (normalReflection e).contDiff).neg hv hfirst hsecond
theorem second_fderiv_oddNormalExtension (e : E) (he : ‖e‖ = 1)
    (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, inner ℝ e x = 0 → u x = 0)
    (hnormal : ∀ x, inner ℝ e x = 0 → fderiv ℝ (fderiv ℝ u) x e e = 0)
    (x v w : E) :
    fderiv ℝ (fderiv ℝ (oddNormalExtension e u)) x v w =
      if 0 ≤ inner ℝ e x then fderiv ℝ (fderiv ℝ u) x v w
      else -fderiv ℝ (fderiv ℝ u) (normalReflection e x) (normalReflection e v) (normalReflection e w) := by
  obtain ⟨hv, hfirst, hsecond⟩ := oddNormalExtension_jet_matching e he u hu hzero hnormal
  have hh := second_fderiv_levelGlue (fun x => inner ℝ e x) (innerSL ℝ e).continuous u
    (fun x => -u (normalReflection e x)) hu (hu.comp (normalReflection e).contDiff).neg hv hfirst hsecond x
  change fderiv ℝ (fderiv ℝ (oddNormalExtension e u)) x = _ at hh
  rw [hh]
  by_cases hx : 0 ≤ inner ℝ e x
  · simp [levelGlue, hx]
  · simp only [levelGlue, if_neg hx]
    exact second_fderiv_neg_pullback u hu (normalReflection e).toContinuousLinearEquiv.toContinuousLinearMap x v w
end Rp.Sch
end
end
section
noncomputable section
open Set InnerProductSpace Laplacian
open scoped Topology
namespace Rp.Sch
theorem normalReflection_coordinate {m : ℕ} (k j : Fin m) :
    normalReflection (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      if j = k then -EuclideanSpace.single j 1 else EuclideanSpace.single j 1 := by
  rw [normalReflection_apply _ _ (by simp)]
  by_cases hj : j = k
  · subst j
    simp only []
    simp [two_smul]
  · simp [hj, Ne.symm hj, EuclideanSpace.inner_single_left]
theorem laplacian_eq_normal_boundary {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, x k = 0 → u x = 0) (x : EuclideanSpace ℝ (Fin m)) (hx : x k = 0) :
    laplacian u x = fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) := by
  rw [laplacian_coordinate]
  apply Finset.sum_eq_single k
  · intro j _ hj
    apply flat_boundary_hessian_zero u hu (EuclideanSpace.single k 1) x _ _ (by simp)
    · simpa [EuclideanSpace.inner_single_left] using hx
    · simp [EuclideanSpace.inner_single_left, Ne.symm hj]
    · simp [EuclideanSpace.inner_single_left, Ne.symm hj]
    · intro y hy
      exact hzero y (by simpa [EuclideanSpace.inner_single_left] using hy)
  · simp
theorem contDiff_odd_of_boundary_laplacian_zero {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, x k = 0 → u x = 0)
    (hlap : ∀ x, x k = 0 → laplacian u x = 0) :
    ContDiff ℝ 2 (oddNormalExtension (EuclideanSpace.single k 1) u) := by
  apply contDiff_oddNormalExtension _ (by simp) u hu
  · intro x hx
    exact hzero x (by simpa [EuclideanSpace.inner_single_left] using hx)
  · intro x hx
    have hx' : x k = 0 := by simpa [EuclideanSpace.inner_single_left] using hx
    rw [← laplacian_eq_normal_boundary k u hu hzero x hx']
    exact hlap x hx'
theorem laplacian_oddNormalExtension {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, x k = 0 → u x = 0)
    (hlap : ∀ x, x k = 0 → laplacian u x = 0) (x : EuclideanSpace ℝ (Fin m)) :
    laplacian (oddNormalExtension (EuclideanSpace.single k 1) u) x =
      oddNormalExtension (EuclideanSpace.single k 1) (laplacian u) x := by
  let e := EuclideanSpace.single k (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hz (x) (hx : inner ℝ e x = 0) : u x = 0 :=
    hzero x (by simpa [e, EuclideanSpace.inner_single_left] using hx)
  have hn (x) (hx : inner ℝ e x = 0) : fderiv ℝ (fderiv ℝ u) x e e = 0 := by
    have hx' : x k = 0 := by simpa [e, EuclideanSpace.inner_single_left] using hx
    rw [← laplacian_eq_normal_boundary k u hu hzero x hx']
    exact hlap x hx'
  rw [laplacian_coordinate]
  change (∑ j : Fin m, fderiv ℝ (fderiv ℝ (oddNormalExtension e u)) x
    (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) = oddNormalExtension e (laplacian u) x
  simp_rw [second_fderiv_oddNormalExtension e he u hu hz hn]
  by_cases hx : 0 ≤ inner ℝ e x
  · simp only [if_pos hx, oddNormalExtension]
    rw [laplacian_coordinate]
  · simp only [if_neg hx, oddNormalExtension]
    rw [laplacian_coordinate, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [e]
    rw [normalReflection_coordinate]
    by_cases hj : j = k <;> simp [hj]
end Rp.Sch
end
end
section
noncomputable section
open Set Metric InnerProductSpace Laplacian
open scoped Topology
namespace Rp.Sch
theorem halfspace_schauder_zero_trace_forcing {m : ℕ} (hm : 3 ≤ m)
    (k : Fin m) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 u → HasCompactSupport u →
      (∀ x, x k = 0 → u x = 0) →
      (∀ x, x k = 0 → laplacian u x = 0) →
      ∀ H, 0 ≤ H →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * H * ‖x - y‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := compact_schauder_estimate_C2 hm hα hα1
  refine ⟨2 * C, by positivity, ?_⟩
  intro u hu huc hz hl H hH hh x hx y hy
  let e := EuclideanSpace.single k (1 : ℝ)
  let U := oddNormalExtension e u
  have hU : ContDiff ℝ 2 U := contDiff_odd_of_boundary_laplacian_zero k u hu hz hl
  have hUc : HasCompactSupport U := hasCompactSupport_oddNormalExtension e u huc
  have hLap (a b : EuclideanSpace ℝ (Fin m)) :
      |laplacian U a - laplacian U b| ≤ (2 * H) * ‖a - b‖ ^ α := by
    change |laplacian (oddNormalExtension (EuclideanSpace.single k 1) u) a -
      laplacian (oddNormalExtension (EuclideanSpace.single k 1) u) b| ≤ _
    rw [laplacian_oddNormalExtension k u hu hz hl, laplacian_oddNormalExtension k u hu hz hl]
    apply oddNormalExtension_holder _ (by simp) _ hα.le hH
    · intro z hz'
      exact hl z (by simpa [EuclideanSpace.inner_single_left] using hz')
    · intro a ha b hb
      exact hh a (by simpa [EuclideanSpace.inner_single_left] using ha)
        b (by simpa [EuclideanSpace.inner_single_left] using hb)
  have hnormal (z) (hz' : inner ℝ e z = 0) : fderiv ℝ (fderiv ℝ u) z e e = 0 := by
    have heq : z k = 0 := by simpa [e, EuclideanSpace.inner_single_left] using hz'
    rw [← laplacian_eq_normal_boundary k u hu hz z heq]
    exact hl z heq
  have hzero (z) (hz' : inner ℝ e z = 0) : u z = 0 :=
    hz z (by simpa [e, EuclideanSpace.inner_single_left] using hz')
  have hsame (z) (hz' : 0 ≤ z k) : fderiv ℝ (fderiv ℝ U) z = fderiv ℝ (fderiv ℝ u) z := by
    ext v w
    change fderiv ℝ (fderiv ℝ (oddNormalExtension e u)) z v w = _
    rw [second_fderiv_oddNormalExtension e (by simp [e]) u hu hzero hnormal]
    simp [e, EuclideanSpace.inner_single_left, hz']
  have h := hb U hU hUc (2 * H) (by positivity) hLap y x
  rw [hsame x hx, hsame y hy] at h
  calc
    _ ≤ C * (2 * H) * ‖x - y‖ ^ α := h
    _ = (2 * C) * H * ‖x - y‖ ^ α := by ring
end Rp.Sch
end
end
section
noncomputable section
open Set Metric
open scoped Topology
namespace Rp.Sch
theorem hessian_zero_outside_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (x : E) (hx : x ∉ tsupport u) : fderiv ℝ (fderiv ℝ u) x = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hh
  exact hx ((tsupport_fderiv_subset ℝ) ((tsupport_fderiv_subset ℝ) hh))
local instance supportFirstGroup (m : ℕ) : NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance supportFirstSpace (m : ℕ) : NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance supportSecondGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance supportSecondSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
theorem halfspace_hessian_bound_of_support {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) {R α H : ℝ} (hR : 0 ≤ R)
    (hα : 0 ≤ α) (hH : 0 ≤ H) (hs : tsupport u ⊆ closedBall 0 R)
    (hh : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α)
    (x : EuclideanSpace ℝ (Fin m)) (hx : 0 ≤ x k) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ H * (2 * R + 1) ^ α := by
  have hzero (y : EuclideanSpace ℝ (Fin m)) (hy : R < ‖y‖) : fderiv ℝ (fderiv ℝ u) y = 0 := by
    apply hessian_zero_outside_support u y
    intro ht
    have hz : ‖y‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hs ht
    linarith
  by_cases hnx : ‖x‖ ≤ R
  · let z : EuclideanSpace ℝ (Fin m) := (R + 1) • EuclideanSpace.single k 1
    have hnz : ‖z‖ = R + 1 := by simp [z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R + 1)]
    have hzk : 0 ≤ z k := by simp [z]; linarith
    have hHz : fderiv ℝ (fderiv ℝ u) z = 0 := hzero z (by rw [hnz]; linarith)
    have hdist : ‖x - z‖ ≤ 2 * R + 1 := (norm_sub_le x z).trans (by rw [hnz]; linarith)
    have hb := hh x hx z hzk
    rw [hHz, sub_zero] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist hα) hH)
  · rw [hzero x (lt_of_not_ge hnx)]
    rw [norm_zero]
    exact mul_nonneg hH (Real.rpow_nonneg (by linarith : 0 ≤ 2 * R + 1) α)
end Rp.Sch
end
end
section
open Set Metric
open scoped Topology
noncomputable section
namespace Rp.Dir
open Rp.Sch
variable {m : ℕ}
local instance uniformLinearFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance uniformLinearFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance uniformLinearSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance uniformLinearSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem localization_affine_first (v : (EuclideanSpace ℝ (Fin m)) → ℝ) (hv : ContDiff ℝ 2 v)
    (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (b x : (EuclideanSpace ℝ (Fin m))) :
    fderiv ℝ (fun z ↦ v (b+A z)) x = (fderiv ℝ v (b+A x)).comp A := by
  have ha : HasFDerivAt (fun z ↦ b+A z) A x := by
    simpa only [zero_add] using A.hasFDerivAt.const_add b
  exact ((hv.differentiable (by norm_num) _).hasFDerivAt.comp x ha).fderiv
theorem localization_affine_second_norm (v : (EuclideanSpace ℝ (Fin m)) → ℝ) (hv : ContDiff ℝ 2 v)
    (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (b x : (EuclideanSpace ℝ (Fin m))) :
    ‖fderiv ℝ (fderiv ℝ (fun z ↦ v (b+A z))) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ v) (b+A x)‖*‖A‖^2 := by
  apply Rp.Sch.bilinear_norm_le_pullback
  exact Rp.Sch.second_fderiv_comp_affine v hv A b x
theorem localization_affine_second_sub_norm (v : (EuclideanSpace ℝ (Fin m)) → ℝ) (hv : ContDiff ℝ 2 v)
    (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (b x y : (EuclideanSpace ℝ (Fin m))) :
    ‖fderiv ℝ (fderiv ℝ (fun z ↦ v (b+A z))) x-
      fderiv ℝ (fderiv ℝ (fun z ↦ v (b+A z))) y‖ ≤
      ‖fderiv ℝ (fderiv ℝ v) (b+A x)-fderiv ℝ (fderiv ℝ v) (b+A y)‖*‖A‖^2 := by
  apply Rp.Sch.bilinear_norm_le_pullback
  intro a c
  simp only [sub_apply, Rp.Sch.second_fderiv_comp_affine v hv A]
public def affineJetConstant (P α : ℝ) : ℝ :=
  1+P+P^2+P^α+P^α*P+P^α*P^2
theorem affineJetConstant_bounds {P α : ℝ} (hP : 0 ≤ P) :
    0 < affineJetConstant P α ∧ 1 ≤ affineJetConstant P α ∧
    P ≤ affineJetConstant P α ∧ P^2 ≤ affineJetConstant P α ∧
    P^α ≤ affineJetConstant P α ∧ P^α*P ≤ affineJetConstant P α ∧
    P^α*P^2 ≤ affineJetConstant P α := by
  have hpow := Real.rpow_nonneg hP α
  have hsq := sq_nonneg P
  have h1 := mul_nonneg hpow hP
  have h2 := mul_nonneg hpow hsq
  unfold affineJetConstant
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
theorem localization_affine_rpow (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (b x y : (EuclideanSpace ℝ (Fin m)))
    {P α : ℝ} (hP : 0 ≤ P) (hA : ‖A‖ ≤ P) (hα : 0 ≤ α) :
    ‖(b+A x)-(b+A y)‖^α ≤ P^α*‖x-y‖^α := by
  have he : (b+A x)-(b+A y) = A (x-y) := by rw [map_sub]; abel
  rw [he, ← Real.mul_rpow hP (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) ((A.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) hα
theorem C2JetHolderBoundsOn.affine_uniform
    {v : (EuclideanSpace ℝ (Fin m)) → ℝ} (hv : ContDiff ℝ 2 v) {S T : Set (EuclideanSpace ℝ (Fin m))} {α N P : ℝ}
    (hN : 0 ≤ N) (hP : 0 ≤ P) (hα : 0 ≤ α)
    (hb : C2JetHolderBoundsOn v S α N) (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (b : (EuclideanSpace ℝ (Fin m)))
    (hA : ‖A‖ ≤ P) (himage : MapsTo (fun z ↦ b+A z) T S) :
    C2JetHolderBoundsOn (fun z ↦ v (b+A z)) T α (affineJetConstant P α*N) := by
  obtain ⟨_,hq0,hq1,hq2,hqa,hqa1,hqa2⟩ := affineJetConstant_bounds (α := α) hP
  have hA2 : ‖A‖^2 ≤ P^2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hd x y := localization_affine_rpow A b x y hP hA hα
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    apply (hb.value _ (himage hx)).trans
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hq0 hN)
  · intro x hx
    rw [localization_affine_first v hv A]
    calc
      _ ≤ ‖fderiv ℝ v (b+A x)‖*‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ N*P := mul_le_mul (hb.first _ (himage hx)) hA (norm_nonneg _) hN
      _ = P*N := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hq1 hN
  · intro x hx
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ v) (b+A x)‖*‖A‖^2 := localization_affine_second_norm v hv A b x
      _ ≤ N*P^2 := mul_le_mul (hb.second _ (himage hx)) hA2 (sq_nonneg _) hN
      _ = P^2*N := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hq2 hN
  · intro x hx y hy
    calc
      _ ≤ N*‖(b+A x)-(b+A y)‖^α := hb.value_sub _ (himage hx) _ (himage hy)
      _ ≤ N*(P^α*‖x-y‖^α) := mul_le_mul_of_nonneg_left (hd x y) hN
      _ = (P^α*N)*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqa hN)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    rw [localization_affine_first v hv A,localization_affine_first v hv A]
    have he : (fderiv ℝ v (b+A x)).comp A-(fderiv ℝ v (b+A y)).comp A =
        (fderiv ℝ v (b+A x)-fderiv ℝ v (b+A y)).comp A := by ext z; rfl
    rw [he]
    calc
      _ ≤ ‖fderiv ℝ v (b+A x)-fderiv ℝ v (b+A y)‖*‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (N*‖(b+A x)-(b+A y)‖^α)*P := mul_le_mul
        (hb.first_sub _ (himage hx) _ (himage hy)) hA (norm_nonneg _)
        (mul_nonneg hN (Real.rpow_nonneg (norm_nonneg _) _))
      _ ≤ (N*(P^α*‖x-y‖^α))*P := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hd x y) hN) hP
      _ = (P^α*P*N)*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqa1 hN)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ v) (b+A x)-fderiv ℝ (fderiv ℝ v) (b+A y)‖*‖A‖^2 :=
        localization_affine_second_sub_norm v hv A b x y
      _ ≤ (N*‖(b+A x)-(b+A y)‖^α)*P^2 := mul_le_mul
        (hb.second_sub _ (himage hx) _ (himage hy)) hA2 (sq_nonneg _)
        (mul_nonneg hN (Real.rpow_nonneg (norm_nonneg _) _))
      _ ≤ (N*(P^α*‖x-y‖^α))*P^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hd x y) hN) (sq_nonneg _)
      _ = (P^α*P^2*N)*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqa2 hN)
        (Real.rpow_nonneg (norm_nonneg _) _)
end Rp.Dir
end
end
section
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Hld
public def matrixEntryCLM {m : ℕ} (i j : Fin m) : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : (Fin m → Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
@[simp] theorem matrixEntryCLM_apply {m : ℕ} (i j : Fin m) (A : Matrix (Fin m) (Fin m) ℝ) :
    matrixEntryCLM i j A = A i j := rfl
end Rp.Sch
end
end
section
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Hld
theorem exists_small_positive_rpow_mul {α K ε ρ : ℝ}
    (hα : 0 < α) (hK : 0 ≤ K) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ r > 0, r < ρ ∧ K * r ^ α < ε := by
  obtain ⟨t, ht, hKt⟩ := exists_pos_mul_lt hε K
  let r := min ρ (t ^ α⁻¹) / 2
  have hroot : 0 < t ^ α⁻¹ := Real.rpow_pos_of_pos ht _
  have hr : 0 < r := by dsimp [r]; positivity
  have hrρ : r < ρ := by dsimp [r]; linarith [min_le_left ρ (t ^ α⁻¹)]
  have hrt : r < t ^ α⁻¹ := by dsimp [r]; linarith [min_le_right ρ (t ^ α⁻¹)]
  have hrpow : r ^ α < t := by
    have hh := Real.rpow_lt_rpow hr.le hrt hα
    rw [Real.rpow_inv_rpow ht.le hα.ne'] at hh
    exact hh
  exact ⟨r, hr, hrρ, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hrpow.le hK) (by nlinarith)⟩
end Rp.Sch
end
end
section
noncomputable section
open Set Matrix
open scoped Topology Matrix.Norms.Elementwise
namespace Rp.Sch
theorem sum_four_exchange {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ι → κ → κ → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
theorem bilinear_matrix_congruence {m : ℕ}
    (H : EuclideanHessian m) (A P : Matrix (Fin m) (Fin m) ℝ) :
    (∑ i, ∑ j, A i j * H
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single i 1))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single j 1))) =
      ∑ k, ∑ l, (P * A * P.transpose) k l *
        H (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
  have he : (∑ i, ∑ j, A i j * H
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single i 1))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single j 1))) =
      ∑ i, ∑ j, ∑ k, ∑ l, A i j * (P k i * P l j *
        H (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [euclidean_bilinear_expansion H]
    simp only [toEuclideanCLM_single, Finset.mul_sum]
  rw [he, sum_four_exchange]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring
public def matrixCongruenceCLM {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => P * A * P.transpose
    map_add' := by intro A B; simp only [Matrix.mul_add, Matrix.add_mul]
    map_smul' := by intro c A; simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
@[simp] theorem matrixCongruenceCLM_apply {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) :
    matrixCongruenceCLM P A = P * A * P.transpose := rfl
theorem nondivergence_comp_affine_matrix {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (P : Matrix (Fin m) (Fin m) ℝ) (x₀ x : EuclideanSpace ℝ (Fin m)) :
    nondivergenceOperator A (fun y => u (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P y)) x =
      ∑ k, ∑ l, (P * A x * P.transpose) k l *
        fderiv ℝ (fderiv ℝ u) (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P x)
          (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
  unfold nondivergenceOperator
  simp_rw [second_fderiv_comp_affine u hu]
  exact bilinear_matrix_congruence _ _ _
end Rp.Sch
end
end
section
noncomputable section
open Set Metric Matrix
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Hld
public def holderLinearAffinePullback {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
    (hα : 0 ≤ α) (f : Rp.Hld.HolderMap E F α) (x₀ : E) (L : E →L[ℝ] E) : Rp.Hld.HolderMap E F α := by
  let φ : C(E, E) := ⟨fun x => x₀ + L x, continuous_const.add L.continuous⟩
  let b : E →ᵇ F := (Rp.Hld.HolderMap.value f).compContinuous φ
  refine Rp.Hld.HolderMap.ofBounded hα b (C := ‖f‖ * ‖L‖ ^ α) ?_
  intro x y
  change ‖Rp.Hld.HolderMap.value f (x₀ + L x) - Rp.Hld.HolderMap.value f (x₀ + L y)‖ ≤ _
  have he : x₀ + L x - (x₀ + L y) = L (x - y) := by rw [map_sub]; abel
  have h := Rp.Hld.HolderMap.norm_sub_le f (x₀ + L x) (x₀ + L y)
  rw [dist_eq_norm, he] at h
  rw [dist_eq_norm]
  calc
    _ ≤ ‖f‖ * ‖L (x - y)‖ ^ α := h
    _ ≤ ‖f‖ * (‖L‖ * ‖x - y‖) ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (L.le_opNorm _) hα) (norm_nonneg _)
    _ = _ := by rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]; ring
@[simp] theorem holderLinearAffinePullback_value {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 ≤ α) (f : Rp.Hld.HolderMap E F α) (x₀ : E) (L : E →L[ℝ] E) (x : E) :
    Rp.Hld.HolderMap.value (holderLinearAffinePullback hα f x₀ L) x = Rp.Hld.HolderMap.value f (x₀ + L x) := rfl
theorem matrix_congruence_cancel {m : ℕ} (P Q A : Matrix (Fin m) (Fin m) ℝ)
    (hPQ : P * Q = 1) : P * (Q * A * Q.transpose) * P.transpose = A := by
  calc
    _ = (P * Q) * A * (P * Q).transpose := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = A := by rw [hPQ, Matrix.transpose_one, one_mul, mul_one]
theorem nondivergence_conjugated_affine {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (P Q : Matrix (Fin m) (Fin m) ℝ) (hPQ : P * Q = 1)
    (x₀ x : EuclideanSpace ℝ (Fin m)) :
    nondivergenceOperator
      (fun y => Q * A (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P y) * Q.transpose)
      (fun y => u (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P y)) x =
      nondivergenceOperator A u (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P x) := by
  rw [nondivergence_comp_affine_matrix _ u hu P]
  simp only [matrix_congruence_cancel P Q _ hPQ, nondivergenceOperator]
end Rp.Sch
end
end
section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace Rp.Sch
local instance boundaryMatrixGroup (m : ℕ) : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance boundaryMatrixSpace (m : ℕ) : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
local instance boundaryMatrixOperatorGroup (m : ℕ) : NormedAddCommGroup
    (Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((Fin m → Fin m → ℝ) →L[ℝ] (Fin m → Fin m → ℝ)))
theorem elementwise_norm_mul_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    ‖A * B‖ ≤ (m : ℝ) * ‖A‖ * ‖B‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k : Fin m, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin m, ‖A‖ * ‖B‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
        (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
theorem elementwise_norm_transpose_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ‖A.transpose‖ ≤ ‖A‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg A)).mpr
  intro i j
  exact Matrix.norm_entry_le_entrywise_sup_norm A
theorem norm_matrixCongruenceCLM_le {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) :
    ‖matrixCongruenceCLM P‖ ≤ (m : ℝ) ^ 2 * ‖P‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro A
  change ‖P * A * P.transpose‖ ≤ (m : ℝ) ^ 2 * ‖P‖ ^ 2 * ‖A‖
  calc
    _ ≤ (m : ℝ) * ‖P * A‖ * ‖P.transpose‖ := elementwise_norm_mul_le _ _
    _ ≤ (m : ℝ) * ((m : ℝ) * ‖P‖ * ‖A‖) * ‖P‖ := by
      gcongr
      · exact elementwise_norm_mul_le P A
      · exact elementwise_norm_transpose_le P
    _ = _ := by ring
theorem norm_matrix_of_euclideanCLM_le {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ‖(Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L‖ ≤ ‖L‖ := by
  let P := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L
  have hP : Matrix.toEuclideanCLM (𝕜 := ℝ) P = L :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply _
  apply (Matrix.norm_le_iff (norm_nonneg L)).mpr
  intro i j
  have he : P i j = L (EuclideanSpace.single j 1) i := by
    rw [← hP]
    exact (toEuclideanCLM_single P i j).symm
  change ‖P i j‖ ≤ ‖L‖
  rw [he]
  have hi := abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ)) (L (EuclideanSpace.single j 1))
  have hj := L.le_opNorm (EuclideanSpace.single j 1)
  simp only [EuclideanSpace.inner_single_left, one_mul, PiLp.norm_single, norm_one,
    map_one, one_mul, mul_one] at hi hj
  have hcoord : ‖L (EuclideanSpace.single j 1) i‖ ≤ ‖L (EuclideanSpace.single j 1)‖ := by
    simpa only [Real.norm_eq_abs] using hi
  exact hcoord.trans hj
end Rp.Sch
end
end
section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace Rp.Sch
theorem normalization_matrices_of_equiv {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin m) ℝ) (hL : linearEllipticMatrix L.toContinuousLinearMap = A) :
    ∃ P Q : Matrix (Fin m) (Fin m) ℝ,
      Matrix.toEuclideanCLM (𝕜 := ℝ) P = L.toContinuousLinearMap ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) Q = L.symm.toContinuousLinearMap ∧
      P * Q = 1 ∧ Q * P = 1 ∧ Q * A * Q.transpose = 1 ∧
      ‖P‖ ≤ ‖L.toContinuousLinearMap‖ ∧ ‖Q‖ ≤ ‖L.symm.toContinuousLinearMap‖ := by
  let P := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L.toContinuousLinearMap
  let Q := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L.symm.toContinuousLinearMap
  have hP : Matrix.toEuclideanCLM (𝕜 := ℝ) P = L.toContinuousLinearMap :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply _
  have hQ : Matrix.toEuclideanCLM (𝕜 := ℝ) Q = L.symm.toContinuousLinearMap :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply _
  have hPQ : P * Q = 1 := by
    apply (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).injective
    rw [map_mul, map_one]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) P * Matrix.toEuclideanCLM (𝕜 := ℝ) Q = 1
    rw [hP, hQ]
    apply ContinuousLinearMap.ext
    intro x
    exact L.apply_symm_apply x
  have hQP : Q * P = 1 := by
    apply (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).injective
    rw [map_mul, map_one]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) Q * Matrix.toEuclideanCLM (𝕜 := ℝ) P = 1
    rw [hP, hQ]
    apply ContinuousLinearMap.ext
    intro x
    exact L.symm_apply_apply x
  have hAeq : A = P * P.transpose := by
    rw [← hL, ← hP, linearEllipticMatrix_toEuclideanCLM]
  refine ⟨P, Q, hP, hQ, hPQ, hQP, ?_, norm_matrix_of_euclideanCLM_le _, norm_matrix_of_euclideanCLM_le _⟩
  rw [hAeq]
  calc
    _ = (Q * P) * (Q * P).transpose := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hQP, Matrix.transpose_one, mul_one]
theorem exists_boundary_normalization_matrices {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) (k : Fin m)
    {ell Λ : ℝ} (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlower : ∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖ ^ 2 ≤
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) A x))
    (hupper : ∀ x : EuclideanSpace ℝ (Fin m),
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) A x) ≤ Λ * ‖x‖ ^ 2) :
    ∃ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
      (P Q : Matrix (Fin m) (Fin m) ℝ) (c : ℝ),
      0 < c ∧ (∀ x, L x k = c * x k) ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) P = L.toContinuousLinearMap ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) Q = L.symm.toContinuousLinearMap ∧
      P * Q = 1 ∧ Q * P = 1 ∧ Q * A * Q.transpose = 1 ∧
      ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
      ‖Q‖ ≤ (Real.sqrt ell)⁻¹ := by
  obtain ⟨L, c, hc, hL, hnormal, hnorm, hinv⟩ :=
    exists_boundary_elliptic_normalization_bounded A hA k hell hΛ hlower hupper
  obtain ⟨P, Q, hP, hQ, hPQ, hQP, hQA, _, hQnorm⟩ := normalization_matrices_of_equiv L A hL
  exact ⟨L, P, Q, c, hc, hnormal, hP, hQ, hPQ, hQP, hQA, hnorm, hinv, hQnorm.trans hinv⟩
end Rp.Sch
end
end
section
noncomputable section
open Set Metric
namespace Rp.Sch
theorem halfspace_hessian_holder_of_affine {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin m)) (hx₀ : x₀ k = 0)
    {s α H N c : ℝ} (hs : 0 < s) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hN : 0 ≤ N) (hLn : ‖L.symm.toContinuousLinearMap‖ ≤ N)
    (hc : 0 < c) (hnormal : ∀ x, L x k = c * x k)
    (hh : ∀ x ∈ ball 0 s, 0 ≤ x k → ∀ y ∈ ball 0 s, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) x -
        fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) y‖ ≤ H * ‖x - y‖ ^ α) :
    ∀ x ∈ ball x₀ (s / (N + 1)), 0 ≤ x k →
      ∀ y ∈ ball x₀ (s / (N + 1)), 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
        (N ^ 2 * N ^ α) * H * ‖x - y‖ ^ α := by
  let v := fun z => u (x₀ + L z)
  let inv := fun z => L.symm (z - x₀)
  have hpoint (z : EuclideanSpace ℝ (Fin m)) : x₀ + L (inv z) = z := by
    dsimp only [inv]
    rw [L.apply_symm_apply]
    abel
  have hinv (z) (hz : z ∈ ball x₀ (s / (N + 1))) : inv z ∈ ball 0 s := by
    change ‖inv z - 0‖ < s
    rw [sub_zero]
    have hz' : ‖z - x₀‖ < s / (N + 1) := by simpa only [mem_ball, dist_eq_norm] using hz
    calc
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖z - x₀‖ := L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ N * ‖z - x₀‖ := mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
      _ ≤ (N + 1) * ‖z - x₀‖ := by nlinarith [norm_nonneg (z - x₀)]
      _ < (N + 1) * (s / (N + 1)) := mul_lt_mul_of_pos_left hz' (by positivity)
      _ = s := by field_simp
  have hinvHalf (z) (hz : 0 ≤ z k) : 0 ≤ (inv z) k := by
    have heq := hnormal (inv z)
    change (L (L.symm (z - x₀))) k = c * (inv z) k at heq
    rw [L.apply_symm_apply] at heq
    have hck : 0 ≤ c * (inv z) k := by simpa [← heq, hx₀] using hz
    exact nonneg_of_mul_nonneg_right hck hc
  have hD (z a b : EuclideanSpace ℝ (Fin m)) :
      fderiv ℝ (fderiv ℝ v) (inv z) (L.symm a) (L.symm b) =
        fderiv ℝ (fderiv ℝ u) z a b := by
    have h := second_fderiv_comp_affine u hu L.toContinuousLinearMap x₀ (inv z) (L.symm a) (L.symm b)
    change fderiv ℝ (fderiv ℝ v) (inv z) (L.symm a) (L.symm b) =
      fderiv ℝ (fderiv ℝ u) (x₀ + L (inv z)) (L (L.symm a)) (L (L.symm b)) at h
    simpa only [hpoint, L.apply_symm_apply] using h
  intro x hx hxk y hy hyk
  have hnorm := bilinear_norm_le_pullback
    (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)
    (fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)) L.symm.toContinuousLinearMap (by
      intro a b
      simp only [sub_apply, ContinuousLinearEquiv.coe_coe, hD])
  have hdist : ‖inv x - inv y‖ ≤ N * ‖x - y‖ := by
    have he : inv x - inv y = L.symm (x - y) := by
      dsimp only [inv]
      rw [← map_sub]
      congr 1
      abel
    rw [he]
    exact (L.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hLn (norm_nonneg _))
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)‖ *
        ‖L.symm.toContinuousLinearMap‖ ^ 2 := hnorm
    _ ≤ (H * ‖inv x - inv y‖ ^ α) * N ^ 2 := by
      apply mul_le_mul (hh _ (hinv x hx) (hinvHalf x hxk) _ (hinv y hy) (hinvHalf y hyk))
      · exact pow_le_pow_left₀ (norm_nonneg _) hLn 2
      · positivity
      · positivity
    _ ≤ (H * (N * ‖x - y‖) ^ α) * N ^ 2 := by
      gcongr
    _ = _ := by rw [Real.mul_rpow hN (norm_nonneg _)]; ring
end Rp.Sch
end
end
section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace Rp.Sch
theorem tsupport_radialCutoff_subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 < r) : tsupport (radialCutoff (E := E) r) ⊆ closedBall 0 (2 * r) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  simp only [mem_closedBall, dist_zero_right]
  by_contra hn
  exact hx (radialCutoff_zero hr (le_of_lt (lt_of_not_ge hn)))
public def scaledLinearEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃L[ℝ] E) {r : ℝ} (hr : r ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse
    (r • L.toContinuousLinearMap) (r⁻¹ • L.symm.toContinuousLinearMap)
    (fun y => by simp [map_smul, smul_smul, hr])
    (fun y => by simp [map_smul, smul_smul, hr])
@[simp] theorem scaledLinearEquiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃L[ℝ] E) {r : ℝ} (hr : r ≠ 0) (x) : scaledLinearEquiv L hr x = L (r • x) := by
  change r • L x = L (r • x)
  rw [map_smul]
theorem norm_scaledLinearEquiv_inv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃L[ℝ] E) {r N : ℝ} (hr : 0 < r) (hN : ‖L.symm.toContinuousLinearMap‖ ≤ N) :
    ‖(scaledLinearEquiv L hr.ne').symm.toContinuousLinearMap‖ ≤ r⁻¹ * N := by
  change ‖r⁻¹ • L.symm.toContinuousLinearMap‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  exact mul_le_mul_of_nonneg_left hN (inv_nonneg.mpr hr.le)
theorem norm_scaledLinearEquiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃L[ℝ] E) {r N : ℝ} (hr : 0 < r) (hN : ‖L.toContinuousLinearMap‖ ≤ N) :
    ‖(scaledLinearEquiv L hr.ne').toContinuousLinearMap‖ ≤ r * N := by
  change ‖r • L.toContinuousLinearMap‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left hN hr.le
theorem scaled_boundary_affine_mem_ball {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin m)) {r N ρ : ℝ}
    (hr : 0 < r) (hN : 0 ≤ N) (hLn : ‖L.toContinuousLinearMap‖ ≤ N)
    (hrρ : r < ρ / (N + 1)) (x : EuclideanSpace ℝ (Fin m)) (hx : ‖x‖ ≤ 1) :
    x₀ + L (r • x) ∈ ball x₀ ρ := by
  change ‖x₀ + L (r • x) - x₀‖ < ρ
  rw [add_sub_cancel_left]
  have hbound : r * (N + 1) < ρ := (lt_div_iff₀ (by positivity)).mp hrρ
  calc
    _ ≤ ‖L.toContinuousLinearMap‖ * ‖r • x‖ := L.toContinuousLinearMap.le_opNorm _
    _ ≤ N * r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      calc
        _ ≤ N * (r * 1) := by gcongr
        _ = _ := by ring
    _ < ρ := by nlinarith
theorem scaled_boundary_affine_coordinate {m : ℕ} (k : Fin m)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin m)) (hx₀ : x₀ k = 0) {r c : ℝ}
    (hnormal : ∀ x, L x k = c * x k) (x : EuclideanSpace ℝ (Fin m)) :
    (x₀ + L (r • x)) k = (r * c) * x k := by
  simp only [PiLp.add_apply, hnormal, hx₀, zero_add, PiLp.smul_apply, smul_eq_mul]
  ring
theorem hessian_radialCutoff_mul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E → ℝ) {r : ℝ} (hr : 0 < r) (x : E) (hx : ‖x‖ < r) :
    fderiv ℝ (fderiv ℝ (fun y => radialCutoff r y * u y)) x = fderiv ℝ (fderiv ℝ u) x := by
  have he : (fun y => radialCutoff r y * u y) =ᶠ[𝓝 x] u := by
    have hb : ∀ᶠ y in 𝓝 x, y ∈ ball 0 r := isOpen_ball.mem_nhds (by simpa using hx)
    filter_upwards [hb] with y hy
    rw [radialCutoff_one hr (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy)), one_mul]
  exact ((he.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).eq_of_nhds
end Rp.Sch
end
end
section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace Rp.Nl
open Rp.Sch Rp.Hld
theorem norm_holderLinearAffinePullback_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 ≤ α) (f : Rp.Hld.HolderMap E F α) (x₀ : E) (L : E →L[ℝ] E) :
    ‖Rp.Sch.holderLinearAffinePullback hα f x₀ L‖ ≤ (1 + ‖L‖ ^ α) * ‖f‖ := by
  apply Rp.Hld.HolderMap.norm_le_of_bounds hα (by positivity)
  · intro x
    exact (Rp.Hld.HolderMap.norm_value_le f (x₀ + L x)).trans (by
      nlinarith only [norm_nonneg f, mul_nonneg (Real.rpow_nonneg (norm_nonneg L) α) (norm_nonneg f)])
  · intro x y
    have he : x₀ + L x - (x₀ + L y) = L (x - y) := by rw [map_sub]; abel
    have hh := Rp.Hld.HolderMap.norm_sub_le f (x₀ + L x) (x₀ + L y)
    rw [dist_eq_norm, he] at hh
    have hb := Real.rpow_le_rpow (norm_nonneg _) (L.le_opNorm (x - y)) hα
    rw [Real.mul_rpow (norm_nonneg L) (norm_nonneg (x - y))] at hb
    change ‖Rp.Hld.HolderMap.value f (x₀ + L x) - Rp.Hld.HolderMap.value f (x₀ + L y)‖ ≤ _
    rw [dist_eq_norm]
    apply hh.trans
    apply (mul_le_mul_of_nonneg_left hb (norm_nonneg f)).trans
    nlinarith only [mul_nonneg (norm_nonneg f) (Real.rpow_nonneg (norm_nonneg (x - y)) α)]
theorem fderiv_linearAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : Differentiable ℝ u) (x₀ x : E) (L : E →L[ℝ] E) :
    fderiv ℝ (fun y => u (x₀ + L y)) x = (fderiv ℝ u (x₀ + L x)).comp L := by
  have hd : HasFDerivAt (fun y : E => x₀ + L y) L x := by
    simpa only [zero_add] using (L.hasFDerivAt (x := x)).const_add x₀
  simpa only [Function.comp_def] using ((hu _).hasFDerivAt.comp x hd).fderiv
end Rp.Nl
end
end
section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Hld
public def normalizedHolderCoefficient {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x₀ : EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : Matrix (Fin m) (Fin m) ℝ) :
    Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α :=
  Rp.Hld.HolderMap.map (matrixCongruenceCLM Q) (holderLinearAffinePullback hα A x₀ L)
@[simp] theorem normalizedHolderCoefficient_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x₀ : EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    Rp.Hld.HolderMap.value (normalizedHolderCoefficient hα A x₀ L Q) x =
      Q * Rp.Hld.HolderMap.value A (x₀+L x) * Q.transpose := rfl
theorem norm_normalizedHolderCoefficient_le {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x₀ : EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : Matrix (Fin m) (Fin m) ℝ) :
    ‖normalizedHolderCoefficient hα A x₀ L Q‖ ≤
      ((m : ℝ)^2*‖Q‖^2*(1+‖L‖^α))*‖A‖ := by
  apply (Rp.Hld.HolderMap.norm_map_le (matrixCongruenceCLM Q) _).trans
  have hm := norm_matrixCongruenceCLM_le Q
  have ha := Rp.Nl.norm_holderLinearAffinePullback_le hα A x₀ L
  exact (mul_le_mul hm ha (norm_nonneg _) (by positivity)).trans_eq (by ring)
end Rp.Sch
end
end
section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Hld
theorem exists_boundary_normalized_holder_field {m : ℕ} {α ell Λ N : ℝ}
    (hα : 0 ≤ α) (hell : 0 < ell) (hΛ : 0 ≤ Λ) (_ : 0 ≤ N)
    (A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hAn : ‖A‖ ≤ N) (x₀ : EuclideanSpace ℝ (Fin m)) (k : Fin m)
    (hA : (Rp.Hld.HolderMap.value A x₀).PosDef)
    (hlower : ∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖ ^ 2 ≤
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (Rp.Hld.HolderMap.value A x₀) x))
    (hupper : ∀ x : EuclideanSpace ℝ (Fin m),
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (Rp.Hld.HolderMap.value A x₀) x) ≤ Λ * ‖x‖ ^ 2) :
    ∃ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
      (Q : Matrix (Fin m) (Fin m) ℝ) (c : ℝ),
      0 < c ∧ (∀ x, L x k = c * x k) ∧
      ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
      Rp.Hld.HolderMap.value (normalizedHolderCoefficient hα A x₀ L.toContinuousLinearMap Q) 0 = 1 ∧
      ‖normalizedHolderCoefficient hα A x₀ L.toContinuousLinearMap Q‖ ≤
        ((m : ℝ)^2 * ((Real.sqrt ell)⁻¹)^2 * (1 + (Real.sqrt Λ)^α)) * N ∧
      (∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → ∀ x,
        nondivergenceOperator (Rp.Hld.HolderMap.value (normalizedHolderCoefficient hα A x₀ L.toContinuousLinearMap Q))
          (fun y => u (x₀ + L y)) x = nondivergenceOperator (Rp.Hld.HolderMap.value A) u (x₀ + L x)) := by
  obtain ⟨L, P, Q, c, hc, hnormal, hP, hQ, hPQ, hQP, hQA, hLn, hLin, hQn⟩ :=
    exists_boundary_normalization_matrices (Rp.Hld.HolderMap.value A x₀) hA k hell hΛ hlower hupper
  refine ⟨L, Q, c, hc, hnormal, hLn, hLin, ?_, ?_, ?_⟩
  · simpa only [normalizedHolderCoefficient_value, map_zero, add_zero] using hQA
  · apply (norm_normalizedHolderCoefficient_le hα A x₀ L.toContinuousLinearMap Q).trans
    gcongr
  · intro u hu x
    have heq := nondivergence_conjugated_affine (Rp.Hld.HolderMap.value A) u hu P Q hPQ x₀ x
    have hLfun : (fun y => x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P y) = (fun y => x₀ + L y) := by
      rw [hP]
      rfl
    change nondivergenceOperator (fun y => Q * Rp.Hld.HolderMap.value A (x₀ + L y) * Q.transpose)
      (fun y => u (x₀ + L y)) x = _
    simpa only [hLfun, hP, ContinuousLinearEquiv.coe_coe, normalizedHolderCoefficient_value] using heq
end Rp.Sch
end
end
section
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Hld
theorem exists_uniform_small_localized_difference
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α N ε ρ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hN : 0 ≤ N)
    (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ r > 0, r < ρ ∧ ∀ (f : Rp.Hld.HolderMap E F α), ‖f‖ ≤ N → ∀ x₀ : E,
      ∃ B : Rp.Hld.HolderMap E F α,
        (∀ x, Rp.Hld.HolderMap.value B x = radialCutoff 1 x •
          dilatedDifference (Rp.Hld.HolderMap.value f) x₀ r x) ∧
        ‖B‖ < ε ∧ (∀ x, x ∉ closedBall 0 2 → Rp.Hld.HolderMap.value B x = 0) := by
  obtain ⟨C, hC, hb⟩ := exists_localized_difference_holder (E := E) (F := F) hα.le hα1.le
  obtain ⟨r, hr, hrρ, hsmall⟩ := exists_small_positive_rpow_mul hα
    (mul_nonneg hC.le hN) hε hρ
  refine ⟨r, hr, hrρ, ?_⟩
  intro f hf x₀
  obtain ⟨B, hval, hn, hs⟩ := hb f x₀ r hr.le
  refine ⟨B, hval, hn.trans_lt ?_, hs⟩
  have hbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hC.le)
    (Real.rpow_nonneg hr.le α)
  exact hbound.trans_lt (by simpa only [mul_assoc] using hsmall)
theorem exists_uniform_halfspace_freezing {m : ℕ} {α N ε ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hN : 0 ≤ N) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ r > 0, r < ρ ∧
      ∀ A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
        ‖A‖ ≤ N → Rp.Hld.HolderMap.value A 0 = 1 →
        ∃ B : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
          ‖B‖ < ε ∧
          (∀ x, ‖x‖ ≤ 1 → 1 - Rp.Hld.HolderMap.value B x = Rp.Hld.HolderMap.value A (r • x)) ∧
          (∀ x, x ∉ closedBall 0 2 → Rp.Hld.HolderMap.value B x = 0) := by
  obtain ⟨r, hr, hrρ, hB⟩ := exists_uniform_small_localized_difference
    (E := EuclideanSpace ℝ (Fin m)) (F := Matrix (Fin m) (Fin m) ℝ) hα hα1 hN hε hρ
  refine ⟨r, hr, hrρ, ?_⟩
  intro A hA hA0
  obtain ⟨B, hval, hn, hs⟩ := hB A hA 0
  refine ⟨B, hn, ?_, hs⟩
  intro x hx
  rw [hval, radialCutoff_one zero_lt_one hx, one_smul]
  simp only [dilatedDifference, hA0, zero_add, sub_sub_cancel]
end Rp.Sch
end
end
section
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Hld
theorem exists_uniform_absorbable_halfspace_freezing {m : ℕ} {α N P ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hN : 0 ≤ N) (hP : 0 ≤ P) (hρ : 0 < ρ) :
    ∃ r > 0, r < ρ ∧
      ∀ A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
        ‖A‖ ≤ N → Rp.Hld.HolderMap.value A 0 = 1 →
        ∃ B : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
          ‖B‖ ≤ 1 ∧ P * (m : ℝ) * m * ‖B‖ * (1 + (3 : ℝ)^α) ≤ 1 / 2 ∧
          (∀ x, ‖x‖ ≤ 1 → 1 - Rp.Hld.HolderMap.value B x = Rp.Hld.HolderMap.value A (r • x)) ∧
          (∀ x, x ∉ closedBall 0 2 → Rp.Hld.HolderMap.value B x = 0) := by
  let D := P * (m : ℝ) * m * (1 + (3 : ℝ)^α)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let ε := 1 / (2 * (D + 1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hεone : ε ≤ 1 := by
    dsimp only [ε]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hDε : D * ε ≤ 1 / 2 := by
    change D * (1 / (2 * (D + 1))) ≤ 1 / 2
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  obtain ⟨r, hr, hrρ, hb⟩ := exists_uniform_halfspace_freezing hα hα1 hN hε hρ
  refine ⟨r, hr, hrρ, ?_⟩
  intro A hA hA0
  obtain ⟨B, hBn, hBval, hBs⟩ := hb A hA hA0
  refine ⟨B, hBn.le.trans hεone, ?_, hBval, hBs⟩
  calc
    _ = D * ‖B‖ := by dsimp only [D]; ring
    _ ≤ D * ε := mul_le_mul_of_nonneg_left hBn.le hD
    _ ≤ 1 / 2 := hDε
end Rp.Sch
end
end
section
noncomputable section
open Set Metric Matrix
open scoped Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Hld
theorem nondivergenceOperator_congr_at {m : ℕ}
    (A B : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x) (h : A x = B x) :
    nondivergenceOperator A u x = nondivergenceOperator B u x := by
  simp only [nondivergenceOperator, h]
public structure BoundaryFrozenData {m : ℕ} {α : ℝ}
    (A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x₀ : EuclideanSpace ℝ (Fin m)) (k : Fin m) (r P ell Λ : ℝ) where
  L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)
  B : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α
  c : ℝ
  c_pos : 0 < c
  normal : ∀ x, L x k = c * x k
  norm_L : ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ
  norm_inv : ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹
  norm_B : ‖B‖ ≤ 1
  small_B : P * (m : ℝ) * m * ‖B‖ * (1 + (3 : ℝ)^α) ≤ 1 / 2
  support_B : ∀ x, x ∉ closedBall 0 2 → Rp.Hld.HolderMap.value B x = 0
  equation : ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u →
    ∀ x, ‖x‖ ≤ 1 →
      nondivergenceOperator (fun y => 1 - Rp.Hld.HolderMap.value B y)
        (fun y => u (x₀ + L (r • y))) x =
      r^2 * nondivergenceOperator (Rp.Hld.HolderMap.value A) u (x₀ + L (r • x))
theorem exists_uniform_boundary_frozen_data {m : ℕ} {α ell Λ N P ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hN : 0 ≤ N) (hP : 0 ≤ P) (hρ : 0 < ρ) :
    ∃ r > 0, r < ρ ∧
      ∀ (A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α),
      ‖A‖ ≤ N → ∀ (x₀ : EuclideanSpace ℝ (Fin m)) (k : Fin m),
      (Rp.Hld.HolderMap.value A x₀).PosDef →
      (∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖^2 ≤
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (Rp.Hld.HolderMap.value A x₀) x)) →
      (∀ x : EuclideanSpace ℝ (Fin m),
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (Rp.Hld.HolderMap.value A x₀) x) ≤ Λ * ‖x‖^2) →
      Nonempty (BoundaryFrozenData A x₀ k r P ell Λ) := by
  let N' := ((m : ℝ)^2 * ((Real.sqrt ell)⁻¹)^2 * (1 + (Real.sqrt Λ)^α)) * N
  have hN' : 0 ≤ N' := by dsimp only [N']; positivity
  obtain ⟨r, hr, hrρ, hfreeze⟩ := exists_uniform_absorbable_halfspace_freezing
    (m := m) hα hα1 hN' hP hρ
  refine ⟨r, hr, hrρ, ?_⟩
  intro A hAn x₀ k hA hlower hupper
  obtain ⟨L, Q, c, hc, hnormal, hLn, hLin, hzero, hnorm, heq⟩ :=
    exists_boundary_normalized_holder_field hα.le hell hΛ hN A hAn x₀ k hA hlower hupper
  let A' := normalizedHolderCoefficient hα.le A x₀ L.toContinuousLinearMap Q
  obtain ⟨B, hBn, hBsmall, hBval, hBs⟩ := hfreeze A' hnorm hzero
  refine ⟨⟨L, B, c, hc, hnormal, hLn, hLin, hBn, hBsmall, hBs, ?_⟩⟩
  intro u hu x hx
  let w := fun y => u (x₀ + L y)
  have hw : ContDiff ℝ 2 w := hu.comp (contDiff_const.add L.contDiff)
  have hd := nondivergence_dilate (Rp.Hld.HolderMap.value A') w hw 0 x r
  simp only [zero_add] at hd
  calc
    _ = nondivergenceOperator (fun y => Rp.Hld.HolderMap.value A' (r • y)) (fun y => w (r • y)) x :=
      nondivergenceOperator_congr_at _ _ _ x (hBval x hx)
    _ = r^2 * nondivergenceOperator (Rp.Hld.HolderMap.value A') w (r • x) := hd
    _ = _ := by rw [heq u hu]
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace Rp.Sch
public def inwardMollifierPoint {m : ℕ} (k : Fin m) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  x + R • EuclideanSpace.single k 1
@[simp] theorem inwardMollifierPoint_coordinate {m : ℕ} (k : Fin m) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : inwardMollifierPoint k R x k = x k + R := by
  simp [inwardMollifierPoint]
theorem norm_inwardMollifierPoint_sub {m : ℕ} (k : Fin m) {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin m)) : ‖inwardMollifierPoint k R x - x‖ = R := by
  simp [inwardMollifierPoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR]
theorem halfspace_of_near_inwardMollifierPoint {m : ℕ} (k : Fin m) {R : ℝ}
    {x y : EuclideanSpace ℝ (Fin m)} (hx : 0 ≤ x k)
    (hy : ‖y - inwardMollifierPoint k R x‖ ≤ R) : 0 ≤ y k := by
  have hc := (PiLp.norm_apply_le (y - inwardMollifierPoint k R x) k).trans hy
  change ‖y k - inwardMollifierPoint k R x k‖ ≤ R at hc
  rw [inwardMollifierPoint_coordinate, Real.norm_eq_abs] at hc
  have := (abs_le.mp hc).1
  linarith
theorem halfspace_inwardMollifierPoint_sub {m : ℕ} (k : Fin m) {R : ℝ}
    {x y : EuclideanSpace ℝ (Fin m)} (hx : 0 ≤ x k) (hy : ‖y‖ ≤ R) :
    0 ≤ (inwardMollifierPoint k R x - y) k := by
  have hc := (PiLp.norm_apply_le y k).trans hy
  rw [Real.norm_eq_abs] at hc
  have := (abs_le.mp hc).2
  change 0 ≤ inwardMollifierPoint k R x k - y k
  rw [inwardMollifierPoint_coordinate]
  linarith
theorem smoothData_error_halfspace {m : ℕ} (k : Fin m)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) {H α : ℝ}
    (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hh : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → |f x - f y| ≤ H * ‖x - y‖ ^ α)
    (x : EuclideanSpace ℝ (Fin m)) (hx : 0 ≤ x k) :
    |smoothData φ f (inwardMollifierPoint k φ.rOut x) - f x| ≤ 2 * H * φ.rOut ^ α := by
  let z := inwardMollifierPoint k φ.rOut x
  have hz : 0 ≤ z k := by dsimp [z]; rw [inwardMollifierPoint_coordinate]; linarith [φ.rOut_pos]
  have herr : |smoothData φ f z - f z| ≤ H * φ.rOut ^ α := by
    have h := φ.dist_normed_convolution_le (μ := volume) hf.aestronglyMeasurable
      (x₀ := z) (ε := H * φ.rOut ^ α) (fun y hy ↦ ?_)
    · simpa only [smoothData, scalarConvolution, convolution_def, ContinuousLinearMap.lsmul_apply,
        smul_eq_mul, dist_eq_norm, Real.norm_eq_abs] using h
    · have hy' : ‖y-z‖ ≤ φ.rOut := by simpa only [mem_ball, dist_eq_norm] using hy.le
      have hyk : 0 ≤ y k := halfspace_of_near_inwardMollifierPoint k hx hy'
      rw [dist_eq_norm, Real.norm_eq_abs]
      exact (hh y hyk z hz).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hy' hα) hH)
  have hzx := hh z hz x hx
  rw [norm_inwardMollifierPoint_sub k φ.rOut_pos.le] at hzx
  have ht := abs_add_le (smoothData φ f z - f z) (f z - f x)
  rw [sub_add_sub_cancel] at ht
  exact ht.trans (by linarith)
theorem mollifier_hessian_bound_halfspace {m : ℕ} (k : Fin m)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    {M : ℝ} (_ : 0 ≤ M) (hbound : ∀ x, 0 ≤ x k → |u x| ≤ M)
    (x v w : EuclideanSpace ℝ (Fin m)) (hx : 0 ≤ x k) :
    |fderiv ℝ (fderiv ℝ (smoothData φ u)) (inwardMollifierPoint k φ.rOut x) v w| ≤
      M * ∫ y, |fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v| := by
  rw [smoothData_hessian_kernel φ u hu huc, ← Real.norm_eq_abs]
  have hb : ∀ᵐ y, ‖fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v *
      u (inwardMollifierPoint k φ.rOut x - y)‖ ≤
      M * |fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v| := by
    filter_upwards with y
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) φ.rOut
    · have hyn : ‖y‖ ≤ φ.rOut := by simpa only [mem_closedBall, dist_zero_right] using hy
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hbound _ (halfspace_inwardMollifierPoint_sub k hx hyn)) (abs_nonneg _)
    · have hy' : y ∉ tsupport (fderiv ℝ (φ.normed volume)) := by
        intro h
        apply hy
        rw [← φ.tsupport_normed_eq (μ := volume)]
        exact tsupport_fderiv_subset ℝ h
      rw [fderiv_of_notMem_tsupport ℝ hy']
      simp
  have hi := (mollifier_hessian_integrable φ w v).norm.const_mul M
  have hi' : Integrable (fun y ↦ M * |fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v|) := by
    simpa only [Real.norm_eq_abs] using hi
  have h := norm_integral_le_of_norm_le hi' hb
  simpa only [integral_const_mul, Real.norm_eq_abs] using h
theorem halfspace_hessian_interpolation_mollifier {m : ℕ} (k : Fin m)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m))) {α : ℝ} (hα : 0 ≤ α) :
    ∃ B ≥ 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      ∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤
        2 * (m : ℝ) * m * φ.rOut ^ α * H + B * M := by
  let B : ℝ := ∑ i : Fin m, ∑ j : Fin m, ∫ y,
    |fderiv ℝ (fderiv ℝ (φ.normed volume)) y (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))|
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ integral_nonneg fun y ↦ abs_nonneg _
  refine ⟨B, hB, ?_⟩
  intro u hu huc H M hH hM hbound hh x hx
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hentry (i j : Fin m) : |fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤ 2 * H * φ.rOut ^ α +
      M * ∫ y, |fderiv ℝ (fderiv ℝ (φ.normed volume)) y
        (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))| := by
    let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
    let w : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j (1 : ℝ)
    have hh' : ∀ a, 0 ≤ a k → ∀ b, 0 ≤ b k →
        |fderiv ℝ (fderiv ℝ u) a v w - fderiv ℝ (fderiv ℝ u) b v w| ≤ H * ‖a-b‖ ^ α := by
      intro a ha b hb
      exact (euclidean_bilinear_entry_le_norm (fderiv ℝ (fderiv ℝ u) a - fderiv ℝ (fderiv ℝ u) b) i j).trans
        (hh a ha b hb)
    have he := smoothData_error_halfspace k φ (fun y ↦ fderiv ℝ (fderiv ℝ u) y v w)
      ((hD.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.clm_apply continuous_const) hH hα hh' x hx
    rw [← second_fderiv_smoothData φ u hu huc _ v w] at he
    have hb := mollifier_hessian_bound_halfspace k φ u hu huc hM hbound x v w hx
    have ht := abs_add_le
      (fderiv ℝ (fderiv ℝ u) x v w - fderiv ℝ (fderiv ℝ (smoothData φ u)) (inwardMollifierPoint k φ.rOut x) v w)
      (fderiv ℝ (fderiv ℝ (smoothData φ u)) (inwardMollifierPoint k φ.rOut x) v w)
    rw [sub_add_cancel, abs_sub_comm] at ht
    exact ht.trans (add_le_add he hb)
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, (2 * H * φ.rOut ^ α + M * ∫ y,
        |fderiv ℝ (fderiv ℝ (φ.normed volume)) y (EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ))|) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, B]
      ring
theorem halfspace_hessian_interpolation {m : ℕ} (k : Fin m) {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      ∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε * H + B * M := by
  have ht : Tendsto (fun j ↦ 2 * (m : ℝ) * m * (standardMollifier m j).rOut ^ α) atTop (𝓝 0) := by
    simpa using ((standardMollifier_radius_tendsto m).rpow_const_nhds_zero hα).const_mul (2 * (m : ℝ) * m)
  obtain ⟨j, hj⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨B, hB, hb⟩ := halfspace_hessian_interpolation_mollifier k (standardMollifier m j) hα.le
  refine ⟨B+1, by linarith, ?_⟩
  intro u hu huc H M hH hM hbound hh x hx
  exact (hb u hu huc H M hH hM hbound hh x hx).trans
    (add_le_add (mul_le_mul_of_nonneg_right hj.le hH)
      (mul_le_mul_of_nonneg_right (by linarith) hM))
end Rp.Sch
end
end
section
open Set Metric
open scoped Topology
noncomputable section
namespace Rp.Sch
theorem convex_coordinate_halfspace {m : ℕ} (k : Fin m) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin m) | 0 ≤ x k} := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ a * x k + b * y k
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
theorem halfspace_fderiv_lipschitz {m : ℕ} (k : Fin m)
    {u : EuclideanSpace ℝ (Fin m) → ℝ} (hu : ContDiff ℝ 2 u) {D : ℝ}
    (hD : ∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ D) :
    ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ D * ‖x-y‖ := by
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  intro x hx y hy
  exact (convex_coordinate_halfspace k).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hDu.differentiable one_ne_zero z) hD hy hx
theorem euclidean_linear_norm_le_of_entries {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hA : ∀ i : Fin m, |A (EuclideanSpace.single i 1)| ≤ D) : ‖A‖ ≤ (m : ℝ) * D := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv : (∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v
  have he : A v = ∑ i : Fin m, v i * A (EuclideanSpace.single i 1) := by
    calc
      A v = A (∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ)) := congrArg A hv.symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  rw [he, Real.norm_eq_abs]
  calc
    _ ≤ ∑ i : Fin m, |v i * A (EuclideanSpace.single i 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, ‖v‖ * D := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
        (hA i) (abs_nonneg _) (norm_nonneg _)
    _ = (m : ℝ) * D * ‖v‖ := by simp; ring
theorem halfspace_gradient_bound {m : ℕ} (k : Fin m)
    {u : EuclideanSpace ℝ (Fin m) → ℝ} (hu : ContDiff ℝ 2 u) {D M : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ D)
    (hbound : ∀ x, 0 ≤ x k → |u x| ≤ M) :
    ∀ x, 0 ≤ x k → ‖fderiv ℝ u x‖ ≤ (m : ℝ) * (D + 2 * M) := by
  intro x hx
  apply euclidean_linear_norm_le_of_entries _ (by positivity)
  intro i
  let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hvk : 0 ≤ v k := by simp [v, PiLp.single_apply]; split_ifs <;> norm_num
  have hline (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (x + t • v) k := by
    change 0 ≤ x k + t * v k
    exact add_nonneg hx (mul_nonneg ht hvk)
  let f : ℝ → ℝ := fun t ↦ u (x + t • v)
  have hf (t : ℝ) : HasDerivAt f (fderiv ℝ u (x + t • v) v) t := by
    have h := (hu.differentiable (by norm_num) (x + t • v)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const v).const_add x)
    simpa only [one_smul, Function.comp_def, id_eq, f] using h
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun t ↦ (hf t).continuousAt)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f
    (fun t ↦ fderiv ℝ u (x + t • v) v) (by norm_num : (0 : ℝ) < 1)
    hfc.continuousOn (fun t _ ↦ hf t)
  simp only [f, one_smul, zero_smul, add_zero, sub_zero, div_one] at he
  have hLip := halfspace_fderiv_lipschitz k hu hH x hx (x+t•v) (hline t ht.1.le)
  have hdist : ‖x - (x+t•v)‖ = t := by
    rw [norm_sub_rev]
    simp only [add_sub_cancel_left, norm_smul, hv, Real.norm_eq_abs, abs_of_pos ht.1, mul_one]
  rw [hdist] at hLip
  have hentry : |fderiv ℝ u x v - fderiv ℝ u (x+t•v) v| ≤ D := by
    have hh := (fderiv ℝ u x - fderiv ℝ u (x+t•v)).le_opNorm v
    simp only [sub_apply, Real.norm_eq_abs, hv, mul_one] at hh
    exact hh.trans (hLip.trans (by nlinarith [ht.2]))
  have hslope : |fderiv ℝ u (x+t•v) v| ≤ 2 * M := by
    rw [he]
    exact (abs_sub _ _).trans (by
      have ha := hbound (x+v) (by simpa only [one_smul] using hline 1 zero_le_one)
      have hb := hbound x hx
      linarith)
  have hh := abs_add_le (fderiv ℝ u x v - fderiv ℝ u (x+t•v) v)
    (fderiv ℝ u (x+t•v) v)
  rw [sub_add_cancel] at hh
  exact hh.trans (add_le_add hentry hslope)
theorem halfspace_holder_of_bounded_lipschitz {m : ℕ} (k : Fin m)
    {F : Type*} [NormedAddCommGroup F] (f : EuclideanSpace ℝ (Fin m) → F)
    {α U L : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hU : 0 ≤ U) (hL : 0 ≤ L)
    (hu : ∀ x, 0 ≤ x k → ‖f x‖ ≤ U)
    (hl : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → ‖f x-f y‖ ≤ L * ‖x-y‖) :
    ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → ‖f x-f y‖ ≤ (L + 2*U) * ‖x-y‖ ^ α := by
  intro x hx y hy
  by_cases hd : ‖x-y‖ ≤ 1
  · have hp := Real.self_le_rpow_of_le_one (norm_nonneg (x-y)) hd hα1
    exact (hl x hx y hy).trans ((mul_le_mul_of_nonneg_left hp hL).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)))
  · have hp : 1 ≤ ‖x-y‖ ^ α := Real.one_le_rpow (le_of_not_ge hd) hα
    have hb : ‖f x-f y‖ ≤ 2*U := (norm_sub_le _ _).trans (by linarith [hu x hx, hu y hy])
    calc
      _ ≤ 2*U := hb
      _ ≤ 2*U*‖x-y‖ ^ α := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
end Rp.Sch
end
end
section
open Set Metric
open scoped Topology
noncomputable section
namespace Rp.Sch
theorem halfspace_lower_jet_interpolation {m : ℕ} (k : Fin m) {α ε : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε * H + B * M) ∧
      (∀ x, 0 ≤ x k → ‖fderiv ℝ u x‖ ≤ ε * H + B * M) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        |u x-u y| ≤ (ε * H + B * M) * ‖x-y‖ ^ α) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ (ε * H + B * M) * ‖x-y‖ ^ α) := by
  let c : ℝ := 1 + 2 * m
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨B₀, hB₀, hinterp⟩ := halfspace_hessian_interpolation k hα (div_pos hε hc)
  let B : ℝ := c * B₀ + 4 * m + 3
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro u hu huc H M hH hM hbound hh
  let D := (ε / c) * H + B₀ * M
  let G : ℝ := m * (D + 2 * M)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hHess : ∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ D :=
    hinterp u hu huc H M hH hM hbound hh
  have hGrad : ∀ x, 0 ≤ x k → ‖fderiv ℝ u x‖ ≤ G :=
    halfspace_gradient_bound k hu hD hM hHess hbound
  have hcore : c * D = ε * H + c * B₀ * M := by
    dsimp [D]
    field_simp
  have hDle : D ≤ ε * H + B * M := by
    have hc1 : 1 ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hmul := mul_le_mul_of_nonneg_right hc1 hD
    dsimp [B]
    nlinarith
  have hGG : G ≤ ε * H + B * M := by
    have hm : (m : ℝ) ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hmul := mul_le_mul_of_nonneg_right hm hD
    dsimp [G, B]
    nlinarith
  have hFU : G + 2*M ≤ ε * H + B*M := by
    have hm : (m : ℝ) ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hmul := mul_le_mul_of_nonneg_right hm hD
    dsimp [G, B]
    nlinarith
  have hDG : D + 2*G ≤ ε * H + B*M := by
    have heq : D + 2*G = c*D + 4*m*M := by dsimp [G, c]; ring
    rw [heq, hcore]
    dsimp [B]
    nlinarith
  have hLipU : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → |u x-u y| ≤ G * ‖x-y‖ := by
    intro x hx y hy
    simpa only [Real.norm_eq_abs] using
      (convex_coordinate_halfspace k).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hu.differentiable (by norm_num) z) hGrad hy hx
  have hHolderU := halfspace_holder_of_bounded_lipschitz k u hα.le hα1 hM hG
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hbound x hx)
    (fun x hx y hy ↦ by simpa only [Real.norm_eq_abs] using hLipU x hx y hy)
  have hHolderD := halfspace_holder_of_bounded_lipschitz k (fderiv ℝ u) hα.le hα1 hG hD
    hGrad (halfspace_fderiv_lipschitz k hu hHess)
  refine ⟨fun x hx ↦ (hHess x hx).trans hDle, fun x hx ↦ (hGrad x hx).trans hGG, ?_, ?_⟩
  · intro x hx y hy
    have h := hHolderU x hx y hy
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right hFU (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    exact (hHolderD x hx y hy).trans
      (mul_le_mul_of_nonneg_right hDG (Real.rpow_nonneg (norm_nonneg _) _))
end Rp.Sch
end
end
section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace Rp.Sch
theorem norm_fderiv_le_affine {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ x : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ u x‖ ≤
      ‖fderiv ℝ (fun z => u (x₀ + L z)) (L.symm (x-x₀))‖ * ‖L.symm.toContinuousLinearMap‖ := by
  have he : (fderiv ℝ (fun z => u (x₀ + L z)) (L.symm (x-x₀))).comp L.symm.toContinuousLinearMap =
      fderiv ℝ u x := by
    have hd := Rp.Nl.fderiv_linearAffine u (hu.differentiable (by norm_num))
      x₀ (L.symm (x-x₀)) L.toContinuousLinearMap
    change fderiv ℝ (fun z => u (x₀ + L z)) (L.symm (x-x₀)) = _ at hd
    rw [hd]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      L.apply_symm_apply, add_sub_cancel]
  rw [← he]
  exact ContinuousLinearMap.opNorm_comp_le _ _
theorem norm_second_fderiv_le_affine {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ x : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) (L.symm (x-x₀))‖ * ‖L.symm.toContinuousLinearMap‖^2 := by
  apply bilinear_norm_le_pullback
  intro v w
  have hd := second_fderiv_comp_affine u hu L.toContinuousLinearMap x₀
    (L.symm (x-x₀)) (L.symm v) (L.symm w)
  simpa only [ContinuousLinearEquiv.coe_coe, L.apply_symm_apply, add_sub_cancel] using hd.symm
theorem fderiv_radialCutoff_mul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E → ℝ) {r : ℝ} (hr : 0 < r) (x : E) (hx : ‖x‖ < r) :
    fderiv ℝ (fun y => radialCutoff r y * u y) x = fderiv ℝ u x := by
  apply Filter.EventuallyEq.fderiv_eq
  have hb : ∀ᶠ y in 𝓝 x, y ∈ ball 0 r := isOpen_ball.mem_nhds (by simpa using hx)
  filter_upwards [hb] with y hy
  rw [radialCutoff_one hr (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy)), one_mul]
theorem affine_halfspace_local_lower_jets {m : ℕ} (k : Fin m) {α J ε : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hJ : 0 ≤ J) (hε : 0 < ε) :
    ∃ D > 0, ∀ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
      ‖L.symm.toContinuousLinearMap‖ ≤ J → ∀ c : ℝ, 0 < c →
      (∀ z, L z k = c * z k) →
      ∀ (x₀ : EuclideanSpace ℝ (Fin m)), x₀ k = 0 →
      ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u →
      ∀ H M, 0 ≤ H → 0 ≤ M →
      (∀ z, 0 ≤ z k → |radialCutoff (1/2) z * u (x₀ + L z)| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L z))) x -
          fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L z))) y‖ ≤ H * ‖x-y‖^α) →
      ∀ x ∈ ball x₀ ((1/4)/(J+1)), 0 ≤ x k →
        |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ ε*H+D*M ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*H+D*M := by
  let C := J^2+J+1
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨B, hB, hb⟩ := halfspace_lower_jet_interpolation k hα hα1 (div_pos hε hC)
  refine ⟨C*B, by positivity, ?_⟩
  intro L hLn c hc hnormal x₀ hx₀ u hu H M hH hM hbound hh x hx hxk
  let v := fun z => u (x₀ + L z)
  let w := fun z => radialCutoff (1/2) z * v z
  have hv : ContDiff ℝ 2 v := hu.comp (contDiff_const.add L.contDiff)
  have hw : ContDiff ℝ 2 w := ((contDiff_radialCutoff _).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).mul hv
  have hwc : HasCompactSupport w := (hasCompactSupport_radialCutoff (by norm_num)).mul_right
  obtain ⟨hess, grad, _, _⟩ := hb w hw hwc H M hH hM hbound hh
  let z := L.symm (x-x₀)
  have hpoint : x₀ + L z = x := by simp only [z, L.apply_symm_apply, add_sub_cancel]
  have hzk : 0 ≤ z k := by
    have he := hnormal z
    have he' : c * z k = x k := by
      rw [← he]
      simp only [z, L.apply_symm_apply, PiLp.sub_apply, hx₀, sub_zero]
    exact nonneg_of_mul_nonneg_right (by rw [he']; exact hxk) hc
  have hznorm : ‖z‖ < 1/4 := by
    have hxx : ‖x-x₀‖ < (1/4)/(J+1) := by simpa only [mem_ball, dist_eq_norm] using hx
    calc
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖x-x₀‖ := L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ J * ‖x-x₀‖ := mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
      _ ≤ (J+1) * ‖x-x₀‖ := by nlinarith [norm_nonneg (x-x₀)]
      _ < (J+1) * ((1/4)/(J+1)) := mul_lt_mul_of_pos_left hxx (by positivity)
      _ = 1/4 := by field_simp
  have hzh : ‖z‖ < 1/2 := by linarith
  have hvalue : w z = u x := by
    change radialCutoff (1/2) z * u (x₀ + L z) = _
    rw [radialCutoff_one (by norm_num) hzh.le, one_mul, hpoint]
  have hg := grad z hzk
  have h2 := hess z hzk
  rw [fderiv_radialCutoff_mul_eq v (by norm_num) z hzh] at hg
  rw [hessian_radialCutoff_mul_eq v (by norm_num) z hzh] at h2
  let A := (ε/C)*H+B*M
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hCJ : J ≤ C := by dsimp only [C]; nlinarith [sq_nonneg J]
  have hCJ2 : J^2 ≤ C := by dsimp only [C]; linarith
  have hCA : C*A = ε*H+(C*B)*M := by dsimp only [A]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · have hvb := hbound z hzk
    change |w z| ≤ M at hvb
    rwa [hvalue] at hvb
  · calc
      _ ≤ ‖fderiv ℝ v z‖ * ‖L.symm.toContinuousLinearMap‖ := norm_fderiv_le_affine u hu L x₀ x
      _ ≤ A * C := mul_le_mul hg (hLn.trans hCJ) (norm_nonneg _) hA
      _ = _ := by rw [mul_comm, hCA]
  · calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ v) z‖ * ‖L.symm.toContinuousLinearMap‖^2 := norm_second_fderiv_le_affine u hu L x₀ x
      _ ≤ A * C := mul_le_mul h2 ((pow_le_pow_left₀ (norm_nonneg _) hLn 2).trans hCJ2) (sq_nonneg _) hA
      _ = _ := by rw [mul_comm, hCA]
end Rp.Sch
end
end
section
noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Hld
public def cutoffFirstHolder {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ)
    (hχc : HasCompactSupport χ) (v : EuclideanSpace ℝ (Fin m)) :
    Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  compactC1Holder (fun x => fderiv ℝ χ x v)
    (((hχ.fderiv_right (m := 2) (by norm_num)).of_le (by norm_num)).clm_apply contDiff_const)
    (hχc.fderiv_apply ℝ v) hα hα1
@[simp] theorem cutoffFirstHolder_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ)
    (hχc : HasCompactSupport χ) (v x : EuclideanSpace ℝ (Fin m)) :
    Rp.Hld.HolderMap.value (cutoffFirstHolder hα hα1 χ hχ hχc v) x = fderiv ℝ χ x v := rfl
public def cutoffSecondHolder {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ)
    (hχc : HasCompactSupport χ) (v w : EuclideanSpace ℝ (Fin m)) :
    Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  compactC1Holder (fun x => fderiv ℝ (fderiv ℝ χ) x v w)
    ((((hχ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const).clm_apply contDiff_const)
    (by
      simpa only [Function.comp_def] using
        (((hχc.fderiv ℝ).fderiv_apply ℝ v).comp_left
          (g := fun l : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => l w) rfl)) hα hα1
@[simp] theorem cutoffSecondHolder_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ)
    (hχc : HasCompactSupport χ) (v w x : EuclideanSpace ℝ (Fin m)) :
    Rp.Hld.HolderMap.value (cutoffSecondHolder hα hα1 χ hχ hχc v w) x = fderiv ℝ (fderiv ℝ χ) x v w := rfl
public def holderMultiply {E : Type*} [MetricSpace E] {α : ℝ} (hα : 0 ≤ α)
    (a : Rp.Hld.HolderMap E ℝ α) : Rp.Hld.HolderMap E ℝ α →L[ℝ] Rp.Hld.HolderMap E ℝ α :=
  Rp.Hld.HolderMap.bilinearCLM hα (ContinuousLinearMap.mul ℝ ℝ) a
@[simp] theorem holderMultiply_value {E : Type*} [MetricSpace E] {α : ℝ} (hα : 0 ≤ α)
    (a b : Rp.Hld.HolderMap E ℝ α) (x : E) :
    Rp.Hld.HolderMap.value (holderMultiply hα a b) x = Rp.Hld.HolderMap.value a x * Rp.Hld.HolderMap.value b x := rfl
public def matrixEntryHolder {m : ℕ} {α : ℝ}
    (A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) (i j : Fin m) :
    Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α := Rp.Hld.HolderMap.mapCLM (matrixEntryCLM i j) A
@[simp] theorem matrixEntryHolder_value {m : ℕ} {α : ℝ}
    (A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (i j : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    Rp.Hld.HolderMap.value (matrixEntryHolder A i j) x = Rp.Hld.HolderMap.value A x i j := rfl
public def holderGradientEvaluation {m : ℕ} {α : ℝ} (v : EuclideanSpace ℝ (Fin m)) :
    Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α →L[ℝ]
      Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α := Rp.Hld.HolderMap.mapCLM (ContinuousLinearMap.apply ℝ ℝ v)
@[simp] theorem holderGradientEvaluation_value {m : ℕ} {α : ℝ}
    (v x : EuclideanSpace ℝ (Fin m))
    (U : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α) :
    Rp.Hld.HolderMap.value (holderGradientEvaluation v U) x = Rp.Hld.HolderMap.value U x v := rfl
public def cutoffValueOperator {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →L[ℝ] Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  ∑ i, ∑ j, (holderMultiply hα (matrixEntryHolder A i j)).comp
    (holderMultiply hα (cutoffSecondHolder hα hα1 χ hχ hχc (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))
public def cutoffGradientOperator {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α →L[ℝ]
      Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  ∑ i, ∑ j, (holderMultiply hα (matrixEntryHolder A i j)).comp
    ((holderMultiply hα (cutoffFirstHolder hα hα1 χ hχ hχc (EuclideanSpace.single i 1))).comp
      (holderGradientEvaluation (EuclideanSpace.single j 1)) +
    (holderMultiply hα (cutoffFirstHolder hα hα1 χ hχ hχc (EuclideanSpace.single j 1))).comp
      (holderGradientEvaluation (EuclideanSpace.single i 1)))
theorem cutoffValueOperator_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (U : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (x : EuclideanSpace ℝ (Fin m)) :
    Rp.Hld.HolderMap.value (cutoffValueOperator hα hα1 A χ hχ hχc U) x =
      ∑ i, ∑ j, Rp.Hld.HolderMap.value A x i j *
        (fderiv ℝ (fderiv ℝ χ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * Rp.Hld.HolderMap.value U x) := by
  simp [cutoffValueOperator]
theorem cutoffGradientOperator_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (V : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (x : EuclideanSpace ℝ (Fin m)) :
    Rp.Hld.HolderMap.value (cutoffGradientOperator hα hα1 A χ hχ hχc V) x =
      ∑ i, ∑ j, Rp.Hld.HolderMap.value A x i j *
        (fderiv ℝ χ x (EuclideanSpace.single i 1) * Rp.Hld.HolderMap.value V x (EuclideanSpace.single j 1) +
         fderiv ℝ χ x (EuclideanSpace.single j 1) * Rp.Hld.HolderMap.value V x (EuclideanSpace.single i 1)) := by
  simp [cutoffGradientOperator, mul_add]
end Rp.Sch
end
end
section
noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Hld
public def cutoffJetForcing {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (F U : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α) :
    Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  holderMultiply hα (compactC1Holder χ (hχ.of_le (by norm_num)) hχc hα hα1) F +
    cutoffValueOperator hα hα1 A χ hχ hχc U + cutoffGradientOperator hα hα1 A χ hχ hχc V
theorem cutoffJetForcing_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (F U : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (x : EuclideanSpace ℝ (Fin m)) :
    Rp.Hld.HolderMap.value (cutoffJetForcing hα hα1 A χ hχ hχc F U V) x =
      χ x * Rp.Hld.HolderMap.value F x + ∑ i, ∑ j, Rp.Hld.HolderMap.value A x i j *
        (Rp.Hld.HolderMap.value U x * fderiv ℝ (fderiv ℝ χ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ χ x (EuclideanSpace.single i 1) * Rp.Hld.HolderMap.value V x (EuclideanSpace.single j 1) +
          Rp.Hld.HolderMap.value V x (EuclideanSpace.single i 1) * fderiv ℝ χ x (EuclideanSpace.single j 1)) := by
  simp only [cutoffJetForcing, Rp.Hld.HolderMap.value_add, BoundedContinuousFunction.add_apply,
    holderMultiply_value, compactC1Holder_value, cutoffValueOperator_value, cutoffGradientOperator_value]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring
end Rp.Sch
end
end
section
noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Hld
private abbrev ScalarHolder (m : ℕ) (α : ℝ) := Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α
private abbrev GradientHolder (m : ℕ) (α : ℝ) :=
  Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α
private abbrev MatrixHolder (m : ℕ) (α : ℝ) :=
  Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α
local instance uniformMatrixNG (m : ℕ) : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance uniformMatrixNS (m : ℕ) : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
local instance uniformGradientNG (m : ℕ) : NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance uniformGradientNS (m : ℕ) : NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance uniformScalarHolderNG (m : ℕ) (α : ℝ) : NormedAddCommGroup (ScalarHolder m α) := inferInstance
local instance uniformScalarHolderNS (m : ℕ) (α : ℝ) : NormedSpace ℝ (ScalarHolder m α) := inferInstance
local instance uniformGradientHolderNG (m : ℕ) (α : ℝ) : NormedAddCommGroup (GradientHolder m α) := inferInstance
local instance uniformGradientHolderNS (m : ℕ) (α : ℝ) : NormedSpace ℝ (GradientHolder m α) := inferInstance
local instance uniformMatrixHolderNG (m : ℕ) (α : ℝ) : NormedAddCommGroup (MatrixHolder m α) := inferInstance
local instance uniformMatrixHolderNS (m : ℕ) (α : ℝ) : NormedSpace ℝ (MatrixHolder m α) := inferInstance
local instance uniformScalarOperatorNG (m : ℕ) (α : ℝ) :
    NormedAddCommGroup (ScalarHolder m α →L[ℝ] ScalarHolder m α) := inferInstance
local instance uniformScalarOperatorNS (m : ℕ) (α : ℝ) :
    NormedSpace ℝ (ScalarHolder m α →L[ℝ] ScalarHolder m α) := inferInstance
local instance uniformGradientOperatorNG (m : ℕ) (α : ℝ) :
    NormedAddCommGroup (GradientHolder m α →L[ℝ] ScalarHolder m α) := inferInstance
local instance uniformGradientOperatorNS (m : ℕ) (α : ℝ) :
    NormedSpace ℝ (GradientHolder m α →L[ℝ] ScalarHolder m α) := inferInstance
public def cutoffValueCoefficientOperator {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α →L[ℝ]
      (Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →L[ℝ] Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) := by
  let H := Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α
  exact ∑ i, ∑ j,
    ((ContinuousLinearMap.compL ℝ H H H).flip
      (holderMultiply hα (cutoffSecondHolder hα hα1 χ hχ hχc
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))).comp
      ((Rp.Hld.HolderMap.bilinearCLM hα (ContinuousLinearMap.mul ℝ ℝ)).comp
        (Rp.Hld.HolderMap.mapCLM (matrixEntryCLM i j)))
theorem cutoffValueCoefficientOperator_apply {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) :
    cutoffValueCoefficientOperator hα hα1 χ hχ hχc A = cutoffValueOperator hα hα1 A χ hχ hχc := by
  simp [cutoffValueCoefficientOperator, cutoffValueOperator, holderMultiply, matrixEntryHolder]
public def cutoffGradientCoefficientOperator {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α →L[ℝ]
      (Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α →L[ℝ]
        Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) := by
  let H := Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α
  let G := Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α
  exact ∑ i, ∑ j,
    ((ContinuousLinearMap.compL ℝ G H H).flip
      ((holderMultiply hα (cutoffFirstHolder hα hα1 χ hχ hχc (EuclideanSpace.single i 1))).comp
        (holderGradientEvaluation (EuclideanSpace.single j 1)) +
       (holderMultiply hα (cutoffFirstHolder hα hα1 χ hχ hχc (EuclideanSpace.single j 1))).comp
        (holderGradientEvaluation (EuclideanSpace.single i 1)))).comp
      ((Rp.Hld.HolderMap.bilinearCLM hα (ContinuousLinearMap.mul ℝ ℝ)).comp
        (Rp.Hld.HolderMap.mapCLM (matrixEntryCLM i j)))
theorem cutoffGradientCoefficientOperator_apply {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) :
    cutoffGradientCoefficientOperator hα hα1 χ hχ hχc A = cutoffGradientOperator hα hα1 A χ hχ hχc := by
  simp [cutoffGradientCoefficientOperator, cutoffGradientOperator, holderMultiply, matrixEntryHolder]
theorem cutoffJetForcing_uniform_bound {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    ∃ C > 0, ∀ (A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
      (F U : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
      (V : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α),
      ‖cutoffJetForcing hα hα1 A χ hχ hχc F U V‖ ≤
        C * (‖F‖ + ‖A‖ * (‖U‖ + ‖V‖)) := by
  let T := holderMultiply hα (compactC1Holder χ (hχ.of_le (by norm_num)) hχc hα hα1)
  let S := cutoffValueCoefficientOperator hα hα1 χ hχ hχc
  let P := cutoffGradientCoefficientOperator hα hα1 χ hχ hχc
  let C := ‖T‖ + ‖S‖ + ‖P‖ + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have ht : ‖T‖ ≤ C := by dsimp only [C]; linarith [norm_nonneg S, norm_nonneg P]
  have hs : ‖S‖ ≤ C := by dsimp only [C]; linarith [norm_nonneg T, norm_nonneg P]
  have hp : ‖P‖ ≤ C := by dsimp only [C]; linarith [norm_nonneg T, norm_nonneg S]
  refine ⟨C, hC, ?_⟩
  intro A F U V
  have hv : ‖cutoffValueOperator hα hα1 A χ hχ hχc U‖ ≤ C * ‖A‖ * ‖U‖ := by
    rw [← cutoffValueCoefficientOperator_apply]
    exact ((S A).le_opNorm U).trans (mul_le_mul_of_nonneg_right
      ((S.le_opNorm A).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg A))) (norm_nonneg U))
  have hg : ‖cutoffGradientOperator hα hα1 A χ hχ hχc V‖ ≤ C * ‖A‖ * ‖V‖ := by
    rw [← cutoffGradientCoefficientOperator_apply]
    exact ((P A).le_opNorm V).trans (mul_le_mul_of_nonneg_right
      ((P.le_opNorm A).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg A))) (norm_nonneg V))
  have hf : ‖T F‖ ≤ C * ‖F‖ := (T.le_opNorm F).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg F))
  calc
    _ ≤ ‖T F‖ + ‖cutoffValueOperator hα hα1 A χ hχ hχc U‖ +
        ‖cutoffGradientOperator hα hα1 A χ hχ hχc V‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C * ‖F‖ + C * ‖A‖ * ‖U‖ + C * ‖A‖ * ‖V‖ := add_le_add (add_le_add hf hv) hg
    _ = _ := by ring
end Rp.Sch
end
end
section
noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Hld
theorem cutoffJetForcing_equation_at {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ u : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (hu : ContDiff ℝ 2 u) (F U : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (x : EuclideanSpace ℝ (Fin m))
    (hU : Rp.Hld.HolderMap.value U x = u x) (hV : Rp.Hld.HolderMap.value V x = fderiv ℝ u x)
    (heq : χ x ≠ 0 → nondivergenceOperator (Rp.Hld.HolderMap.value A) u x = Rp.Hld.HolderMap.value F x) :
    nondivergenceOperator (Rp.Hld.HolderMap.value A) (fun y => χ y * u y) x =
      Rp.Hld.HolderMap.value (cutoffJetForcing hα hα1 A χ hχ hχc F U V) x := by
  rw [nondivergence_cutoff (Rp.Hld.HolderMap.value A) χ u (hχ.of_le (by norm_num)) hu,
    cutoffJetForcing_value]
  simp only [hU, hV, cutoffCommutatorEntry]
  congr 1
  by_cases hx : χ x = 0
  · simp only [hx, zero_mul]
  · rw [heq hx]
end Rp.Sch
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace Rp.Sch
theorem geometric_holder_absorption {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (s : Set E) (α M H₀ : ℝ) (hM : 0 ≤ M) (hH₀ : 0 ≤ H₀)
    (h₀ : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ H₀ * ‖x - y‖ ^ α)
    (hstep : ∀ H, 0 ≤ H →
      (∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ H * ‖x - y‖ ^ α) →
      ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ (M + H / 2) * ‖x - y‖ ^ α) :
    ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ (2 * M) * ‖x - y‖ ^ α := by
  have hn (n : ℕ) : ∀ x ∈ s, ∀ y ∈ s,
      ‖f x - f y‖ ≤ (2 * M + (1 / 2 : ℝ) ^ n * H₀) * ‖x - y‖ ^ α := by
    induction n with
    | zero =>
      intro x hx y hy
      apply (h₀ x hx y hy).trans
      exact mul_le_mul_of_nonneg_right (by norm_num; linarith) (Real.rpow_nonneg (norm_nonneg _) _)
    | succ n ih =>
      have hh := hstep (2 * M + (1 / 2 : ℝ) ^ n * H₀) (by positivity) ih
      have he : M + (2 * M + (1 / 2 : ℝ) ^ n * H₀) / 2 =
          2 * M + (1 / 2 : ℝ) ^ (n + 1) * H₀ := by rw [pow_succ]; ring
      simpa only [he] using hh
  intro x hx y hy
  have ht : Tendsto (fun n : ℕ => (2 * M + (1 / 2 : ℝ) ^ n * H₀) * ‖x - y‖ ^ α)
      atTop (𝓝 ((2 * M) * ‖x - y‖ ^ α)) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    simpa using (tendsto_const_nhds.add (hp.mul_const H₀)).mul_const (‖x - y‖ ^ α)
  exact ge_of_tendsto ht (Filter.Eventually.of_forall fun n => hn n x hx y hy)
end Rp.Sch
end
end
section
noncomputable section
open Set Laplacian
open scoped Matrix.Norms.Elementwise
namespace Rp.Sch
theorem matrix_hessian_contraction_sub_le {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ) (H K : EuclideanHessian m) :
    |matrixHessianFunctional A H - matrixHessianFunctional B K| ≤
      (m : ℝ) * m * (‖A‖ * ‖H - K‖ + ‖A - B‖ * ‖K‖) := by
  have he : matrixHessianFunctional A H - matrixHessianFunctional B K =
      matrixHessianFunctional A (H - K) + matrixHessianFunctional (A - B) K := by
    change (matrixHessianFunctionalCLM m A) H - (matrixHessianFunctionalCLM m B) K =
      (matrixHessianFunctionalCLM m A) (H - K) + (matrixHessianFunctionalCLM m (A - B)) K
    simp only [map_sub, sub_apply]
    ring
  have h₁ : |matrixHessianFunctional A (H - K)| ≤ (m : ℝ) * m * ‖A‖ * ‖H - K‖ := by
    exact ((matrixHessianFunctional A).le_opNorm (H - K)).trans
      (mul_le_mul_of_nonneg_right (norm_matrixHessianFunctional_le A) (norm_nonneg _))
  have h₂ : |matrixHessianFunctional (A - B) K| ≤ (m : ℝ) * m * ‖A - B‖ * ‖K‖ := by
    exact ((matrixHessianFunctional (A - B)).le_opNorm K).trans
      (mul_le_mul_of_nonneg_right (norm_matrixHessianFunctional_le _) (norm_nonneg _))
  rw [he]
  calc
    _ ≤ |matrixHessianFunctional A (H - K)| + |matrixHessianFunctional (A - B) K| := abs_add_le _ _
    _ ≤ (m : ℝ) * m * ‖A‖ * ‖H - K‖ + (m : ℝ) * m * ‖A - B‖ * ‖K‖ := add_le_add h₁ h₂
    _ = _ := by ring
theorem laplacian_perturbation_holder_on {m : ℕ}
    (B : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (s : Set (EuclideanSpace ℝ (Fin m)))
    {α θ M H K F : ℝ} (hθ : 0 ≤ θ) (hM : 0 ≤ M) (_ : 0 ≤ H) (_ : 0 ≤ K)
    (hclose : ∀ x ∈ s, ‖B x‖ ≤ θ)
    (hB : ∀ x ∈ s, ∀ y ∈ s, ‖B x - B y‖ ≤ M * ‖x - y‖ ^ α)
    (hDu : ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K)
    (hHu : ∀ x ∈ s, ∀ y ∈ s,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α)
    (hLu : ∀ x ∈ s, ∀ y ∈ s,
      |nondivergenceOperator (fun z => 1 - B z) u x - nondivergenceOperator (fun z => 1 - B z) u y| ≤
        F * ‖x - y‖ ^ α) :
    ∀ x ∈ s, ∀ y ∈ s, |laplacian u x - laplacian u y| ≤
      (F + (m : ℝ) * m * (θ * H + M * K)) * ‖x - y‖ ^ α := by
  have he (x) : laplacian u x - nondivergenceOperator (fun z => 1 - B z) u x =
      matrixHessianFunctional (B x) (fderiv ℝ (fderiv ℝ u) x) := by
    rw [laplacian_sub_nondivergenceOperator, matrixHessianFunctional_apply]
    congr 1
    ext i
    congr 1
    ext j
    simp only [Matrix.sub_apply, Matrix.one_apply]
    ring
  intro x hx y hy
  have hb := matrix_hessian_contraction_sub_le (B x) (B y)
    (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) y)
  have hprod₁ := mul_le_mul (hclose x hx) (hHu x hx y hy) (norm_nonneg _) hθ
  have hprod₂ := mul_le_mul (hB x hx y hy) (hDu y hy) (norm_nonneg _)
    (mul_nonneg hM (Real.rpow_nonneg (norm_nonneg _) _))
  have herr : |(laplacian u x - nondivergenceOperator (fun z => 1 - B z) u x) -
      (laplacian u y - nondivergenceOperator (fun z => 1 - B z) u y)| ≤
      (m : ℝ) * m * (θ * H + M * K) * ‖x - y‖ ^ α := by
    rw [he, he]
    apply hb.trans
    calc
      _ ≤ (m : ℝ) * m * (θ * (H * ‖x - y‖ ^ α) + (M * ‖x - y‖ ^ α) * K) :=
        mul_le_mul_of_nonneg_left (add_le_add hprod₁ hprod₂) (by positivity)
      _ = _ := by ring
  have hid : laplacian u x - laplacian u y =
      (nondivergenceOperator (fun z => 1 - B z) u x - nondivergenceOperator (fun z => 1 - B z) u y) +
      ((laplacian u x - nondivergenceOperator (fun z => 1 - B z) u x) -
        (laplacian u y - nondivergenceOperator (fun z => 1 - B z) u y)) := by ring
  rw [hid]
  exact (abs_add_le _ _).trans ((add_le_add (hLu x hx y hy) herr).trans_eq (by ring))
end Rp.Sch
end
end
section
noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace Rp.Sch
local instance smallBoundaryFirstGroup (m : ℕ) : NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance smallBoundaryFirstSpace (m : ℕ) : NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance smallBoundarySecondGroup (m : ℕ) : NormedAddCommGroup (EuclideanHessian m) := inferInstance
local instance smallBoundarySecondSpace (m : ℕ) : NormedSpace ℝ (EuclideanHessian m) := inferInstance
theorem halfspace_small_coefficients {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 3 u)
    (B : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    {R α C θ M F : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hs : tsupport u ⊆ closedBall 0 R)
    (hclose : ∀ x, 0 ≤ x k → ‖B x‖ ≤ θ)
    (hB : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → ‖B x - B y‖ ≤ M * ‖x - y‖ ^ α)
    (hLu : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      |nondivergenceOperator (fun z => 1 - B z) u x - nondivergenceOperator (fun z => 1 - B z) u y| ≤
        F * ‖x - y‖ ^ α)
    (hPoisson : ∀ K, 0 ≤ K →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → |laplacian u x - laplacian u y| ≤ K * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * K * ‖x - y‖ ^ α)
    (hsmall : C * (m : ℝ) * m * (θ + M * (2 * R + 1) ^ α) ≤ 1 / 2) :
    ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ 2 * C * F * ‖x - y‖ ^ α := by
  have huc : HasCompactSupport u := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).of_isClosed_subset
    (isClosed_tsupport u) hs
  have hHc : HasCompactSupport (fderiv ℝ (fderiv ℝ u)) := (huc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  have hHC1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  obtain ⟨H₀, hH₀, _, hinit⟩ := compact_C1_holder _ hHC1 hHc hα hα1
  have hfinal := geometric_holder_absorption (fderiv ℝ (fderiv ℝ u)) {x | 0 ≤ x k}
    α (C * F) H₀ (mul_nonneg hC hF) hH₀.le (fun x _ y _ => hinit x y)
  have hstep : ∀ H, 0 ≤ H →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ (C * F + H / 2) * ‖x - y‖ ^ α := by
    intro H hH hh
    have hsup := halfspace_hessian_bound_of_support k u hR hα hH hs hh
    have hforce := laplacian_perturbation_holder_on B u {x | 0 ≤ x k}
      hθ hM hH (mul_nonneg hH (Real.rpow_nonneg (by linarith) _))
      hclose hB hsup hh hLu
    have hest := hPoisson (F + (m : ℝ) * m * (θ * H + M * (H * (2 * R + 1) ^ α)))
      (by positivity) hforce
    intro x hx y hy
    apply (hest x hx y hy).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    have hsmallH := mul_le_mul_of_nonneg_right hsmall hH
    nlinarith only [hsmallH]
  intro x hx y hy
  simpa only [mul_assoc] using hfinal hstep x hx y hy
end Rp.Sch
end
end
section
noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Hld
theorem halfspace_cutoff_estimate_of_poisson {m : ℕ} (k : Fin m) {α R P : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 ≤ R) (hP : 0 ≤ P)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (hχR : tsupport χ ⊆ closedBall 0 R)
    (hPoisson : ∀ v : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 3 v →
      tsupport v ⊆ closedBall 0 R → (∀ x, x k = 0 → v x = 0) →
      ∀ H, 0 ≤ H →
        (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → |laplacian v x - laplacian v y| ≤ H * ‖x - y‖ ^ α) →
        ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ ≤ P * H * ‖x - y‖ ^ α)
    (B : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hsmall : P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 3 u)
    (hz : ∀ x, x k = 0 → u x = 0)
    (F U : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (hU : ∀ x, 0 ≤ x k → Rp.Hld.HolderMap.value U x = u x)
    (hV : ∀ x, 0 ≤ x k → Rp.Hld.HolderMap.value V x = fderiv ℝ u x)
    (heq : ∀ x, 0 ≤ x k → χ x ≠ 0 →
      nondivergenceOperator (fun y => 1 - Rp.Hld.HolderMap.value B y) u x = Rp.Hld.HolderMap.value F x) :
    let A := Rp.Hld.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
    let G := cutoffJetForcing hα hα1 A χ hχ hχc F U V
    ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
        fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤ 2 * P * ‖G‖ * ‖x - y‖ ^ α := by
  let A := Rp.Hld.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
  let G := cutoffJetForcing hα hα1 A χ hχ hχc F U V
  have hAval : (Rp.Hld.HolderMap.value A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ) =
      (fun y => 1 - Rp.Hld.HolderMap.value B y) := by
    funext y
    rfl
  have hactual (x) (hx : 0 ≤ x k) :
      nondivergenceOperator (fun y => 1 - Rp.Hld.HolderMap.value B y) (fun z => χ z * u z) x =
        Rp.Hld.HolderMap.value G x := by
    rw [← hAval]
    exact cutoffJetForcing_equation_at hα hα1 A χ u hχ hχc (hu.of_le (by norm_num)) F U V x
      (hU x hx) (hV x hx) (fun hne => by rw [hAval]; exact heq x hx hne)
  have hs : tsupport (fun z => χ z * u z) ⊆ closedBall 0 R :=
    tsupport_mul_subset_left.trans hχR
  apply halfspace_small_coefficients k (fun z => χ z * u z) (hχ.mul hu) (Rp.Hld.HolderMap.value B)
    hR hα hα1 hP (norm_nonneg B) (norm_nonneg B) (norm_nonneg G) hs
  · intro x _
    exact Rp.Hld.HolderMap.norm_value_le B x
  · intro x _ y _
    simpa only [dist_eq_norm] using Rp.Hld.HolderMap.norm_sub_le B x y
  · intro x hx y hy
    rw [hactual x hx, hactual y hy]
    simpa only [Real.norm_eq_abs, dist_eq_norm] using Rp.Hld.HolderMap.norm_sub_le G x y
  · exact hPoisson _ (hχ.mul hu) hs (fun x hx => by simp only [hz x hx, mul_zero])
  · nlinarith only [hsmall]
end Rp.Sch
end
end
section
noncomputable section
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def liftFirstJet (ℓ : E →L[ℝ] ℝ) (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (x : E) : E →L[ℝ] ℝ :=
  (ℓ x * s x) • ℓ + ((ℓ x) ^ 2 / 2) • D x
public def liftSecondJet (ℓ : E →L[ℝ] ℝ) (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (s x) • ℓ.smulRight ℓ + (ℓ x) • ((D x).smulRight ℓ + ℓ.smulRight (D x)) +
    ((ℓ x) ^ 2 / 2) • DD x
theorem hasFDerivAt_halfSquare (ℓ : E →L[ℝ] ℝ) (x : E) :
    HasFDerivAt (fun y ↦ (ℓ y) ^ 2 / 2) ((ℓ x) • ℓ) x := by
  have h : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (ℓ x) (ℓ x) := by
    convert! (hasDerivAt_pow 2 (ℓ x)).div_const 2 using 1 ; norm_num
  exact h.comp_hasFDerivAt x ℓ.hasFDerivAt
theorem hasFDerivAt_quadraticLift (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (x : E)
    (hs : HasFDerivAt s (D x) x) :
    HasFDerivAt (fun y ↦ (ℓ y) ^ 2 / 2 * s y) (liftFirstJet ℓ s D x) x := by
  convert! (hasFDerivAt_halfSquare ℓ x).mul hs using 1
  ext v
  simp only [liftFirstJet, add_apply, smul_apply, smul_eq_mul]
  ring
theorem hasFDerivAt_liftFirstJet (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    (x : E) (hs : HasFDerivAt s (D x) x) (hD : HasFDerivAt D (DD x) x) :
    HasFDerivAt (liftFirstJet ℓ s D) (liftSecondJet ℓ s D DD x) x := by
  have h1 := (ℓ.hasFDerivAt.mul hs).smul_const ℓ
  have h2 := (hasFDerivAt_halfSquare ℓ x).smul hD
  convert! h1.add h2 using 1
  ext v w
  simp only [liftSecondJet, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply]
  ring
@[simp] theorem liftFirstJet_boundary (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) {x : E} (hx : ℓ x = 0) :
    liftFirstJet ℓ s D x = 0 := by simp [liftFirstJet, hx]
@[simp] theorem liftSecondJet_boundary (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    {x : E} (hx : ℓ x = 0) :
    liftSecondJet ℓ s D DD x = (s x) • ℓ.smulRight ℓ := by
  ext v w
  simp [liftSecondJet, hx]
end Rp.Sch
end
end
section
noncomputable section
open Set Metric
namespace Rp.Sch
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem abs_linear_height_sub_le (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (x y : E) :
    |ℓ x - ℓ y| ≤ ‖x - y‖ := by
  rw [← map_sub, ← Real.norm_eq_abs]
  exact (ℓ.le_opNorm (x - y)).trans (by nlinarith [norm_nonneg (x - y)])
theorem holder_of_boundary_jet_and_derivative
    (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (f b : E → F)
    {α A B C : ℝ} (hα : 0 < α) (hαone : α < 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (herr : ∀ x, ‖f x - b x‖ ≤ A * |ℓ x| ^ α)
    (htrace : ∀ x y, ‖b x - b y‖ ≤ B * ‖x - y‖ ^ α)
    (hdiff : ∀ x, ℓ x ≠ 0 → DifferentiableAt ℝ f x)
    (hder : ∀ x, ℓ x ≠ 0 → ‖fderiv ℝ f x‖ ≤ C * |ℓ x| ^ (α - 1))
    (x y : E) :
    ‖f x - f y‖ ≤ (C + A * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) + B) * ‖x - y‖ ^ α := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero, le_refl]
  let d := ‖x - y‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hdα : 0 ≤ d ^ α := Real.rpow_nonneg hd.le _
  have hscale : 0 ≤ A * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) + B :=
    add_nonneg (mul_nonneg hA (add_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (by norm_num) _))) hB
  by_cases hnear : 2 * d < |ℓ x|
  · have hheight (z : E) (hz : z ∈ closedBall x d) : d < |ℓ z| := by
      have hz' : ‖x - z‖ ≤ d := by simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using hz
      have hl := abs_linear_height_sub_le ℓ hℓ x z
      have ht : |ℓ x| ≤ |ℓ x - ℓ z| + |ℓ z| := by
        simpa only [sub_add_cancel] using abs_add_le (ℓ x - ℓ z) (ℓ z)
      linarith
    have hne (z : E) (hz : z ∈ closedBall x d) : ℓ z ≠ 0 :=
      abs_pos.mp (hd.trans (hheight z hz))
    have hbnd (z : E) (hz : z ∈ closedBall x d) :
        ‖fderiv ℝ f z‖ ≤ C * d ^ (α - 1) := by
      apply (hder z (hne z hz)).trans
      apply mul_le_mul_of_nonneg_left _ hC
      exact Real.rpow_le_rpow_of_nonpos hd (hheight z hz).le (by linarith)
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ hdiff z (hne z hz)) hbnd (convex_closedBall x d)
      (mem_closedBall_self hd.le) (show y ∈ closedBall x d by simp [d, dist_eq_norm, norm_sub_rev])
    have hpow : d ^ (α - 1) * d = d ^ α := by
      rw [Real.rpow_sub_one hd.ne', div_mul_cancel₀ _ hd.ne']
    have hsmall : ‖f x - f y‖ ≤ C * d ^ α := by
      rw [norm_sub_rev (f y), norm_sub_rev y] at hmv
      change ‖f x - f y‖ ≤ C * d ^ (α - 1) * d at hmv
      simpa only [mul_assoc, hpow] using hmv
    exact hsmall.trans (mul_le_mul_of_nonneg_right (by linarith) hdα)
  · have hheightx : |ℓ x| ≤ 2 * d := le_of_not_gt hnear
    have hheighty : |ℓ y| ≤ 3 * d := by
      have hl := abs_linear_height_sub_le ℓ hℓ y x
      rw [norm_sub_rev y] at hl
      have ht : |ℓ y| ≤ |ℓ y - ℓ x| + |ℓ x| := by
        simpa only [sub_add_cancel] using abs_add_le (ℓ y - ℓ x) (ℓ x)
      linarith
    have hxpow := Real.rpow_le_rpow (abs_nonneg (ℓ x)) hheightx hα.le
    have hypow := Real.rpow_le_rpow (abs_nonneg (ℓ y)) hheighty hα.le
    rw [Real.mul_rpow (by norm_num) hd.le] at hxpow hypow
    have ht : ‖f x - f y‖ ≤ ‖f x - b x‖ + ‖b x - b y‖ + ‖f y - b y‖ := by
      calc
        _ ≤ ‖f x - b x‖ + ‖b x - f y‖ := by
          simpa only [dist_eq_norm] using dist_triangle (f x) (b x) (f y)
        _ ≤ _ := by
          have h := dist_triangle (b x) (b y) (f y)
          simp only [dist_eq_norm] at h
          rw [norm_sub_rev (b y)] at h
          linarith
    have hx := herr x
    have hy := herr y
    have hb := htrace x y
    have ha := mul_le_mul_of_nonneg_left hxpow hA
    have ha' := mul_le_mul_of_nonneg_left hypow hA
    change ‖f x - f y‖ ≤ (C + A * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) + B) * d ^ α
    change ‖b x - b y‖ ≤ B * d ^ α at hb
    nlinarith [mul_nonneg hC hdα]
end Rp.Sch
end
end
section
noncomputable section
open Filter
open scoped Topology
namespace Rp.Sch
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem hasFDerivAt_of_holder_remainder
    (f : E → F) (L : E →L[ℝ] F) (x : E) {C α : ℝ} (hα : 0 < α)
    (hbound : ∀ᶠ y in 𝓝 x,
      ‖f y - f x - L (y - x)‖ ≤ C * ‖y - x‖ ^ (1 + α)) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_tendsto]
  have hmajor : ∀ᶠ y in 𝓝 x,
      ‖y - x‖⁻¹ * ‖f y - f x - L (y - x)‖ ≤ C * ‖y - x‖ ^ α := by
    filter_upwards [hbound] with y hy
    by_cases he : y = x
    · subst y
      simp [Real.zero_rpow hα.ne']
    · have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      calc
        _ ≤ ‖y - x‖⁻¹ * (C * ‖y - x‖ ^ (1 + α)) :=
          mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hn.le)
        _ = C * ‖y - x‖ ^ α := by
          rw [Real.rpow_add hn, Real.rpow_one]
          field_simp
  have ht : Tendsto (fun y : E ↦ C * ‖y - x‖ ^ α) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y : E ↦ C * ‖y - x‖ ^ α) :=
      continuous_const.mul
        ((continuous_id.sub continuous_const).norm.rpow_const (fun _ ↦ Or.inr hα.le))
    simpa only [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero] using hc.tendsto x
  exact squeeze_zero' (Filter.Eventually.of_forall (fun y ↦ mul_nonneg
    (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))) hmajor ht
end Rp.Sch
end
end
section
noncomputable section
open Filter
open scoped Topology
namespace Rp.Sch
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem hasFDerivAt_boundary_firstJet
    (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (g b : E → F)
    {α C H : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (_ : 0 ≤ H)
    (hb : ∀ x y, ‖b x - b y‖ ≤ H * ‖x - y‖ ^ α)
    (herr : ∀ y, ‖g y - ℓ y • b y‖ ≤ C * |ℓ y| ^ (1 + α))
    {x : E} (hx : ℓ x = 0) :
    HasFDerivAt g (ℓ.smulRight (b x)) x := by
  have hgx : g x = 0 := by
    have ht := herr x
    rw [hx, zero_smul, sub_zero, abs_zero, Real.zero_rpow (by linarith : 1 + α ≠ 0), mul_zero] at ht
    exact norm_eq_zero.mp (le_antisymm ht (norm_nonneg _))
  apply hasFDerivAt_of_holder_remainder _ _ _ hα (C := C + H)
  filter_upwards with y
  have hl : |ℓ y| ≤ ‖y - x‖ := by
    simpa only [hx, sub_zero] using abs_linear_height_sub_le ℓ hℓ y x
  have hpow : |ℓ y| ^ (1 + α) ≤ ‖y - x‖ ^ (1 + α) :=
    Real.rpow_le_rpow (abs_nonneg _) hl (by linarith)
  have hp : ‖y - x‖ * ‖y - x‖ ^ α = ‖y - x‖ ^ (1 + α) := by
    by_cases hy : y = x
    · subst y
      simp [Real.zero_rpow hα.ne', Real.zero_rpow (by linarith : 1 + α ≠ 0)]
    · rw [Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr hy)), Real.rpow_one]
  have he : g y - g x - (ℓ.smulRight (b x)) (y - x) =
      (g y - ℓ y • b y) + ℓ y • (b y - b x) := by
    simp only [hgx, sub_zero, ContinuousLinearMap.smulRight_apply, map_sub, hx, smul_sub, zero_smul]
    abel
  rw [he]
  calc
    _ ≤ ‖g y - ℓ y • b y‖ + ‖ℓ y • (b y - b x)‖ := norm_add_le _ _
    _ ≤ C * ‖y - x‖ ^ (1 + α) + ‖y - x‖ * (H * ‖y - x‖ ^ α) := by
      apply add_le_add ((herr y).trans (mul_le_mul_of_nonneg_left hpow hC))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hl (hb y x) (norm_nonneg _) (norm_nonneg _)
    _ = (C + H) * ‖y - x‖ ^ (1 + α) := by
      rw [mul_left_comm ‖y - x‖ H, hp]
      ring
theorem contDiff_two_of_derivative_fields
    (f : E → F) (g : E → E →L[ℝ] F) (h : E → E →L[ℝ] E →L[ℝ] F)
    (hf : ∀ x, HasFDerivAt f (g x) x)
    (hg : ∀ x, HasFDerivAt g (h x) x) (hh : Continuous h) :
    ContDiff ℝ 2 f := by
  change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f
  apply contDiff_succ_iff_fderiv.mpr
  refine ⟨fun x ↦ (hf x).differentiableAt, ?_, ?_⟩
  · intro hn
    norm_num at hn
  · have he : fderiv ℝ f = g := funext (fun x ↦ (hf x).fderiv)
    rw [he]
    exact contDiff_one_iff_hasFDerivAt.mpr ⟨h, hh, hg⟩
end Rp.Sch
end
end
section
noncomputable section
open Filter
open scoped Topology
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem eq_boundary_of_scale_error (ℓ : E →L[ℝ] ℝ) (s b : E → ℝ)
    {α C : ℝ} (hα : 0 < α) (herr : ∀ y, |s y - b y| ≤ C * |ℓ y| ^ α)
    {x : E} (hx : ℓ x = 0) : s x = b x := by
  have he := herr x
  rw [hx, abs_zero, Real.zero_rpow hα.ne', mul_zero] at he
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm he (abs_nonneg _)))
omit [NormedSpace ℝ E] in
theorem holder_smul_fixed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : E → ℝ) {α H : ℝ}
    (hb : ∀ x y, |b x - b y| ≤ H * ‖x - y‖ ^ α)
    (T : F) (hT : ‖T‖ ≤ 1) (x y : E) :
    ‖b x • T - b y • T‖ ≤ H * ‖x - y‖ ^ α := by
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |b x - b y| * 1 := mul_le_mul_of_nonneg_left hT (abs_nonneg _)
    _ ≤ _ := by simpa only [mul_one] using hb x y
theorem hasFDerivAt_quadraticLift_boundary
    (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (s : E → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hs : ∀ y, |s y| ≤ M)
    {x : E} (hx : ℓ x = 0) :
    HasFDerivAt (fun y ↦ (ℓ y) ^ 2 / 2 * s y) (0 : E →L[ℝ] ℝ) x := by
  apply hasFDerivAt_of_holder_remainder _ _ _ (α := 1) (C := M / 2) (by norm_num)
  filter_upwards with y
  have hl : |ℓ y| ≤ ‖y - x‖ := by
    simpa only [hx, sub_zero] using abs_linear_height_sub_le ℓ hℓ y x
  have hsquare : (ℓ y) ^ 2 ≤ ‖y - x‖ ^ 2 := by
    have hh := mul_le_mul hl hl (abs_nonneg (ℓ y)) (norm_nonneg (y - x))
    nlinarith [sq_abs (ℓ y)]
  have hq : 0 ≤ (ℓ y) ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
  simp only [hx, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul, sub_zero,
    zero_apply, Real.norm_eq_abs, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two,
    abs_mul, abs_of_nonneg hq]
  have hmul := mul_le_mul_of_nonneg_left (hs y) hq
  have hmul' := mul_le_mul_of_nonneg_right hsquare hM
  nlinarith
end Rp.Sch
end
end
section
noncomputable section
open Filter
open scoped Topology
namespace Rp.Sch
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuous_of_real_holder_bound (f : E → F) {α C : ℝ} (hα : 0 < α)
    (hb : ∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto f (𝓝 x) (𝓝 (f x))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun y : E ↦ C * ‖y - x‖ ^ α) :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
      (fun _ ↦ Or.inr hα.le))
  have ht : Tendsto (fun y : E ↦ C * ‖y - x‖ ^ α) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero] using hc.tendsto x
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ hb y x) ht
end Rp.Sch
end
end
section
noncomputable section
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance liftDualNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance liftDualNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance liftBilinearNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance liftBilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
public def crossJetMap (ℓ : E →L[ℝ] ℝ) :
    (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).flip ℓ +
    ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ) ℓ
@[simp] theorem crossJetMap_apply (ℓ D : E →L[ℝ] ℝ) :
    crossJetMap ℓ D = D.smulRight ℓ + ℓ.smulRight D := rfl
theorem norm_crossJetMap_apply_le (ℓ D : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) :
    ‖crossJetMap ℓ D‖ ≤ 2 * ‖D‖ := by
  rw [crossJetMap_apply]
  have ht := norm_add_le (D.smulRight ℓ) (ℓ.smulRight D)
  rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply] at ht
  nlinarith [mul_le_mul_of_nonneg_left hℓ (norm_nonneg D)]
theorem norm_crossJetMap_le (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) :
    ‖crossJetMap ℓ‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  exact fun D ↦ norm_crossJetMap_apply_le ℓ D hℓ
theorem norm_normalTensor_le (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) :
    ‖ℓ.smulRight ℓ‖ ≤ 1 := by
  rw [ContinuousLinearMap.norm_smulRight_apply]
  nlinarith [norm_nonneg ℓ]
theorem norm_liftFirstJet_sub_le (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (x : E) (b : ℝ) :
    ‖liftFirstJet ℓ s D x - ℓ x • (b • ℓ)‖ ≤
      |ℓ x| * |s x - b| + (ℓ x) ^ 2 / 2 * ‖D x‖ := by
  have he : liftFirstJet ℓ s D x - ℓ x • (b • ℓ) =
      (ℓ x * (s x - b)) • ℓ + ((ℓ x) ^ 2 / 2) • D x := by
    ext v
    simp only [liftFirstJet, sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  have hq : 0 ≤ (ℓ x) ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hq]
  have ht := mul_le_mul_of_nonneg_left hℓ
    (mul_nonneg (abs_nonneg (ℓ x)) (abs_nonneg (s x - b)))
  exact add_le_add (by simpa only [mul_one] using ht) le_rfl
theorem norm_liftSecondJet_sub_le (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) (b : ℝ) :
    ‖liftSecondJet ℓ s D DD x - b • ℓ.smulRight ℓ‖ ≤
      |s x - b| + 2 * |ℓ x| * ‖D x‖ + (ℓ x) ^ 2 / 2 * ‖DD x‖ := by
  have he : liftSecondJet ℓ s D DD x - b • ℓ.smulRight ℓ =
      (s x - b) • ℓ.smulRight ℓ + (ℓ x) • crossJetMap ℓ (D x) +
        ((ℓ x) ^ 2 / 2) • DD x := by
    ext v w
    simp only [liftSecondJet, crossJetMap_apply, sub_apply, add_apply, smul_apply,
      smul_eq_mul, ContinuousLinearMap.smulRight_apply]
    ring
  rw [he]
  have ht := norm_add_le ((s x - b) • ℓ.smulRight ℓ + (ℓ x) • crossJetMap ℓ (D x))
    (((ℓ x) ^ 2 / 2) • DD x)
  have ht' := norm_add_le ((s x - b) • ℓ.smulRight ℓ) ((ℓ x) • crossJetMap ℓ (D x))
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at ht'
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))] at ht
  have h1 := mul_le_mul_of_nonneg_left (norm_normalTensor_le ℓ hℓ) (abs_nonneg (s x - b))
  have h2 := mul_le_mul_of_nonneg_left (norm_crossJetMap_apply_le ℓ (D x) hℓ) (abs_nonneg (ℓ x))
  nlinarith
end Rp.Sch
end
end
section
noncomputable section
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance thirdDualNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance thirdDualNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance thirdBilinearNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdBilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdTrilinearNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdTrilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem differentiableAt_liftSecondJet
    (ℓ : E →L[ℝ] ℝ) (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    (DDD : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (x : E) (hs : HasFDerivAt s (D x) x)
    (hD : HasFDerivAt D (DD x) x) (hDD : HasFDerivAt DD (DDD x) x) :
    DifferentiableAt ℝ (liftSecondJet ℓ s D DD) x := by
  have h1 := hs.smul_const (ℓ.smulRight ℓ)
  have h2 := ℓ.hasFDerivAt.smul ((crossJetMap ℓ).hasFDerivAt.comp x hD)
  have h3 := (hasFDerivAt_halfSquare ℓ x).smul hDD
  convert! ((h1.add h2).add h3).differentiableAt using 1
theorem norm_fderiv_liftSecondJet_le
    (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    (DDD : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (x : E) (hs : HasFDerivAt s (D x) x)
    (hD : HasFDerivAt D (DD x) x) (hDD : HasFDerivAt DD (DDD x) x) :
    ‖fderiv ℝ (liftSecondJet ℓ s D DD) x‖ ≤
      3 * ‖D x‖ + 3 * |ℓ x| * ‖DD x‖ + (ℓ x) ^ 2 / 2 * ‖DDD x‖ := by
  let P := ℓ.smulRight ℓ
  let Q := crossJetMap ℓ
  let T1 := (D x).smulRight P
  let T2 := ℓ x • Q.comp (DD x) + ℓ.smulRight (Q (D x))
  let T3 := ((ℓ x) ^ 2 / 2) • DDD x + (ℓ x • ℓ).smulRight (DD x)
  have h1 : HasFDerivAt (fun y ↦ s y • P) T1 x := hs.smul_const P
  have h2 : HasFDerivAt (fun y ↦ ℓ y • Q (D y)) T2 x := by
    exact ℓ.hasFDerivAt.smul (Q.hasFDerivAt.comp x hD)
  have h3 : HasFDerivAt (fun y ↦ ((ℓ y) ^ 2 / 2) • DD y) T3 x := by
    exact (hasFDerivAt_halfSquare ℓ x).smul hDD
  have hall : HasFDerivAt (liftSecondJet ℓ s D DD) (T1 + T2 + T3) x := by
    convert! (h1.add h2).add h3 using 1
  rw [hall.fderiv]
  have hT1 : ‖T1‖ ≤ ‖D x‖ := by
    dsimp only [T1]
    rw [ContinuousLinearMap.norm_smulRight_apply]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (norm_normalTensor_le ℓ hℓ) (norm_nonneg (D x))
  have hQDD : ‖Q.comp (DD x)‖ ≤ 2 * ‖DD x‖ :=
    (ContinuousLinearMap.opNorm_comp_le Q (DD x)).trans
      (mul_le_mul_of_nonneg_right (norm_crossJetMap_le ℓ hℓ) (norm_nonneg (DD x)))
  have hT2 : ‖T2‖ ≤ 2 * |ℓ x| * ‖DD x‖ + 2 * ‖D x‖ := by
    have ht := norm_add_le (ℓ x • Q.comp (DD x)) (ℓ.smulRight (Q (D x)))
    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply] at ht
    have ha := mul_le_mul_of_nonneg_left hQDD (abs_nonneg (ℓ x))
    have hb : ‖ℓ‖ * ‖Q (D x)‖ ≤ 2 * ‖D x‖ := by
      calc
        _ ≤ 1 * ‖Q (D x)‖ := mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)
        _ ≤ 2 * ‖D x‖ := by simpa only [one_mul] using norm_crossJetMap_apply_le ℓ (D x) hℓ
    dsimp only [T2]
    nlinarith
  have hT3 : ‖T3‖ ≤ (ℓ x) ^ 2 / 2 * ‖DDD x‖ + |ℓ x| * ‖DD x‖ := by
    have ht := norm_add_le (((ℓ x) ^ 2 / 2) • DDD x) ((ℓ x • ℓ).smulRight (DD x))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num)),
      ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs] at ht
    have hh := mul_le_mul_of_nonneg_left hℓ (abs_nonneg (ℓ x))
    have hh' := mul_le_mul_of_nonneg_right hh (norm_nonneg (DD x))
    dsimp only [T3]
    nlinarith
  have ht := norm_add_le (T1 + T2) T3
  have ht' := norm_add_le T1 T2
  linarith
end Rp.Sch
end
end
section
noncomputable section
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance scaleDualNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance scaleDualNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance scaleBilinearNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance scaleBilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance scaleTrilinearNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance scaleTrilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem height_rpow_cancel_one {t : ℝ} (ht : 0 < t) (a : ℝ) :
    t * t ^ (a - 1) = t ^ a := by
  rw [Real.rpow_sub_one ht.ne']
  field_simp
theorem height_rpow_cancel_two {t : ℝ} (ht : 0 < t) (a : ℝ) :
    t ^ 2 * t ^ (a - 2) = t ^ a := by
  calc
    _ = t ^ (2 : ℝ) * t ^ (a - 2) := by rw [Real.rpow_two]
    _ = t ^ ((2 : ℝ) + (a - 2)) := (Real.rpow_add ht _ _).symm
    _ = t ^ a := by congr 1; ring
theorem liftFirstJet_scale_error (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (x : E) (b : ℝ)
    {α C0 C1 : ℝ} (ht : ℓ x ≠ 0)
    (h0 : |s x - b| ≤ C0 * |ℓ x| ^ α)
    (h1 : ‖D x‖ ≤ C1 * |ℓ x| ^ (α - 1)) :
    ‖liftFirstJet ℓ s D x - ℓ x • (b • ℓ)‖ ≤
      (C0 + C1 / 2) * |ℓ x| ^ (1 + α) := by
  have htpos : 0 < |ℓ x| := abs_pos.mpr ht
  have ha := mul_le_mul_of_nonneg_left h0 (abs_nonneg (ℓ x))
  have hb := mul_le_mul_of_nonneg_left h1 (div_nonneg (sq_nonneg (ℓ x)) (by norm_num : (0 : ℝ) ≤ 2))
  have hp0 : |ℓ x| * |ℓ x| ^ α = |ℓ x| ^ (1 + α) := by
    rw [Real.rpow_add htpos, Real.rpow_one]
  have hp1 : (ℓ x) ^ 2 * |ℓ x| ^ (α - 1) = |ℓ x| ^ (1 + α) := by
    rw [← sq_abs (ℓ x)]
    convert height_rpow_cancel_two htpos (1 + α) using 1 ; congr 1 ; ring_nf
  have hraw := norm_liftFirstJet_sub_le ℓ hℓ s D x b
  calc
    _ ≤ |ℓ x| * (C0 * |ℓ x| ^ α) + (ℓ x) ^ 2 / 2 * (C1 * |ℓ x| ^ (α - 1)) :=
      hraw.trans (add_le_add ha hb)
    _ = _ := by
      calc
        _ = C0 * (|ℓ x| * |ℓ x| ^ α) + C1 / 2 * ((ℓ x) ^ 2 * |ℓ x| ^ (α - 1)) := by ring
        _ = _ := by rw [hp0, hp1]; ring
theorem liftSecondJet_scale_error (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) (b : ℝ)
    {α C0 C1 C2 : ℝ} (ht : ℓ x ≠ 0)
    (h0 : |s x - b| ≤ C0 * |ℓ x| ^ α)
    (h1 : ‖D x‖ ≤ C1 * |ℓ x| ^ (α - 1))
    (h2 : ‖DD x‖ ≤ C2 * |ℓ x| ^ (α - 2)) :
    ‖liftSecondJet ℓ s D DD x - b • ℓ.smulRight ℓ‖ ≤
      (C0 + 2 * C1 + C2 / 2) * |ℓ x| ^ α := by
  have htpos : 0 < |ℓ x| := abs_pos.mpr ht
  have h1' := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (ℓ x)))
  have h2' := mul_le_mul_of_nonneg_left h2 (div_nonneg (sq_nonneg (ℓ x)) (by norm_num : (0 : ℝ) ≤ 2))
  have hp1 := height_rpow_cancel_one htpos α
  have hp2 : (ℓ x) ^ 2 * |ℓ x| ^ (α - 2) = |ℓ x| ^ α := by
    rw [← sq_abs (ℓ x)]
    exact height_rpow_cancel_two htpos α
  calc
    _ ≤ C0 * |ℓ x| ^ α + 2 * |ℓ x| * (C1 * |ℓ x| ^ (α - 1)) +
        (ℓ x) ^ 2 / 2 * (C2 * |ℓ x| ^ (α - 2)) :=
      (norm_liftSecondJet_sub_le ℓ hℓ s D DD x b).trans (add_le_add (add_le_add h0 h1') h2')
    _ = _ := by
      calc
        _ = C0 * |ℓ x| ^ α + 2 * C1 * (|ℓ x| * |ℓ x| ^ (α - 1)) +
            C2 / 2 * ((ℓ x) ^ 2 * |ℓ x| ^ (α - 2)) := by ring
        _ = _ := by rw [hp1, hp2]; ring
theorem liftSecondJet_derivative_scale_bound (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    (DDD : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (x : E) {α C1 C2 C3 : ℝ} (ht : ℓ x ≠ 0)
    (hs : HasFDerivAt s (D x) x) (hD : HasFDerivAt D (DD x) x)
    (hDD : HasFDerivAt DD (DDD x) x)
    (h1 : ‖D x‖ ≤ C1 * |ℓ x| ^ (α - 1))
    (h2 : ‖DD x‖ ≤ C2 * |ℓ x| ^ (α - 2))
    (h3 : ‖DDD x‖ ≤ C3 * |ℓ x| ^ (α - 3)) :
    ‖fderiv ℝ (liftSecondJet ℓ s D DD) x‖ ≤
      (3 * C1 + 3 * C2 + C3 / 2) * |ℓ x| ^ (α - 1) := by
  have htpos : 0 < |ℓ x| := abs_pos.mpr ht
  have ha := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)
  have hb := mul_le_mul_of_nonneg_left h2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (abs_nonneg (ℓ x)))
  have hc := mul_le_mul_of_nonneg_left h3
    (div_nonneg (sq_nonneg (ℓ x)) (by norm_num : (0 : ℝ) ≤ 2))
  have hp1 : |ℓ x| * |ℓ x| ^ (α - 2) = |ℓ x| ^ (α - 1) := by
    convert height_rpow_cancel_one htpos (α - 1) using 1 ; congr 1 ; ring_nf
  have hp2 : (ℓ x) ^ 2 * |ℓ x| ^ (α - 3) = |ℓ x| ^ (α - 1) := by
    rw [← sq_abs (ℓ x)]
    convert height_rpow_cancel_two htpos (α - 1) using 1 ; congr 1 ; ring_nf
  calc
    _ ≤ 3 * (C1 * |ℓ x| ^ (α - 1)) +
        3 * |ℓ x| * (C2 * |ℓ x| ^ (α - 2)) +
        (ℓ x) ^ 2 / 2 * (C3 * |ℓ x| ^ (α - 3)) :=
      (norm_fderiv_liftSecondJet_le ℓ hℓ s D DD DDD x hs hD hDD).trans
        (add_le_add (add_le_add ha hb) hc)
    _ = _ := by
      calc
        _ = 3 * C1 * |ℓ x| ^ (α - 1) +
            3 * C2 * (|ℓ x| * |ℓ x| ^ (α - 2)) +
            C3 / 2 * ((ℓ x) ^ 2 * |ℓ x| ^ (α - 3)) := by ring
        _ = _ := by rw [hp1, hp2]; ring
end Rp.Sch
end
end
section
noncomputable section
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance assemblyDualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance assemblyDualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance assemblyBilinearGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance assemblyBilinearSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance assemblyTrilinearGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance assemblyTrilinearSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
public structure BoundaryLiftRegularization (ℓ : E →L[ℝ] ℝ) (α : ℝ) where
  s : E → ℝ
  b : E → ℝ
  D : E → E →L[ℝ] ℝ
  DD : E → E →L[ℝ] E →L[ℝ] ℝ
  DDD : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ
  M : ℝ
  H : ℝ
  C0 : ℝ
  C1 : ℝ
  C2 : ℝ
  C3 : ℝ
  nonneg_M : 0 ≤ M
  nonneg_H : 0 ≤ H
  nonneg_C0 : 0 ≤ C0
  nonneg_C1 : 0 ≤ C1
  nonneg_C2 : 0 ≤ C2
  nonneg_C3 : 0 ≤ C3
  bounded : ∀ x, |s x| ≤ M
  holder : ∀ x y, |b x - b y| ≤ H * ‖x - y‖ ^ α
  error : ∀ x, |s x - b x| ≤ C0 * |ℓ x| ^ α
  deriv_s : ∀ x, ℓ x ≠ 0 → HasFDerivAt s (D x) x
  deriv_D : ∀ x, ℓ x ≠ 0 → HasFDerivAt D (DD x) x
  deriv_DD : ∀ x, ℓ x ≠ 0 → HasFDerivAt DD (DDD x) x
  bound_D : ∀ x, ℓ x ≠ 0 → ‖D x‖ ≤ C1 * |ℓ x| ^ (α - 1)
  bound_DD : ∀ x, ℓ x ≠ 0 → ‖DD x‖ ≤ C2 * |ℓ x| ^ (α - 2)
  bound_DDD : ∀ x, ℓ x ≠ 0 → ‖DDD x‖ ≤ C3 * |ℓ x| ^ (α - 3)
namespace BoundaryLiftRegularization
variable {ℓ : E →L[ℝ] ℝ} {α : ℝ}
public def value (a : BoundaryLiftRegularization ℓ α) (x : E) : ℝ := (ℓ x) ^ 2 / 2 * a.s x
public def first (a : BoundaryLiftRegularization ℓ α) := liftFirstJet ℓ a.s a.D
public def second (a : BoundaryLiftRegularization ℓ α) := liftSecondJet ℓ a.s a.D a.DD
public def holderConstant (a : BoundaryLiftRegularization ℓ α) : ℝ :=
  (3 * a.C1 + 3 * a.C2 + a.C3 / 2) +
    (a.C0 + 2 * a.C1 + a.C2 / 2) * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) + a.H
theorem hasFDerivAt_value (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (x : E) : HasFDerivAt a.value (a.first x) x := by
  by_cases hx : ℓ x = 0
  · have h := hasFDerivAt_quadraticLift_boundary ℓ hℓ a.s a.nonneg_M a.bounded hx
    change HasFDerivAt (fun y ↦ (ℓ y) ^ 2 / 2 * a.s y) (liftFirstJet ℓ a.s a.D x) x
    rw [liftFirstJet_boundary ℓ a.s a.D hx]
    exact h
  · exact hasFDerivAt_quadraticLift ℓ a.s a.D x (a.deriv_s x hx)
theorem first_error (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (x : E) :
    ‖a.first x - ℓ x • (a.b x • ℓ)‖ ≤ (a.C0 + a.C1 / 2) * |ℓ x| ^ (1 + α) := by
  by_cases hx : ℓ x = 0
  · simp [BoundaryLiftRegularization.first, hx,
      Real.zero_rpow (by linarith : 1 + α ≠ 0)]
  · exact liftFirstJet_scale_error ℓ hℓ a.s a.D x (a.b x) hx
      (a.error x) (a.bound_D x hx)
theorem hasFDerivAt_first (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (x : E) : HasFDerivAt a.first (a.second x) x := by
  by_cases hx : ℓ x = 0
  · have hb := eq_boundary_of_scale_error ℓ a.s a.b hα a.error hx
    have hd := hasFDerivAt_boundary_firstJet ℓ hℓ a.first (fun y ↦ a.b y • ℓ)
      hα (add_nonneg a.nonneg_C0 (div_nonneg a.nonneg_C1 (by norm_num)))
      a.nonneg_H (holder_smul_fixed a.b a.holder ℓ hℓ) (a.first_error hℓ hα) hx
    convert! hd using 1
    ext v w
    simp [BoundaryLiftRegularization.second, liftSecondJet_boundary ℓ a.s a.D a.DD hx, hb,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  · exact hasFDerivAt_liftFirstJet ℓ a.s a.D a.DD x (a.deriv_s x hx) (a.deriv_D x hx)
theorem second_error (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (x : E) :
    ‖a.second x - a.b x • ℓ.smulRight ℓ‖ ≤
      (a.C0 + 2 * a.C1 + a.C2 / 2) * |ℓ x| ^ α := by
  by_cases hx : ℓ x = 0
  · have hb := eq_boundary_of_scale_error ℓ a.s a.b hα a.error hx
    simp [BoundaryLiftRegularization.second, hb, hx,
      Real.zero_rpow hα.ne']
  · exact liftSecondJet_scale_error ℓ hℓ a.s a.D a.DD x (a.b x) hx
      (a.error x) (a.bound_D x hx) (a.bound_DD x hx)
theorem second_holder (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (hαone : α < 1) (x y : E) :
    ‖a.second x - a.second y‖ ≤ a.holderConstant * ‖x - y‖ ^ α := by
  apply holder_of_boundary_jet_and_derivative ℓ hℓ a.second
    (fun z ↦ a.b z • ℓ.smulRight ℓ) hα hαone
    (add_nonneg (add_nonneg a.nonneg_C0 (mul_nonneg (by norm_num) a.nonneg_C1))
      (div_nonneg a.nonneg_C2 (by norm_num))) a.nonneg_H
    (add_nonneg (add_nonneg (mul_nonneg (by norm_num) a.nonneg_C1)
      (mul_nonneg (by norm_num) a.nonneg_C2)) (div_nonneg a.nonneg_C3 (by norm_num)))
    (a.second_error hℓ hα)
    (holder_smul_fixed a.b a.holder (ℓ.smulRight ℓ) (norm_normalTensor_le ℓ hℓ))
  · intro z hz
    exact differentiableAt_liftSecondJet ℓ a.s a.D a.DD a.DDD z
      (a.deriv_s z hz) (a.deriv_D z hz) (a.deriv_DD z hz)
  · intro z hz
    exact liftSecondJet_derivative_scale_bound ℓ hℓ a.s a.D a.DD a.DDD z hz
      (a.deriv_s z hz) (a.deriv_D z hz) (a.deriv_DD z hz)
      (a.bound_D z hz) (a.bound_DD z hz) (a.bound_DDD z hz)
theorem contDiff_value (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (hαone : α < 1) : ContDiff ℝ 2 a.value := by
  exact contDiff_two_of_derivative_fields a.value a.first a.second
    (a.hasFDerivAt_value hℓ) (a.hasFDerivAt_first hℓ hα)
    (continuous_of_real_holder_bound a.second hα (a.second_holder hℓ hα hαone))
theorem fderiv_value (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1) :
    fderiv ℝ a.value = a.first := funext (fun x ↦ (a.hasFDerivAt_value hℓ x).fderiv)
theorem fderiv_fderiv_value (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) : fderiv ℝ (fderiv ℝ a.value) = a.second := by
  rw [a.fderiv_value hℓ]
  exact funext (fun x ↦ (a.hasFDerivAt_first hℓ hα x).fderiv)
end BoundaryLiftRegularization
end Rp.Sch
end
end
section
noncomputable section
open InnerProductSpace
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def normalProjectionMap (e : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ e).smulRight e
omit [FiniteDimensional ℝ E] in
theorem normalProjection_eq_half (e : E) (he : ‖e‖ = 1) (x : E) :
    normalProjection e x = (1 / 2 : ℝ) • (x + normalReflection e x) := by
  rw [normalReflection_apply e x he]
  dsimp only [normalProjection]
  module
omit [FiniteDimensional ℝ E] in
theorem norm_normalProjection_le (e : E) (he : ‖e‖ = 1) (x : E) :
    ‖normalProjection e x‖ ≤ ‖x‖ := by
  rw [normalProjection_eq_half e he, norm_smul, Real.norm_eq_abs]
  have hn : ‖normalReflection e x‖ = ‖x‖ := (normalReflection e).norm_map x
  have ht := norm_add_le x (normalReflection e x)
  rw [hn] at ht
  norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith
public def normalRegularizationMap (e : E) : E →L[ℝ] ℝ × E :=
  (innerSL ℝ e).prod (normalProjectionMap e)
omit [FiniteDimensional ℝ E] in
@[simp] theorem normalRegularizationMap_apply (e x : E) :
    normalRegularizationMap e x = (inner ℝ e x, normalProjection e x) := rfl
omit [FiniteDimensional ℝ E] in
theorem norm_normalRegularizationMap_le (e : E) (he : ‖e‖ = 1) :
    ‖normalRegularizationMap e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [normalRegularizationMap_apply, Prod.norm_def, max_le_iff, one_mul]
  constructor
  · simpa only [Real.norm_eq_abs, he, one_mul] using abs_real_inner_le_norm e x
  · exact norm_normalProjection_le e he x
end Rp.Sch
end
end
section
noncomputable section
namespace Rp.Sch
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local instance pullFGGroup : NormedAddCommGroup (F →L[ℝ] G) := inferInstance
local instance pullFGSpace : NormedSpace ℝ (F →L[ℝ] G) := inferInstance
local instance pullEGGroup : NormedAddCommGroup (E →L[ℝ] G) := inferInstance
local instance pullEGSpace : NormedSpace ℝ (E →L[ℝ] G) := inferInstance
local instance pullFFGGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullFFGSpace : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullEEGGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance pullEEGSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance pullEFGGroup : NormedAddCommGroup (E →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullEFGSpace : NormedSpace ℝ (E →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullFFFGGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullFFFGSpace : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullEEEGGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance pullEEEGSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] G) := inferInstance
public def precomposeJet (L : E →L[ℝ] F) : (F →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) :=
  (ContinuousLinearMap.compL ℝ E F G).flip L
@[simp] theorem precomposeJet_apply (L : E →L[ℝ] F) (T : F →L[ℝ] G) :
    precomposeJet L T = T.comp L := rfl
theorem norm_precomposeJet_apply (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (T : F →L[ℝ] G) : ‖precomposeJet L T‖ ≤ ‖T‖ := by
  exact (ContinuousLinearMap.opNorm_comp_le T L).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (norm_nonneg T))
theorem norm_precomposeJet (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) :
    ‖precomposeJet (G := G) L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  simpa only [one_mul] using norm_precomposeJet_apply L hL T
public def precomposeSecondJet (L : E →L[ℝ] F) :
    (F →L[ℝ] F →L[ℝ] G) →L[ℝ] (E →L[ℝ] E →L[ℝ] G) :=
  (ContinuousLinearMap.compL ℝ E (F →L[ℝ] G) (E →L[ℝ] G) (precomposeJet L)).comp
    (precomposeJet L)
@[simp] theorem precomposeSecondJet_apply (L : E →L[ℝ] F) (T : F →L[ℝ] F →L[ℝ] G) :
    precomposeSecondJet L T = (precomposeJet L).comp (T.comp L) := rfl
theorem norm_precomposeSecondJet_apply (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (T : F →L[ℝ] F →L[ℝ] G) : ‖precomposeSecondJet L T‖ ≤ ‖T‖ := by
  calc
    _ ≤ ‖precomposeJet L‖ * ‖T.comp L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖T.comp L‖ := mul_le_mul_of_nonneg_right (norm_precomposeJet L hL) (norm_nonneg _)
    _ ≤ ‖T‖ := by
      rw [one_mul]
      exact (ContinuousLinearMap.opNorm_comp_le T L).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (norm_nonneg T))
theorem norm_precomposeSecondJet (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) :
    ‖precomposeSecondJet (G := G) L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  simpa only [one_mul] using norm_precomposeSecondJet_apply L hL T
public def precomposeThirdJet (L : E →L[ℝ] F) (T : F →L[ℝ] F →L[ℝ] F →L[ℝ] G) :
    E →L[ℝ] E →L[ℝ] E →L[ℝ] G := (precomposeSecondJet L).comp (T.comp L)
theorem norm_precomposeThirdJet (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (T : F →L[ℝ] F →L[ℝ] F →L[ℝ] G) : ‖precomposeThirdJet L T‖ ≤ ‖T‖ := by
  calc
    _ ≤ ‖precomposeSecondJet (G := G) L‖ * ‖T.comp L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖T.comp L‖ := mul_le_mul_of_nonneg_right (norm_precomposeSecondJet L hL) (norm_nonneg _)
    _ ≤ ‖T‖ := by
      rw [one_mul]
      exact (ContinuousLinearMap.opNorm_comp_le T L).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (norm_nonneg T))
theorem hasFDerivAt_precomposeFirstJet (L : E →L[ℝ] F)
    (D : F → F →L[ℝ] G) (DD : F → F →L[ℝ] F →L[ℝ] G)
    (x : E) (hD : HasFDerivAt D (DD (L x)) (L x)) :
    HasFDerivAt (fun y ↦ precomposeJet L (D (L y))) (precomposeSecondJet L (DD (L x))) x := by
  exact (precomposeJet L).hasFDerivAt.comp x (hD.comp x L.hasFDerivAt)
theorem hasFDerivAt_precomposeSecondJet (L : E →L[ℝ] F)
    (DD : F → F →L[ℝ] F →L[ℝ] G) (DDD : F → F →L[ℝ] F →L[ℝ] F →L[ℝ] G)
    (x : E) (hDD : HasFDerivAt DD (DDD (L x)) (L x)) :
    HasFDerivAt (fun y ↦ precomposeSecondJet L (DD (L y)))
      (precomposeThirdJet L (DDD (L x))) x := by
  exact (precomposeSecondJet L).hasFDerivAt.comp x (hDD.comp x L.hasFDerivAt)
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set
open scoped ContDiff Topology
namespace Rp.Sch
open Rp.Quat Rp.Green
universe u v
variable {E A F : Type u} {T : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace T] [CompactSpace T] [T2Space T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T] {μ : Measure T} [IsFiniteMeasure μ]
omit [CompleteSpace F] in
theorem hasFDerivAt_weighted_kernel_integral {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (w : T → ℝ) (hw : Continuous w)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t, w t • K (y, s t) ∂μ)
      (∫ t, w t • Rp.Green.partialFirstDerivative K (x, s t) ∂μ) x := by
  have hmap : Continuous (fun p : E × T => (p.1, s p.2)) :=
    continuous_fst.prodMk (hs.comp continuous_snd)
  have hmaps : MapsTo (fun p : E × T => (p.1, s p.2)) (U ×ˢ univ) Ω :=
    fun p hp => hdom p.1 hp.1 p.2
  have hcont : ContinuousOn (fun p : E × T => w p.2 • K (p.1, s p.2)) (U ×ˢ univ) :=
    (hw.comp continuous_snd).continuousOn.smul (hK.continuousOn.comp hmap.continuousOn hmaps)
  have hd (y : E) (hy : y ∈ U) (t : T) :
      HasFDerivAt (fun z => w t • K (z, s t)) (w t • Rp.Green.partialFirstDerivative K (y, s t)) y :=
    (Rp.Green.hasFDerivAt_first_section hΩ hK y (s t) (hdom y hy t)).const_smul (w t)
  have hdcont : ContinuousOn (fun p : E × T =>
      fderiv ℝ (fun z => w p.2 • K (z, s p.2)) p.1) (U ×ˢ univ) := by
    apply ((hw.comp continuous_snd).continuousOn.smul
      ((Rp.Green.contDiffOn_partialFirstDerivative hΩ hK).continuousOn.comp hmap.continuousOn hmaps)).congr
    intro p hp
    exact (hd p.1 hp.1 p.2).fderiv
  have h := Rp.Quat.hasFDerivAt_integral_compact hU (fun y t => w t • K (y, s t)) hx hcont hdcont
    (fun y hy t => (hd y hy t).differentiableAt) (μ := μ)
  have he : (fun t => fderiv ℝ (fun y => w t • K (y, s t)) x) =
      (fun t => w t • Rp.Green.partialFirstDerivative K (x, s t)) := funext fun t => (hd x hx t).fderiv
  rw [he] at h
  exact h
theorem contDiffOn_weighted_kernel_integral_nat (n : ℕ) {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (w : T → ℝ) (hw : Continuous w)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) :
    ContDiffOn ℝ n (fun y => ∫ t, w t • K (y, s t) ∂μ) U := by
  induction n generalizing F with
  | zero =>
    apply contDiffOn_zero.mpr
    intro x hx
    exact (hasFDerivAt_weighted_kernel_integral hU hΩ K hK s hs w hw hdom hx).continuousAt.continuousWithinAt
  | succ n ih =>
    have hd : DifferentiableOn ℝ (fun y => ∫ t, w t • K (y, s t) ∂μ) U := fun x hx =>
      (hasFDerivAt_weighted_kernel_integral hU hΩ K hK s hs w hw hdom hx).differentiableAt.differentiableWithinAt
    have hid := ih (Rp.Green.partialFirstDerivative K) (Rp.Green.contDiffOn_partialFirstDerivative hΩ hK)
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨hd, by simp, ?_⟩
    apply hid.congr
    intro x hx
    exact (hasFDerivAt_weighted_kernel_integral hU hΩ K hK s hs w hw hdom hx).fderiv
theorem contDiffOn_weighted_kernel_integral {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (w : T → ℝ) (hw : Continuous w)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) :
    ContDiffOn ℝ ∞ (fun y => ∫ t, w t • K (y, s t) ∂μ) U := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_weighted_kernel_integral_nat n hU hΩ K hK s hs w hw hdom
end Rp.Sch
end
end
section
noncomputable section
open Set
namespace Rp.Sch
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem iteratedFDeriv_affine_scalar (f : E → F) {t : ℝ} (ht : t ≠ 0)
    (z x : E) (n : ℕ) :
    iteratedFDeriv ℝ n (fun y => f (t • y + z)) x =
      t ^ n • iteratedFDeriv ℝ n f (t • x + z) := by
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse
    (t • ContinuousLinearMap.id ℝ E) (t⁻¹ • ContinuousLinearMap.id ℝ E)
    (fun y => by simp [smul_smul, ht]) (fun y => by simp [smul_smul, ht])
  have hi := L.iteratedFDerivWithin_comp_right (fun y => f (y + z))
    uniqueDiffOn_univ (mem_univ (L x)) n
  simp only [preimage_univ, iteratedFDerivWithin_univ] at hi
  change iteratedFDeriv ℝ n ((fun y => f (y + z)) ∘ L) x = _
  rw [hi, iteratedFDeriv_comp_add_right]
  ext v
  change iteratedFDeriv ℝ n f (t • x + z) (fun i => t • v i) =
    (t ^ n) • iteratedFDeriv ℝ n f (t • x + z) v
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ n f (t • x + z)).map_smul_univ (fun _ => t) v
theorem norm_iteratedFDeriv_affine_scalar (f : E → F) {t : ℝ} (ht : t ≠ 0)
    (z x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f (t • y + z)) x‖ =
      |t| ^ n * ‖iteratedFDeriv ℝ n f (t • x + z)‖ := by
  rw [iteratedFDeriv_affine_scalar f ht z x n, norm_smul, Real.norm_eq_abs, abs_pow]
theorem norm_iteratedFDeriv_sub_const (f : E → F) (c : F) (x : E) {n : ℕ} (hn : n ≠ 0) :
    ‖iteratedFDeriv ℝ n (fun y => f y - c) x‖ = ‖iteratedFDeriv ℝ n f x‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv]
  congr 2
  funext y
  exact fderiv_sub_const c
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace Rp.Sch
open Rp.Hld
public def boundaryMollifier (m : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩
public def regularizedTrace {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ y, (boundaryMollifier m).normed volume y * h (x - t • y)
theorem integrable_regularizedTrace {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Continuous h)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun y ↦ (boundaryMollifier m).normed volume y * h (x - t • y)) := by
  have hc : Continuous (fun y : EuclideanSpace ℝ (Fin m) ↦ h (x - t • y)) :=
    hh.comp (continuous_const.sub (continuous_id.const_smul t))
  have hρ : Continuous ((boundaryMollifier m).normed volume) :=
    (boundaryMollifier m).continuous_normed
  have hs : HasCompactSupport (fun y ↦ (boundaryMollifier m).normed volume y * h (x - t • y)) := by
    exact ((boundaryMollifier m).hasCompactSupport_normed (μ := volume)).mul_right
  exact (hρ.mul hc).integrable_of_hasCompactSupport hs
@[simp] theorem regularizedTrace_zero {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace h 0 x = h x := by
  simp only [regularizedTrace, zero_smul, sub_zero, integral_mul_const,
    (boundaryMollifier m).integral_normed, one_mul]
theorem norm_regularizedTrace_le {m : ℕ} {α : ℝ}
    (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    |regularizedTrace (Rp.Hld.HolderMap.value h) t x| ≤ ‖h‖ := by
  have hb : ∀ᵐ y, ‖(boundaryMollifier m).normed volume y *
      Rp.Hld.HolderMap.value h (x - t • y)‖ ≤ (boundaryMollifier m).normed volume y * ‖h‖ := by
    filter_upwards with y
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ((boundaryMollifier m).nonneg_normed y)]
    exact mul_le_mul_of_nonneg_left (Rp.Hld.HolderMap.norm_value_le h _)
      ((boundaryMollifier m).nonneg_normed y)
  have hi := ((boundaryMollifier m).integrable_normed (μ := volume)).mul_const ‖h‖
  simpa only [regularizedTrace, Real.norm_eq_abs, integral_mul_const,
    (boundaryMollifier m).integral_normed, one_mul] using norm_integral_le_of_norm_le hi hb
theorem regularizedTrace_sub {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Continuous h)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace h t x - h x =
      ∫ y, (boundaryMollifier m).normed volume y * (h (x - t • y) - h x) := by
  have hc : h x = ∫ y, (boundaryMollifier m).normed volume y * h x := by
    rw [integral_mul_const, (boundaryMollifier m).integral_normed, one_mul]
  change (∫ y, (boundaryMollifier m).normed volume y * h (x - t • y)) - h x = _
  conv_lhs => rw [hc]
  rw [← integral_sub (integrable_regularizedTrace h hh t x)
    (((boundaryMollifier m).integrable_normed (μ := volume)).mul_const (h x))]
  apply integral_congr_ae
  filter_upwards with y
  ring
theorem norm_regularizedTrace_sub_le {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    |regularizedTrace (Rp.Hld.HolderMap.value h) t x - Rp.Hld.HolderMap.value h x| ≤ ‖h‖ * |t| ^ α := by
  rw [regularizedTrace_sub _ (Rp.Hld.HolderMap.value h).continuous]
  have hb : ∀ᵐ y, ‖(boundaryMollifier m).normed volume y *
      (Rp.Hld.HolderMap.value h (x - t • y) - Rp.Hld.HolderMap.value h x)‖ ≤
      (boundaryMollifier m).normed volume y * (‖h‖ * |t| ^ α) := by
    filter_upwards with y
    by_cases hy : (boundaryMollifier m).normed volume y = 0
    · simp [hy]
    have hymem : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 := by
      change y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (boundaryMollifier m).rOut
      rw [← (boundaryMollifier m).support_normed_eq (μ := volume)]
      exact hy
    have hynorm : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hymem).le
    have hd : ‖x - t • y - x‖ ≤ |t| := by
      have he : x - t • y - x = -(t • y) := by abel
      rw [he, norm_neg, norm_smul, Real.norm_eq_abs]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hynorm (abs_nonneg t)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ((boundaryMollifier m).nonneg_normed y)]
    apply mul_le_mul_of_nonneg_left _ ((boundaryMollifier m).nonneg_normed y)
    have hh := Rp.Hld.HolderMap.norm_sub_le h (x - t • y) x
    rw [dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hd hα) (norm_nonneg h))
  have hi := ((boundaryMollifier m).integrable_normed (μ := volume)).mul_const (‖h‖ * |t| ^ α)
  simpa only [Real.norm_eq_abs, integral_mul_const,
    (boundaryMollifier m).integral_normed, one_mul] using norm_integral_le_of_norm_le hi hb
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped ContDiff Topology
namespace Rp.Sch
public def boundarySmoothingKernel (m : ℕ)
    (q : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  (|q.1.1| ^ m)⁻¹ * (boundaryMollifier m).normed volume (q.1.1⁻¹ • (q.1.2 - q.2))
theorem regularizedTrace_kernel {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    {t : ℝ} (ht : t ≠ 0) (z : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace h t z = ∫ y, boundarySmoothingKernel m ((t, z), y) * h y := by
  let f := fun y : EuclideanSpace ℝ (Fin m) =>
    (boundaryMollifier m).normed volume (t⁻¹ • y) * h (z - y)
  have hi := Measure.integral_comp_smul volume f t
  have he : (fun y => f (t • y)) =
      (fun y => (boundaryMollifier m).normed volume y * h (z - t • y)) := by
    funext y
    simp only [f, inv_smul_smul₀ ht]
  rw [he] at hi
  change regularizedTrace h t z = _ at hi
  rw [finrank_euclideanSpace, Fintype.card_fin, abs_inv, abs_pow, smul_eq_mul] at hi
  rw [hi]
  have hs := integral_sub_left_eq_self f volume z
  rw [← hs, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [boundarySmoothingKernel, f, sub_sub_cancel]
  ring
theorem contDiffOn_boundarySmoothingKernel (m : ℕ) :
    ContDiffOn ℝ ∞ (boundarySmoothingKernel m) {q | q.1.1 ≠ 0} := by
  intro q hq
  have ht : ContDiffAt ℝ ∞ (fun p : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) => p.1.1) q :=
    contDiffAt_fst.fst
  have hz : ContDiffAt ℝ ∞ (fun p : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) => p.1.2 - p.2) q :=
    contDiffAt_fst.snd.sub contDiffAt_snd
  have harg := (ht.inv hq).smul hz
  have hρ : ContDiff ℝ ∞ ((boundaryMollifier m).normed volume) :=
    (boundaryMollifier m).contDiff_normed (μ := volume)
  exact (((ht.abs hq).pow m).inv (pow_ne_zero _ (abs_ne_zero.mpr hq))).mul
    (hρ.contDiffAt.comp q harg) |>.contDiffWithinAt
theorem boundarySmoothingKernel_eq_zero {m : ℕ} {t : ℝ} (ht : t ≠ 0)
    (z y : EuclideanSpace ℝ (Fin m)) (hy : |t| + ‖z‖ < ‖y‖) :
    boundarySmoothingKernel m ((t, z), y) = 0 := by
  suffices hzero : (boundaryMollifier m).normed volume (t⁻¹ • (z - y)) = 0 by
    simp only [boundarySmoothingKernel, hzero, mul_zero]
  by_contra hn
  have hm : t⁻¹ • (z - y) ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    change t⁻¹ • (z - y) ∈ ball (0 : EuclideanSpace ℝ (Fin m)) (boundaryMollifier m).rOut
    rw [← (boundaryMollifier m).support_normed_eq (μ := volume)]
    exact hn
  have hb : ‖z - y‖ < |t| := by
    have hh := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hm) (abs_pos.mpr ht)
    rw [← Real.norm_eq_abs t, ← norm_smul, smul_inv_smul₀ ht, mul_one] at hh
    simpa only [Real.norm_eq_abs] using hh
  have hn := norm_sub_le z (z - y)
  rw [sub_sub_cancel] at hn
  linarith
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped ContDiff Topology
namespace Rp.Sch
public def smoothingParameterSet (m : ℕ) (R : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
  {p | p.1 ≠ 0 ∧ |p.1| + ‖p.2‖ < R}
theorem isOpen_smoothingParameterSet (m : ℕ) (R : ℝ) : IsOpen (smoothingParameterSet m R) :=
  (isOpen_ne.preimage continuous_fst).inter
    (isOpen_lt (continuous_fst.abs.add continuous_snd.norm) continuous_const)
theorem regularizedTrace_eq_ball_kernel {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    {R : ℝ} {p : ℝ × EuclideanSpace ℝ (Fin m)} (hp : p ∈ smoothingParameterSet m R) :
    regularizedTrace h p.1 p.2 =
      ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin m)) R, boundarySmoothingKernel m (p, y) * h y := by
  rw [regularizedTrace_kernel h hp.1]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hn : R < ‖y‖ := lt_of_not_ge (fun hn => hy (mem_closedBall_zero_iff.mpr hn))
  rw [boundarySmoothingKernel_eq_zero hp.1 p.2 y (hp.2.trans hn), zero_mul]
theorem contDiffOn_regularizedTrace_parameterSet {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Continuous h) (R : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2)
      (smoothingParameterSet m R) := by
  let K := closedBall (0 : EuclideanSpace ℝ (Fin m)) R
  have hK : IsCompact K := isCompact_closedBall _ _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
  let ν : Measure K := (volume.restrict K).comap Subtype.val
  have hΩ : IsOpen {q : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) | q.1.1 ≠ 0} :=
    isOpen_ne.preimage (continuous_fst.fst)
  have hs := contDiffOn_weighted_kernel_integral (μ := ν)
    (isOpen_smoothingParameterSet m R) hΩ (boundarySmoothingKernel m)
    (contDiffOn_boundarySmoothingKernel m) (fun t : K => (t : EuclideanSpace ℝ (Fin m)))
    continuous_subtype_val (fun t : K => h t) (hh.comp continuous_subtype_val)
    (fun p hp _ => hp.1)
  apply hs.congr
  intro p hp
  rw [regularizedTrace_eq_ball_kernel h hp]
  have he := integral_subtype_comap (μ := volume.restrict K) hK.isClosed.measurableSet
    (fun y => boundarySmoothingKernel m (p, y) * h y)
  simpa only [ν, Measure.restrict_restrict hK.isClosed.measurableSet, inter_self,
    smul_eq_mul, mul_comm] using he.symm
theorem contDiffAt_regularizedTrace {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Continuous h)
    (p : ℝ × EuclideanSpace ℝ (Fin m)) (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h q.1 q.2) p := by
  let R := |p.1| + ‖p.2‖ + 1
  have hmem : p ∈ smoothingParameterSet m R := ⟨hp, by dsimp [R]; linarith⟩
  exact (contDiffOn_regularizedTrace_parameterSet h hh R p hmem).contDiffAt
    ((isOpen_smoothingParameterSet m R).mem_nhds hmem)
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set
namespace Rp.Sch
theorem regularizedTrace_sub_const {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : Continuous h) (c t : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace (fun y => h y - c) t z = regularizedTrace h t z - c := by
  unfold regularizedTrace
  simp_rw [mul_sub]
  rw [integral_sub (integrable_regularizedTrace h hh t z)
    ((boundaryMollifier m).integrable_normed.mul_const c), integral_mul_const,
    (boundaryMollifier m).integral_normed, one_mul]
theorem regularizedTrace_affine_data {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (t s : ℝ) (z x : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace (fun y => h (z + t • y)) s x =
      regularizedTrace h (t * s) (z + t • x) := by
  unfold regularizedTrace
  apply integral_congr_ae
  filter_upwards with y
  congr 2
  simp only [smul_sub, smul_smul]
  abel
theorem regularizedTrace_affine_cancel {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : Continuous h) (t : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
      regularizedTrace (fun y => h (z + t • y) - h z) p.1 p.2) =
    (fun p => regularizedTrace h (t • p + (0, z)).1 (t • p + (0, z)).2 - h z) := by
  funext p
  have hc : Continuous (fun y : EuclideanSpace ℝ (Fin m) => h (z + t • y)) :=
    hh.comp (continuous_const.add (continuous_id.const_smul t))
  rw [regularizedTrace_sub_const (fun y => h (z + t • y)) hc, regularizedTrace_affine_data]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, add_zero,
    add_comm z]
theorem regularizedTrace_derivative_scaling {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : Continuous h) {t : ℝ} (ht : t ≠ 0) (z : EuclideanSpace ℝ (Fin m))
    {n : ℕ} (hn : n ≠ 0) :
    ‖iteratedFDeriv ℝ n (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
      regularizedTrace (fun y => h (z + t • y) - h z) p.1 p.2) (1, 0)‖ =
    |t| ^ n * ‖iteratedFDeriv ℝ n (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
      regularizedTrace h p.1 p.2) (t, z)‖ := by
  rw [regularizedTrace_affine_cancel h hh t z, norm_iteratedFDeriv_sub_const _ _ _ hn]
  have hs := norm_iteratedFDeriv_affine_scalar
    (fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2) ht (0, z) (1, 0) n
  simpa only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, Prod.mk_add_mk, add_zero, zero_add] using hs
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Filter
open scoped ContDiff Topology
namespace Rp.Sch
open Rp.Quat Rp.Green
universe u v
variable {E A F : Type u} {T : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace T] [CompactSpace T] [T2Space T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T] {μ : Measure T} [IsFiniteMeasure μ]
local instance kernelJetFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance kernelJetFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance kernelJetSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance kernelJetSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance kernelJetThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance kernelJetThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance kernelJetFirstComplete : CompleteSpace (E →L[ℝ] F) := ContinuousLinearMap.instCompleteSpace
local instance kernelJetSecondComplete : CompleteSpace (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.instCompleteSpace
local instance kernelJetThirdComplete : CompleteSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.instCompleteSpace
omit [CompleteSpace F] in
theorem weighted_kernel_integral_three_derivatives {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (w : T → ℝ) (hw : Continuous w)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) {x : E} (hx : x ∈ U) :
    let I := fun y => ∫ t, w t • K (y, s t) ∂μ
    fderiv ℝ I x = (∫ t, w t • Rp.Green.partialFirstDerivative K (x, s t) ∂μ) ∧
    fderiv ℝ (fderiv ℝ I) x =
      (∫ t, w t • Rp.Green.partialFirstDerivative (Rp.Green.partialFirstDerivative K) (x, s t) ∂μ) ∧
    fderiv ℝ (fderiv ℝ (fderiv ℝ I)) x =
      (∫ t, w t • Rp.Green.partialFirstDerivative (Rp.Green.partialFirstDerivative (Rp.Green.partialFirstDerivative K)) (x, s t) ∂μ) := by
  dsimp only
  let K₁ := Rp.Green.partialFirstDerivative K
  let K₂ := Rp.Green.partialFirstDerivative K₁
  have hK₁ := Rp.Green.contDiffOn_partialFirstDerivative hΩ hK
  have hK₂ := Rp.Green.contDiffOn_partialFirstDerivative hΩ hK₁
  have h₁ (y : E) (hy : y ∈ U) :=
    (hasFDerivAt_weighted_kernel_integral hU hΩ K hK s hs w hw hdom hy (μ := μ)).fderiv
  have h₂ (y : E) (hy : y ∈ U) :
      fderiv ℝ (fderiv ℝ (fun z => ∫ t, w t • K (z, s t) ∂μ)) y =
        ∫ t, w t • K₂ (y, s t) ∂μ := by
    have he : (fderiv ℝ (fun z => ∫ t, w t • K (z, s t) ∂μ)) =ᶠ[𝓝 y]
        (fun z => ∫ t, w t • K₁ (z, s t) ∂μ) := by
      filter_upwards [hU.mem_nhds hy] with z hz using h₁ z hz
    rw [he.fderiv_eq]
    exact (hasFDerivAt_weighted_kernel_integral hU hΩ K₁ hK₁ s hs w hw hdom hy (μ := μ)).fderiv
  refine ⟨h₁ x hx, h₂ x hx, ?_⟩
  have he : (fderiv ℝ (fderiv ℝ (fun z => ∫ t, w t • K (z, s t) ∂μ))) =ᶠ[𝓝 x]
      (fun z => ∫ t, w t • K₂ (z, s t) ∂μ) := by
    filter_upwards [hU.mem_nhds hx] with z hz using h₂ z hz
  rw [he.fderiv_eq]
  exact (hasFDerivAt_weighted_kernel_integral hU hΩ K₂ hK₂ s hs w hw hdom hx (μ := μ)).fderiv
omit [CompleteSpace F] [TopologicalSpace T] [CompactSpace T] [T2Space T] [SecondCountableTopology T] [BorelSpace T] in
theorem norm_weighted_integral_le (f : T → F) (w : T → ℝ) {M W : ℝ}
    (hf : ∀ t, ‖f t‖ ≤ M) (hw : ∀ t, |w t| ≤ W) (hM : 0 ≤ M) :
    ‖∫ t, w t • f t ∂μ‖ ≤ μ.real univ * (W * M) := by
  have hb : ∀ᵐ t ∂μ, ‖w t • f t‖ ≤ W * M := by
    filter_upwards with t
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hf t) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hw t) hM)
  have hi := norm_integral_le_of_norm_le (integrable_const (W * M) (μ := μ)) hb
  simpa only [integral_const, smul_eq_mul] using hi
omit [CompleteSpace F] in
theorem exists_weighted_kernel_three_bound {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) {x : E} (hx : x ∈ U) :
    ∃ C > 0, ∀ (w : T → ℝ), Continuous w → ∀ W, 0 ≤ W → (∀ t, |w t| ≤ W) →
      let I := fun y => ∫ t, w t • K (y, s t) ∂μ
      ‖fderiv ℝ I x‖ ≤ C * W ∧
      ‖fderiv ℝ (fderiv ℝ I) x‖ ≤ C * W ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ I)) x‖ ≤ C * W := by
  have hsect {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (g : E × A → G) (hg : ContinuousOn g Ω) : Continuous (fun t => g (x, s t)) := by
    rw [← continuousOn_univ]
    exact hg.comp (continuous_const.prodMk hs).continuousOn (fun t _ => hdom x hx t)
  let K₁ := Rp.Green.partialFirstDerivative K
  let K₂ := Rp.Green.partialFirstDerivative K₁
  let K₃ := Rp.Green.partialFirstDerivative K₂
  have hK₁ := Rp.Green.contDiffOn_partialFirstDerivative hΩ hK
  have hK₂ := Rp.Green.contDiffOn_partialFirstDerivative hΩ hK₁
  have hK₃ := Rp.Green.contDiffOn_partialFirstDerivative hΩ hK₂
  obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn (hsect K₁ hK₁.continuousOn).continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_univ.exists_bound_of_continuousOn (hsect K₂ hK₂.continuousOn).continuousOn
  obtain ⟨M₃, hM₃⟩ := isCompact_univ.exists_bound_of_continuousOn (hsect K₃ hK₃.continuousOn).continuousOn
  let M := |M₁| + |M₂| + |M₃| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hm₁ : ∀ t, ‖K₁ (x, s t)‖ ≤ M := by
    intro t
    have ht := hM₁ t (mem_univ t)
    dsimp [M]
    linarith [le_abs_self M₁, abs_nonneg M₂, abs_nonneg M₃]
  have hm₂ : ∀ t, ‖K₂ (x, s t)‖ ≤ M := by
    intro t
    have ht := hM₂ t (mem_univ t)
    dsimp [M]
    linarith [le_abs_self M₂, abs_nonneg M₁, abs_nonneg M₃]
  have hm₃ : ∀ t, ‖K₃ (x, s t)‖ ≤ M := by
    intro t
    have ht := hM₃ t (mem_univ t)
    dsimp [M]
    linarith [le_abs_self M₃, abs_nonneg M₁, abs_nonneg M₂]
  refine ⟨(μ.real univ + 1) * M, mul_pos (by positivity) hM, ?_⟩
  intro w hw W hW hsup
  dsimp only
  obtain ⟨h₁, h₂, h₃⟩ := weighted_kernel_integral_three_derivatives hU hΩ K hK s hs w hw hdom hx (μ := μ)
  rw [h₁, h₂, h₃]
  have hbound : μ.real univ * (W * M) ≤ (μ.real univ + 1) * M * W := by
    nlinarith [mul_nonneg hW hM.le]
  exact ⟨(norm_weighted_integral_le _ w hm₁ hsup hM.le).trans hbound,
    (norm_weighted_integral_le _ w hm₂ hsup hM.le).trans hbound,
    (norm_weighted_integral_le _ w hm₃ hsup hM.le).trans hbound⟩
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped ContDiff Topology
namespace Rp.Sch
local instance unitJetFirstGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance unitJetFirstSpace (m : ℕ) : NormedSpace ℝ ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance unitJetSecondGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance unitJetSecondSpace (m : ℕ) : NormedSpace ℝ ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance unitJetThirdGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem exists_regularizedTrace_unit_three_bound (m : ℕ) :
    ∃ C > 0, ∀ (h : EuclideanSpace ℝ (Fin m) → ℝ), Continuous h →
      ∀ W, 0 ≤ W → (∀ y, ‖y‖ ≤ 3 → |h y| ≤ W) →
      let S := fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2
      ‖fderiv ℝ S (1, 0)‖ ≤ C * W ∧
      ‖fderiv ℝ (fderiv ℝ S) (1, 0)‖ ≤ C * W ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ S)) (1, 0)‖ ≤ C * W := by
  let K := closedBall (0 : EuclideanSpace ℝ (Fin m)) 3
  have hK : IsCompact K := isCompact_closedBall _ _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
  let ν : Measure K := (volume.restrict K).comap Subtype.val
  have hΩ : IsOpen {q : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) | q.1.1 ≠ 0} :=
    isOpen_ne.preimage continuous_fst.fst
  have hx : (1, (0 : EuclideanSpace ℝ (Fin m))) ∈ smoothingParameterSet m 3 := by
    constructor <;> norm_num
  obtain ⟨C, hC, hb⟩ := exists_weighted_kernel_three_bound (μ := ν)
    (isOpen_smoothingParameterSet m 3) hΩ (boundarySmoothingKernel m)
    (contDiffOn_boundarySmoothingKernel m) (fun t : K => (t : EuclideanSpace ℝ (Fin m)))
    continuous_subtype_val (fun p hp _ => hp.1) hx
  refine ⟨C, hC, ?_⟩
  intro h hh W hW hsup
  have hbounds := hb (fun t : K => h t) (hh.comp continuous_subtype_val) W hW
    (fun t => hsup t (mem_closedBall_zero_iff.mp t.property))
  have he : (fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2) =ᶠ[𝓝 (1, 0)]
      (fun p => ∫ t : K, h t • boundarySmoothingKernel m (p, t) ∂ν) := by
    filter_upwards [(isOpen_smoothingParameterSet m 3).mem_nhds hx] with p hp
    rw [regularizedTrace_eq_ball_kernel h hp]
    have hi := integral_subtype_comap (μ := volume.restrict K) hK.isClosed.measurableSet
      (fun y => boundarySmoothingKernel m (p, y) * h y)
    simpa only [ν, Measure.restrict_restrict hK.isClosed.measurableSet, inter_self,
      smul_eq_mul, mul_comm] using hi.symm
  dsimp only
  rw [he.fderiv_eq, he.fderiv.fderiv_eq, he.fderiv.fderiv.fderiv_eq]
  exact hbounds
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set
namespace Rp.Sch
open Rp.Hld
theorem exists_regularizedTrace_unit_iterated_bound (m : ℕ) :
    ∃ C > 0, ∀ (h : EuclideanSpace ℝ (Fin m) → ℝ), Continuous h →
      ∀ W, 0 ≤ W → (∀ y, ‖y‖ ≤ 3 → |h y| ≤ W) → ∀ n : ℕ, 1 ≤ n → n ≤ 3 →
      ‖iteratedFDeriv ℝ n (fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2)
        (1, 0)‖ ≤ C * W := by
  obtain ⟨C, hC, hb⟩ := exists_regularizedTrace_unit_three_bound m
  refine ⟨C, hC, ?_⟩
  intro h hh W hW hsup n hn hn3
  obtain ⟨h₁, h₂, h₃⟩ := hb h hh W hW hsup
  interval_cases n
  · simpa only [norm_iteratedFDeriv_one] using h₁
  · rw [show 2 = 1 + 1 by rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    exact h₂
  · rw [show 3 = 2 + 1 by rfl, ← norm_iteratedFDeriv_fderiv,
      show 2 = 1 + 1 by rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    exact h₃
theorem exists_regularizedTrace_holder_derivative_bound (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      ∀ (p : ℝ × EuclideanSpace ℝ (Fin m)), p.1 ≠ 0 → ∀ n : ℕ, 1 ≤ n → n ≤ 3 →
      ‖iteratedFDeriv ℝ n (fun q : ℝ × EuclideanSpace ℝ (Fin m) =>
        regularizedTrace (Rp.Hld.HolderMap.value h) q.1 q.2) p‖ ≤
        C * ‖h‖ * |p.1| ^ (α - (n : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := exists_regularizedTrace_unit_iterated_bound m
  refine ⟨C * (3 : ℝ) ^ α, mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro h p hp n hn hn3
  let g := fun y : EuclideanSpace ℝ (Fin m) => Rp.Hld.HolderMap.value h (p.2 + p.1 • y) - Rp.Hld.HolderMap.value h p.2
  have hg : Continuous g := ((Rp.Hld.HolderMap.value h).continuous.comp
    (continuous_const.add (continuous_id.const_smul p.1))).sub continuous_const
  have hsup : ∀ y, ‖y‖ ≤ 3 → |g y| ≤ ‖h‖ * |p.1| ^ α * (3 : ℝ) ^ α := by
    intro y hy
    have ht := Rp.Hld.HolderMap.norm_sub_le h (p.2 + p.1 • y) p.2
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at ht
    have hh := Real.rpow_le_rpow (mul_nonneg (abs_nonneg p.1) (norm_nonneg y))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg p.1)) hα
    calc
      |g y| ≤ ‖h‖ * (|p.1| * ‖y‖) ^ α := by simpa only [g, Real.norm_eq_abs] using ht
      _ ≤ ‖h‖ * (|p.1| * 3) ^ α := mul_le_mul_of_nonneg_left hh (norm_nonneg _)
      _ = ‖h‖ * |p.1| ^ α * (3 : ℝ) ^ α := by rw [Real.mul_rpow (abs_nonneg _) (by norm_num)]; ring
  have hunit := hb g hg (‖h‖ * |p.1| ^ α * (3 : ℝ) ^ α) (by positivity) hsup n hn hn3
  rw [show g = (fun y => Rp.Hld.HolderMap.value h (p.2 + p.1 • y) - Rp.Hld.HolderMap.value h p.2) by rfl,
    regularizedTrace_derivative_scaling _ (Rp.Hld.HolderMap.value h).continuous hp p.2 (by omega)] at hunit
  have htp : 0 < |p.1| := abs_pos.mpr hp
  have hpow : |p.1| ^ (α - (n : ℝ)) * |p.1| ^ n = |p.1| ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_add htp]
    congr 1
    ring
  apply (mul_le_mul_iff_right₀ (pow_pos htp n)).mp
  calc
    _ ≤ C * (‖h‖ * |p.1| ^ α * (3 : ℝ) ^ α) := hunit
    _ = |p.1| ^ n * (C * (3 : ℝ) ^ α * ‖h‖ * |p.1| ^ (α - (n : ℝ))) := by
      rw [← hpow]
      ring
end Rp.Sch
end
end
section
noncomputable section
namespace Rp.Sch
open Rp.Hld
local instance smoothingFirstGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance smoothingFirstSpace (m : ℕ) : NormedSpace ℝ ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance smoothingSecondGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance smoothingSecondSpace (m : ℕ) : NormedSpace ℝ ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance smoothingThirdGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem exists_regularizedTrace_three_derivative_bound (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      ∀ (p : ℝ × EuclideanSpace ℝ (Fin m)), p.1 ≠ 0 →
      let S := fun q : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace (Rp.Hld.HolderMap.value h) q.1 q.2
      ‖fderiv ℝ S p‖ ≤ C * ‖h‖ * |p.1| ^ (α - 1) ∧
      ‖fderiv ℝ (fderiv ℝ S) p‖ ≤ C * ‖h‖ * |p.1| ^ (α - 2) ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ S)) p‖ ≤ C * ‖h‖ * |p.1| ^ (α - 3) := by
  obtain ⟨C, hC, hb⟩ := exists_regularizedTrace_holder_derivative_bound m hα
  refine ⟨C, hC, ?_⟩
  intro h p hp
  dsimp only
  have h₁ := hb h p hp 1 (by omega) (by omega)
  have h₂ := hb h p hp 2 (by omega) (by omega)
  have h₃ := hb h p hp 3 (by omega) (by omega)
  simp only [norm_iteratedFDeriv_one, Nat.cast_one] at h₁
  rw [show 2 = 1 + 1 by rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h₂
  rw [show 3 = 2 + 1 by rfl, ← norm_iteratedFDeriv_fderiv,
    show 2 = 1 + 1 by rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h₃
  exact ⟨h₁, by norm_num only [Nat.cast_add, Nat.cast_one] at h₂; exact h₂,
    by norm_num only [Nat.cast_add, Nat.cast_one] at h₃; exact h₃⟩
end Rp.Sch
end
end
section
noncomputable section
namespace Rp.Sch
open Rp.Hld
variable {m : ℕ} {α : ℝ}
local instance dataFirstGroup : NormedAddCommGroup ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
local instance dataFirstSpace : NormedSpace ℝ ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
local instance dataSecondGroup : NormedAddCommGroup ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
local instance dataSecondSpace : NormedSpace ℝ ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
local instance dataThirdGroup : NormedAddCommGroup ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
local instance dataThirdSpace : NormedSpace ℝ ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
theorem regularizedTrace_three_derivatives (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (p : (ℝ × (EuclideanSpace ℝ (Fin m)))) (hp : p.1 ≠ 0) :
    let S := fun q : (ℝ × (EuclideanSpace ℝ (Fin m))) ↦ regularizedTrace (Rp.Hld.HolderMap.value h) q.1 q.2
    HasFDerivAt S (fderiv ℝ S p) p ∧
      HasFDerivAt (fderiv ℝ S) (fderiv ℝ (fderiv ℝ S) p) p ∧
      HasFDerivAt (fderiv ℝ (fderiv ℝ S)) (fderiv ℝ (fderiv ℝ (fderiv ℝ S)) p) p := by
  dsimp only
  have hs := contDiffAt_regularizedTrace (Rp.Hld.HolderMap.value h) (Rp.Hld.HolderMap.value h).continuous p hp
  have hs1 := hs.fderiv_right (m := 2) (WithTop.coe_le_coe.mpr le_top)
  have hs2 := hs1.fderiv_right (m := 1) (by norm_num)
  exact ⟨(hs.differentiableAt (by simp)).hasFDerivAt,
    (hs1.differentiableAt (by norm_num)).hasFDerivAt,
    (hs2.differentiableAt (by norm_num)).hasFDerivAt⟩
theorem exists_boundaryLiftRegularization (hα : 0 ≤ α) (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1)
    (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    ∃ a : BoundaryLiftRegularization (innerSL ℝ e) α,
      a.s = (fun x ↦ regularizedTrace (Rp.Hld.HolderMap.value h) (inner ℝ e x) (normalProjection e x)) ∧
      a.b = (fun x ↦ Rp.Hld.HolderMap.value h (normalProjection e x)) := by
  obtain ⟨C, hC, hb⟩ := exists_regularizedTrace_three_derivative_bound m hα
  let L := normalRegularizationMap e
  let S := fun q : (ℝ × (EuclideanSpace ℝ (Fin m))) ↦ regularizedTrace (Rp.Hld.HolderMap.value h) q.1 q.2
  let D := fun x ↦ precomposeJet L (fderiv ℝ S (L x))
  let DD := fun x ↦ precomposeSecondJet L (fderiv ℝ (fderiv ℝ S) (L x))
  let DDD := fun x ↦ precomposeThirdJet L (fderiv ℝ (fderiv ℝ (fderiv ℝ S)) (L x))
  have hL : ‖L‖ ≤ 1 := norm_normalRegularizationMap_le e he
  have hder (x : (EuclideanSpace ℝ (Fin m))) (hx : (innerSL ℝ e) x ≠ 0) :=
    regularizedTrace_three_derivatives h (L x) hx
  refine ⟨{
    s := fun x ↦ S (L x)
    b := fun x ↦ Rp.Hld.HolderMap.value h (normalProjection e x)
    D := D
    DD := DD
    DDD := DDD
    M := ‖h‖
    H := ‖h‖
    C0 := ‖h‖
    C1 := C * ‖h‖
    C2 := C * ‖h‖
    C3 := C * ‖h‖
    nonneg_M := norm_nonneg h
    nonneg_H := norm_nonneg h
    nonneg_C0 := norm_nonneg h
    nonneg_C1 := mul_nonneg hC.le (norm_nonneg h)
    nonneg_C2 := mul_nonneg hC.le (norm_nonneg h)
    nonneg_C3 := mul_nonneg hC.le (norm_nonneg h)
    bounded := fun x ↦ norm_regularizedTrace_le h _ _
    holder := ?_
    error := fun x ↦ norm_regularizedTrace_sub_le hα h _ _
    deriv_s := ?_
    deriv_D := ?_
    deriv_DD := ?_
    bound_D := ?_
    bound_DD := ?_
    bound_DDD := ?_
  }, rfl, rfl⟩
  · intro x y
    have hp : ‖normalProjection e x - normalProjection e y‖ ≤ ‖x - y‖ := by
      change ‖normalProjectionMap e x - normalProjectionMap e y‖ ≤ _
      rw [← map_sub]
      exact norm_normalProjection_le e he (x - y)
    have hhb := Rp.Hld.HolderMap.norm_sub_le h (normalProjection e x) (normalProjection e y)
    simp only [Real.norm_eq_abs, dist_eq_norm] at hhb
    exact hhb.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hp hα) (norm_nonneg h))
  · intro x hx
    exact (hder x hx).1.comp x L.hasFDerivAt
  · intro x hx
    exact hasFDerivAt_precomposeFirstJet L (fderiv ℝ S) (fderiv ℝ (fderiv ℝ S)) x
      (hder x hx).2.1
  · intro x hx
    exact hasFDerivAt_precomposeSecondJet L (fderiv ℝ (fderiv ℝ S))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ S))) x (hder x hx).2.2
  · intro x hx
    exact (norm_precomposeJet_apply L hL _).trans (hb h (L x) hx).1
  · intro x hx
    exact (norm_precomposeSecondJet_apply L hL _).trans (hb h (L x) hx).2.1
  · intro x hx
    exact (norm_precomposeThirdJet L hL _).trans (hb h (L x) hx).2.2
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter InnerProductSpace
open scoped Topology
namespace Rp.Sch
open Rp.Hld
public def regularizedBoundaryLift {m : ℕ} (e : EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (inner ℝ e x) ^ 2 / 2 * regularizedTrace h (inner ℝ e x) (normalProjection e x)
@[simp] theorem regularizedBoundaryLift_zero {m : ℕ}
    (e : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : inner ℝ e x = 0) :
    regularizedBoundaryLift e h x = 0 := by
  simp [regularizedBoundaryLift, hx]
theorem regularizedBoundaryLift_quadratic {m : ℕ} {α : ℝ}
    (e : EuclideanSpace ℝ (Fin m)) (he : ‖e‖ = 1)
    (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    {x : EuclideanSpace ℝ (Fin m)} (hx : inner ℝ e x = 0)
    (y : EuclideanSpace ℝ (Fin m)) :
    |regularizedBoundaryLift e (Rp.Hld.HolderMap.value h) y| ≤ ‖h‖ / 2 * ‖y - x‖ ^ 2 := by
  have hi : |inner ℝ e y| ≤ ‖y - x‖ := by
    simpa only [inner_sub_right, hx, sub_zero, he, one_mul] using
      abs_real_inner_le_norm e (y - x)
  have hi2 : (inner ℝ e y) ^ 2 ≤ ‖y - x‖ ^ 2 := by
    have hh := mul_le_mul hi hi (abs_nonneg (inner ℝ e y)) (norm_nonneg (y - x))
    nlinarith [sq_abs (inner ℝ e y)]
  change |(inner ℝ e y) ^ 2 / 2 * regularizedTrace _ _ _| ≤ _
  rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]
  calc
    _ ≤ ((inner ℝ e y) ^ 2 / 2) * ‖h‖ :=
      mul_le_mul_of_nonneg_left (norm_regularizedTrace_le h _ _)
        (div_nonneg (sq_nonneg _) (by norm_num))
    _ ≤ ‖h‖ / 2 * ‖y - x‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hi2 (norm_nonneg h)]
theorem hasFDerivAt_regularizedBoundaryLift_boundary {m : ℕ} {α : ℝ}
    (e : EuclideanSpace ℝ (Fin m)) (he : ‖e‖ = 1)
    (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    {x : EuclideanSpace ℝ (Fin m)} (hx : inner ℝ e x = 0) :
    HasFDerivAt (regularizedBoundaryLift e (Rp.Hld.HolderMap.value h))
      (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) x := by
  apply hasFDerivAt_of_holder_remainder _ _ _ (α := 1) (C := ‖h‖ / 2) (by norm_num)
  filter_upwards with y
  simpa only [regularizedBoundaryLift_zero e _ hx, sub_zero, zero_apply,
    Real.norm_eq_abs, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] using
    regularizedBoundaryLift_quadratic e he h hx y
end Rp.Sch
end
end
section
noncomputable section
namespace Rp.Sch
open Rp.Hld
variable {m : ℕ} {α : ℝ}
local instance rawFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance rawFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance rawSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance rawSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem boundaryLiftRegularization_value_eq (e : (EuclideanSpace ℝ (Fin m))) (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (a : BoundaryLiftRegularization (innerSL ℝ e) α)
    (ha : a.s = fun x ↦ regularizedTrace (Rp.Hld.HolderMap.value h) (inner ℝ e x) (normalProjection e x)) :
    a.value = regularizedBoundaryLift e (Rp.Hld.HolderMap.value h) := by
  ext x
  simp only [Rp.Sch.BoundaryLiftRegularization.value, regularizedBoundaryLift, ha]
  rfl
theorem contDiff_regularizedBoundaryLift (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    ContDiff ℝ 2 (regularizedBoundaryLift e (Rp.Hld.HolderMap.value h)) := by
  obtain ⟨a, ha, _⟩ := exists_boundaryLiftRegularization hα.le e he h
  have hℓ : ‖innerSL ℝ e‖ ≤ 1 := by rw [innerSL_apply_norm, he]
  rw [← boundaryLiftRegularization_value_eq e h a ha]
  exact a.contDiff_value hℓ hα hαone
theorem exists_regularizedBoundaryLift_hessian_holder (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    ∃ C ≥ 0, ∀ x y,
      ‖fderiv ℝ (fderiv ℝ (regularizedBoundaryLift e (Rp.Hld.HolderMap.value h))) x -
        fderiv ℝ (fderiv ℝ (regularizedBoundaryLift e (Rp.Hld.HolderMap.value h))) y‖ ≤
        C * ‖x - y‖ ^ α := by
  obtain ⟨a, ha, _⟩ := exists_boundaryLiftRegularization hα.le e he h
  have hℓ : ‖innerSL ℝ e‖ ≤ 1 := by rw [innerSL_apply_norm, he]
  have hn : 0 ≤ a.holderConstant := by
    dsimp only [Rp.Sch.BoundaryLiftRegularization.holderConstant]
    have h0 := a.nonneg_C0
    have h1 := a.nonneg_C1
    have h2 := a.nonneg_C2
    have h3 := a.nonneg_C3
    have hH := a.nonneg_H
    positivity
  refine ⟨a.holderConstant, hn, ?_⟩
  rw [← boundaryLiftRegularization_value_eq e h a ha, a.fderiv_fderiv_value hℓ hα]
  exact a.second_holder hℓ hα hαone
theorem fderiv_fderiv_regularizedBoundaryLift_boundary (hα : 0 < α)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (x : (EuclideanSpace ℝ (Fin m)))
    (hx : inner ℝ e x = 0) :
    fderiv ℝ (fderiv ℝ (regularizedBoundaryLift e (Rp.Hld.HolderMap.value h))) x =
      Rp.Hld.HolderMap.value h x • (innerSL ℝ e).smulRight (innerSL ℝ e) := by
  obtain ⟨a, ha, hb⟩ := exists_boundaryLiftRegularization hα.le e he h
  have hℓ : ‖innerSL ℝ e‖ ≤ 1 := by rw [innerSL_apply_norm, he]
  rw [← boundaryLiftRegularization_value_eq e h a ha, a.fderiv_fderiv_value hℓ hα]
  change liftSecondJet (innerSL ℝ e) a.s a.D a.DD x = _
  rw [liftSecondJet_boundary _ _ _ _ hx]
  have hs := eq_boundary_of_scale_error (innerSL ℝ e) a.s a.b hα a.error hx
  rw [hs, hb]
  simp only [normalProjection, hx, zero_smul, sub_zero]
end Rp.Sch
end
end
section
noncomputable section
open Set Metric
namespace Rp.Sch
open Rp.Hld
variable {m : ℕ} {α : ℝ}
local instance compactLiftFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance compactLiftFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance compactLiftSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance compactLiftSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
public def compactBoundaryLift (e : (EuclideanSpace ℝ (Fin m))) (R : ℝ) (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (x : (EuclideanSpace ℝ (Fin m))) : ℝ :=
  radialCutoff R x * regularizedBoundaryLift e (Rp.Hld.HolderMap.value h) x
theorem contDiff_compactBoundaryLift (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (R : ℝ) (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    ContDiff ℝ 2 (compactBoundaryLift e R h) :=
  ((contDiff_radialCutoff R).of_le (WithTop.coe_le_coe.mpr le_top)).mul
    (contDiff_regularizedBoundaryLift hα hαone e he h)
theorem hasCompactSupport_compactBoundaryLift (e : (EuclideanSpace ℝ (Fin m))) {R : ℝ} (hR : 0 < R)
    (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) : HasCompactSupport (compactBoundaryLift e R h) :=
  (hasCompactSupport_radialCutoff hR).mul_right
theorem exists_compactBoundaryLift_hessian_holder (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R) (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    ∃ H : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α,
      ∀ x, Rp.Hld.HolderMap.value H x = fderiv ℝ (fderiv ℝ (compactBoundaryLift e R h)) x := by
  obtain ⟨C, hC, hh⟩ := exists_regularizedBoundaryLift_hessian_holder hα hαone e he h
  exact Rp.Nl.exists_cutoff_hessian_holder (radialCutoff R)
    (regularizedBoundaryLift e (Rp.Hld.HolderMap.value h))
    ((contDiff_radialCutoff R).of_le (WithTop.coe_le_coe.mpr le_top)) (hasCompactSupport_radialCutoff hR)
    (contDiff_regularizedBoundaryLift hα hαone e he h) 0
    (r := 2 * R) (R := 2 * R + 1) (by linarith) (by linarith) hα.le hαone.le hC
    (fun x ↦ ⟨radialCutoff_nonneg R x, radialCutoff_le_one R x⟩)
    (by
      intro x hx
      apply radialCutoff_zero hR
      have := not_le.mp (show ¬ ‖x‖ ≤ 2 * R by simpa only [mem_closedBall, dist_zero_right] using hx)
      linarith)
    (fun x _ y _ ↦ hh x y)
theorem exists_globalC2Holder_compactBoundaryLift (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R) (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    ∃ W : GlobalC2Holder m α,
      ∀ x : (EuclideanSpace ℝ (Fin m)), Rp.Hld.C2Holder.value W ⟨x, mem_univ x⟩ = compactBoundaryLift e R h x := by
  let f := compactBoundaryLift e R h
  have hf : ContDiff ℝ 2 f := contDiff_compactBoundaryLift hα hαone e he R h
  have hfc : HasCompactSupport f := hasCompactSupport_compactBoundaryLift e hR h
  obtain ⟨H, hH⟩ := exists_compactBoundaryLift_hessian_holder hα hαone e he hR h
  obtain ⟨M0, h0⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨M1, h1⟩ := (hfc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hf.fderiv_right (m := 1) (by norm_num)).continuous
  have h2 (x : (EuclideanSpace ℝ (Fin m))) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖H‖ := by
    rw [← hH x]
    exact Rp.Hld.HolderMap.norm_value_le H x
  have hh (x y : (EuclideanSpace ℝ (Fin m))) : ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤
      ‖H‖ * dist x y ^ α := by
    rw [← hH x, ← hH y]
    exact Rp.Hld.HolderMap.norm_sub_le H x y
  exact ⟨Rp.Hld.C2Holder.ofContDiff isOpen_univ (Subset.rfl : (univ : Set (EuclideanSpace ℝ (Fin m))) ⊆ univ) hα.le f hf
    (fun x _ ↦ h0 x) (fun x _ ↦ h1 x) (fun x _ ↦ h2 x) (fun x _ y _ ↦ hh x y),
    fun _ ↦ rfl⟩
end Rp.Sch
end
end
section
noncomputable section
open _root_.MeasureTheory Set
namespace Rp.Sch
open Rp.Hld
variable {m : ℕ} {α : ℝ}
theorem regularizedTrace_holder_add (h g : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (t : ℝ) (z : (EuclideanSpace ℝ (Fin m))) :
    regularizedTrace (Rp.Hld.HolderMap.value (h + g)) t z =
      regularizedTrace (Rp.Hld.HolderMap.value h) t z + regularizedTrace (Rp.Hld.HolderMap.value g) t z := by
  change (∫ y, (boundaryMollifier m).normed volume y *
    (Rp.Hld.HolderMap.value h (z - t • y) + Rp.Hld.HolderMap.value g (z - t • y))) = _
  simp only [mul_add]
  exact integral_add (integrable_regularizedTrace _ (Rp.Hld.HolderMap.value h).continuous t z)
    (integrable_regularizedTrace _ (Rp.Hld.HolderMap.value g).continuous t z)
theorem regularizedTrace_holder_smul (c : ℝ) (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (t : ℝ) (z : (EuclideanSpace ℝ (Fin m))) :
    regularizedTrace (Rp.Hld.HolderMap.value (c • h)) t z =
      c * regularizedTrace (Rp.Hld.HolderMap.value h) t z := by
  change (∫ y, (boundaryMollifier m).normed volume y *
    (c * Rp.Hld.HolderMap.value h (z - t • y))) = _
  simp only [mul_left_comm _ c]
  exact integral_const_mul c _
public def regularizedTraceEvaluation (t : ℝ) (z : (EuclideanSpace ℝ (Fin m))) : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →L[ℝ] ℝ :=
  LinearMap.mkContinuous {
    toFun := fun h ↦ regularizedTrace (Rp.Hld.HolderMap.value h) t z
    map_add' := fun h g ↦ regularizedTrace_holder_add h g t z
    map_smul' := fun c h ↦ regularizedTrace_holder_smul c h t z
  } 1 (fun h ↦ by
    change ‖regularizedTrace (Rp.Hld.HolderMap.value h) t z‖ ≤ 1 * ‖h‖
    simpa only [one_mul, Real.norm_eq_abs] using norm_regularizedTrace_le h t z)
@[simp] theorem regularizedTraceEvaluation_apply (t : ℝ) (z : (EuclideanSpace ℝ (Fin m))) (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    regularizedTraceEvaluation t z h = regularizedTrace (Rp.Hld.HolderMap.value h) t z := rfl
public def compactBoundaryLiftEvaluation (e : (EuclideanSpace ℝ (Fin m))) (R : ℝ) (x : (EuclideanSpace ℝ (Fin m))) : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →L[ℝ] ℝ :=
  (radialCutoff R x * (inner ℝ e x) ^ 2 / 2) •
    regularizedTraceEvaluation (inner ℝ e x) (normalProjection e x)
@[simp] theorem compactBoundaryLiftEvaluation_apply (e : (EuclideanSpace ℝ (Fin m))) (R : ℝ) (x : (EuclideanSpace ℝ (Fin m)))
    (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    compactBoundaryLiftEvaluation e R x h = compactBoundaryLift e R h x := by
  simp only [compactBoundaryLiftEvaluation, smul_apply, smul_eq_mul,
    regularizedTraceEvaluation_apply, compactBoundaryLift, regularizedBoundaryLift]
  ring
end Rp.Sch
end
end
section
noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace Rp.Sch
open Rp.Hld
variable {m : ℕ} {α R : ℝ}
local instance boundedLiftOpen : Fact (IsOpen (univ : Set (EuclideanSpace ℝ (Fin m)))) := ⟨isOpen_univ⟩
public def globalC2Evaluation (x : (EuclideanSpace ℝ (Fin m))) : GlobalC2Holder m α →L[ℝ] ℝ :=
  LinearMap.mkContinuous {
    toFun := fun W ↦ Rp.Hld.fullValue W x
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
  } 1 (fun W ↦ by
    change ‖Rp.Hld.fullValue W x‖ ≤ 1 * ‖W‖
    simpa only [one_mul] using Rp.Hld.fullValue_norm_le W x)
@[simp] theorem globalC2Evaluation_apply (x : (EuclideanSpace ℝ (Fin m))) (W : GlobalC2Holder m α) :
    globalC2Evaluation x W = Rp.Hld.fullValue W x := rfl
theorem globalC2_ext {W V : GlobalC2Holder m α}
    (h : ∀ x, Rp.Hld.fullValue W x = Rp.Hld.fullValue V x) : W = V := by
  apply Rp.Hld.C2Holder.value_injective (by simp)
  apply BoundedContinuousFunction.ext
  intro x
  exact h x
public def boundaryLift (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) : GlobalC2Holder m α :=
  (exists_globalC2Holder_compactBoundaryLift hα hαone e he hR h).choose
theorem boundaryLift_value (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (x : (EuclideanSpace ℝ (Fin m))) :
    Rp.Hld.fullValue (boundaryLift hα hαone e he hR h) x = compactBoundaryLift e R h x :=
  (exists_globalC2Holder_compactBoundaryLift hα hαone e he hR h).choose_spec x
public def boundaryLiftLinear (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →ₗ[ℝ] GlobalC2Holder m α where
  toFun := boundaryLift hα hαone e he hR
  map_add' := by
    intro h g
    apply globalC2_ext
    intro x
    change Rp.Hld.fullValue (boundaryLift hα hαone e he hR (h + g)) x =
      Rp.Hld.fullValue (boundaryLift hα hαone e he hR h) x + Rp.Hld.fullValue (boundaryLift hα hαone e he hR g) x
    simp only [boundaryLift_value, ← compactBoundaryLiftEvaluation_apply, map_add]
  map_smul' := by
    intro c h
    apply globalC2_ext
    intro x
    change Rp.Hld.fullValue (boundaryLift hα hαone e he hR (c • h)) x =
      c • Rp.Hld.fullValue (boundaryLift hα hαone e he hR h) x
    simp only [boundaryLift_value, ← compactBoundaryLiftEvaluation_apply, map_smul]
theorem continuous_boundaryLiftLinear (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) :
    Continuous (boundaryLiftLinear hα hαone e he hR) := by
  apply LinearMap.continuous_of_seq_closed_graph
  intro u h W hu hW
  apply globalC2_ext
  intro x
  have ha := ((globalC2Evaluation (α := α) x).continuous.tendsto W).comp hW
  have hb := ((compactBoundaryLiftEvaluation (α := α) e R x).continuous.tendsto h).comp hu
  have heq : (fun n ↦ globalC2Evaluation x (boundaryLiftLinear hα hαone e he hR (u n))) =
      (fun n ↦ compactBoundaryLiftEvaluation e R x (u n)) := by
    funext n
    simp only [globalC2Evaluation_apply, compactBoundaryLiftEvaluation_apply]
    exact boundaryLift_value hα hαone e he hR (u n) x
  change Tendsto (fun n ↦ globalC2Evaluation x (boundaryLiftLinear hα hαone e he hR (u n)))
    atTop (𝓝 (globalC2Evaluation x W)) at ha
  rw [heq] at ha
  have hv := tendsto_nhds_unique ha hb
  simp only [globalC2Evaluation_apply, compactBoundaryLiftEvaluation_apply] at hv
  exact hv.trans (boundaryLift_value hα hαone e he hR h x).symm
public def boundaryLiftCLM (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →L[ℝ] GlobalC2Holder m α :=
  ⟨boundaryLiftLinear hα hαone e he hR, continuous_boundaryLiftLinear hα hαone e he hR⟩
theorem boundaryLiftCLM_value (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (x : (EuclideanSpace ℝ (Fin m))) :
    Rp.Hld.fullValue (boundaryLiftCLM hα hαone e he hR h) x = compactBoundaryLift e R h x :=
  boundaryLift_value hα hαone e he hR h x
end Rp.Sch
end
end
section
noncomputable section
open Set Metric InnerProductSpace Laplacian
namespace Rp.Sch
open Rp.Hld
variable {m : ℕ} {α : ℝ}
local instance jetsFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance jetsFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance jetsSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance jetsSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem compactBoundaryLift_zero (e : (EuclideanSpace ℝ (Fin m))) (R : ℝ) (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (x : (EuclideanSpace ℝ (Fin m))) (hx : inner ℝ e x = 0) : compactBoundaryLift e R h x = 0 := by
  simp only [compactBoundaryLift, regularizedBoundaryLift_zero e _ hx, mul_zero]
theorem fderiv_compactBoundaryLift_zero (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (R : ℝ)
    (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (x : (EuclideanSpace ℝ (Fin m))) (hx : inner ℝ e x = 0) :
    fderiv ℝ (compactBoundaryLift e R h) x = 0 := by
  have hf := hasFDerivAt_regularizedBoundaryLift_boundary e he h hx
  have hp := ((contDiff_radialCutoff R).differentiable (by simp) x).hasFDerivAt.mul hf
  change fderiv ℝ (radialCutoff R * regularizedBoundaryLift e (Rp.Hld.HolderMap.value h)) x = 0
  simpa only [regularizedBoundaryLift_zero e _ hx, zero_smul, smul_zero, add_zero] using hp.fderiv
theorem hessian_compactBoundaryLift_boundary (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (R : ℝ) (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (x : (EuclideanSpace ℝ (Fin m))) (hx : inner ℝ e x = 0) :
    fderiv ℝ (fderiv ℝ (compactBoundaryLift e R h)) x =
      (radialCutoff R x * Rp.Hld.HolderMap.value h x) • (innerSL ℝ e).smulRight (innerSL ℝ e) := by
  have hf := (hasFDerivAt_regularizedBoundaryLift_boundary e he h hx).fderiv
  have hh := Rp.Nl.cutoff_hessian (radialCutoff R)
    (regularizedBoundaryLift e (Rp.Hld.HolderMap.value h))
    ((contDiff_radialCutoff R).of_le (WithTop.coe_le_coe.mpr le_top))
    (contDiff_regularizedBoundaryLift hα hαone e he h) x
  change fderiv ℝ (fderiv ℝ (fun y ↦ radialCutoff R y *
    regularizedBoundaryLift e (Rp.Hld.HolderMap.value h) y)) x = _
  rw [hh, fderiv_fderiv_regularizedBoundaryLift_boundary hα e he h x hx]
  ext v w
  simp [Rp.Nl.cutoffCommutator, regularizedBoundaryLift_zero e _ hx, hf,
    smul_eq_mul, mul_assoc]
theorem hessian_compactBoundaryLift_supported_boundary (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R) (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (hs : ∀ x, R < ‖x‖ → Rp.Hld.HolderMap.value h x = 0)
    (x : (EuclideanSpace ℝ (Fin m))) (hx : inner ℝ e x = 0) :
    fderiv ℝ (fderiv ℝ (compactBoundaryLift e R h)) x =
      Rp.Hld.HolderMap.value h x • (innerSL ℝ e).smulRight (innerSL ℝ e) := by
  rw [hessian_compactBoundaryLift_boundary hα hαone e he R h x hx]
  by_cases hxr : ‖x‖ ≤ R
  · rw [radialCutoff_one hR hxr, one_mul]
  · rw [hs x (lt_of_not_ge hxr), mul_zero]
theorem laplacian_compactBoundaryLift_boundary (hα : 0 < α) (hαone : α < 1)
    (k : Fin m) {R : ℝ} (hR : 0 < R) (h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (hs : ∀ x, R < ‖x‖ → Rp.Hld.HolderMap.value h x = 0)
    (x : (EuclideanSpace ℝ (Fin m))) (hx : x k = 0) :
    laplacian (compactBoundaryLift (EuclideanSpace.single k 1) R h) x = Rp.Hld.HolderMap.value h x := by
  have hinner : inner ℝ (EuclideanSpace.single k 1) x = 0 := by
    simpa [EuclideanSpace.inner_single_left] using hx
  rw [laplacian_eq_normal_boundary k _
    (contDiff_compactBoundaryLift hα hαone _ (by simp) R h)
    (fun y hy ↦ compactBoundaryLift_zero _ R h y (by simpa [EuclideanSpace.inner_single_left] using hy)) x hx]
  rw [hessian_compactBoundaryLift_supported_boundary hα hαone _ (by simp) hR h hs x hinner]
  simp [ContinuousLinearMap.smulRight_apply]
end Rp.Sch
end
end
section
noncomputable section
open Set Metric InnerProductSpace Laplacian
namespace Rp.Sch
open Rp.Hld
variable {m : ℕ} {α R : ℝ}
local instance liftFinalFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance liftFinalFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance liftFinalSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance liftFinalSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem exists_boundary_jet_lift (k : Fin m) (hα : 0 < α) (hαone : α < 1) (hR : 0 < R) :
    ∃ C > 0, ∀ h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      (∀ x, R < ‖x‖ → Rp.Hld.HolderMap.value h x = 0) →
      ∃ W : GlobalC2Holder m α,
        ‖W‖ ≤ C * ‖h‖ ∧ HasCompactSupport (Rp.Hld.fullValue W) ∧
        (∀ x, 2 * R ≤ ‖x‖ → Rp.Hld.fullValue W x = 0) ∧
        (∀ x, x k = 0 → Rp.Hld.fullValue W x = 0) ∧
        (∀ x, x k = 0 → fderiv ℝ (Rp.Hld.fullValue W) x = 0) ∧
        (∀ x, x k = 0 → fderiv ℝ (fderiv ℝ (Rp.Hld.fullValue W)) x
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) = Rp.Hld.HolderMap.value h x) ∧
        (∀ x, x k = 0 → laplacian (Rp.Hld.fullValue W) x = Rp.Hld.HolderMap.value h x) := by
  let e : (EuclideanSpace ℝ (Fin m)) := EuclideanSpace.single k 1
  have he : ‖e‖ = 1 := by simp [e]
  let T := boundaryLiftCLM hα hαone e he hR
  refine ⟨‖T‖ + 1, by positivity, ?_⟩
  intro h hs
  have hvalue : Rp.Hld.fullValue (T h) = compactBoundaryLift e R h := by
    funext x
    exact boundaryLiftCLM_value hα hαone e he hR h x
  refine ⟨T h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (T.le_opNorm h).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h))
  · rw [hvalue]
    exact hasCompactSupport_compactBoundaryLift e hR h
  · intro x hx
    rw [hvalue]
    simp only [compactBoundaryLift, radialCutoff_zero hR hx, zero_mul]
  · intro x hx
    rw [hvalue]
    exact compactBoundaryLift_zero e R h x (by simpa [e, EuclideanSpace.inner_single_left] using hx)
  · intro x hx
    rw [hvalue]
    exact fderiv_compactBoundaryLift_zero e he R h x
      (by simpa [e, EuclideanSpace.inner_single_left] using hx)
  · intro x hx
    rw [hvalue, hessian_compactBoundaryLift_supported_boundary hα hαone e he hR h hs x
      (by simpa [e, EuclideanSpace.inner_single_left] using hx)]
    simp [e, ContinuousLinearMap.smulRight_apply]
  · intro x hx
    rw [hvalue]
    exact laplacian_compactBoundaryLift_boundary hα hαone k hR h hs x hx
theorem exists_boundary_jet_lift_function (k : Fin m) (hα : 0 < α) (hαone : α < 1) (hR : 0 < R) :
    ∃ C > 0, ∀ h : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      (∀ x, R < ‖x‖ → Rp.Hld.HolderMap.value h x = 0) →
      ∃ W : (EuclideanSpace ℝ (Fin m)) → ℝ,
        ContDiff ℝ 2 W ∧ HasCompactSupport W ∧
        (∀ x, x k = 0 → W x = 0) ∧
        (∀ x, x k = 0 → fderiv ℝ W x = 0) ∧
        (∀ x, x k = 0 → laplacian W x = Rp.Hld.HolderMap.value h x) ∧
        (∀ x y, ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ ≤
          (C * ‖h‖) * ‖x - y‖ ^ α) := by
  obtain ⟨C, hC, hlift⟩ := exists_boundary_jet_lift k hα hαone hR
  refine ⟨C, hC, ?_⟩
  intro h hs
  obtain ⟨W, hnorm, hc, _, hzero, hfirst, _, hlap⟩ := hlift h hs
  refine ⟨Rp.Hld.fullValue W, Rp.Hld.contDiff_fullValue W, hc, hzero, hfirst, hlap, ?_⟩
  intro x y
  exact (Rp.Hld.fullValue_second_holder W x y).trans (by
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg (norm_nonneg _) _))
end Rp.Sch
end
end
section
noncomputable section
open Set InnerProductSpace
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def normalFold (e x : E) : E := if 0 ≤ inner ℝ e x then x else normalReflection e x
omit [FiniteDimensional ℝ E] in
theorem normalFold_nonneg (e x : E) (he : ‖e‖ = 1) : 0 ≤ inner ℝ e (normalFold e x) := by
  by_cases hx : 0 ≤ inner ℝ e x
  · simp [normalFold, hx]
  · simp only [normalFold, if_neg hx, inner_normalReflection e x he]
    linarith
omit [FiniteDimensional ℝ E] in
theorem norm_normalFold (e x : E) : ‖normalFold e x‖ = ‖x‖ := by
  by_cases hx : 0 ≤ inner ℝ e x <;> simp [normalFold, hx]
omit [FiniteDimensional ℝ E] in
theorem norm_sub_normalReflection_le (e x y : E) (he : ‖e‖ = 1)
    (hx : 0 ≤ inner ℝ e x) (hy : inner ℝ e y ≤ 0) :
    ‖x - normalReflection e y‖ ≤ ‖x - y‖ := by
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have heq : ‖x - normalReflection e y‖ ^ 2 = ‖x - y‖ ^ 2 + 4 * inner ℝ e x * inner ℝ e y := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, normalReflection_apply e y he]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hee,
      real_inner_comm x e, real_inner_comm y e]
    ring
  have hp := mul_nonpos_of_nonneg_of_nonpos hx hy
  nlinarith [norm_nonneg (x - normalReflection e y), norm_nonneg (x - y)]
omit [FiniteDimensional ℝ E] in
theorem normalFold_norm_sub_le (e x y : E) (he : ‖e‖ = 1) :
    ‖normalFold e x - normalFold e y‖ ≤ ‖x - y‖ := by
  by_cases hx : 0 ≤ inner ℝ e x <;> by_cases hy : 0 ≤ inner ℝ e y
  · simp [normalFold, hx, hy]
  · simpa only [normalFold, if_pos hx, if_neg hy] using
      norm_sub_normalReflection_le e x y he hx (le_of_lt (lt_of_not_ge hy))
  · simpa only [normalFold, if_neg hx, if_pos hy, norm_sub_rev] using
      norm_sub_normalReflection_le e y x he hy (le_of_lt (lt_of_not_ge hx))
  · simp only [normalFold, if_neg hx, if_neg hy, ← map_sub, (normalReflection e).norm_map, le_refl]
omit [FiniteDimensional ℝ E] in
theorem normalFold_lipschitz (e : E) (he : ‖e‖ = 1) : LipschitzWith 1 (normalFold e) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using normalFold_norm_sub_le e x y he
omit [FiniteDimensional ℝ E] in
theorem evenNormalExtension_holder (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) (x y : E) :
    |f (normalFold e x) - f (normalFold e y)| ≤ H * ‖x - y‖ ^ α := by
  exact (hh _ (normalFold_nonneg e x he) _ (normalFold_nonneg e y he)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (normalFold_norm_sub_le e x y he) hα) hH)
end Rp.Sch
end
end
section
noncomputable section
open Set Metric InnerProductSpace
open scoped BoundedContinuousFunction
namespace Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem evenNormalExtension_norm_le (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {R α H : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hs : ∀ x, R < ‖x‖ → f x = 0)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) (x : E) :
    ‖f (normalFold e x)‖ ≤ H * (2 * R + 1) ^ α := by
  by_cases hx : R < ‖x‖
  · rw [hs _ (by simpa only [norm_normalFold] using hx), norm_zero]
    positivity
  have hxR : ‖normalFold e x‖ ≤ R := by simpa only [norm_normalFold] using le_of_not_gt hx
  let z := (R + 1) • e
  have hnz : ‖z‖ = R + 1 := by
    simp only [z, norm_smul, Real.norm_eq_abs, he, mul_one, abs_of_nonneg (by linarith : 0 ≤ R + 1)]
  have hz : 0 ≤ inner ℝ e z := by
    simp only [z, real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    linarith
  have hzero : f z = 0 := hs z (by rw [hnz]; linarith)
  have hd : ‖normalFold e x - z‖ ≤ 2 * R + 1 :=
    (norm_sub_le _ _).trans (by rw [hnz]; linarith)
  have h := hh _ (normalFold_nonneg e x he) z hz
  rw [hzero, sub_zero, ← Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hd hα) hH)
omit [FiniteDimensional ℝ E] in
theorem exists_halfspace_holder_extension (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    (hf : Continuous f) {R α H : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hs : ∀ x, R < ‖x‖ → f x = 0)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ∃ F : Rp.Hld.HolderMap E ℝ α,
      (∀ x, 0 ≤ inner ℝ e x → Rp.Hld.HolderMap.value F x = f x) ∧
      (∀ x, R < ‖x‖ → Rp.Hld.HolderMap.value F x = 0) ∧
      ‖F‖ ≤ (1 + (2 * R + 1) ^ α) * H := by
  let U := H * (2 * R + 1) ^ α
  have hU : 0 ≤ U := mul_nonneg hH (Real.rpow_nonneg (by linarith) _)
  have hsup : ∀ x, ‖f (normalFold e x)‖ ≤ U :=
    evenNormalExtension_norm_le e he f hR hα hH hs hh
  let V : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f (normalFold e x)) (hf.comp (normalFold_lipschitz e he).continuous) U hsup
  have hV : ∀ x y, ‖V x - V y‖ ≤ H * (dist x y) ^ α := by
    intro x y
    simpa only [V, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Real.norm_eq_abs,
      dist_eq_norm] using evenNormalExtension_holder e he f hα hH hh x y
  let F := Rp.Hld.HolderMap.ofBounded hα V hV
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x hx
    change f (normalFold e x) = f x
    simp only [normalFold, if_pos hx]
  · intro x hx
    change f (normalFold e x) = 0
    exact hs _ (by simpa only [norm_normalFold] using hx)
  · have hnV : ‖V‖ ≤ U :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hU hsup
    calc
      ‖F‖ ≤ max ‖V‖ H := Rp.Hld.HolderMap.norm_ofBounded_le hα V hH hV
      _ ≤ max U H := max_le_max hnV le_rfl
      _ ≤ U + H := max_le (le_add_of_nonneg_right hH) (le_add_of_nonneg_left hU)
      _ = (1 + (2 * R + 1) ^ α) * H := by dsimp [U]; ring
end Rp.Sch
end
end
section
noncomputable section
open Set Metric InnerProductSpace Laplacian
open scoped Topology
namespace Rp.Sch
theorem laplacian_holder_of_hessian_holder {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) {α H : ℝ}
    (x y : EuclideanSpace ℝ (Fin m))
    (hh : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α) :
    |laplacian u x - laplacian u y| ≤ (m : ℝ) * H * ‖x - y‖ ^ α := by
  simp only [laplacian_coordinate, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin m, |fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) -
        fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, H * ‖x - y‖ ^ α := by
      apply Finset.sum_le_sum
      intro i _
      exact (euclidean_bilinear_entry_le_norm
        (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) i i).trans hh
    _ = _ := by simp; ring
theorem halfspace_schauder_from_lift {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (u W : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 u → ContDiff ℝ 2 W → HasCompactSupport u → HasCompactSupport W →
      (∀ x, x k = 0 → u x = 0) → (∀ x, x k = 0 → W x = 0) →
      (∀ x, x k = 0 → laplacian W x = laplacian u x) →
      ∀ H L, 0 ≤ H → 0 ≤ L →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ ≤ L * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          (C * (H + m * L) + L) * ‖x - y‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := halfspace_schauder_zero_trace_forcing hm k hα hα1
  refine ⟨C, hC, ?_⟩
  intro u W hu hW huc hWc hzero hWzero hmatch H L hH hL hHolder hWHolder x hx y hy
  let v := fun z => u z - W z
  have hv : ContDiff ℝ 2 v := hu.sub hW
  have hvc : HasCompactSupport v := huc.sub hWc
  have hlap (z) : laplacian v z = laplacian u z - laplacian W z :=
    hu.contDiffAt.laplacian_sub hW.contDiffAt
  have hz (z) (hz' : z k = 0) : v z = 0 := by simp [v, hzero z hz', hWzero z hz']
  have hlz (z) (hz' : z k = 0) : laplacian v z = 0 := by rw [hlap, hmatch z hz', sub_self]
  have hforce (a) (ha : 0 ≤ a k) (b) (hb' : 0 ≤ b k) :
      |laplacian v a - laplacian v b| ≤ (H + m * L) * ‖a - b‖ ^ α := by
    rw [hlap, hlap]
    calc
      _ = |(laplacian u a - laplacian u b) - (laplacian W a - laplacian W b)| := by congr 1; ring
      _ ≤ |laplacian u a - laplacian u b| + |laplacian W a - laplacian W b| := abs_sub _ _
      _ ≤ H * ‖a - b‖ ^ α + (m : ℝ) * L * ‖a - b‖ ^ α :=
        add_le_add (hHolder a ha b hb') (laplacian_holder_of_hessian_holder W a b (hWHolder a ha b hb'))
      _ = _ := by ring
  have hvHolder := hb v hv hvc hz hlz (H + m * L) (by positivity) hforce x hx y hy
  have heq : fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y =
      (fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y) +
      (fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y) := by
    rw [second_fderiv_sub u W hu hW, second_fderiv_sub u W hu hW]
    abel
  rw [heq]
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ +
        ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ := by
      simpa only using! norm_add_le
        (fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y)
        (fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y)
    _ ≤ C * (H + m * L) * ‖x - y‖ ^ α + L * ‖x - y‖ ^ α :=
      add_le_add hvHolder (hWHolder x hx y hy)
    _ = _ := by ring
end Rp.Sch
end
end
section
noncomputable section
open Set Metric InnerProductSpace Laplacian
namespace Rp.Sch
theorem laplacian_zero_outside_support {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x) (hx : x ∉ tsupport u) :
    laplacian u x = 0 := by
  simp only [laplacian_coordinate, hessian_zero_outside_support u x hx,
    zero_apply, Finset.sum_const_zero]
theorem halfspace_poisson_schauder {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 u → tsupport u ⊆ closedBall 0 R →
      (∀ x, x k = 0 → u x = 0) →
      ∀ H, 0 ≤ H →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          C * H * ‖x - y‖ ^ α := by
  obtain ⟨C₀, hC₀, hbase⟩ := halfspace_schauder_from_lift hm k hα hα1
  obtain ⟨C₁, hC₁, hlift⟩ := exists_boundary_jet_lift_function k hα hα1 hR
  let B := C₁ * (1 + (2 * R + 1) ^ α)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C₀ * (1 + m * B) + B, by positivity, ?_⟩
  intro u hu hs hz H hH hh
  have huc : HasCompactSupport u :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).of_isClosed_subset (isClosed_tsupport u) hs
  have hsLap (x) (hx : R < ‖x‖) : laplacian u x = 0 := by
    apply laplacian_zero_outside_support u x
    intro hxs
    have : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hs hxs
    linarith
  obtain ⟨F, hF, hFs, hFn⟩ := exists_halfspace_holder_extension
    (EuclideanSpace.single k 1) (by simp) (laplacian u)
    (continuous_laplacian_of_two u hu) hR.le hα.le hH hsLap (by
      intro x hx y hy
      exact hh x (by simpa [EuclideanSpace.inner_single_left] using hx)
        y (by simpa [EuclideanSpace.inner_single_left] using hy))
  obtain ⟨W, hW, hWc, hWz, _, hWlap, hWh⟩ := hlift F hFs
  have hbound : C₁ * ‖F‖ ≤ B * H := by
    exact (mul_le_mul_of_nonneg_left hFn hC₁.le).trans_eq (by dsimp [B]; ring)
  have hWmatch (x) (hx : x k = 0) : laplacian W x = laplacian u x := by
    rw [hWlap x hx]
    exact hF x (by simp [EuclideanSpace.inner_single_left, hx])
  have hWH (x) (_hx : 0 ≤ x k) (y) (_hy : 0 ≤ y k) :
      ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ ≤ (B * H) * ‖x-y‖ ^ α :=
    (hWh x y).trans (mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg (norm_nonneg _) _))
  intro x hx y hy
  have hb := hbase u W hu hW huc hWc hz hWz hWmatch H (B * H) hH (by positivity)
    hh hWH x hx y hy
  exact hb.trans_eq (by ring)
end Rp.Sch
end
end
section
noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Hld
theorem halfspace_cutoff_schauder {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : EuclideanSpace ℝ (Fin m) → ℝ)
      (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ B : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u →
      (∀ x, x k = 0 → u x = 0) →
      ∀ (F U : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
        (V : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α),
      (∀ x, 0 ≤ x k → Rp.Hld.HolderMap.value U x = u x) →
      (∀ x, 0 ≤ x k → Rp.Hld.HolderMap.value V x = fderiv ℝ u x) →
      (∀ x, 0 ≤ x k → χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - Rp.Hld.HolderMap.value B y) u x = Rp.Hld.HolderMap.value F x) →
      let A := Rp.Hld.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
      let G := cutoffJetForcing hα.le hα1.le A χ hχ hχc F U V
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤ 2 * P * ‖G‖ * ‖x - y‖ ^ α := by
  obtain ⟨P, hP, hPoisson⟩ := halfspace_poisson_schauder hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR B hsmall u hu hz F U V hU hV heq
  exact halfspace_cutoff_estimate_of_poisson k hα.le hα1.le hR.le hP.le χ hχ hχc hχR
    (fun v hv hs hz => hPoisson v (hv.of_le (by norm_num)) hs hz)
    B hsmall u hu hz F U V hU hV heq
end Rp.Sch
end
end
section
noncomputable section
open Set InnerProductSpace
open scoped BoundedContinuousFunction
namespace Rp.Sch
open Rp.Hld
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [NormedSpace ℝ F] [FiniteDimensional ℝ E] in
theorem normalFold_holder (e : E) (he : ‖e‖ = 1) (f : E → F)
    {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      ‖f x - f y‖ ≤ H * ‖x - y‖ ^ α) (x y : E) :
    ‖f (normalFold e x) - f (normalFold e y)‖ ≤ H * ‖x - y‖ ^ α := by
  exact (hh _ (normalFold_nonneg e x he) _ (normalFold_nonneg e y he)).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (normalFold_norm_sub_le e x y he) hα) hH)
omit [FiniteDimensional ℝ E] in
theorem exists_bounded_halfspace_holder_extension (e : E) (he : ‖e‖ = 1) (f : E → F)
    (hf : Continuous f) {α H M : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hbound : ∀ x, 0 ≤ inner ℝ e x → ‖f x‖ ≤ M)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      ‖f x - f y‖ ≤ H * ‖x - y‖ ^ α) :
    ∃ A : Rp.Hld.HolderMap E F α,
      (∀ x, 0 ≤ inner ℝ e x → Rp.Hld.HolderMap.value A x = f x) ∧
      ‖A‖ ≤ max M H := by
  have hsup : ∀ x, ‖f (normalFold e x)‖ ≤ M := fun x => hbound _ (normalFold_nonneg e x he)
  let V : E →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f (normalFold e x)) (hf.comp (normalFold_lipschitz e he).continuous) M hsup
  have hV : ∀ x y, ‖V x - V y‖ ≤ H * (dist x y) ^ α := by
    intro x y
    simpa only [V, BoundedContinuousFunction.coe_ofNormedAddCommGroup, dist_eq_norm]
      using normalFold_holder e he f hα hH hh x y
  refine ⟨Rp.Hld.HolderMap.ofBounded hα V hV, ?_, ?_⟩
  · intro x hx
    change f (normalFold e x) = f x
    simp only [normalFold, if_pos hx]
  · exact (Rp.Hld.HolderMap.norm_ofBounded_le hα V hH hV).trans
      (max_le_max (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM hsup) le_rfl)
end Rp.Sch
end
end
section
open Set InnerProductSpace
noncomputable section
namespace Rp.Sch
open Rp.Hld
variable {m : ℕ} {α : ℝ}
local instance jetExtensionFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance jetExtensionFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem exists_coordinate_halfspace_holder_extension
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : Fin m) (f : (EuclideanSpace ℝ (Fin m)) → F) (hf : Continuous f) {H M : ℝ}
    (hα : 0 ≤ α) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hbound : ∀ x, 0 ≤ x k → ‖f x‖ ≤ M)
    (hh : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖f x - f y‖ ≤ H * ‖x-y‖ ^ α) :
    ∃ A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) F α,
      (∀ x, 0 ≤ x k → Rp.Hld.HolderMap.value A x = f x) ∧ ‖A‖ ≤ max M H := by
  have hn : ‖(EuclideanSpace.single k 1 : (EuclideanSpace ℝ (Fin m)))‖ = 1 := by simp
  obtain ⟨A, hA, hnorm⟩ := exists_bounded_halfspace_holder_extension
    (EuclideanSpace.single k 1) hn f hf hα hH hM
    (by simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using hbound)
    (by simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using hh)
  refine ⟨A, ?_, hnorm⟩
  simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using hA
theorem halfspace_lower_jet_holder_extensions (k : Fin m)
    (hα : 0 < α) (hα1 : α ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : (EuclideanSpace ℝ (Fin m)) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      ∃ (U : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (V : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α),
        (∀ x, 0 ≤ x k → Rp.Hld.HolderMap.value U x = u x) ∧
        (∀ x, 0 ≤ x k → Rp.Hld.HolderMap.value V x = fderiv ℝ u x) ∧
        ‖U‖ ≤ ε * H + B * M ∧ ‖V‖ ≤ ε * H + B * M := by
  obtain ⟨B₀, hB₀, hinterp⟩ := halfspace_lower_jet_interpolation k hα hα1 hε
  refine ⟨B₀ + 1, by positivity, ?_⟩
  intro u hu huc H M hH hM hbound hh
  obtain ⟨_, hgrad, hvalue, hfirst⟩ := hinterp u hu huc H M hH hM hbound hh
  let D := ε * H + B₀ * M
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨U, hU, hUn⟩ := exists_coordinate_halfspace_holder_extension k u hu.continuous
    hα.le hD hM (by simpa only [Real.norm_eq_abs] using hbound)
    (by simpa only [Real.norm_eq_abs] using hvalue)
  obtain ⟨V, hV, hVn⟩ := exists_coordinate_halfspace_holder_extension k (fderiv ℝ u)
    (hu.continuous_fderiv (by norm_num)) hα.le hD hD hgrad hfirst
  have hDle : D ≤ ε * H + (B₀ + 1) * M := by dsimp [D]; nlinarith
  have hMle : M ≤ ε * H + (B₀ + 1) * M := by
    nlinarith [mul_nonneg hε.le hH, mul_nonneg hB₀.le hM]
  exact ⟨U, V, hU, hV, hUn.trans (max_le hMle hDle),
    hVn.trans (by simpa only [max_self] using hDle)⟩
end Rp.Sch
end
end
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Sch
open Rp.Hld
variable {m : ℕ} {α : ℝ}
local instance cutoffInterpFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance cutoffInterpFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance cutoffInterpMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance cutoffInterpMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
theorem halfspace_cutoff_forcing_interpolation (k : Fin m)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (χ : (EuclideanSpace ℝ (Fin m)) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    {N ε : ℝ} (hN : 0 ≤ N) (hε : 0 < ε) :
    ∃ D > 0, ∀ (u : (EuclideanSpace ℝ (Fin m)) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      ∀ (A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α), ‖A‖ ≤ N →
      ∀ F : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      ∃ (U : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (V : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α),
        (∀ x, 0 ≤ x k → Rp.Hld.HolderMap.value U x = u x) ∧
        (∀ x, 0 ≤ x k → Rp.Hld.HolderMap.value V x = fderiv ℝ u x) ∧
        ‖cutoffJetForcing hα.le hα1 A χ hχ hχc F U V‖ ≤
          ε * H + D * (‖F‖ + M) := by
  obtain ⟨C, hC, hforce⟩ := cutoffJetForcing_uniform_bound hα.le hα1 χ hχ hχc
  let δ := ε / (2 * C * (N + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨B, hB, hext⟩ := halfspace_lower_jet_holder_extensions k hα hα1 hδ
  let D := C + 2 * C * N * B + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hscale : 2 * C * (N + 1) * δ = ε := by
    dsimp [δ]
    field_simp
  have hsmall : 2 * C * N * δ ≤ ε := by
    have ht := mul_le_mul_of_nonneg_left (show N ≤ N + 1 by linarith)
      (show 0 ≤ 2 * C * δ by positivity)
    nlinarith only [ht, hscale]
  refine ⟨D, hD, ?_⟩
  intro u hu huc H M hH hM hbound hh A hA F
  obtain ⟨U, V, hU, hV, hUn, hVn⟩ := hext u hu huc H M hH hM hbound hh
  refine ⟨U, V, hU, hV, ?_⟩
  have hsum : ‖U‖ + ‖V‖ ≤ 2 * (δ * H + B * M) := by linarith
  have hnonneg : 0 ≤ 2 * (δ * H + B * M) := by positivity
  have hproduct : ‖A‖ * (‖U‖ + ‖V‖) ≤ N * (2 * (δ * H + B * M)) :=
    mul_le_mul hA hsum (by positivity) hN
  have hbase := (hforce A F U V).trans
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl ‖F‖) hproduct) hC.le)
  have hsmallH := mul_le_mul_of_nonneg_right hsmall hH
  have hCF : C * ‖F‖ ≤ D * ‖F‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg F)
    dsimp [D]
    have ht : 0 ≤ 2 * C * N * B := by positivity
    linarith
  have hBM : (2 * C * N * B) * M ≤ D * M := by
    apply mul_le_mul_of_nonneg_right _ hM
    dsimp [D]
    linarith
  nlinarith only [hbase, hsmallH, hCF, hBM]
end Rp.Sch
end
end
section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Sch
open Rp.Hld
variable {m : ℕ} {α : ℝ}
local instance localCutoffMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance localCutoffMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
theorem halfspace_localized_hessian_interpolation (hm : 3 ≤ m) (k : Fin m)
    {R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : (EuclideanSpace ℝ (Fin m)) → ℝ) (_ : ContDiff ℝ 3 χ) (_ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ N ε : ℝ, 0 ≤ N → 0 < ε → ∃ D > 0,
      ∀ B : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ‖Rp.Hld.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u → HasCompactSupport u →
      (∀ x, x k = 0 → u x = 0) →
      ∀ (F : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, 0 ≤ x k → χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - Rp.Hld.HolderMap.value B y) u x = Rp.Hld.HolderMap.value F x) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖ ^ α := by
  obtain ⟨P, hP, hlocal⟩ := halfspace_cutoff_schauder hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR N ε hN hε
  obtain ⟨D, hD, hinterp⟩ := halfspace_cutoff_forcing_interpolation k hα hα1.le
    χ hχ hχc hN (div_pos hε (show 0 < 2 * P by positivity))
  refine ⟨2 * P * D, by positivity, ?_⟩
  intro B hsmall hBN u hu huc hz F H M hH hM hbound hh heq
  let A := Rp.Hld.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
  obtain ⟨U, V, hU, hV, hG⟩ := hinterp u (hu.of_le (by norm_num)) huc H M
    hH hM hbound hh A hBN F
  have hloc := hlocal χ hχ hχc hχR B hsmall u hu hz F U V hU hV heq
  intro x hx y hy
  have hmul := mul_le_mul_of_nonneg_left hG (show 0 ≤ 2 * P by positivity)
  have hscale : 2 * P * (ε / (2 * P) * H + D * (‖F‖ + M)) =
      ε * H + (2 * P * D) * (‖F‖ + M) := by
    field_simp
  rw [hscale] at hmul
  exact (hloc x hx y hy).trans
    (mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (norm_nonneg _) _))
theorem nested_cutoff_germ {χ η u : (EuclideanSpace ℝ (Fin m)) → ℝ}
    (hη : ∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1)
    {x : (EuclideanSpace ℝ (Fin m))} (hx : χ x ≠ 0) : (fun y => η y * u y) =ᶠ[𝓝 x] u := by
  have hx' : x ∈ tsupport χ := subset_closure hx
  filter_upwards [hη x hx'] with y hy
  simp only [hy, one_mul]
theorem nested_cutoff_product {χ η u : (EuclideanSpace ℝ (Fin m)) → ℝ}
    (hη : ∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) :
    (fun x => χ x * (η x * u x)) = (fun x => χ x * u x) := by
  funext x
  by_cases hx : χ x = 0
  · simp only [hx, zero_mul]
  · rw [(nested_cutoff_germ hη hx).eq_of_nhds]
theorem nested_cutoff_operator {χ η u : (EuclideanSpace ℝ (Fin m)) → ℝ}
    (hη : ∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1)
    (A : (EuclideanSpace ℝ (Fin m)) → Matrix (Fin m) (Fin m) ℝ) {x : (EuclideanSpace ℝ (Fin m))} (hx : χ x ≠ 0) :
    nondivergenceOperator A (fun y => η y * u y) x = nondivergenceOperator A u x := by
  have h := ((nested_cutoff_germ (u := u) hη hx).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  simp only [nondivergenceOperator, h]
end Rp.Sch
end
end
section
noncomputable section
namespace Rp.Sch
open Rp.Hld
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ}
public def affineDriftHolder (hα : 0 ≤ α) (b : Rp.Hld.HolderMap E E α)
    (x₀ : E) (T : E ≃L[ℝ] E) (c : ℝ) : Rp.Hld.HolderMap E E α :=
  c • Rp.Hld.HolderMap.mapCLM T.symm.toContinuousLinearMap
    (holderLinearAffinePullback hα b x₀ T.toContinuousLinearMap)
@[simp] theorem affineDriftHolder_value (hα : 0 ≤ α) (b : Rp.Hld.HolderMap E E α)
    (x₀ : E) (T : E ≃L[ℝ] E) (c : ℝ) (x : E) :
    Rp.Hld.HolderMap.value (affineDriftHolder hα b x₀ T c) x =
      c • T.symm (Rp.Hld.HolderMap.value b (x₀ + T x)) := rfl
theorem norm_affineDriftHolder_le (hα : 0 ≤ α) (b : Rp.Hld.HolderMap E E α)
    (x₀ : E) (T : E ≃L[ℝ] E) (c : ℝ) :
    ‖affineDriftHolder hα b x₀ T c‖ ≤
      |c| * ‖T.symm.toContinuousLinearMap‖ *
        (1 + ‖T.toContinuousLinearMap‖ ^ α) * ‖b‖ := by
  change ‖c • Rp.Hld.HolderMap.map T.symm.toContinuousLinearMap
    (holderLinearAffinePullback hα b x₀ T.toContinuousLinearMap)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |c| * (‖T.symm.toContinuousLinearMap‖ *
        ‖holderLinearAffinePullback hα b x₀ T.toContinuousLinearMap‖) :=
      mul_le_mul_of_nonneg_left (Rp.Hld.HolderMap.norm_map_le _ _) (abs_nonneg _)
    _ ≤ |c| * (‖T.symm.toContinuousLinearMap‖ *
        ((1 + ‖T.toContinuousLinearMap‖ ^ α) * ‖b‖)) := by
      gcongr
      exact Rp.Nl.norm_holderLinearAffinePullback_le hα b x₀ T.toContinuousLinearMap
    _ = _ := by ring
theorem affineDriftHolder_derivative (hα : 0 ≤ α) (b : Rp.Hld.HolderMap E E α)
    (u : E → ℝ) (hu : Differentiable ℝ u)
    (x₀ : E) (T : E ≃L[ℝ] E) (c : ℝ) (x : E) :
    fderiv ℝ (fun y => u (x₀ + T y)) x
        (Rp.Hld.HolderMap.value (affineDriftHolder hα b x₀ T c) x) =
      c * fderiv ℝ u (x₀ + T x) (Rp.Hld.HolderMap.value b (x₀ + T x)) := by
  rw [affineDriftHolder_value]
  have hd : fderiv ℝ (fun y => u (x₀ + T y)) x =
      (fderiv ℝ u (x₀ + T x)).comp T.toContinuousLinearMap :=
    Rp.Nl.fderiv_linearAffine u hu x₀ x T.toContinuousLinearMap
  rw [hd]
  change fderiv ℝ u (x₀ + T x) (T (c • T.symm (Rp.Hld.HolderMap.value b (x₀ + T x)))) = _
  simp only [map_smul, T.apply_symm_apply, smul_eq_mul]
end Rp.Sch
end
end
section
noncomputable section
namespace Rp.Sch
open Rp.Hld
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem norm_scaled_affine_forcing_le {α r N : ℝ} (hα : 0 ≤ α)
    (hr : 0 ≤ r) (hrone : r ≤ 1) (_ : 0 ≤ N)
    (F : Rp.Hld.HolderMap E ℝ α) (x₀ : E) (T : E →L[ℝ] E) (hT : ‖T‖ ≤ N) :
    ‖(r^2) • holderLinearAffinePullback hα F x₀ T‖ ≤ (1 + N^α) * ‖F‖ := by
  have hpull := Rp.Nl.norm_holderLinearAffinePullback_le hα F x₀ T
  have hr2 : |r^2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ 1 * ((1 + N^α) * ‖F‖) := by
      apply mul_le_mul hr2 _ (norm_nonneg _) (by positivity)
      exact hpull.trans (by gcongr)
    _ = _ := one_mul _
theorem norm_scaled_affine_drift_le {α r N J Nb : ℝ} (hα : 0 ≤ α)
    (hN : 0 ≤ N) (hJ : 0 ≤ J) (_ : 0 ≤ Nb)
    (b : Rp.Hld.HolderMap E E α) (hb : ‖b‖ ≤ Nb) (x₀ : E) (T : E ≃L[ℝ] E)
    (hT : ‖T.toContinuousLinearMap‖ ≤ N) (hTi : ‖T.symm.toContinuousLinearMap‖ ≤ J) :
    ‖affineDriftHolder hα b x₀ T (r^2)‖ ≤ r^2 * J * (1 + N^α) * Nb := by
  apply (norm_affineDriftHolder_le hα b x₀ T (r^2)).trans
  rw [abs_of_nonneg (sq_nonneg r)]
  gcongr
theorem schauder_pullback_constant_bound {K Q D ε H M F F' : ℝ}
    (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hF : 0 ≤ F) (hF' : F' ≤ Q*F) :
    K * ((ε/(K+1))*H + D*(F'+M)) ≤ ε*H + ((K+1)*D*(Q+1))*(F+M) := by
  have hKe : K * (ε/(K+1)) ≤ ε := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hforcing : K*D*(F'+M) ≤ ((K+1)*D*(Q+1))*(F+M) := by
    calc
      _ ≤ K*D*(Q*F+M) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (K+1)*D*(Q*F+M) := by gcongr; linarith
      _ ≤ (K+1)*D*((Q+1)*(F+M)) := by
        gcongr
        nlinarith
      _ = _ := by ring
  nlinarith [mul_le_mul_of_nonneg_right hKe hH]
end Rp.Sch
end
end
section
noncomputable section
open Set Metric
open scoped Topology ComplexOrder
namespace Rp.Nl
open Rp.Quat Rp.Dir
local instance componentFirstGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance componentFirstSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance componentSecondGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance componentSecondSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance componentThirdGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance componentThirdSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem clm_norm_le_sum_basis {I E F : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis I ℝ E) (L : E →L[ℝ] F) :
    ‖L‖ ≤ ∑ i, ‖L (b i)‖ := by
  classical
  apply L.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro x
  have he : L x = ∑ i, inner ℝ (b i) x • L (b i) := by
    conv_lhs => rw [← b.sum_repr' x]
    simp only [map_sum, map_smul]
  rw [he]
  calc
    _ ≤ ∑ i, ‖inner ℝ (b i) x • L (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖x‖ * ‖L (b i)‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [b.norm_eq_one, one_mul] using norm_inner_le_norm (b i) x
    _ = _ := by rw [← Finset.mul_sum]; ring
theorem third_derivative_directional_hessian {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ 3 u) (x v : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v = fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u v)) x := by
  ext i j
  have he : Rp.Dir.directionalDerivative (Rp.Dir.directionalDerivative u j) i =
      fun y => fderiv ℝ (fderiv ℝ u) y i j := by
    funext y
    exact Rp.Dir.directionalDerivative_twice (hu.of_le (by norm_num)) i j y
  have ht := Rp.Dir.directionalDerivative_triple_comm hu v i j x
  rw [he, Rp.Dir.directionalDerivative_twice (Rp.Dir.contDiff_directionalDerivative hu (by norm_num) v)] at ht
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y i j) x v = _ at ht
  rwa [Rp.Quat.fderiv_second_apply hu.contDiffAt v i j] at ht
end Rp.Nl
end
end
section
noncomputable section
open Set
namespace Rp.Sch
open Rp.Hld Rp.Dir Rp.Nl
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local instance thirdJetFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance thirdJetFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance thirdJetSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdJetSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdJetThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdJetThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem norm_fderiv_directional_le (u : E → ℝ) (hu : ContDiff ℝ 2 u) (v x : E) :
    ‖fderiv ℝ (Rp.Dir.directionalDerivative u v) x‖ ≤ ‖fderiv ℝ (fderiv ℝ u) x‖*‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro z
  change ‖Rp.Dir.directionalDerivative (Rp.Dir.directionalDerivative u v) z x‖ ≤ _
  rw [Rp.Dir.directionalDerivative_twice hu]
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ u) x z‖*‖v‖ := (fderiv ℝ (fderiv ℝ u) x z).le_opNorm v
    _ ≤ (‖fderiv ℝ (fderiv ℝ u) x‖*‖z‖)*‖v‖ :=
      mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ u) x).le_opNorm z) (norm_nonneg _)
    _ = _ := by ring
theorem exists_directional_C2Holder {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    {α Q : ℝ} (hα : 0 ≤ α) (hQ : 0 ≤ Q) (u : E → ℝ) (hu : ContDiff ℝ 3 u)
    (T : Rp.Hld.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hT : ∀ x : K, Rp.Hld.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)
    (h₁ : ∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ Q)
    (h₂ : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ Q)
    (v : E) (hv : ‖v‖ ≤ 1) :
    ∃ U : Rp.Hld.C2Holder (F := ℝ) hΩK α, ‖U‖ ≤ Q+‖T‖ ∧
      (∀ x : K, Rp.Hld.C2Holder.value U x = Rp.Dir.directionalDerivative u v x) ∧
      (∀ x : K, Rp.Hld.C2Holder.firstDerivative U x = fderiv ℝ (Rp.Dir.directionalDerivative u v) x) ∧
      (∀ x : K, Rp.Hld.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u v)) x) := by
  let w := Rp.Dir.directionalDerivative u v
  have hw : ContDiff ℝ 2 w := Rp.Dir.contDiff_directionalDerivative hu (by norm_num) v
  have hw₀ : ∀ x ∈ K, ‖w x‖ ≤ Q := by
    intro x hx
    exact ((fderiv ℝ u x).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (by simpa only [mul_one] using h₁ x hx))
  have hw₁ : ∀ x ∈ K, ‖fderiv ℝ w x‖ ≤ Q := by
    intro x hx
    exact (norm_fderiv_directional_le u (hu.of_le (by norm_num)) v x).trans
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (by simpa only [mul_one] using h₂ x hx))
  have hw₂ : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ ‖T‖ := by
    intro x hx
    rw [← Rp.Nl.third_derivative_directional_hessian u hu, ← hT ⟨x, hx⟩]
    exact ((Rp.Hld.HolderMap.value T ⟨x,hx⟩).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans
        (by simpa only [mul_one] using Rp.Hld.HolderMap.norm_value_le T ⟨x,hx⟩))
  have hwh : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ w) x-fderiv ℝ (fderiv ℝ w) y‖ ≤ ‖T‖*(dist x y)^α := by
    intro x hx y hy
    rw [← Rp.Nl.third_derivative_directional_hessian u hu, ← Rp.Nl.third_derivative_directional_hessian u hu,
      ← hT ⟨x,hx⟩, ← hT ⟨y,hy⟩, ← sub_apply]
    exact ((Rp.Hld.HolderMap.value T ⟨x,hx⟩-Rp.Hld.HolderMap.value T ⟨y,hy⟩).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans
        (by simpa only [mul_one, Subtype.dist_eq] using Rp.Hld.HolderMap.norm_sub_le T ⟨x,hx⟩ ⟨y,hy⟩))
  let U := Rp.Hld.C2Holder.ofContDiff hΩ hΩK hα w hw hw₀ hw₁ hw₂ hwh
  refine ⟨U, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  apply Rp.Hld.C2Holder.norm_le_of_bounds hα (add_nonneg hQ (norm_nonneg _))
  · intro x
    exact (hw₀ x x.property).trans (le_add_of_nonneg_right (norm_nonneg _))
  · intro x
    exact (hw₁ x x.property).trans (le_add_of_nonneg_right (norm_nonneg _))
  · intro x
    exact (hw₂ x x.property).trans (le_add_of_nonneg_left hQ)
  · intro x y
    exact (hwh x x.property y y.property).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hQ) (Real.rpow_nonneg dist_nonneg _))
end Rp.Sch
end
end
section
noncomputable section
open Set
namespace Rp.Sch
open Rp.Dir Rp.Nl Rp.Hld
local instance isoFirstGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance isoFirstSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance isoSecondGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance isoSecondSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance isoThirdGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance isoThirdSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
theorem trilinear_norm_le_of_apply (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ v w z, ‖T v w z‖ ≤ C*‖v‖*‖w‖*‖z‖) : ‖T‖ ≤ C := by
  apply T.opNorm_le_bound hC
  intro v
  apply (T v).opNorm_le_bound (mul_nonneg hC (norm_nonneg _))
  intro w
  exact (T v w).opNorm_le_bound (by positivity) (h v w)
theorem trilinear_norm_le_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (U : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w z, T v w z = U (e v) (e w) (e z)) : ‖T‖ ≤ ‖U‖ := by
  apply trilinear_norm_le_of_apply T (norm_nonneg _)
  intro v w z
  rw [h]
  calc
    _ ≤ ‖U (e v) (e w)‖*‖e z‖ := (U (e v) (e w)).le_opNorm (e z)
    _ ≤ (‖U (e v)‖*‖e w‖)*‖e z‖ :=
      mul_le_mul_of_nonneg_right ((U (e v)).le_opNorm (e w)) (norm_nonneg _)
    _ ≤ ((‖U‖*‖e v‖)*‖e w‖)*‖e z‖ := by
      gcongr
      exact U.le_opNorm (e v)
    _ = _ := by simp only [e.norm_map]
theorem trilinear_norm_eq_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (U : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w z, T v w z = U (e v) (e w) (e z)) : ‖T‖ = ‖U‖ := by
  apply le_antisymm (trilinear_norm_le_isometric_pullback e T U h)
  apply trilinear_norm_le_isometric_pullback e.symm U T
  intro v w z
  simpa only [LinearIsometryEquiv.apply_symm_apply] using (h (e.symm v) (e.symm w) (e.symm z)).symm
theorem third_fderiv_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 3 u) (x v w z : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x v w z =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e x) (e v) (e w) (e z) := by
  rw [Rp.Nl.third_derivative_directional_hessian _ (hu.comp e.contDiff),
    directional_isometry_comp e u (hu.differentiable (by norm_num)) v]
  have hh := Rp.Dir.second_fderiv_comp_between _
    (Rp.Dir.contDiff_directionalDerivative hu (by norm_num) (e v))
    e.toContinuousLinearEquiv.toContinuousLinearMap x w z
  simpa only [Rp.Nl.third_derivative_directional_hessian u hu] using! hh
theorem norm_third_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 3 u) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x‖ =
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e x)‖ :=
  trilinear_norm_eq_isometric_pullback e _ _ (third_fderiv_isometry_comp e u hu x)
theorem norm_third_sub_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 3 u) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x-
      fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) y‖ =
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e x)-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e y)‖ := by
  apply trilinear_norm_eq_isometric_pullback e
  intro v w z
  simp only [sub_apply,third_fderiv_isometry_comp e u hu]
end Rp.Sch
end
end
section
noncomputable section
open Set
namespace Rp.Sch
open Rp.Dir Rp.Hld
local instance transFirstGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance transFirstSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance transSecondGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance transSecondSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance transThirdGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance transThirdSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
theorem exists_third_holder_isometry (e : E ≃ₗᵢ[ℝ] F) {K : Set F} {α : ℝ}
    (hα : 0 ≤ α) (u : F → ℝ) (hu : ContDiff ℝ 4 u)
    (T : Rp.Hld.HolderMap K (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) α)
    (hT : ∀ x : K, Rp.Hld.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) :
    ∃ T' : Rp.Hld.HolderMap (e ⁻¹' K) (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      ‖T'‖ ≤ ‖T‖ ∧ ∀ x : e ⁻¹' K,
        Rp.Hld.HolderMap.value T' x = fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x := by
  have hu3 : ContDiff ℝ 3 u := hu.of_le (by norm_num)
  have hc : Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) :=
    ((((hu.comp e.contDiff).fderiv_right (m := 3) (by norm_num)).fderiv_right
      (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuous
  have hn x (hx : x ∈ e ⁻¹' K) :
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x‖ ≤ ‖T‖ := by
    rw [norm_third_isometry_comp e u hu3, ← hT ⟨e x,hx⟩]
    exact Rp.Hld.HolderMap.norm_value_le T _
  let v := Rp.Hld.boundedRestriction (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) hc.continuousOn ‖T‖ hn
  have hh (x y : e ⁻¹' K) : ‖v x-v y‖ ≤ ‖T‖*(dist x y)^α := by
    change ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x-
      fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) y‖ ≤ _
    rw [norm_third_sub_isometry_comp e u hu3, ← hT ⟨e x,x.property⟩, ← hT ⟨e y,y.property⟩]
    simpa only [Subtype.dist_eq,e.isometry.dist_eq] using
      Rp.Hld.HolderMap.norm_sub_le T ⟨e x,x.property⟩ ⟨e y,y.property⟩
  let T' := Rp.Hld.HolderMap.ofBounded hα v hh
  refine ⟨T', ?_, fun _ => rfl⟩
  apply Rp.Hld.HolderMap.norm_le_of_bounds hα (norm_nonneg _)
  · intro x
    exact hn x x.property
  · exact hh
end Rp.Sch
end
end
section
noncomputable section
open Set Module
namespace Rp.Sch
open Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem fderiv_densityPath (f g : E → ℝ) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (t : ℝ) (x : E) :
    fderiv ℝ (Rp.Dir.densityPath f g t) x = (1-t) • fderiv ℝ f x+t • fderiv ℝ g x := by
  exact (((hf x).hasFDerivAt.const_smul (1-t)).add
    ((hg x).hasFDerivAt.const_smul t)).fderiv
theorem norm_affine_segment_le_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : F} {C D t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ D) : ‖(1-t) • x+t • y‖ ≤ C+D := by
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  calc
    _ ≤ ‖(1-t) • x‖+‖t • y‖ := norm_add_le _ _
    _ = (1-t)*‖x‖+t*‖y‖ := by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht',abs_of_nonneg ht.1]
    _ ≤ (1-t)*C+t*D := add_le_add
      (mul_le_mul_of_nonneg_left hx ht') (mul_le_mul_of_nonneg_left hy ht.1)
    _ ≤ C+D := by nlinarith [mul_nonneg ht.1 hC,mul_nonneg ht' hD]
end Rp.Sch
end
end
section
noncomputable section
open Set Module
open scoped Matrix.Norms.Elementwise ComplexOrder
namespace Rp.Sch
open Rp.Dir Rp.Quat Rp.Hld Rp.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance pathDataFirstGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathDataFirstSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathDataSecondGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathDataSecondSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
public structure InteriorThirdPathData (e : (Rp.Dir.CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : (Rp.Dir.CoordinateSpace n 4) → ℝ) (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}) where
  exponent : ℝ
  exponent_pos : 0 < exponent
  exponent_lt_one : exponent < 1
  normBound : ℝ
  normBound_pos : 0 < normBound
  lower : ℝ
  lower_pos : 0 < lower
  upper : ℝ
  upper_nonneg : 0 ≤ upper
  densityBound : ℝ
  densityBound_nonneg : 0 ≤ densityBound
  jets : Rp.Dir.SmoothPathSolution e lat r B₀ F₀ F₁ → Rp.Hld.C2Holder (F := ℝ) hΩK exponent
  jet_norm : ∀ s, ‖jets s‖ ≤ normBound
  jet_value : ∀ s (x : {x | r x ≤ 0}), Rp.Hld.C2Holder.value (jets s) x = B₀ x+s.u x
  jet_first : ∀ s (x : {x | r x ≤ 0}), Rp.Hld.C2Holder.firstDerivative (jets s) x =
    fderiv ℝ (fun y => B₀ y+s.u y) x
  jet_second : ∀ s (x : {x | r x ≤ 0}), Rp.Hld.C2Holder.secondDerivative (jets s) x =
    fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)) x
  coefficient_bounds : ∀ (s : Rp.Dir.SmoothPathSolution e lat r B₀ F₀ F₁) (x : (Rp.Dir.CoordinateSpace n 4)), r x < 0 → ∀ v : (Rp.Dir.CoordinateSpace n 4),
    lower*‖v‖^2 ≤ inner ℝ v
      (Rp.Dir.detRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (fun y => B₀ y+s.u y) x) v) ∧
    inner ℝ v (Rp.Dir.detRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (fun y => B₀ y+s.u y) x) v) ≤ upper*‖v‖^2
  density_norm : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, r x ≤ 0 →
    ‖fderiv ℝ (Rp.Dir.densityPath F₀ F₁ t) x‖ ≤ densityBound
  density_holder : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
    ‖fderiv ℝ (Rp.Dir.densityPath F₀ F₁ t) x-fderiv ℝ (Rp.Dir.densityPath F₀ F₁ t) y‖ ≤
      densityBound*dist x y^exponent
end Rp.Sch
end
end
section
open Set Metric Module
noncomputable section
namespace Rp.Sch
open Rp.Dir Rp.Quat Rp.Hld
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance pathGlobalThirdFirstGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathGlobalThirdFirstSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathGlobalThirdSecondGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathGlobalThirdSecondSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathGlobalThirdThirdGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathGlobalThirdThirdSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
public def BoundaryThirdPathEstimate
    {e : (Rp.Dir.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (Rp.Dir.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) : Prop :=
  ∀ x₀ : (Rp.Dir.CoordinateSpace n 4), r x₀ = 0 → ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
    ∀ s : Rp.Dir.SmoothPathSolution e lat r B₀ F₀ F₁,
    ∀ T : Rp.Hld.HolderMap {x | r x ≤ 0} ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) d.exponent,
    (∀ x : {x | r x ≤ 0}, Rp.Hld.HolderMap.value T x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x) →
    (∀ x ∈ closedBall x₀ δ, r x ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x‖ ≤ ε*‖T‖+D) ∧
    (∀ x ∈ closedBall x₀ δ, r x ≤ 0 → ∀ y ∈ closedBall x₀ δ, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) x-
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) y‖ ≤
          (ε*‖T‖+D)*dist x y^d.exponent)
end Rp.Sch
end
end
section
noncomputable section
open Set Metric InnerProductSpace
namespace Rp.Ell
open Rp.Hld Rp.Sch
variable {m : ℕ}
public def closedCoordinateHalfPatch (k : Fin m) (x₀ : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) := closedBall x₀ ρ ∩ {x | 0 ≤ x k}
theorem isCompact_closedCoordinateHalfPatch (k : Fin m) (x₀ : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) : IsCompact (closedCoordinateHalfPatch k x₀ ρ) :=
  (isCompact_closedBall x₀ ρ).inter_right (isClosed_le continuous_const (by fun_prop))
theorem mem_closure_positive_coordinate_patch (k : Fin m)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ U) (hxk : 0 ≤ x k) :
    x ∈ closure (U ∩ {y | 0 < y k}) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU x hx
  let t := min ε δ / 2
  have ht : 0 < t := half_pos (lt_min hε hδ)
  have htε : t < ε := by dsimp only [t]; linarith [min_le_left ε δ]
  have htδ : t < δ := by dsimp only [t]; linarith [min_le_right ε δ]
  let y := x + t • EuclideanSpace.single k (1 : ℝ)
  have hdist : dist y x = t := by
    simp [y, dist_eq_norm, norm_smul, abs_of_pos ht]
  refine ⟨y, ⟨hδU (by simpa only [mem_ball, hdist] using htδ), ?_⟩, ?_⟩
  · change 0 < x k + t * (EuclideanSpace.single k (1 : ℝ)) k
    simpa using add_pos_of_nonneg_of_pos hxk ht
  · simpa only [dist_comm x y, hdist] using htε
theorem equation_on_nonnegative_coordinate_patch
    {F : Type*} [TopologicalSpace F] [T2Space F]
    (k : Fin m) {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin m) → F} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x ∈ U, 0 < x k → f x = g x) :
    ∀ x ∈ U, 0 ≤ x k → f x = g x := by
  intro x hx hxk
  exact (show EqOn f g (U ∩ {y | 0 < y k}) from fun y hy => he y hy.1 hy.2).closure
    hf hg (mem_closure_positive_coordinate_patch k hU hx hxk)
theorem continuous_nondivergenceOperator
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    (hA : Continuous A) {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu : ContDiff ℝ 2 u) : Continuous (Rp.Sch.nondivergenceOperator A u) := by
  have hD₁ : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hD : Continuous (fderiv ℝ (fderiv ℝ u)) := hD₁.continuous_fderiv (by norm_num)
  unfold Rp.Sch.nondivergenceOperator
  fun_prop
end Rp.Ell
end
end
section
noncomputable section
open Set Metric
namespace Rp.Ell
variable {m : ℕ}
public def positiveCoordinateHalfPatch (k : Fin m) : Set (EuclideanSpace ℝ (Fin m)) :=
  ball 0 (1/2) ∩ {x | 0 < x k}
theorem isOpen_positiveCoordinateHalfPatch (k : Fin m) :
    IsOpen (positiveCoordinateHalfPatch k) :=
  isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
theorem convex_positiveCoordinateHalfPatch (k : Fin m) :
    Convex ℝ (positiveCoordinateHalfPatch k) := by
  apply (convex_ball (0 : (EuclideanSpace ℝ (Fin m))) (1/2)).inter
  intro x hx y hy a b ha hb hab
  change 0 < a*x k+b*y k
  have hp : 0 < a ∨ 0 < b := by
    rcases eq_or_lt_of_le ha with h | h
    · right
      linarith
    · exact Or.inl h
  rcases hp with hp | hp
  · exact add_pos_of_pos_of_nonneg (mul_pos hp hx) (mul_nonneg hb hy.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos hp hy)
theorem closure_positiveCoordinateHalfPatch (k : Fin m) :
    closure (positiveCoordinateHalfPatch k) = closedCoordinateHalfPatch k 0 (1/2) := by
  apply Subset.antisymm
  · apply closure_minimal
    · intro x hx
      exact ⟨ball_subset_closedBall hx.1, (show 0 < x k from hx.2).le⟩
    · exact (isCompact_closedCoordinateHalfPatch k 0 (1/2)).isClosed
  · intro x hx
    have hxnorm : ‖x‖ ≤ (1/2 : ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hx.1
    have hxk : 0 ≤ x k := hx.2
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let t : ℝ := min (ε/2) (1/2)
    have ht : 0 < t := lt_min (by positivity) (by norm_num)
    have ht1 : t ≤ (1/2 : ℝ) := min_le_right _ _
    have hte : t ≤ ε/2 := min_le_left _ _
    have ht0 : 0 ≤ 1-t := by linarith
    let q : (EuclideanSpace ℝ (Fin m)) := (1/4 : ℝ) • EuclideanSpace.single k (1 : ℝ)
    have hq : ‖q‖ = (1/4 : ℝ) := by simp [q, norm_smul]
    have hqk : q k = (1/4 : ℝ) := by simp [q]
    let y : (EuclideanSpace ℝ (Fin m)) := (1-t) • x+t • q
    have hynorm : ‖y‖ < (1/2 : ℝ) := by
      calc
        ‖y‖ ≤ ‖(1-t) • x‖+‖t • q‖ := norm_add_le _ _
        _ = (1-t)*‖x‖+t*(1/4) := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg ht0, abs_of_pos ht, hq]
        _ ≤ (1-t)*(1/2)+t*(1/4) := by gcongr
        _ < 1/2 := by linarith
    have hyk : 0 < y k := by
      change 0 < (1-t)*x k+t*q k
      rw [hqk]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ht0 hxk) (mul_pos ht (by norm_num))
    have hdiff : y-x = t • (q-x) := by dsimp only [y]; module
    have hdist : dist x y < ε := by
      rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      calc
        t*‖q-x‖ ≤ t*(‖q‖+‖x‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht.le
        _ ≤ t*((1/4)+(1/2)) := by rw [hq]; gcongr
        _ < ε := by linarith
    exact ⟨y, ⟨by simpa only [mem_ball, dist_zero_right] using hynorm, hyk⟩, hdist⟩
section Isometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def positiveIsometryHalfPatch (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) : Set E :=
  e.symm ⁻¹' positiveCoordinateHalfPatch k
theorem isOpen_positiveIsometryHalfPatch (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) :
    IsOpen (positiveIsometryHalfPatch e k) :=
  (isOpen_positiveCoordinateHalfPatch k).preimage e.symm.continuous
theorem convex_positiveIsometryHalfPatch (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) :
    Convex ℝ (positiveIsometryHalfPatch e k) := by
  intro x hx y hy a b ha hb hab
  change e.symm (a • x+b • y) ∈ positiveCoordinateHalfPatch k
  rw [map_add, map_smul, map_smul]
  exact convex_positiveCoordinateHalfPatch k hx hy ha hb hab
theorem closure_positiveIsometryHalfPatch (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) :
    closure (positiveIsometryHalfPatch e k) = e.symm ⁻¹' closedCoordinateHalfPatch k 0 (1/2) := by
  have h := e.symm.toHomeomorph.preimage_closure (positiveCoordinateHalfPatch k)
  change e.symm ⁻¹' closure (positiveCoordinateHalfPatch k) =
    closure (e.symm ⁻¹' positiveCoordinateHalfPatch k) at h
  rw [positiveIsometryHalfPatch, ← h, closure_positiveCoordinateHalfPatch]
theorem isCompact_closure_positiveIsometryHalfPatch (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) :
    IsCompact (closure (positiveIsometryHalfPatch e k)) := by
  rw [closure_positiveIsometryHalfPatch]
  have heq : e.symm ⁻¹' closedCoordinateHalfPatch k 0 (1/2) =
      e '' closedCoordinateHalfPatch k 0 (1/2) := by
    ext x
    constructor
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_preimage, e.symm_apply_apply] using hy
  rw [heq]
  exact (isCompact_closedCoordinateHalfPatch k 0 (1/2)).image e.continuous
theorem diameter_positiveIsometryHalfPatch (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) :
    ∀ x ∈ closure (positiveIsometryHalfPatch e k),
      ∀ y ∈ closure (positiveIsometryHalfPatch e k), ‖x-y‖ ≤ 1 := by
  intro x hx y hy
  rw [closure_positiveIsometryHalfPatch] at hx hy
  have hxnorm : ‖x‖ ≤ (1/2 : ℝ) := by
    simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hx.1
  have hynorm : ‖y‖ ≤ (1/2 : ℝ) := by
    simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hy.1
  exact (norm_sub_le x y).trans (by linarith)
theorem halfPatch_subset_isometry_closure (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) :
    closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure (positiveIsometryHalfPatch e k) := by
  intro x hx
  rw [mem_preimage, closure_positiveIsometryHalfPatch, mem_preimage, e.symm_apply_apply]
  exact hx
theorem positive_halfBall_mem_isometry_patch (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m)
    {x : (EuclideanSpace ℝ (Fin m))} (hx : x ∈ ball 0 (1/8)) (hxk : 0 < x k) :
    e x ∈ positiveIsometryHalfPatch e k := by
  change e.symm (e x) ∈ positiveCoordinateHalfPatch k
  rw [e.symm_apply_apply]
  exact ⟨ball_subset_ball (by norm_num) hx, hxk⟩
end Isometry
end Rp.Ell
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Rp.Ell
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem exists_physical_smooth_coordinate_chart (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m)
    {r : E → ℝ} (hr : ContDiff ℝ ∞ r) (a : E) (hg : fderiv ℝ r a ≠ 0) :
    ∃ (c : ℝ) (G P : E → E), 0 < c ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧
      G 0 = a ∧ ∀ z ∈ closedBall 0 2,
        (fun y => P (G y)) =ᶠ[𝓝 z] id ∧ r (G z)-r a = -c*(e.symm z) k := by
  have hd : fderiv ℝ (r ∘ e) (e.symm a) =
      (fderiv ℝ r a).comp e.toContinuousLinearEquiv.toContinuousLinearMap := by
    have h := ((hr.differentiable (by simp) (e (e.symm a))).hasFDerivAt.comp
      (e.symm a) e.toContinuousLinearEquiv.hasFDerivAt).fderiv
    simpa only [e.apply_symm_apply] using h
  have hne : fderiv ℝ (r ∘ e) (e.symm a) ≠ 0 := by
    intro hz
    apply hg
    ext v
    have heq := congrArg (fun L : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ => L (e.symm v)) hz
    rw [hd] at heq
    change (fderiv ℝ r a) (e (e.symm v)) = 0 at heq
    change (fderiv ℝ r a) v = 0
    simpa only [e.apply_symm_apply] using heq
  obtain ⟨c, _, G₀, P₀, hc, _, hG₀, hP₀, hGzero, hchart⟩ :=
    exists_smooth_bounded_coordinate_chart k (hr.comp e.contDiff) (e.symm a) hne
      isOpen_univ (mem_univ _)
  let G : E → E := fun z => e (G₀ (e.symm z))
  let P : E → E := fun z => e (P₀ (e.symm z))
  refine ⟨c, G, P, hc, e.contDiff.comp (hG₀.comp e.symm.contDiff),
    e.contDiff.comp (hP₀.comp e.symm.contDiff), ?_, ?_⟩
  · simp only [G, map_zero, hGzero, e.apply_symm_apply]
  · intro z hz
    have hb : e.symm z ∈ closedBall 0 2 := by
      simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hz
    have hch := hchart (e.symm z) hb
    constructor
    · have h := hch.2.1.comp_tendsto (e.symm.continuous.tendsto z)
      filter_upwards [h] with y hy
      change e (P₀ (e.symm (e (G₀ (e.symm y))))) = y
      change P₀ (G₀ (e.symm y)) = e.symm y at hy
      rw [e.symm_apply_apply, hy, e.apply_symm_apply]
    · simpa only [G, Function.comp_apply, e.apply_symm_apply] using hch.2.2.1
end Rp.Ell
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace Rp.Ell
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem continuous_jet_hasFDerivWithinAt {S : Set E} (hS : IsOpen S) (hconv : Convex ℝ S)
    {f : E → F} {D : E → E →L[ℝ] F}
    (hf : ContinuousOn f (closure S)) (hD : ContinuousOn D (closure S))
    (hd : ∀ y ∈ S, HasFDerivAt f (D y) y) {x : E} (hx : x ∈ closure S) :
    HasFDerivWithinAt f (D x) (closure S) x := by
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) hconv hS
    (fun y hy => (hf y hy).mono subset_closure)
  apply ((hD x hx).mono subset_closure).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hd y hy).fderiv.symm
end Rp.Ell
namespace Rp.Hld.C2Holder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K S : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance boundaryJetFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance boundaryJetFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
end Rp.Hld.C2Holder
end
end
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace Rp.Hld.C2Holder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K S : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance chartJetFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance chartJetFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance chartJetSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance chartJetSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
theorem norm_secondDerivative_le (U : C2Holder (F := F) hΩK α) :
    ‖C2Holder.secondDerivative U‖ ≤ ‖U‖ :=
  (Rp.Hld.HolderMap.value_norm_le _).trans ((le_max_right _ _).trans (le_max_right _ _))
theorem hasFDerivWithinAt_chart_first (U : C2Holder (F := F) hΩK α)
    (hS : IsOpen S) (hconv : Convex ℝ S) {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {x : E} (hx : x ∈ closure S) :
    HasFDerivWithinAt (fun y => boundedZeroExtension (C2Holder.firstDerivative U) (G y))
      ((boundedZeroExtension (C2Holder.secondDerivative U) (G x)).comp (fderiv ℝ G x))
      (closure S) x := by
  apply Rp.Ell.continuous_jet_hasFDerivWithinAt hS hconv
    ((continuousOn_boundedZeroExtension (C2Holder.firstDerivative U)).comp
      hG.continuous.continuousOn hGK)
    (D := fun y => (boundedZeroExtension (C2Holder.secondDerivative U) (G y)).comp (fderiv ℝ G y))
  · exact ((continuousOn_boundedZeroExtension (C2Holder.secondDerivative U)).comp
      hG.continuous.continuousOn hGK).clm_comp (hG.continuous_fderiv one_ne_zero).continuousOn
  · intro y hy
    exact (U.hasFDerivAt_first_extension (hGΩ hy)).comp y
      (hG.differentiable one_ne_zero y).hasFDerivAt
  · exact hx
theorem chart_first_lipschitz (U : C2Holder (F := F) hΩK α)
    (hS : IsOpen S) (hconv : Convex ℝ S) {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (_ : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    {x y : E} (hx : x ∈ closure S) (hy : y ∈ closure S) :
    ‖C2Holder.firstDerivative U ⟨G x, hGK hx⟩ - C2Holder.firstDerivative U ⟨G y, hGK hy⟩‖ ≤
      L * ‖U‖ * ‖x-y‖ := by
  have hb : ∀ z ∈ closure S,
      ‖(boundedZeroExtension (C2Holder.secondDerivative U) (G z)).comp (fderiv ℝ G z)‖ ≤ L * ‖U‖ := by
    intro z hz
    rw [boundedZeroExtension_apply _ (hGK hz)]
    calc
      _ ≤ ‖C2Holder.secondDerivative U ⟨G z, hGK hz⟩‖ * ‖fderiv ℝ G z‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖U‖ * L := mul_le_mul
        (((C2Holder.secondDerivative U).norm_coe_le_norm _).trans U.norm_secondDerivative_le)
        (hDG z hz) (norm_nonneg _) (norm_nonneg _)
      _ = _ := mul_comm _ _
  have hh := hconv.closure.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => U.hasFDerivWithinAt_chart_first hS hconv hG hGK hGΩ hz) hb hy hx
  simpa only [boundedZeroExtension_apply _ (hGK hx),
    boundedZeroExtension_apply _ (hGK hy)] using hh
theorem exists_chart_first_holder (U : C2Holder (F := F) hΩK α)
    (hS : IsOpen S) (hconv : Convex ℝ S) {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1) :
    ∃ D : HolderMap (closure S) (E →L[ℝ] F) α,
      (∀ x, Rp.Hld.HolderMap.value D x = C2Holder.firstDerivative U ⟨G x, hGK x.property⟩) ∧
      ‖D‖ ≤ max 1 L * ‖U‖ := by
  let f : closure S →ᵇ (E →L[ℝ] F) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => C2Holder.firstDerivative U ⟨G x, hGK x.property⟩)
      ((C2Holder.firstDerivative U).continuous.comp
        ((hG.continuous.comp continuous_subtype_val).subtype_mk (fun x => hGK x.property)))
      ‖U‖ (fun x => ((C2Holder.firstDerivative U).norm_coe_le_norm _).trans U.norm_firstDerivative_le)
  have hf : ∀ x y : closure S, ‖f x-f y‖ ≤ (L*‖U‖)*(dist x y)^α := by
    intro x y
    have hd : ‖(x:E)-(y:E)‖ ≤ ‖(x:E)-(y:E)‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam _ x.property _ y.property) hα1
    exact (U.chart_first_lipschitz hS hconv hG hGK hGΩ hL hDG x.property y.property).trans
      (by simpa only [Subtype.dist_eq, dist_eq_norm] using
        mul_le_mul_of_nonneg_left hd (show 0 ≤ L*‖U‖ by positivity))
  refine ⟨Rp.Hld.HolderMap.ofBounded hα f hf, fun x => rfl, ?_⟩
  apply (Rp.Hld.HolderMap.norm_ofBounded_le hα f (by positivity) hf).trans
  have hfn : ‖f‖ ≤ ‖U‖ := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (norm_nonneg U) _
  exact (max_le_max hfn le_rfl).trans_eq (by rw [max_mul_of_nonneg _ _ (norm_nonneg U), one_mul])
theorem exists_chart_second_holder (U : C2Holder (F := F) hΩK α)
    {G : E → E} (hG : Continuous G) (hGK : MapsTo G (closure S) K)
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖G x-G y‖ ≤ L*‖x-y‖)
    (hα : 0 ≤ α) :
    ∃ H : HolderMap (closure S) (E →L[ℝ] E →L[ℝ] F) α,
      (∀ x, Rp.Hld.HolderMap.value H x = C2Holder.secondDerivative U ⟨G x, hGK x.property⟩) ∧
      ‖H‖ ≤ max 1 (L^α) * ‖U‖ := by
  let f : closure S →ᵇ (E →L[ℝ] E →L[ℝ] F) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => C2Holder.secondDerivative U ⟨G x, hGK x.property⟩)
      ((C2Holder.secondDerivative U).continuous.comp
        ((hG.comp continuous_subtype_val).subtype_mk (fun x => hGK x.property)))
      ‖U‖ (fun x => ((C2Holder.secondDerivative U).norm_coe_le_norm _).trans U.norm_secondDerivative_le)
  have hf : ∀ x y : closure S, ‖f x-f y‖ ≤ (L^α*‖U‖)*(dist x y)^α := by
    intro x y
    have hh := U.secondDerivative_holder ⟨G x, hGK x.property⟩ ⟨G y, hGK y.property⟩
    calc
      _ ≤ ‖U‖ * ‖G x-G y‖^α := by
        change ‖C2Holder.secondDerivative U _ - C2Holder.secondDerivative U _‖ ≤ _
        simpa only [Subtype.dist_eq, dist_eq_norm] using hh
      _ ≤ ‖U‖ * (L*‖(x:E)-(y:E)‖)^α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hLip _ x.property _ y.property) hα) (norm_nonneg _)
      _ = _ := by rw [Real.mul_rpow hL (norm_nonneg _), Subtype.dist_eq, dist_eq_norm]; ring
  refine ⟨Rp.Hld.HolderMap.ofBounded hα f hf, fun x => rfl, ?_⟩
  apply (Rp.Hld.HolderMap.norm_ofBounded_le hα f (by positivity) hf).trans
  have hfn : ‖f‖ ≤ ‖U‖ := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (norm_nonneg U) _
  exact (max_le_max hfn le_rfl).trans_eq (by rw [max_mul_of_nonneg _ _ (norm_nonneg U), one_mul])
end Rp.Hld.C2Holder
end
end
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace Rp.Hld
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_fixed_holder_on_compact_convex {S : Set E}
    (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (f : E → F) (hf : ContDiff ℝ 1 f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ P : HolderMap S F α, ∀ x : S, Rp.Hld.HolderMap.value P x = f x := by
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  let M := max 0 (max M₀ M₁)
  have hM : 0 ≤ M := le_max_left _ _
  have h₀ : M₀ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : M₁ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  let b : S →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x) (hf.continuous.comp continuous_subtype_val) M
    (fun x => (hM₀ x x.property).trans h₀)
  have hh (x y : S) : ‖b x-b y‖ ≤ M*dist x y^α := by
    have hl : ‖f x-f y‖ ≤ M*‖(x:E)-(y:E)‖ :=
      hSc.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf.differentiable one_ne_zero z)
        (fun z hz => (hM₁ z hz).trans h₁) y.property x.property
    have hp : ‖(x:E)-(y:E)‖ ≤ ‖(x:E)-(y:E)‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam x x.property y y.property) hα1
    exact hl.trans (by simpa only [Subtype.dist_eq, dist_eq_norm] using
      mul_le_mul_of_nonneg_left hp hM)
  exact ⟨Rp.Hld.HolderMap.ofBounded hα b hh, fun _ => rfl⟩
end Rp.Hld
end
end
section
noncomputable section
open scoped BoundedContinuousFunction
namespace Rp.Hld
variable {X Y F : Type*} [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
theorem exists_holder_lipschitz_pullback (hα : 0 ≤ α)
    (f : HolderMap Y F α) (g : X → Y) (hg : Continuous g)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, dist (g x) (g y) ≤ L*dist x y) :
    ∃ P : HolderMap X F α,
      (∀ x, Rp.Hld.HolderMap.value P x = Rp.Hld.HolderMap.value f (g x)) ∧
      ‖P‖ ≤ max 1 (L^α)*‖f‖ := by
  let b : X →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Rp.Hld.HolderMap.value f (g x)) ((Rp.Hld.HolderMap.value f).continuous.comp hg)
    ‖f‖ (fun x => Rp.Hld.HolderMap.norm_value_le f (g x))
  have hh (x y : X) : ‖b x-b y‖ ≤ (L^α*‖f‖)*dist x y^α := by
    calc
      _ ≤ ‖f‖*dist (g x) (g y)^α := Rp.Hld.HolderMap.norm_sub_le f (g x) (g y)
      _ ≤ ‖f‖*(L*dist x y)^α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (hLip x y) hα) (norm_nonneg f)
      _ = _ := by rw [Real.mul_rpow hL dist_nonneg]; ring
  refine ⟨Rp.Hld.HolderMap.ofBounded hα b hh, fun _ => rfl, ?_⟩
  apply (Rp.Hld.HolderMap.norm_ofBounded_le hα b (by positivity) hh).trans
  have hbn : ‖b‖ ≤ ‖f‖ := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (norm_nonneg f) _
  exact (max_le_max hbn le_rfl).trans_eq
    (by rw [max_mul_of_nonneg _ _ (norm_nonneg f), one_mul])
end Rp.Hld
end
end
section
noncomputable section
namespace Rp.Ell
open Rp.Dir InnerProductSpace Filter
open scoped Topology
section Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def fieldCommutator (A : E → E →L[ℝ] E) (f : E → ℝ) (T : E → E) (x : E) : ℝ :=
  ∑ i, let b := stdOrthonormalBasis ℝ E i
    fderiv ℝ (fderiv ℝ f) x (A x b) (fderiv ℝ T x b) +
    fderiv ℝ (fderiv ℝ f) x b (fderiv ℝ T x (A x b)) +
    fderiv ℝ f x (fderiv ℝ (fderiv ℝ T) x (A x b) b)
theorem ellipticTrace_eq_hessian_sum (A : E → E →L[ℝ] E) {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    ellipticTrace A f x = ∑ i, fderiv ℝ (fderiv ℝ f) x
      (A x (stdOrthonormalBasis ℝ E i)) (stdOrthonormalBasis ℝ E i) := by
  let b := stdOrthonormalBasis ℝ E
  change LinearMap.trace ℝ E ((A x).toLinearMap * (fderiv ℝ (gradient f) x).toLinearMap) = _
  rw [LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (b i) (fderiv ℝ (gradient f) x (A x (b i))) = _
  rw [real_inner_comm, inner_fderiv_gradient_at hf]
theorem ellipticTrace_fieldDerivative (A : E → E →L[ℝ] E) {f : E → ℝ} {T : E → E}
    (hf : ContDiff ℝ 3 f) (hT : ContDiff ℝ 2 T) (x : E) :
    ellipticTrace A (fieldDerivative f T) x =
      ellipticTrace A (Rp.Dir.directionalDerivative f (T x)) x + fieldCommutator A f T x := by
  rw [ellipticTrace_eq_hessian_sum A
      (contDiff_fieldDerivative hf hT (by norm_num)).contDiffAt,
    ellipticTrace_eq_hessian_sum A
      (Rp.Dir.contDiff_directionalDerivative hf (by norm_num : (2 : WithTop ENat) + 1 ≤ 3) (T x)).contDiffAt]
  simp only [hessian_fieldDerivative hf hT, Rp.Dir.hessian_directionalDerivative hf, fieldCommutator,
    Finset.sum_add_distrib]
  ring
end Elliptic
theorem log_equation_fieldDerivative_eq {n : ℕ}
    {u f : Rp.Dir.CoordinateSpace n 4 → ℝ} {T : Rp.Dir.CoordinateSpace n 4 → Rp.Dir.CoordinateSpace n 4}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) {x : Rp.Dir.CoordinateSpace n 4}
    (hf : DifferentiableAt ℝ f x)
    (heq : (fun y => Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y))
      =ᶠ[𝓝 x] f) :
    ellipticTrace (fun y => Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y))
      (fieldDerivative u T) x = fderiv ℝ f x (T x) / f x +
        fieldCommutator (fun y => Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y)) u T x := by
  rw [ellipticTrace_fieldDerivative _ hu hT,
    Rp.Dir.logRealOperator_linearization _ (Rp.Dir.contDiff_directionalDerivative hu (m := 2) (by norm_num) _),
    Rp.Dir.mooreLinearization_directional_eq hu (T x) hf heq, heq.eq_of_nhds]
  rfl
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Rp.Hld InnerProductSpace
variable {X E F : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
public def holderEvaluate (A : Rp.Hld.HolderMap X (E →L[ℝ] F) α) (v : E) : Rp.Hld.HolderMap X F α :=
  Rp.Hld.HolderMap.map (ContinuousLinearMap.apply ℝ F v) A
omit [FiniteDimensional ℝ E] in
@[simp] theorem value_holderEvaluate (A : Rp.Hld.HolderMap X (E →L[ℝ] F) α) (v : E) (x : X) :
    Rp.Hld.HolderMap.value (holderEvaluate A v) x = Rp.Hld.HolderMap.value A x v := rfl
omit [FiniteDimensional ℝ E] in
theorem holderEvaluate_norm_le (A : Rp.Hld.HolderMap X (E →L[ℝ] F) α) {v : E} (hv : ‖v‖ ≤ 1) :
    ‖holderEvaluate A v‖ ≤ ‖A‖ := by
  have hb : ‖ContinuousLinearMap.apply ℝ F v‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro L
    exact (L.le_opNorm v).trans (by nlinarith [norm_nonneg L])
  exact (Rp.Hld.HolderMap.norm_map_le _ A).trans (by nlinarith [norm_nonneg A])
section Commutator
local instance commutatorFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance commutatorFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance commutatorSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance commutatorSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance commutatorFieldGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance commutatorFieldSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance commutatorFieldSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance commutatorFieldSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
public def holderFieldCommutator (hα : 0 ≤ α)
    (D : Rp.Hld.HolderMap X (E →L[ℝ] ℝ) α) (H : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (A J : Rp.Hld.HolderMap X (E →L[ℝ] E) α) (K : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] E) α) :
    Rp.Hld.HolderMap X ℝ α :=
  ∑ i, let b := stdOrthonormalBasis ℝ E i
    Rp.Hld.HolderMap.action hα (Rp.Hld.HolderMap.action hα H (holderEvaluate A b)) (holderEvaluate J b) +
    Rp.Hld.HolderMap.action hα (holderEvaluate H b) (Rp.Hld.HolderMap.action hα J (holderEvaluate A b)) +
    Rp.Hld.HolderMap.action hα D (holderEvaluate (Rp.Hld.HolderMap.action hα K (holderEvaluate A b)) b)
theorem value_holderFieldCommutator (hα : 0 ≤ α)
    (D : Rp.Hld.HolderMap X (E →L[ℝ] ℝ) α) (H : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (A J : Rp.Hld.HolderMap X (E →L[ℝ] E) α) (K : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] E) α) (x : X) :
    Rp.Hld.HolderMap.value (holderFieldCommutator hα D H A J K) x =
      ∑ i, let b := stdOrthonormalBasis ℝ E i
        Rp.Hld.HolderMap.value H x (Rp.Hld.HolderMap.value A x b) (Rp.Hld.HolderMap.value J x b) +
        Rp.Hld.HolderMap.value H x b (Rp.Hld.HolderMap.value J x (Rp.Hld.HolderMap.value A x b)) +
        Rp.Hld.HolderMap.value D x (Rp.Hld.HolderMap.value K x (Rp.Hld.HolderMap.value A x b) b) := by
  change Rp.Hld.HolderMap.valueCLM (holderFieldCommutator hα D H A J K) x = _
  simp [holderFieldCommutator, map_sum, Rp.Hld.HolderMap.value_add]
theorem holderFieldCommutator_norm_le (hα : 0 ≤ α)
    (D : Rp.Hld.HolderMap X (E →L[ℝ] ℝ) α) (H : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (A J : Rp.Hld.HolderMap X (E →L[ℝ] E) α) (K : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] E) α) :
    ‖holderFieldCommutator hα D H A J K‖ ≤
      Module.finrank ℝ E * (8 * ‖H‖ * ‖A‖ * ‖J‖ + 4 * ‖D‖ * ‖A‖ * ‖K‖) := by
  unfold holderFieldCommutator
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E),
        (8 * ‖H‖ * ‖A‖ * ‖J‖ + 4 * ‖D‖ * ‖A‖ * ‖K‖) := by
      apply Finset.sum_le_sum
      intro i _
      let b := stdOrthonormalBasis ℝ E i
      have hb : ‖b‖ ≤ 1 := (stdOrthonormalBasis ℝ E).norm_eq_one i |>.le
      have h1 : ‖Rp.Hld.HolderMap.action hα (Rp.Hld.HolderMap.action hα H (holderEvaluate A b))
          (holderEvaluate J b)‖ ≤ 4 * ‖H‖ * ‖A‖ * ‖J‖ := by
        apply (Rp.Hld.HolderMap.norm_action_le hα _ _).trans
        calc
          _ ≤ 2 * (2 * ‖H‖ * ‖A‖) * ‖J‖ := by
            gcongr
            · exact (Rp.Hld.HolderMap.norm_action_le hα _ _).trans
                (mul_le_mul_of_nonneg_left (holderEvaluate_norm_le A hb) (by positivity))
            · exact holderEvaluate_norm_le J hb
          _ = _ := by ring
      have h2 : ‖Rp.Hld.HolderMap.action hα (holderEvaluate H b)
          (Rp.Hld.HolderMap.action hα J (holderEvaluate A b))‖ ≤ 4 * ‖H‖ * ‖A‖ * ‖J‖ := by
        apply (Rp.Hld.HolderMap.norm_action_le hα _ _).trans
        calc
          _ ≤ 2 * ‖H‖ * (2 * ‖J‖ * ‖A‖) := by
            gcongr
            · exact holderEvaluate_norm_le H hb
            · exact (Rp.Hld.HolderMap.norm_action_le hα _ _).trans
                (mul_le_mul_of_nonneg_left (holderEvaluate_norm_le A hb) (by positivity))
          _ = _ := by ring
      have h3 : ‖Rp.Hld.HolderMap.action hα D
          (holderEvaluate (Rp.Hld.HolderMap.action hα K (holderEvaluate A b)) b)‖ ≤
          4 * ‖D‖ * ‖A‖ * ‖K‖ := by
        apply (Rp.Hld.HolderMap.norm_action_le hα _ _).trans
        calc
          _ ≤ 2 * ‖D‖ * (2 * ‖K‖ * ‖A‖) := by
            gcongr
            exact (holderEvaluate_norm_le _ hb).trans
              ((Rp.Hld.HolderMap.norm_action_le hα _ _).trans
                (mul_le_mul_of_nonneg_left (holderEvaluate_norm_le A hb) (by positivity)))
          _ = _ := by ring
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
end Commutator
end Rp.Ell
end
end
section
noncomputable section
open Filter
open scoped Topology
namespace Rp.Ell
theorem third_fderiv_comp
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 3 f (g x)) (hg : ContDiffAt ℝ 3 g x) (q v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => f (g y)))) x q v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)
        (fderiv ℝ g x q) (fderiv ℝ g x v) (fderiv ℝ g x w) +
      fderiv ℝ (fderiv ℝ f) (g x)
        (fderiv ℝ (fderiv ℝ g) x q v) (fderiv ℝ g x w) +
      fderiv ℝ (fderiv ℝ f) (g x)
        (fderiv ℝ g x v) (fderiv ℝ (fderiv ℝ g) x q w) +
      fderiv ℝ (fderiv ℝ f) (g x)
        (fderiv ℝ g x q) (fderiv ℝ (fderiv ℝ g) x v w) +
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x q v w) := by
  have hfd : DifferentiableAt ℝ f (g x) := hf.differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hf₁ : ContDiffAt ℝ 2 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 2 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have ha := (hf₂.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd.hasFDerivAt
  have hb := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hc := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have hd := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd.hasFDerivAt
  have he := ((hg₂.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have hright := ((ha.clm_apply hb).clm_apply hc).add (hd.clm_apply he)
  have hfg : ContDiffAt ℝ 3 (fun y => f (g y)) x := hf.comp x hg
  have hfg₁ : ContDiffAt ℝ 2 (fderiv ℝ (fun y => f (g y))) x :=
    hfg.fderiv_right (by norm_num)
  have hfg₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fun y => f (g y)))) x :=
    hfg₁.fderiv_right (by norm_num)
  have hleft := ((hfg₂.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have heq : (fun y => fderiv ℝ (fderiv ℝ (fun z => f (g z))) y v w) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y v) (fderiv ℝ g y w) +
        fderiv ℝ f (g y) (fderiv ℝ (fderiv ℝ g) y v w)) := by
    filter_upwards [hg.eventually (by norm_num),
      hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))]
      with y hgy hfy
    exact second_fderiv_comp (hfy.of_le (by norm_num)) (hgy.of_le (by norm_num)) v w
  have hder := hleft.unique (hright.congr_of_eventuallyEq heq)
  have hval := congrArg (fun L => L q) hder
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    add_apply, zero_apply, map_zero, zero_add,
    add_zero, add_assoc, add_left_comm, add_comm] using hval
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Rp.Hld
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}
local instance thirdComposeFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance thirdComposeFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance thirdComposeSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdComposeSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdComposeThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdComposeThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdComposeFieldGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance thirdComposeFieldSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance thirdComposeFieldSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance thirdComposeFieldSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance thirdComposeFieldThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance thirdComposeFieldThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
public def holderThirdComposeComponent (hα : 0 ≤ α)
    (D : Rp.Hld.HolderMap X (E →L[ℝ] ℝ) α)
    (H : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : Rp.Hld.HolderMap X (E →L[ℝ] E) α)
    (K : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (q v w : E) : Rp.Hld.HolderMap X ℝ α :=
  Rp.Hld.HolderMap.action hα (Rp.Hld.HolderMap.action hα (Rp.Hld.HolderMap.action hα T
    (holderEvaluate J q)) (holderEvaluate J v)) (holderEvaluate J w) +
  Rp.Hld.HolderMap.action hα (Rp.Hld.HolderMap.action hα H (holderEvaluate (holderEvaluate K q) v))
    (holderEvaluate J w) +
  Rp.Hld.HolderMap.action hα (Rp.Hld.HolderMap.action hα H (holderEvaluate J v))
    (holderEvaluate (holderEvaluate K q) w) +
  Rp.Hld.HolderMap.action hα (Rp.Hld.HolderMap.action hα H (holderEvaluate J q))
    (holderEvaluate (holderEvaluate K v) w) +
  Rp.Hld.HolderMap.action hα D (holderEvaluate (holderEvaluate (holderEvaluate L q) v) w)
omit [FiniteDimensional ℝ E] in
theorem holderThirdComposeComponent_norm_le (hα : 0 ≤ α)
    (D : Rp.Hld.HolderMap X (E →L[ℝ] ℝ) α)
    (H : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : Rp.Hld.HolderMap X (E →L[ℝ] E) α)
    (K : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    {q v w : E} (hq : ‖q‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖holderThirdComposeComponent hα D H T J K L q v w‖ ≤
      8*‖T‖*‖J‖^3 + 12*‖H‖*‖K‖*‖J‖ + 2*‖D‖*‖L‖ := by
  have hpair (a b : Rp.Hld.HolderMap X E α) :
      ‖Rp.Hld.HolderMap.action hα (Rp.Hld.HolderMap.action hα H a) b‖ ≤ 4*‖H‖*‖a‖*‖b‖ := by
    apply (Rp.Hld.HolderMap.norm_action_le hα _ _).trans
    calc
      _ ≤ 2*(2*‖H‖*‖a‖)*‖b‖ := by
        gcongr
        exact Rp.Hld.HolderMap.norm_action_le hα H a
      _ = _ := by ring
  have htriple (a b c : Rp.Hld.HolderMap X E α) :
      ‖Rp.Hld.HolderMap.action hα (Rp.Hld.HolderMap.action hα (Rp.Hld.HolderMap.action hα T a) b) c‖ ≤
        8*‖T‖*‖a‖*‖b‖*‖c‖ := by
    apply (Rp.Hld.HolderMap.norm_action_le hα _ _).trans
    calc
      _ ≤ 2*(2*(2*‖T‖*‖a‖)*‖b‖)*‖c‖ := by
        gcongr
        apply (Rp.Hld.HolderMap.norm_action_le hα _ _).trans
        gcongr
        exact Rp.Hld.HolderMap.norm_action_le hα T a
      _ = _ := by ring
  have hKn (a b : E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
      ‖holderEvaluate (holderEvaluate K a) b‖ ≤ ‖K‖ :=
    (holderEvaluate_norm_le _ hb).trans (holderEvaluate_norm_le _ ha)
  let a := Rp.Hld.HolderMap.action hα (Rp.Hld.HolderMap.action hα (Rp.Hld.HolderMap.action hα T
    (holderEvaluate J q)) (holderEvaluate J v)) (holderEvaluate J w)
  let b := Rp.Hld.HolderMap.action hα (Rp.Hld.HolderMap.action hα H (holderEvaluate (holderEvaluate K q) v))
    (holderEvaluate J w)
  let c := Rp.Hld.HolderMap.action hα (Rp.Hld.HolderMap.action hα H (holderEvaluate J v))
    (holderEvaluate (holderEvaluate K q) w)
  let d := Rp.Hld.HolderMap.action hα (Rp.Hld.HolderMap.action hα H (holderEvaluate J q))
    (holderEvaluate (holderEvaluate K v) w)
  let e := Rp.Hld.HolderMap.action hα D (holderEvaluate (holderEvaluate (holderEvaluate L q) v) w)
  have ha : ‖a‖ ≤ 8*‖T‖*‖J‖^3 := by
    apply (htriple _ _ _).trans
    calc
      _ ≤ 8*‖T‖*‖J‖*‖J‖*‖J‖ := by
        gcongr
        · exact holderEvaluate_norm_le _ hq
        · exact holderEvaluate_norm_le _ hv
        · exact holderEvaluate_norm_le _ hw
      _ = _ := by ring
  have hb : ‖b‖ ≤ 4*‖H‖*‖K‖*‖J‖ := by
    apply (hpair _ _).trans
    gcongr
    · exact hKn q v hq hv
    · exact holderEvaluate_norm_le _ hw
  have hc : ‖c‖ ≤ 4*‖H‖*‖K‖*‖J‖ := by
    apply (hpair _ _).trans
    calc
      _ ≤ 4*‖H‖*‖J‖*‖K‖ := by
        gcongr
        · exact holderEvaluate_norm_le _ hv
        · exact hKn q w hq hw
      _ = _ := by ring
  have hd : ‖d‖ ≤ 4*‖H‖*‖K‖*‖J‖ := by
    apply (hpair _ _).trans
    calc
      _ ≤ 4*‖H‖*‖J‖*‖K‖ := by
        gcongr
        · exact holderEvaluate_norm_le _ hq
        · exact hKn v w hv hw
      _ = _ := by ring
  have he : ‖e‖ ≤ 2*‖D‖*‖L‖ := by
    apply (Rp.Hld.HolderMap.norm_action_le hα _ _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (holderEvaluate_norm_le _ hw).trans
      ((holderEvaluate_norm_le _ hv).trans (holderEvaluate_norm_le _ hq))
  change ‖a+b+c+d+e‖ ≤ _
  linarith [norm_add_le a b, norm_add_le (a+b) c, norm_add_le (a+b+c) d,
    norm_add_le (a+b+c+d) e]
end Rp.Ell
end
end
section
noncomputable section
open Set
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction MatrixOrder ComplexOrder
namespace Rp.Hld.HolderMap
variable {X : Type*} [MetricSpace X] {α : ℝ}
theorem exists_positive_reciprocal (hα : 0 ≤ α) (f : HolderMap X ℝ α)
    {μ : ℝ} (hμ : 0 < μ) (hf : ∀ x, μ ≤ HolderMap.value f x) :
    ∃ g : HolderMap X ℝ α, (∀ x, HolderMap.value g x = (HolderMap.value f x)⁻¹) ∧
      ‖g‖ ≤ μ⁻¹ + (μ*μ)⁻¹ * ‖f‖ := by
  have hp (x : X) : 0 < HolderMap.value f x := hμ.trans_le (hf x)
  let g : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (HolderMap.value f x)⁻¹)
    ((HolderMap.value f).continuous.inv₀ (fun x => (hp x).ne')) μ⁻¹ (fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hp x))]
      exact inv_anti₀ hμ (hf x))
  have hg : ∀ x y, ‖g x-g y‖ ≤ ((μ*μ)⁻¹ * ‖f‖) * (dist x y)^α := by
    intro x y
    have hxy : 0 < HolderMap.value f x * HolderMap.value f y := mul_pos (hp x) (hp y)
    have hprod : μ*μ ≤ HolderMap.value f x * HolderMap.value f y := mul_le_mul (hf x) (hf y) hμ.le (hp x).le
    have hi : (HolderMap.value f x)⁻¹-(HolderMap.value f y)⁻¹ =
        (HolderMap.value f y-HolderMap.value f x)/(HolderMap.value f x*HolderMap.value f y) := by
      field_simp [(hp x).ne', (hp y).ne']
    change ‖(HolderMap.value f x)⁻¹-(HolderMap.value f y)⁻¹‖ ≤ _
    rw [hi, norm_div, Real.norm_of_nonneg hxy.le, norm_sub_rev]
    calc
      _ ≤ (‖f‖*(dist x y)^α)/(μ*μ) :=
        div_le_div₀ (by positivity) (HolderMap.norm_sub_le f x y) (mul_pos hμ hμ) hprod
      _ = _ := by ring
  refine ⟨HolderMap.ofBounded hα g hg, fun x => rfl, ?_⟩
  have hgn : ‖g‖ ≤ μ⁻¹ := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (inv_nonneg.mpr hμ.le) _
  apply (HolderMap.norm_ofBounded_le hα g (by positivity) hg).trans
  exact max_le ((hgn.trans (le_add_of_nonneg_right (by positivity))))
    (le_add_of_nonneg_left (by positivity))
end Rp.Hld.HolderMap
namespace Rp.Dir
open Rp.Quat Rp.Moore Rp.Ell Rp.Hld
local instance logCoefficientEndGroup (n : ℕ) :
    NormedAddCommGroup (Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4) := inferInstance
local instance logCoefficientEndSpace (n : ℕ) :
    NormedSpace ℝ (Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4) := inferInstance
local instance logCoefficientEndEndGroup (n : ℕ) :
    NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4) →L[ℝ]
      (Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance logCoefficientEndEndSpace (n : ℕ) :
    NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4) →L[ℝ]
      (Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4)) := inferInstance
theorem logRealOperator_eq_smul_detRealOperator {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Rp.Dir.Q) :
    Rp.Dir.logRealOperator A = (Rp.Moore.mooreDet n A)⁻¹ • Rp.Dir.detRealOperator A := by
  unfold Rp.Dir.logRealOperator Rp.Dir.detRealOperator Rp.Ell.symmetricTraceDual
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul]
  congr 1
  change ((Rp.Moore.mooreDet n A)⁻¹ * Rp.Dir.detOperatorFunctional A _) / 2 = _
  ring
theorem exists_logRealOperator_holder_bound {X : Type*} [MetricSpace X]
    (n : ℕ) {α R μ : ℝ} (hα : 0 ≤ α) (hR : 0 ≤ R) (hμ : 0 < μ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ A : HolderMap X (Matrix (Fin n) (Fin n) Rp.Dir.Q) α, ‖A‖ ≤ R →
      (∀ x, μ ≤ Rp.Moore.mooreDet n (Rp.Hld.HolderMap.value A x)) →
      ∃ B : HolderMap X (Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4) α,
        (∀ x, Rp.Hld.HolderMap.value B x = Rp.Dir.logRealOperator (Rp.Hld.HolderMap.value A x)) ∧ ‖B‖ ≤ C := by
  obtain ⟨Cd, hCd, hd⟩ := Rp.Hld.HolderMap.exists_compose_contDiff_bound
    (X := X) (Rp.Moore.contDiff_mooreDet n 1) hα hR
  obtain ⟨Ca, hCa, ha⟩ := Rp.Hld.HolderMap.exists_compose_contDiff_bound
    (X := X) (Rp.Dir.contDiff_detRealOperator n 1) hα hR
  let L : ℝ →L[ℝ] (Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4) →L[ℝ]
      (Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4) := ContinuousLinearMap.lsmul ℝ ℝ
  let C := (2*‖L‖) * (μ⁻¹+(μ*μ)⁻¹*(Cd*(1+R))) * (Ca*(1+R))
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro A hA hdet
  obtain ⟨d, hed, hdn⟩ := hd A hA
  obtain ⟨a, hea, han⟩ := ha A hA
  obtain ⟨dI, heI, hIn⟩ := Rp.Hld.HolderMap.exists_positive_reciprocal hα d hμ
    (fun x => by rw [hed]; exact hdet x)
  refine ⟨Rp.Hld.HolderMap.bilinear hα L dI a, ?_, ?_⟩
  · intro x
    rw [Rp.Hld.HolderMap.value_bilinear, heI, hed, hea, Rp.Dir.logRealOperator_eq_smul_detRealOperator]
    rfl
  · apply (Rp.Hld.HolderMap.norm_bilinear_le hα L dI a).trans
    have hd' : ‖d‖ ≤ Cd*(1+R) := hdn.trans (mul_le_mul_of_nonneg_left (by linarith) hCd)
    have ha' : ‖a‖ ≤ Ca*(1+R) := han.trans (mul_le_mul_of_nonneg_left (by linarith) hCa)
    have hi' : ‖dI‖ ≤ μ⁻¹+(μ*μ)⁻¹*(Cd*(1+R)) := hIn.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd'
        (inv_nonneg.mpr (mul_nonneg hμ.le hμ.le))))
    dsimp only [C]
    gcongr
theorem exists_logRealCoefficient_bound {n : ℕ}
    {Ω K : Set (Rp.Dir.CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α R μ : ℝ}
    (hα : 0 ≤ α) (hR : 0 ≤ R) (hμ : 0 < μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : C2Holder (F := ℝ) hΩK α, ‖U‖ ≤ R →
      (∀ x : K, μ ≤ Rp.Moore.mooreDet n (Rp.Hld.HolderMap.value (Rp.Dir.quaternionHessianField hΩK α Rp.Quat.fourSlots U) x)) →
      ∃ B : HolderMap K (Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4) α,
        (∀ x : K, Rp.Hld.HolderMap.value B x =
          Rp.Dir.logRealOperator (Rp.Hld.HolderMap.value (Rp.Dir.quaternionHessianField hΩK α Rp.Quat.fourSlots U) x)) ∧
        ‖B‖ ≤ C := by
  let J := Rp.Dir.quaternionHessianField hΩK α Rp.Quat.fourSlots
  obtain ⟨C, hC, hc⟩ := Rp.Dir.exists_logRealOperator_holder_bound (X := K) n hα
    (mul_nonneg (norm_nonneg J) hR) hμ
  refine ⟨C, hC, fun U hU hdet => hc (J U) ?_ hdet⟩
  exact (J.le_opNorm U).trans (mul_le_mul_of_nonneg_left hU (norm_nonneg J))
end Rp.Dir
end
end
section
noncomputable section
open Set
namespace Rp.Ell
open Rp.Dir
theorem hessian_directional_cycle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} (hu : ContDiff ℝ 3 u) (v w e x : E) :
    fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u e)) x v w =
      fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u v)) x w e := by
  have h := Rp.Dir.directionalDerivative_triple_comm hu v w e x
  rw [Rp.Dir.directionalDerivative_twice (Rp.Dir.contDiff_directionalDerivative hu (m := 2) (by norm_num) e),
    Rp.Dir.directionalDerivative_twice (Rp.Dir.contDiff_directionalDerivative hu (m := 2) (by norm_num) v)] at h
  exact h
variable {I : Type*} [Fintype I] [DecidableEq I]
public def tangentThirdEntry (u : EuclideanSpace ℝ I → ℝ) (k i j : I)
    (x : EuclideanSpace ℝ I) : ℝ :=
  if i = k then
    fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single j 1))) x
      (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
  else
    fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1))) x
      (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
theorem normal_directional_hessian_entry {u : EuclideanSpace ℝ I → ℝ}
    (hu : ContDiff ℝ 3 u) (k i j : I) (x : EuclideanSpace ℝ I) :
    fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single k 1))) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = tangentThirdEntry u k i j x := by
  by_cases hi : i = k
  · subst i
    simp only [tangentThirdEntry]
    exact (hessian_directional_cycle hu (EuclideanSpace.single k 1)
      (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) x).symm
  · simp only [tangentThirdEntry, if_neg hi]
    exact hessian_directional_cycle hu _ _ _ _
omit [Fintype I] in
theorem tangentThirdEntry_uses_tangent (k i j : I) (h : (i, j) ≠ (k, k)) :
    (if i = k then j else i) ≠ k := by
  split_ifs with hi
  · intro hj
    exact h (Prod.ext hi hj)
  · exact hi
theorem pure_normal_third_eq {u : EuclideanSpace ℝ I → ℝ}
    (hu : ContDiff ℝ 3 u) (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (k : I) (x : EuclideanSpace ℝ I) (R : ℝ) (hA : A x k k ≠ 0)
    (heq : Rp.Dir.indexedNondivergenceOperator A
      (Rp.Dir.directionalDerivative u (EuclideanSpace.single k 1)) x = R) :
    fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single k 1))) x
      (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) =
      (R - ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k, k),
        A x p.1 p.2 * tangentThirdEntry u k p.1 p.2 x) / A x k k := by
  let H := fun p : I × I => A x p.1 p.2 *
    fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single k 1))) x
      (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1)
  have hs : (∑ p : I × I, H p) = R := by
    simpa only [H, Fintype.sum_prod_type, Rp.Dir.indexedNondivergenceOperator] using heq
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (I × I)) H
    (Finset.mem_univ (k, k))
  have hknown : (∑ p ∈ (Finset.univ : Finset (I × I)).erase (k, k), H p) =
      ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k, k),
        A x p.1 p.2 * tangentThirdEntry u k p.1 p.2 x := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [H, normal_directional_hessian_entry hu]
  rw [hs, hknown] at hsplit
  apply (eq_div_iff hA).mpr
  dsimp only [H] at hsplit
  nlinarith
end Rp.Ell
end
end
section
noncomputable section
open Set
namespace Rp.Ell
open Rp.Hld Rp.Dir
variable {X : Type*} [MetricSpace X] {α : ℝ}
public def scalarHolderMul (hα : 0 ≤ α) (f g : Rp.Hld.HolderMap X ℝ α) : Rp.Hld.HolderMap X ℝ α :=
  Rp.Hld.HolderMap.bilinear hα (ContinuousLinearMap.lsmul ℝ ℝ) f g
@[simp] theorem value_scalarHolderMul (hα : 0 ≤ α) (f g : Rp.Hld.HolderMap X ℝ α) (x : X) :
    Rp.Hld.HolderMap.value (scalarHolderMul hα f g) x = Rp.Hld.HolderMap.value f x * Rp.Hld.HolderMap.value g x := rfl
theorem scalarHolderMul_norm_le (hα : 0 ≤ α) (f g : Rp.Hld.HolderMap X ℝ α) :
    ‖scalarHolderMul hα f g‖ ≤ 2 * ‖f‖ * ‖g‖ := by
  apply (Rp.Hld.HolderMap.norm_bilinear_le hα (ContinuousLinearMap.lsmul ℝ ℝ) f g).trans
  gcongr
  simp
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem exists_pure_normal_third_holder
    {S : Set (EuclideanSpace ℝ I)} (hα : 0 ≤ α)
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u) (k : I)
    (a : EuclideanSpace ℝ I → Matrix I I ℝ)
    (A T : I × I → Rp.Hld.HolderMap S ℝ α) (R : Rp.Hld.HolderMap S ℝ α)
    (hA : ∀ p (x : S), Rp.Hld.HolderMap.value (A p) x = a x p.1 p.2)
    (hT : ∀ p, p ≠ (k,k) → ∀ x : S,
      Rp.Hld.HolderMap.value (T p) x = tangentThirdEntry u k p.1 p.2 x)
    {μ : ℝ} (hμ : 0 < μ) (hpos : ∀ x : S, μ ≤ a x k k)
    (heq : ∀ x : S, Rp.Dir.indexedNondivergenceOperator a
      (Rp.Dir.directionalDerivative u (EuclideanSpace.single k 1)) x = Rp.Hld.HolderMap.value R x) :
    ∃ H : Rp.Hld.HolderMap S ℝ α,
      (∀ x : S, Rp.Hld.HolderMap.value H x =
        fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single k 1))) x
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) ∧
      ‖H‖ ≤ 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
        (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * ‖T p‖) := by
  obtain ⟨aI, haI, hnI⟩ := Rp.Hld.HolderMap.exists_positive_reciprocal hα (A (k,k)) hμ
    (fun x => by rw [hA]; exact hpos x)
  let U := R - ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), scalarHolderMul hα (A p) (T p)
  have hU : ‖U‖ ≤ ‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * ‖T p‖ := by
    apply (norm_sub_le _ _).trans
    apply add_le_add le_rfl
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p _ => scalarHolderMul_norm_le hα (A p) (T p)))
  refine ⟨scalarHolderMul hα aI U, ?_, ?_⟩
  · intro x
    have hneq : a x k k ≠ 0 := (hμ.trans_le (hpos x)).ne'
    rw [value_scalarHolderMul, haI, hA, pure_normal_third_eq hu a k x _ hneq (heq x)]
    have hUv : Rp.Hld.HolderMap.value U x = Rp.Hld.HolderMap.value R x -
        ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k),
          a x p.1 p.2 * tangentThirdEntry u k p.1 p.2 x := by
      change Rp.Hld.HolderMap.valueCLM U x = _
      simp only [U, map_sub, map_sum, BoundedContinuousFunction.sub_apply,
        BoundedContinuousFunction.sum_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      exact congrArg₂ (fun a b : ℝ => a*b) (hA p x) (hT p (Finset.mem_erase.mp hp).1 x)
    rw [hUv]
    ring
  · exact (scalarHolderMul_norm_le hα aI U).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hnI (by norm_num)) hU (norm_nonneg _)
        (by positivity))
end Rp.Ell
end
end
section
noncomputable section
open Set
namespace Rp.Ell
open Rp.Dir Rp.Nl
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance boundaryThirdTensorFirstGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance boundaryThirdTensorFirstSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance boundaryThirdTensorSecondGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance boundaryThirdTensorSecondSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
theorem trilinear_norm_le_of_coordinate_bound
    (T : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ)
    {M : ℝ}
    (h : ∀ i j k, |T (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      (EuclideanSpace.single k 1)| ≤ M) :
    ‖T‖ ≤ (Fintype.card I : ℝ)^3 * M := by
  calc
    ‖T‖ ≤ ∑ i, ‖T (EuclideanSpace.single i 1)‖ := by
      simpa only [EuclideanSpace.basisFun_apply] using
        Rp.Nl.clm_norm_le_sum_basis (EuclideanSpace.basisFun I ℝ) T
    _ ≤ ∑ _i : I, ∑ _j : I, ∑ _k : I, M := by
      apply Finset.sum_le_sum
      intro i _
      have h₁ := Rp.Nl.clm_norm_le_sum_basis (EuclideanSpace.basisFun I ℝ) (T (EuclideanSpace.single i 1))
      simp only [EuclideanSpace.basisFun_apply] at h₁
      apply h₁.trans
      apply Finset.sum_le_sum
      intro j _
      have h₂ := Rp.Nl.clm_norm_le_sum_basis (EuclideanSpace.basisFun I ℝ)
        (T (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      simp only [EuclideanSpace.basisFun_apply] at h₂
      apply h₂.trans
      apply Finset.sum_le_sum
      intro k _
      simpa only [EuclideanSpace.basisFun_apply, Real.norm_eq_abs] using h i j k
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
theorem third_difference_le_of_tangential_and_normal
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u)
    (k : I) (x y : EuclideanSpace ℝ I) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (htan : ∀ i, i ≠ k →
      ‖fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1))) x -
        fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1))) y‖ ≤ M)
    (hnormal : |fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single k 1))) x
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) -
        fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single k 1))) y
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)| ≤ N) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x - fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
      (Fintype.card I : ℝ)^3 * (M+N) := by
  have hentry (i) (hi : i ≠ k) (a b : I) :
      |fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1))) x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) -
        fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1))) y
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)| ≤ M := by
    let D := fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1))) x -
      fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1))) y
    have hD := (D (EuclideanSpace.single a 1)).le_opNorm (EuclideanSpace.single b 1)
    have hD' := D.le_opNorm (EuclideanSpace.single a 1)
    have he : ‖D (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)‖ ≤ ‖D‖ := by
      simpa using hD.trans (mul_le_mul_of_nonneg_right hD' (norm_nonneg _))
    exact (show _ ≤ ‖D‖ from he).trans (htan i hi)
  apply trilinear_norm_le_of_coordinate_bound
  intro i a b
  simp only [sub_apply, Rp.Nl.third_derivative_directional_hessian u hu]
  by_cases hi : i = k
  · subst i
    by_cases ha : a = k
    · subst a
      by_cases hb : b = k
      · subst b
        exact hnormal.trans (le_add_of_nonneg_left hM)
      · rw [hessian_directional_cycle hu (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
            (EuclideanSpace.single b 1) x |>.symm,
          hessian_directional_cycle hu (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
            (EuclideanSpace.single b 1) y |>.symm]
        exact (hentry b hb k k).trans (le_add_of_nonneg_right hN)
    · rw [hessian_directional_cycle hu (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
          (EuclideanSpace.single k 1) x,
        hessian_directional_cycle hu (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
          (EuclideanSpace.single k 1) y]
      exact (hentry a ha b k).trans (le_add_of_nonneg_right hN)
  · exact (hentry i hi a b).trans (le_add_of_nonneg_right hN)
theorem third_norm_le_of_tangential_and_normal
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u)
    (k : I) (x : EuclideanSpace ℝ I) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (htan : ∀ i, i ≠ k →
      ‖fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1))) x‖ ≤ M)
    (hnormal : |fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single k 1))) x
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)| ≤ N) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ (Fintype.card I : ℝ)^3 * (M+N) := by
  have hentry (i) (hi : i ≠ k) (a b : I) :
      |fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1))) x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)| ≤ M := by
    let D := fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1))) x
    have hD := (D (EuclideanSpace.single a 1)).le_opNorm (EuclideanSpace.single b 1)
    have hD' := D.le_opNorm (EuclideanSpace.single a 1)
    have he : ‖D (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)‖ ≤ ‖D‖ := by
      simpa using hD.trans (mul_le_mul_of_nonneg_right hD' (norm_nonneg _))
    exact (show _ ≤ ‖D‖ from he).trans (htan i hi)
  apply trilinear_norm_le_of_coordinate_bound
  intro i a b
  simp only [Rp.Nl.third_derivative_directional_hessian u hu]
  by_cases hi : i = k
  · subst i
    by_cases ha : a = k
    · subst a
      by_cases hb : b = k
      · subst b
        exact hnormal.trans (le_add_of_nonneg_left hM)
      · rw [hessian_directional_cycle hu (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
            (EuclideanSpace.single b 1) x |>.symm]
        exact (hentry b hb k k).trans (le_add_of_nonneg_right hN)
    · rw [hessian_directional_cycle hu (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
          (EuclideanSpace.single k 1) x]
      exact (hentry a ha b k).trans (le_add_of_nonneg_right hN)
  · exact (hentry i hi a b).trans (le_add_of_nonneg_right hN)
end Rp.Ell
end
end
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace Rp.Ell
open Rp.Hld
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance composeTensorFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance composeTensorFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance composeTensorSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance composeTensorSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance composeTensorThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance composeTensorThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance composeTensorFieldGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance composeTensorFieldSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance composeTensorFieldSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance composeTensorFieldSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance composeTensorFieldThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance composeTensorFieldThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
theorem exists_trilinear_holder_of_coordinates {S : Set (EuclideanSpace ℝ I)} {α C : ℝ} (hα : 0 ≤ α)
    (hC : 0 ≤ C) (t : S → (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) (ht : Continuous t)
    (R : I → I → I → Rp.Hld.HolderMap S ℝ α)
    (hRn : ∀ i j k, ‖R i j k‖ ≤ C)
    (hRv : ∀ i j k (x : S), Rp.Hld.HolderMap.value (R i j k) x =
      t x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) :
    ∃ P : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
      (∀ x, Rp.Hld.HolderMap.value P x = t x) ∧ ‖P‖ ≤ (Fintype.card I : ℝ)^3*C := by
  let N := (Fintype.card I : ℝ)^3*C
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hn (x : S) : ‖t x‖ ≤ N := by
    apply trilinear_norm_le_of_coordinate_bound
    intro i j k
    rw [← hRv i j k x, ← Real.norm_eq_abs]
    exact (Rp.Hld.HolderMap.norm_value_le _ _).trans (hRn i j k)
  have hh (x y : S) : ‖t x-t y‖ ≤ N*dist x y^α := by
    calc
      _ ≤ (Fintype.card I : ℝ)^3*(C*dist x y^α) := by
        apply trilinear_norm_le_of_coordinate_bound
        intro i j k
        simp only [sub_apply]
        rw [← hRv i j k x, ← hRv i j k y, ← Real.norm_eq_abs]
        exact (Rp.Hld.HolderMap.norm_sub_le _ _ _).trans
          (mul_le_mul_of_nonneg_right (hRn i j k) (Real.rpow_nonneg dist_nonneg α))
      _ = N*dist x y^α := by dsimp only [N]; ring
  let P : S →ᵇ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup t ht N hn
  refine ⟨Rp.Hld.HolderMap.ofBounded hα P hh, fun _ => rfl, ?_⟩
  exact (Rp.Hld.HolderMap.norm_ofBounded_le hα P hN hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hN hn) le_rfl)
theorem third_composition_bound_nonneg {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    0 ≤ 8*c*d^3 + 12*b*e*d + 2*a*f := by positivity
theorem third_chain_linear_bound {d D H T J K L A B R S : ℝ}
    (hd : 0 ≤ d) (hJ : 0 ≤ J) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hD : D ≤ A*R) (hH : H ≤ B*R) (hT : T ≤ B*S) :
    d*(8*T*J^3+12*H*K*J+2*D*L) ≤
      (d*(8*B*J^3+12*B*K*J+2*A*L)+1)*(R+S) := by
  calc
    _ ≤ d*(8*(B*(R+S))*J^3+12*(B*(R+S))*K*J+2*(A*(R+S))*L) := by
      gcongr
      · exact hT.trans (mul_le_mul_of_nonneg_left (by linarith) hB)
      · exact hH.trans (mul_le_mul_of_nonneg_left (by linarith) hB)
      · exact hD.trans (mul_le_mul_of_nonneg_left (by linarith) hA)
    _ ≤ _ := by nlinarith
omit [DecidableEq I] in
theorem continuous_third_composition {u : (EuclideanSpace ℝ I) → ℝ} {G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)}
    (hu : ContDiff ℝ 3 u) (hG : ContDiff ℝ 3 G) :
    Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y))))) := by
  have h₁ : ContDiff ℝ 2 (fderiv ℝ (fun y => u (G y))) := (hu.comp hG).fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fun y => u (G y)))) := h₁.fderiv_right (by norm_num)
  exact h₂.continuous_fderiv one_ne_zero
public def thirdBasisComponent {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    (D : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (H : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (J : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (K : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (L : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α) (i j k : I) : Rp.Hld.HolderMap S ℝ α :=
  holderThirdComposeComponent (X := S) (E := EuclideanSpace ℝ I) hα D H T J K L
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
theorem thirdBasisComponent_norm {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    (D : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (H : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (J : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (K : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (L : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α) (i j k : I) :
    ‖thirdBasisComponent hα D H T J K L i j k‖ ≤
      8*‖T‖*‖J‖^3+12*‖H‖*‖K‖*‖J‖+2*‖D‖*‖L‖ :=
  holderThirdComposeComponent_norm_le (X := S) (E := EuclideanSpace ℝ I) hα D H T J K L
    (by simp) (by simp) (by simp)
theorem thirdBasisComponent_value {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    (D : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (H : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (J : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (K : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (L : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α) (i j k : I) (x : S) :
    Rp.Hld.HolderMap.value (thirdBasisComponent hα D H T J K L i j k) x =
      Rp.Hld.HolderMap.value T x (Rp.Hld.HolderMap.value J x (EuclideanSpace.single i 1))
        (Rp.Hld.HolderMap.value J x (EuclideanSpace.single j 1)) (Rp.Hld.HolderMap.value J x (EuclideanSpace.single k 1)) +
      Rp.Hld.HolderMap.value H x (Rp.Hld.HolderMap.value K x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        (Rp.Hld.HolderMap.value J x (EuclideanSpace.single k 1)) +
      Rp.Hld.HolderMap.value H x (Rp.Hld.HolderMap.value J x (EuclideanSpace.single j 1))
        (Rp.Hld.HolderMap.value K x (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)) +
      Rp.Hld.HolderMap.value H x (Rp.Hld.HolderMap.value J x (EuclideanSpace.single i 1))
        (Rp.Hld.HolderMap.value K x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) +
      Rp.Hld.HolderMap.value D x (Rp.Hld.HolderMap.value L x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) := rfl
theorem exists_third_holder_of_chain_formula {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    (t : S → (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) (ht : Continuous t)
    (D : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (H : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (J : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (K : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (L : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (heq : ∀ (x : S) (q v w : (EuclideanSpace ℝ I)), t x q v w =
      Rp.Hld.HolderMap.value T x (Rp.Hld.HolderMap.value J x q) (Rp.Hld.HolderMap.value J x v) (Rp.Hld.HolderMap.value J x w) +
      Rp.Hld.HolderMap.value H x (Rp.Hld.HolderMap.value K x q v) (Rp.Hld.HolderMap.value J x w) +
      Rp.Hld.HolderMap.value H x (Rp.Hld.HolderMap.value J x v) (Rp.Hld.HolderMap.value K x q w) +
      Rp.Hld.HolderMap.value H x (Rp.Hld.HolderMap.value J x q) (Rp.Hld.HolderMap.value K x v w) +
      Rp.Hld.HolderMap.value D x (Rp.Hld.HolderMap.value L x q v w)) :
    ∃ P : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
      (∀ x : S, Rp.Hld.HolderMap.value P x = t x) ∧
      ‖P‖ ≤ (Fintype.card I : ℝ)^3 *
        (8*‖T‖*‖J‖^3 + 12*‖H‖*‖K‖*‖J‖ + 2*‖D‖*‖L‖) := by
  let C := 8*‖T‖*‖J‖^3 + 12*‖H‖*‖K‖*‖J‖ + 2*‖D‖*‖L‖
  have hC : 0 ≤ C := third_composition_bound_nonneg
    (norm_nonneg D) (norm_nonneg H) (norm_nonneg T) (norm_nonneg J) (norm_nonneg K) (norm_nonneg L)
  let R : I → I → I → Rp.Hld.HolderMap S ℝ α := thirdBasisComponent hα D H T J K L
  have hRn (i j k : I) : ‖R i j k‖ ≤ C :=
    thirdBasisComponent_norm hα D H T J K L i j k
  have hRv (i j k : I) (x : S) : Rp.Hld.HolderMap.value (R i j k) x =
      t x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := by
    exact (thirdBasisComponent_value hα D H T J K L i j k x).trans
      (heq x _ _ _).symm
  exact exists_trilinear_holder_of_coordinates (I := I) hα hC t ht R hRn hRv
theorem exists_composed_third_holder {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    {u : (EuclideanSpace ℝ I) → ℝ} {G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hu : ContDiff ℝ 3 u) (hG : ContDiff ℝ 3 G)
    (D : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (H : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (J : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (K : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (L : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (hD : ∀ x : S, Rp.Hld.HolderMap.value D x = fderiv ℝ u (G x))
    (hH : ∀ x : S, Rp.Hld.HolderMap.value H x = fderiv ℝ (fderiv ℝ u) (G x))
    (hT : ∀ x : S, Rp.Hld.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (G x))
    (hJ : ∀ x : S, Rp.Hld.HolderMap.value J x = fderiv ℝ G x)
    (hK : ∀ x : S, Rp.Hld.HolderMap.value K x = fderiv ℝ (fderiv ℝ G) x)
    (hL : ∀ x : S, Rp.Hld.HolderMap.value L x = fderiv ℝ (fderiv ℝ (fderiv ℝ G)) x) :
    ∃ P : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
      (∀ x : S, Rp.Hld.HolderMap.value P x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)))) x) ∧
      ‖P‖ ≤ (Fintype.card I : ℝ)^3 *
        (8*‖T‖*‖J‖^3 + 12*‖H‖*‖K‖*‖J‖ + 2*‖D‖*‖L‖) := by
  apply exists_third_holder_of_chain_formula hα _
    ((continuous_third_composition hu hG).comp continuous_subtype_val) D H T J K L
  intro x q v w
  rw [hD, hH, hT, hJ, hK, hL]
  exact third_fderiv_comp hu.contDiffAt hG.contDiffAt q v w
end Rp.Ell
end
end
section
noncomputable section
open Set
namespace Rp.Ell
open Rp.Hld
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance thirdChartFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance thirdChartFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance thirdChartSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance thirdChartSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance thirdChartThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance thirdChartThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance thirdChartFieldGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance thirdChartFieldSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance thirdChartFieldSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance thirdChartFieldSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance thirdChartFieldThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance thirdChartFieldThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
omit [DecidableEq I] in
theorem exists_fixed_chart_jet_holders {S : Set (EuclideanSpace ℝ I)} (hS : IsCompact S)
    (hSc : Convex ℝ S) (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hG : ContDiff ℝ 4 G) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ (J : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
      (K : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
      (L : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α),
      (∀ x : S, Rp.Hld.HolderMap.value J x = fderiv ℝ G x) ∧
      (∀ x : S, Rp.Hld.HolderMap.value K x = fderiv ℝ (fderiv ℝ G) x) ∧
      (∀ x : S, Rp.Hld.HolderMap.value L x = fderiv ℝ (fderiv ℝ (fderiv ℝ G)) x) := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ G)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) := h₂.fderiv_right (by norm_num)
  obtain ⟨J, hJ⟩ := Rp.Hld.exists_fixed_holder_on_compact_convex hS hSc hdiam _
    (h₁.of_le (by norm_num)) hα hα1
  obtain ⟨K, hK⟩ := Rp.Hld.exists_fixed_holder_on_compact_convex hS hSc hdiam _
    (h₂.of_le (by norm_num)) hα hα1
  obtain ⟨L, hL⟩ := Rp.Hld.exists_fixed_holder_on_compact_convex hS hSc hdiam _ h₃ hα hα1
  exact ⟨J, K, L, hJ, hK, hL⟩
omit [DecidableEq I] in
theorem exists_chart_original_jet_holders
    {Ω K S : Set (EuclideanSpace ℝ I)} {hΩK : Ω ⊆ K} {α M : ℝ}
    (U : Rp.Hld.C2Holder (F := ℝ) hΩK α) (hS : IsOpen S) (hSc : Convex ℝ S)
    {G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (hM : 0 ≤ M) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ M)
    (hLip : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖G x-G y‖ ≤ M*‖x-y‖)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (u : (EuclideanSpace ℝ I) → ℝ)
    (hU₁ : ∀ x : K, Rp.Hld.C2Holder.firstDerivative U x = fderiv ℝ u x)
    (hU₂ : ∀ x : K, Rp.Hld.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x)
    (T : Rp.Hld.HolderMap K ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (hT : ∀ x : K, Rp.Hld.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) :
    ∃ (D : Rp.Hld.HolderMap (closure S) ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
      (H : Rp.Hld.HolderMap (closure S) ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
      (T' : Rp.Hld.HolderMap (closure S) ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α),
      (∀ x : closure S, Rp.Hld.HolderMap.value D x = fderiv ℝ u (G x)) ∧
      (∀ x : closure S, Rp.Hld.HolderMap.value H x = fderiv ℝ (fderiv ℝ u) (G x)) ∧
      (∀ x : closure S, Rp.Hld.HolderMap.value T' x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (G x)) ∧
      ‖D‖ ≤ max 1 M*‖U‖ ∧ ‖H‖ ≤ max 1 (M^α)*‖U‖ ∧ ‖T'‖ ≤ max 1 (M^α)*‖T‖ := by
  obtain ⟨D, hD, hDn⟩ := U.exists_chart_first_holder hS hSc hG hGK hGΩ hM hDG hα hα1 hdiam
  obtain ⟨H, hH, hHn⟩ := U.exists_chart_second_holder hG.continuous hGK hM hLip hα
  let g : closure S → K := fun x => ⟨G x, hGK x.property⟩
  have hg : Continuous g := (hG.continuous.comp continuous_subtype_val).subtype_mk _
  have hgLip (x y : closure S) : dist (g x) (g y) ≤ M*dist x y := by
    simpa only [g, Subtype.dist_eq, dist_eq_norm] using hLip x x.property y y.property
  obtain ⟨T', hT', hTn⟩ := Rp.Hld.exists_holder_lipschitz_pullback hα T g hg hM hgLip
  exact ⟨D, H, T', fun x => (hD x).trans (hU₁ _), fun x => (hH x).trans (hU₂ _),
    fun x => (hT' x).trans (hT _), hDn, hHn, hTn⟩
theorem exists_uniform_chart_third_holder
    {Ω K S : Set (EuclideanSpace ℝ I)} (hΩK : Ω ⊆ K) (hS : IsOpen S) (hSc : Convex ℝ S)
    (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    {G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hG : ContDiff ℝ 4 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ U : Rp.Hld.C2Holder (F := ℝ) hΩK α, ∀ u : (EuclideanSpace ℝ I) → ℝ, ContDiff ℝ 3 u →
      (∀ x : K, Rp.Hld.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, Rp.Hld.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      ∀ T : Rp.Hld.HolderMap K ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
      (∀ x : K, Rp.Hld.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) →
      ∃ P : Rp.Hld.HolderMap (closure S) ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
        (∀ x : closure S, Rp.Hld.HolderMap.value P x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)))) x) ∧
        ‖P‖ ≤ C*(‖U‖+‖T‖) := by
  obtain ⟨J, J₂, J₃, hJ, hJ₂, hJ₃⟩ := exists_fixed_chart_jet_holders
    hcompact hSc.closure hdiam hG hα hα1
  obtain ⟨M₀, hM₀⟩ := hcompact.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by norm_num)).continuousOn
  let M := max 1 M₀
  have hM : 0 ≤ M := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hDG (x) (hx : x ∈ closure S) : ‖fderiv ℝ G x‖ ≤ M :=
    (hM₀ x hx).trans (le_max_right _ _)
  have hLip (x) (hx : x ∈ closure S) (y) (hy : y ∈ closure S) :
      ‖G x-G y‖ ≤ M*‖x-y‖ := hSc.closure.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hG.differentiable (by norm_num) z) hDG hy hx
  let A := max 1 M
  let B := max 1 (M^α)
  let C := (Fintype.card I : ℝ)^3*(8*B*‖J‖^3+12*B*‖J₂‖*‖J‖+2*A*‖J₃‖)+1
  have hA : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro U u hu hU₁ hU₂ T hT
  obtain ⟨D, H, T', hD, hH, hT', hDn, hHn, hTn⟩ := exists_chart_original_jet_holders
    U hS hSc (hG.of_le (by norm_num)) hGK hGΩ hM hDG hLip hα hα1 hdiam u hU₁ hU₂ T hT
  obtain ⟨P, hP, hPn⟩ := exists_composed_third_holder hα hu (hG.of_le (by norm_num))
    D H T' J J₂ J₃ hD hH hT' hJ hJ₂ hJ₃
  refine ⟨P, hP, hPn.trans ?_⟩
  exact third_chain_linear_bound (by positivity) (norm_nonneg J) (norm_nonneg J₂)
    (norm_nonneg J₃) hA hB (norm_nonneg U) (norm_nonneg T) hDn hHn hTn
end Rp.Ell
end
end
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace Rp.Hld
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [NormedSpace ℝ E] in
theorem exists_holder_field_of_bounds {S : Set E} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (f : E → F) (hf : ContinuousOn f S)
    (hn : ∀ x ∈ S, ‖f x‖ ≤ M)
    (hh : ∀ x ∈ S, ∀ y ∈ S, ‖f x-f y‖ ≤ M*‖x-y‖^α) :
    ∃ P : HolderMap S F α, (∀ x : S, Rp.Hld.HolderMap.value P x = f x) ∧ ‖P‖ ≤ M := by
  let b : S →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x) hf.domRestrict M (fun x => hn x x.property)
  have hb (x y : S) : ‖b x-b y‖ ≤ M*dist x y^α := by
    change ‖f x-f y‖ ≤ M*dist x y^α
    simpa only [Subtype.dist_eq, dist_eq_norm] using hh x x.property y y.property
  refine ⟨Rp.Hld.HolderMap.ofBounded hα b hb, fun _ => rfl, ?_⟩
  exact (Rp.Hld.HolderMap.norm_ofBounded_le hα b hM hb).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM _) le_rfl)
theorem exists_fixed_holder_on_compact [ProperSpace E] {S : Set E}
    (hS : IsCompact S) (f : E → F) (hf : ContDiff ℝ 1 f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ P : HolderMap S F α, ∀ x : S, Rp.Hld.HolderMap.value P x = f x := by
  obtain ⟨C, hC, hn, hh⟩ := Rp.Dir.smooth_jet_compact_holder_bound f hf hS hα hα1
  obtain ⟨P, hP, _⟩ := exists_holder_field_of_bounds hα hC.le f hf.continuous.continuousOn hn
    (fun x hx y hy => by simpa only [dist_eq_norm] using hh x hx y hy)
  exact ⟨P, hP⟩
local instance lowerHolderFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance lowerHolderFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance lowerHolderSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance lowerHolderSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem exists_lower_jet_holder {S : Set E} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (hb : Rp.Dir.C2JetHolderBoundsOn u S α M) :
    ∃ (D : HolderMap S (E →L[ℝ] ℝ) α) (H : HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α),
      (∀ x : S, Rp.Hld.HolderMap.value D x = fderiv ℝ u x) ∧
      (∀ x : S, Rp.Hld.HolderMap.value H x = fderiv ℝ (fderiv ℝ u) x) ∧
      ‖D‖ ≤ M ∧ ‖H‖ ≤ M := by
  obtain ⟨D, hD, hDn⟩ := exists_holder_field_of_bounds hα hM (fderiv ℝ u)
    (hu.continuous_fderiv (by norm_num)).continuousOn hb.first hb.first_sub
  have h₁ : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  obtain ⟨H, hH, hHn⟩ := exists_holder_field_of_bounds hα hM (fderiv ℝ (fderiv ℝ u))
    (h₁.continuous_fderiv one_ne_zero).continuousOn hb.second hb.second_sub
  exact ⟨D, H, hD, hH, hDn, hHn⟩
end Rp.Hld
end
end
section
noncomputable section
namespace Rp.Ell
open Rp.Hld
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance thirdSubFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance thirdSubFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance thirdSubSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdSubSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdSubThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdSubThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem exists_fixed_third_holder [ProperSpace E] {K : Set E} (hK : IsCompact K)
    (u : E → ℝ) (hu : ContDiff ℝ 4 u) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ T : Rp.Hld.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      ∀ x : K, Rp.Hld.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  exact Rp.Hld.exists_fixed_holder_on_compact hK _ h₃ hα hα1
theorem third_fderiv_sub {u v : E → ℝ} (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v) (x : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y))) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x - fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x := by
  have hu₁ : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hv₁ : ContDiff ℝ 2 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have hu₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) := hu₁.fderiv_right (by norm_num)
  have hv₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ v)) := hv₁.fderiv_right (by norm_num)
  have h₁ : fderiv ℝ (fun y => u y-v y) = fun y => fderiv ℝ u y-fderiv ℝ v y := by
    funext y
    exact fderiv_sub (hu.differentiable (by norm_num) y) (hv.differentiable (by norm_num) y)
  have h₂ : fderiv ℝ (fun y => fderiv ℝ u y-fderiv ℝ v y) =
      fun y => fderiv ℝ (fderiv ℝ u) y-fderiv ℝ (fderiv ℝ v) y := by
    funext y
    exact fderiv_sub (hu₁.differentiable (by norm_num) y) (hv₁.differentiable (by norm_num) y)
  rw [h₁, h₂]
  exact fderiv_sub (hu₂.differentiable one_ne_zero x) (hv₂.differentiable one_ne_zero x)
theorem subtracted_third_holder {K : Set E} {α : ℝ} {u v : E → ℝ}
    (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v)
    (T B : Rp.Hld.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hT : ∀ x : K, Rp.Hld.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)
    (hB : ∀ x : K, Rp.Hld.HolderMap.value B x = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x) :
    (∀ x : K, Rp.Hld.HolderMap.value (T-B) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y))) x) ∧ ‖T-B‖ ≤ ‖T‖+‖B‖ := by
  refine ⟨?_, norm_sub_le T B⟩
  intro x
  change Rp.Hld.HolderMap.value T x-Rp.Hld.HolderMap.value B x = _
  rw [hT, hB, third_fderiv_sub hu hv]
theorem exists_subtracted_third_holder {K : Set E} {α : ℝ} {u v : E → ℝ}
    (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v)
    (T B : Rp.Hld.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hT : ∀ x : K, Rp.Hld.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)
    (hB : ∀ x : K, Rp.Hld.HolderMap.value B x = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x) :
    ∃ P : Rp.Hld.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : K, Rp.Hld.HolderMap.value P x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y))) x) ∧
      ‖P‖ ≤ ‖T‖+‖B‖ :=
  ⟨T-B, subtracted_third_holder hu hv T B hT hB⟩
theorem exists_restored_third_holder {K : Set E} {α : ℝ} {u v : E → ℝ}
    (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v)
    (T B : Rp.Hld.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hT : ∀ x : K, Rp.Hld.HolderMap.value T x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y))) x)
    (hB : ∀ x : K, Rp.Hld.HolderMap.value B x = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x) :
    ∃ P : Rp.Hld.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : K, Rp.Hld.HolderMap.value P x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
      ‖P‖ ≤ ‖T‖+‖B‖ := by
  refine ⟨T+B, ?_, norm_add_le T B⟩
  intro x
  change Rp.Hld.HolderMap.value T x+Rp.Hld.HolderMap.value B x = _
  rw [hT, hB, third_fderiv_sub hu hv]
  exact sub_add_cancel _ _
theorem third_background_bound {C q R S p : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hp : p ≤ C*(R+S)) :
    p+q ≤ (C+q+1)*(1+R+S) := by
  nlinarith
end Rp.Ell
end
end
section
noncomputable section
open Set
namespace Rp.Ell
open Rp.Hld
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance subChartFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance subChartFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance subChartSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance subChartSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance subChartThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance subChartThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
theorem exists_uniform_subtracted_chart_third_holder
    {Ω K S : Set (EuclideanSpace ℝ I)} (hΩK : Ω ⊆ K) (hS : IsOpen S) (hSc : Convex ℝ S)
    (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    {G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hG : ContDiff ℝ 4 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (B₀ : (EuclideanSpace ℝ I) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ U : Rp.Hld.C2Holder (F := ℝ) hΩK α, ∀ u : (EuclideanSpace ℝ I) → ℝ, ContDiff ℝ 3 u →
      (∀ x : K, Rp.Hld.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, Rp.Hld.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      ∀ T : Rp.Hld.HolderMap K ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
      (∀ x : K, Rp.Hld.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) →
      ∃ P : Rp.Hld.HolderMap (closure S) ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
        (∀ x : closure S, Rp.Hld.HolderMap.value P x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)-B₀ (G y)))) x) ∧
        ‖P‖ ≤ C*(1+‖U‖+‖T‖) := by
  obtain ⟨C₀, hC₀, hchart⟩ := exists_uniform_chart_third_holder hΩK hS hSc
    hcompact hdiam hG hGK hGΩ hα hα1
  have hb : ContDiff ℝ 4 (fun y => B₀ (G y)) := hB₀.comp hG
  obtain ⟨Q, hQ⟩ := exists_fixed_third_holder hcompact _ hb hα hα1
  refine ⟨C₀+‖Q‖+1, by positivity, ?_⟩
  intro U u hu hU₁ hU₂ T hT
  obtain ⟨P, hP, hPn⟩ := hchart U u hu hU₁ hU₂ T hT
  obtain ⟨V, hv, hn⟩ := exists_subtracted_third_holder
    (hu.comp (hG.of_le (by norm_num))) (hb.of_le (by norm_num)) P Q hP hQ
  exact ⟨V, hv, hn.trans (third_background_bound hC₀.le
    (norm_nonneg Q) (norm_nonneg U) (norm_nonneg T) hPn)⟩
end Rp.Ell
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace Rp.Ell
open Rp.Hld Rp.Dir
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance inverseThirdFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseThirdFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseThirdSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseThirdSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseThirdThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseThirdThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseThirdFieldGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance inverseThirdFieldSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance inverseThirdFieldSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance inverseThirdFieldSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance inverseThirdFieldThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance inverseThirdFieldThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
omit [DecidableEq I] in
theorem exists_fixed_compact_chart_jets {S : Set (EuclideanSpace ℝ I)} (hS : IsCompact S)
    {P : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hP : ContDiff ℝ 4 P) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ (J : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
      (J₂ : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
      (J₃ : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α),
      (∀ x : S, Rp.Hld.HolderMap.value J x = fderiv ℝ P x) ∧
      (∀ x : S, Rp.Hld.HolderMap.value J₂ x = fderiv ℝ (fderiv ℝ P) x) ∧
      (∀ x : S, Rp.Hld.HolderMap.value J₃ x = fderiv ℝ (fderiv ℝ (fderiv ℝ P)) x) := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ P) := hP.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ P)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ P))) := h₂.fderiv_right (by norm_num)
  obtain ⟨J, hJ⟩ := Rp.Hld.exists_fixed_holder_on_compact hS _ (h₁.of_le (by norm_num)) hα hα1
  obtain ⟨J₂, hJ₂⟩ := Rp.Hld.exists_fixed_holder_on_compact hS _ (h₂.of_le (by norm_num)) hα hα1
  obtain ⟨J₃, hJ₃⟩ := Rp.Hld.exists_fixed_holder_on_compact hS _ h₃ hα hα1
  exact ⟨J, J₂, J₃, hJ, hJ₂, hJ₃⟩
omit [DecidableEq I] in
theorem exists_pulledback_jet_holders {S K : Set (EuclideanSpace ℝ I)} {α L N M : ℝ}
    (hα : 0 ≤ α) (hL : 0 ≤ L) (hN : 0 ≤ N) (hM : 0 ≤ M)
    (p : S → K) (hp : Continuous p) (hpl : ∀ x y, dist (p x) (p y) ≤ L*dist x y)
    (v : (EuclideanSpace ℝ I) → ℝ) (hv : ContDiff ℝ 3 v) (hvb : Rp.Dir.C2JetHolderBoundsOn v K α N)
    (hvn : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ M)
    (hvh : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y‖ ≤ M*‖x-y‖^α) :
    ∃ (D : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
      (H : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
      (T : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α),
      (∀ x : S, Rp.Hld.HolderMap.value D x = fderiv ℝ v (p x)) ∧
      (∀ x : S, Rp.Hld.HolderMap.value H x = fderiv ℝ (fderiv ℝ v) (p x)) ∧
      (∀ x : S, Rp.Hld.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) (p x)) ∧
      ‖D‖ ≤ max 1 (L^α)*N ∧ ‖H‖ ≤ max 1 (L^α)*N ∧ ‖T‖ ≤ max 1 (L^α)*M := by
  obtain ⟨D, H, hD, hH, hDn, hHn⟩ := Rp.Hld.exists_lower_jet_holder hα hN v (hv.of_le (by norm_num)) hvb
  have hvc : Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) :=
    continuous_third_composition hv (contDiff_id : ContDiff ℝ 3 (id : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)))
  obtain ⟨T, hT, hTn⟩ := Rp.Hld.exists_holder_field_of_bounds hα hM _ hvc.continuousOn hvn hvh
  obtain ⟨D', hD', hD'n⟩ := Rp.Hld.exists_holder_lipschitz_pullback hα D p hp hL hpl
  obtain ⟨H', hH', hH'n⟩ := Rp.Hld.exists_holder_lipschitz_pullback hα H p hp hL hpl
  obtain ⟨T', hT', hT'n⟩ := Rp.Hld.exists_holder_lipschitz_pullback hα T p hp hL hpl
  have hB : 0 ≤ max 1 (L^α) := le_trans (by norm_num) (le_max_left _ _)
  exact ⟨D', H', T', fun x => (hD' x).trans (hD _), fun x => (hH' x).trans (hH _),
    fun x => (hT' x).trans (hT _),
    hD'n.trans (mul_le_mul_of_nonneg_left hDn hB),
    hH'n.trans (mul_le_mul_of_nonneg_left hHn hB),
    hT'n.trans (mul_le_mul_of_nonneg_left hTn hB)⟩
theorem exists_inverse_chart_third_holder {S : Set (EuclideanSpace ℝ I)} (hS : IsCompact S)
    {P : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hP : ContDiff ℝ 4 P) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ K : Set (EuclideanSpace ℝ I), MapsTo P S K → ∀ v u : (EuclideanSpace ℝ I) → ℝ, ContDiff ℝ 3 v →
      (∀ x ∈ S, (fun y => v (P y)) =ᶠ[𝓝 x] u) →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M → Rp.Dir.C2JetHolderBoundsOn v K α N →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ M) →
      (∀ x ∈ K, ∀ y ∈ K,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y‖ ≤
          M*‖x-y‖^α) →
      ∃ U : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
        (∀ x : S, Rp.Hld.HolderMap.value U x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
        ‖U‖ ≤ C*(N+M) := by
  obtain ⟨J, J₂, J₃, hJ, hJ₂, hJ₃⟩ := exists_fixed_compact_chart_jets hS hP hα hα1
  obtain ⟨L, hL, _, hLip⟩ := Rp.Dir.smooth_jet_compact_holder_bound P (hP.of_le (by norm_num))
    hS (by norm_num : (0 : ℝ) ≤ 1) le_rfl
  let B := max 1 (L^α)
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  let C := (Fintype.card I : ℝ)^3*(8*B*‖J‖^3+12*B*‖J₂‖*‖J‖+2*B*‖J₃‖)+1
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro K hPK v u hv heq N M hN hM hvb hvn hvh
  let p : S → K := fun x => ⟨P x, hPK x.property⟩
  have hp : Continuous p := (hP.continuous.comp continuous_subtype_val).subtype_mk _
  have hpl (x y : S) : dist (p x) (p y) ≤ L*dist x y := by
    simpa only [p, Subtype.dist_eq, dist_eq_norm, Real.rpow_one] using hLip x x.property y y.property
  obtain ⟨D', H', T', hD', hH', hT', hD'n, hH'n, hT'n⟩ :=
    exists_pulledback_jet_holders hα hL.le hN hM p hp hpl v hv hvb hvn hvh
  obtain ⟨U, hU, hUn⟩ := exists_composed_third_holder hα hv (hP.of_le (by norm_num))
    D' H' T' J J₂ J₃ hD' hH' hT' hJ hJ₂ hJ₃
  refine ⟨U, ?_, hUn.trans ?_⟩
  · intro x
    exact (hU x).trans (((heq x x.property).fderiv.fderiv).fderiv_eq)
  · exact third_chain_linear_bound (by positivity) (norm_nonneg J) (norm_nonneg J₂)
      (norm_nonneg J₃) hB hB hN hM hD'n hH'n hT'n
end Rp.Ell
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace Rp.Ell
open Rp.Hld Rp.Dir
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance inverseSubFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseSubFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseSubSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseSubSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseSubThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseSubThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
theorem exists_inverse_subtracted_third_holder {S : Set (EuclideanSpace ℝ I)} (hS : IsCompact S)
    {P : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hP : ContDiff ℝ 4 P) (B₀ : (EuclideanSpace ℝ I) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ K : Set (EuclideanSpace ℝ I), MapsTo P S K → ∀ v u : (EuclideanSpace ℝ I) → ℝ,
      ContDiff ℝ 3 v → ContDiff ℝ 3 u →
      (∀ x ∈ S, (fun y => v (P y)) =ᶠ[𝓝 x] (fun y => u y-B₀ y)) →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M → Rp.Dir.C2JetHolderBoundsOn v K α N →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ M) →
      (∀ x ∈ K, ∀ y ∈ K,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y‖ ≤
          M*‖x-y‖^α) →
      ∃ U : Rp.Hld.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
        (∀ x : S, Rp.Hld.HolderMap.value U x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
        ‖U‖ ≤ C*(1+N+M) := by
  obtain ⟨C₀, hC₀, hreturn⟩ := exists_inverse_chart_third_holder hS hP hα hα1
  obtain ⟨Q, hQ⟩ := exists_fixed_third_holder hS B₀ hB₀ hα hα1
  refine ⟨C₀+‖Q‖+1, by positivity, ?_⟩
  intro K hPK v u hv hu heq N M hN hM hvb hvn hvh
  obtain ⟨T, hT, hTn⟩ := hreturn K hPK v (fun y => u y-B₀ y) hv heq N M hN hM hvb hvn hvh
  obtain ⟨V, hV, hn⟩ := exists_restored_third_holder hu (hB₀.of_le (by norm_num)) T Q hT hQ
  exact ⟨V, hV, hn.trans (third_background_bound hC₀.le (norm_nonneg Q) hN hM hTn)⟩
end Rp.Ell
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Rp.Ell
open Rp.Hld Rp.Dir
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance thirdCoverFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance thirdCoverFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance thirdCoverSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance thirdCoverSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance thirdCoverThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance thirdCoverThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
omit [DecidableEq I] in
theorem exists_level_chart_coverage {P G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} {a : (EuclideanSpace ℝ I)}
    {r ℓ : (EuclideanSpace ℝ I) → ℝ} {c : ℝ} (hc : 0 < c)
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : (EuclideanSpace ℝ I))] id)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*ℓ z)
    (hra : r a = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R > 0, ∃ V : Set (EuclideanSpace ℝ I), IsOpen V ∧ a ∈ V ∧ closedBall a R ⊆ V ∧
      (∀ x ∈ V, G (P x) = x) ∧
      MapsTo P (closedBall a R ∩ {x | r x ≤ 0}) (ball 0 δ ∩ {z | 0 ≤ ℓ z}) := by
  obtain ⟨_, R, hR, V, hV, haV, hRV, hleft, hPV⟩ :=
    exists_inverse_chart_neighborhood hP hG hG0 hinv (lt_min hδ zero_lt_one)
  refine ⟨R, hR, V, hV, haV, hRV, hleft, ?_⟩
  intro x hx
  have hxV := hRV hx.1
  have hsmall := hPV hxV
  have hb : P x ∈ closedBall 0 2 := by
    apply ball_subset_closedBall
    exact ball_subset_ball (by exact (min_le_right δ 1).trans (by norm_num)) hsmall
  have heq : r x = -c*ℓ (P x) := by
    simpa only [hleft x hxV, hra, sub_zero] using hlevel (P x) hb
  refine ⟨ball_subset_ball (min_le_left δ 1) hsmall, ?_⟩
  have hrx : r x ≤ 0 := hx.2
  change 0 ≤ ℓ (P x)
  rw [heq] at hrx
  nlinarith
theorem exists_physical_third_return {P G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} {a : (EuclideanSpace ℝ I)}
    {r ℓ : (EuclideanSpace ℝ I) → ℝ} {c : ℝ} (hc : 0 < c) (hr : Continuous r)
    (hP : ContDiff ℝ 4 P) (hG : ContDiff ℝ 4 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : (EuclideanSpace ℝ I))] id)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*ℓ z)
    (hra : r a = 0) (B₀ : (EuclideanSpace ℝ I) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α δ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ : 0 < δ) :
    ∃ R > 0, ∃ C > 0, ∀ u : (EuclideanSpace ℝ I) → ℝ, ContDiff ℝ 3 u →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M →
      Rp.Dir.C2JetHolderBoundsOn (fun z => u (G z)-B₀ (G z))
        (ball 0 δ ∩ {z | 0 ≤ ℓ z}) α N →
      (∀ z ∈ ball 0 δ ∩ {z | 0 ≤ ℓ z},
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)-B₀ (G y)))) z‖ ≤ M) →
      (∀ z ∈ ball 0 δ ∩ {z | 0 ≤ ℓ z}, ∀ w ∈ ball 0 δ ∩ {z | 0 ≤ ℓ z},
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)-B₀ (G y)))) z-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)-B₀ (G y)))) w‖ ≤
            M*‖z-w‖^α) →
      (∀ x ∈ closedBall a R, r x ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ C*(1+N+M)) ∧
      (∀ x ∈ closedBall a R, r x ≤ 0 → ∀ y ∈ closedBall a R, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤ C*(1+N+M)*‖x-y‖^α) := by
  obtain ⟨R, hR, V, hV, _, hRV, hleft, hmaps⟩ := exists_level_chart_coverage hc
    (hP.of_le (by norm_num)) (hG.of_le (by norm_num)) hG0 hinv hlevel hra hδ
  have hcompact : IsCompact (closedBall a R ∩ {x | r x ≤ 0}) :=
    (isCompact_closedBall a R).inter_right (isClosed_le hr continuous_const)
  obtain ⟨C, hC, hreturn⟩ := exists_inverse_subtracted_third_holder hcompact hP B₀ hB₀ hα hα1
  refine ⟨R, hR, C, hC, ?_⟩
  intro u hu N M hN hM hb hn hh
  have heq (x) (hx : x ∈ closedBall a R ∩ {x | r x ≤ 0}) :
      (fun y => u (G (P y))-B₀ (G (P y))) =ᶠ[𝓝 x] (fun y => u y-B₀ y) := by
    filter_upwards [hV.mem_nhds (hRV hx.1)] with y hy
    rw [hleft y hy]
  obtain ⟨T, hT, hTn⟩ := hreturn _ hmaps _ u
    ((hu.sub (hB₀.of_le (by norm_num))).comp (hG.of_le (by norm_num)))
    hu heq N M hN hM hb hn hh
  constructor
  · intro x hx hrx
    rw [← hT ⟨x, hx, hrx⟩]
    exact (Rp.Hld.HolderMap.norm_value_le T _).trans hTn
  · intro x hx hrx y hy hry
    rw [← hT ⟨x, hx, hrx⟩, ← hT ⟨y, hy, hry⟩]
    have hbound := Rp.Hld.HolderMap.norm_sub_le T ⟨x, hx, hrx⟩ ⟨y, hy, hry⟩
    exact hbound.trans (mul_le_mul_of_nonneg_right hTn (by positivity))
end Rp.Ell
end
end
section
noncomputable section
open Filter Set
open scoped Topology
namespace Rp.Ell
open Rp.Dir
variable {I : Type*} [Fintype I] [DecidableEq I]
omit [DecidableEq I] in
theorem directionalDerivative_zero_on_hyperplane
    {u : EuclideanSpace ℝ I → ℝ} {U : Set (EuclideanSpace ℝ I)}
    (hU : IsOpen U) (ell : EuclideanSpace ℝ I →L[ℝ] ℝ) (c : ℝ)
    (hz : ∀ z ∈ U, ell z = c → u z = 0)
    {x v : EuclideanSpace ℝ I} (hx : x ∈ U) (hxc : ell x = c)
    (hv : ell v = 0) (hu : DifferentiableAt ℝ u x) : Rp.Dir.directionalDerivative u v x = 0 := by
  have hp : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd : HasDerivAt (fun t : ℝ => u (x+t • v)) (Rp.Dir.directionalDerivative u v x) 0 :=
    hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  have he : (fun t : ℝ => u (x+t • v)) =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) := by
    have hpn : Tendsto (fun t : ℝ => x+t • v) (𝓝 0) (𝓝 x) := by
      simpa using hp.continuousAt.tendsto
    filter_upwards [hpn.eventually (hU.mem_nhds hx)] with t ht
    exact hz _ ht (by simp only [map_add, map_smul, hv, smul_zero, add_zero, hxc])
  exact hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he)
end Rp.Ell
end
end
section
noncomputable section
open Set Metric
namespace Rp.Ell
open Rp.Hld Rp.Dir Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}
local instance lowerJetsFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance lowerJetsFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance lowerJetsSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance lowerJetsSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
omit [FiniteDimensional ℝ E] in
theorem second_fderiv_sub_fun (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : E) : fderiv ℝ (fderiv ℝ (fun y => f y-g y)) x =
      fderiv ℝ (fderiv ℝ f) x-fderiv ℝ (fderiv ℝ g) x := by
  have hd : fderiv ℝ (fun y => f y-g y) = fun y => fderiv ℝ f y-fderiv ℝ g y := by
    funext y
    exact fderiv_sub (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y)
  rw [hd]
  exact fderiv_sub ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
theorem exists_chart_remainder_lower_bound
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (G : E → E) (hG : ContDiff ℝ 3 G)
    (B₀ : E → ℝ) (hB₀ : ContDiff ℝ 3 B₀)
    {S Ω K : Set E} (hS : IsCompact S) (hconv : Convex ℝ S)
    (hGK : MapsTo G S K) {hΩK : Ω ⊆ K}
    {α R : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 ≤ R) :
    ∃ V > 0, ∀ u : E → ℝ, ContDiff ℝ 2 u →
      ∀ U : Rp.Hld.C2Holder (F := ℝ) hΩK α, ‖U‖ ≤ R →
      (∀ x : K, Rp.Hld.C2Holder.value U x = u x) →
      (∀ x : K, Rp.Hld.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, Rp.Hld.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      ∀ x, e x ∈ S →
        ‖fderiv ℝ (((fun y => u y-B₀ y) ∘ G) ∘ e) x‖ ≤ V ∧
        ‖fderiv ℝ (fderiv ℝ (((fun y => u y-B₀ y) ∘ G) ∘ e)) x‖ ≤ V := by
  obtain ⟨C,hC,hjet⟩ := Rp.Dir.exists_chart_jet_holder_bound G hG hS hconv hGK
    (hΩK := hΩK) hα hα1
  obtain ⟨B,hB,hbackground⟩ := Rp.Dir.exists_smooth_jet_holder_bounds (B₀ ∘ G) (hB₀.comp hG) hS hα hα1
  refine ⟨C*R+B,by positivity,?_⟩
  intro u hu U hUn hU0 hU1 hU2 x hx
  have hj := hjet u hu U hU0 hU1 hU2
  have huc : ContDiff ℝ 2 (u ∘ G) := hu.comp (hG.of_le (by norm_num))
  have hbc : ContDiff ℝ 2 (B₀ ∘ G) := (hB₀.comp hG).of_le (by norm_num)
  have hrc : ContDiff ℝ 2 ((fun y => u y-B₀ y) ∘ G) :=
    (hu.sub (hB₀.of_le (by norm_num))).comp (hG.of_le (by norm_num))
  constructor
  · rw [Rp.Dir.norm_fderiv_isometry_comp e _ (hrc.differentiable (by norm_num))]
    change ‖fderiv ℝ (fun y => (u ∘ G) y-(B₀ ∘ G) y) (e x)‖ ≤ _
    have hd : fderiv ℝ (fun y => (u ∘ G) y-(B₀ ∘ G) y) (e x) =
        fderiv ℝ (u ∘ G) (e x)-fderiv ℝ (B₀ ∘ G) (e x) :=
      fderiv_sub (huc.differentiable (by norm_num) _) (hbc.differentiable (by norm_num) _)
    rw [hd]
    exact (norm_sub_le _ _).trans (add_le_add
      ((hj.first _ hx).trans (mul_le_mul_of_nonneg_left hUn hC.le)) (hbackground.first _ hx))
  · rw [Rp.Dir.norm_second_isometry_comp e _ hrc]
    change ‖fderiv ℝ (fderiv ℝ (fun y => (u ∘ G) y-(B₀ ∘ G) y)) (e x)‖ ≤ _
    rw [second_fderiv_sub_fun _ _ huc hbc]
    exact (norm_sub_le _ _).trans (add_le_add
      ((hj.second _ hx).trans (mul_le_mul_of_nonneg_left hUn hC.le)) (hbackground.second _ hx))
theorem coordinate_tangent_zero_of_trace (k : Fin m) (u : (EuclideanSpace ℝ (Fin m)) → ℝ)
    (hu : ContDiff ℝ 1 u)
    (hz : ∀ x ∈ ball 0 (1/2 : ℝ), x k = 0 → u x = 0) :
    ∀ i, i ≠ k → ∀ x ∈ ball 0 (1/8 : ℝ), x k = 0 →
      Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1) x = 0 := by
  intro i hi x hx hxk
  let ell : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ := (EuclideanSpace.proj k)
  apply directionalDerivative_zero_on_hyperplane isOpen_ball ell 0 hz
    ((ball_subset_ball (by norm_num)) hx) hxk _ (hu.differentiable one_ne_zero x)
  simp [ell, Ne.symm hi]
end Rp.Ell
end
end
section
noncomputable section
open Set
namespace Rp.Ell
open Rp.Hld Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance remainderJetsFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance remainderJetsFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance remainderJetsSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance remainderJetsSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem norm_remainder_difference_le {F : Type*} [SeminormedAddCommGroup F] (a b c d : F) :
    ‖(a-b)-(c-d)‖ ≤ ‖a-c‖+‖b-d‖ := by
  rw [show (a-b)-(c-d) = (a-c)-(b-d) by abel]
  exact norm_sub_le _ _
omit [FiniteDimensional ℝ E] in
theorem c2JetHolderBoundsOn_sub {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {S : Set E} {α A B : ℝ} (hfb : Rp.Dir.C2JetHolderBoundsOn f S α A)
    (hgb : Rp.Dir.C2JetHolderBoundsOn g S α B) :
    Rp.Dir.C2JetHolderBoundsOn (fun x => f x-g x) S α (A+B) := by
  have hd x : fderiv ℝ (fun y => f y-g y) x = fderiv ℝ f x-fderiv ℝ g x :=
    fderiv_sub (hf.differentiable (by norm_num) _) (hg.differentiable (by norm_num) _)
  have hd₂ x := second_fderiv_sub_fun f g hf hg x
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (norm_sub_le _ _).trans (add_le_add (hfb.value x hx) (hgb.value x hx))
  · intro x hx
    rw [hd]
    exact (norm_sub_le _ _).trans (add_le_add (hfb.first x hx) (hgb.first x hx))
  · intro x hx
    rw [hd₂]
    exact (norm_sub_le _ _).trans (add_le_add (hfb.second x hx) (hgb.second x hx))
  · intro x hx y hy
    exact (norm_remainder_difference_le _ _ _ _).trans
      ((add_le_add (hfb.value_sub x hx y hy) (hgb.value_sub x hx y hy)).trans_eq (add_mul _ _ _).symm)
  · intro x hx y hy
    rw [hd,hd]
    exact (norm_remainder_difference_le _ _ _ _).trans
      ((add_le_add (hfb.first_sub x hx y hy) (hgb.first_sub x hx y hy)).trans_eq (add_mul _ _ _).symm)
  · intro x hx y hy
    rw [hd₂,hd₂]
    exact (norm_remainder_difference_le _ _ _ _).trans
      ((add_le_add (hfb.second_sub x hx y hy) (hgb.second_sub x hx y hy)).trans_eq (add_mul _ _ _).symm)
omit [FiniteDimensional ℝ E] in
theorem c2JetHolderBoundsOn_mono {f : E → ℝ} {S : Set E} {α A B : ℝ}
    (h : Rp.Dir.C2JetHolderBoundsOn f S α A) (hAB : A ≤ B) : Rp.Dir.C2JetHolderBoundsOn f S α B := by
  refine ⟨fun x hx => (h.value x hx).trans hAB,
    fun x hx => (h.first x hx).trans hAB, fun x hx => (h.second x hx).trans hAB,?_,?_,?_⟩
  · intro x hx y hy
    exact (h.value_sub x hx y hy).trans (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    exact (h.first_sub x hx y hy).trans (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    exact (h.second_sub x hx y hy).trans (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (norm_nonneg _) _))
theorem exists_chart_remainder_jet_bound
    (G : E → E) (hG : ContDiff ℝ 3 G) (B₀ : E → ℝ) (hB₀ : ContDiff ℝ 3 B₀)
    {S Ω K : Set E} (hS : IsCompact S) (hconv : Convex ℝ S)
    (hGK : MapsTo G S K) {hΩK : Ω ⊆ K}
    {α R : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 ≤ R) :
    ∃ V > 0, ∀ u : E → ℝ, ContDiff ℝ 2 u →
      ∀ U : Rp.Hld.C2Holder (F := ℝ) hΩK α, ‖U‖ ≤ R →
      (∀ x : K, Rp.Hld.C2Holder.value U x = u x) →
      (∀ x : K, Rp.Hld.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, Rp.Hld.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      Rp.Dir.C2JetHolderBoundsOn ((fun x => u x-B₀ x) ∘ G) S α V := by
  obtain ⟨C,hC,hjet⟩ := Rp.Dir.exists_chart_jet_holder_bound G hG hS hconv hGK
    (hΩK := hΩK) hα hα1
  obtain ⟨B,hB,hbackground⟩ := Rp.Dir.exists_smooth_jet_holder_bounds (B₀ ∘ G) (hB₀.comp hG) hS hα hα1
  refine ⟨C*R+B,by positivity,?_⟩
  intro u hu U hUn hU0 hU1 hU2
  apply c2JetHolderBoundsOn_mono (c2JetHolderBoundsOn_sub
    (hu.comp (hG.of_le (by norm_num))) ((hB₀.comp hG).of_le (by norm_num))
    (hjet u hu U hU0 hU1 hU2) hbackground)
  exact add_le_add (mul_le_mul_of_nonneg_left hUn hC.le) le_rfl
end Rp.Ell
end
end
section
open Set Metric
open scoped Topology
noncomputable section
namespace Rp.Dir
open Rp.Sch
variable {m : ℕ}
local instance uniformCutoffFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance uniformCutoffFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance uniformCutoffSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance uniformCutoffSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem exists_halfspace_radial_cutoff_jet_bound (k : Fin m)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 2 v → ∀ N : ℝ, 0 ≤ N →
      C2JetHolderBoundsOn v ({x | 0 ≤ x k} ∩ closedBall 0 2) α N →
      (∀ x, 0 ≤ x k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ Rp.Sch.radialCutoff (1/2) z*v z)) x‖ ≤ C*N) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ Rp.Sch.radialCutoff (1/2) z*v z)) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ Rp.Sch.radialCutoff (1/2) z*v z)) y‖ ≤ C*N*‖x-y‖^α) := by
  let T : Set (EuclideanSpace ℝ (Fin m)) := {x | 0 ≤ x k}
  let S := T ∩ closedBall (0 : (EuclideanSpace ℝ (Fin m))) 2
  let η : (EuclideanSpace ℝ (Fin m)) → ℝ := Rp.Sch.radialCutoff (1/2)
  have hTc : IsClosed T := isClosed_le continuous_const (by fun_prop)
  have hSc : IsCompact S := (isCompact_closedBall (0 : (EuclideanSpace ℝ (Fin m))) 2).inter_left hTc
  have hη : ContDiff ℝ 3 η := (Rp.Sch.contDiff_radialCutoff _).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  have hs : tsupport η ⊆ closedBall (0 : (EuclideanSpace ℝ (Fin m))) 1 := by
    have hh : tsupport (Rp.Sch.radialCutoff (1/2) : (EuclideanSpace ℝ (Fin m)) → ℝ) ⊆ closedBall 0 (2*(1/2)) :=
      Rp.Sch.tsupport_radialCutoff_subset (by norm_num)
    simpa only [show (2:ℝ)*(1/2)=1 by norm_num] using hh
  obtain ⟨A,hA,hηA⟩ := exists_smooth_jet_holder_bounds η hη hSc hα hα1
  refine ⟨16*A,by positivity,?_⟩
  intro v hv N hN hvN
  let f := fun z ↦ η z*v z
  let F := fderiv ℝ (fderiv ℝ f)
  obtain ⟨hFn,hFh⟩ := cutoff_hessian_bounds_on η v (hη.of_le (by norm_num)) hv
    hA.le hN hηA hvN
  have hFzero x (hx : x ∉ closedBall (0 : (EuclideanSpace ℝ (Fin m))) 1) : F x = 0 := by
    apply Rp.Sch.hessian_zero_outside_support f x
    exact fun h ↦ hx (hs (tsupport_mul_subset_left h))
  have hFnT x (hxT : x ∈ T) : ‖F x‖ ≤ 4*A*N := by
    by_cases hx : x ∈ closedBall (0 : (EuclideanSpace ℝ (Fin m))) 2
    · exact hFn x ⟨hxT,hx⟩
    · rw [hFzero x (fun h ↦ hx (closedBall_subset_closedBall (by norm_num : (1:ℝ)≤2) h)),norm_zero]
      positivity
  have hFhT := holder_on_of_support_separated F T 0 (r := 1) (R := 2) (by norm_num) hα
    (C := 8*A*N) (M := 4*A*N) (by positivity) (by positivity)
    (fun x _ hx ↦ hFzero x hx) hFnT hFh
  constructor
  · intro x hx
    exact (hFnT x hx).trans (by nlinarith [mul_nonneg hA.le hN])
  · intro x hx y hy
    have hh := hFhT x hx y hy
    norm_num only [show (2:ℝ)-1=1 by norm_num, Real.one_rpow, div_one] at hh
    exact hh.trans_eq (by ring)
end Rp.Dir
end
end
section
open Set Metric
open scoped Topology
noncomputable section
namespace Rp.Dir
open Rp.Sch Rp.Hld
variable {m : ℕ}
local instance uniformChartFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance uniformChartFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance uniformChartSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance uniformChartSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem normalized_linear_mapsTo_halfball (k : Fin m) (L : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    {r K R : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (hL : ‖L‖ ≤ K)
    (hrK : r*K < R/2) (hp : MapsTo L {x | 0 ≤ x k} {x | 0 ≤ x k}) :
    MapsTo (fun z ↦ L (r • z)) ({x | 0 ≤ x k} ∩ closedBall 0 2)
      ({x | 0 ≤ x k} ∩ closedBall 0 R) := by
  intro x hx
  constructor
  · apply hp
    change 0 ≤ (r • x) k
    simp only [PiLp.smul_apply,smul_eq_mul]
    exact mul_nonneg hr hx.1
  · have hxnorm : ‖x‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hx.2
    rw [mem_closedBall,dist_zero_right]
    calc
      _ ≤ ‖L‖*‖r • x‖ := L.le_opNorm _
      _ = ‖L‖*(r*‖x‖) := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
      _ ≤ K*(r*2) := mul_le_mul hL (mul_le_mul_of_nonneg_left hxnorm hr)
        (mul_nonneg hr (norm_nonneg _)) hK
      _ ≤ R := by nlinarith
theorem exists_uniform_halfspace_chart_hessian_bound
    (k : Fin m) (G : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ 3 G)
    {R r K : ℝ} (_ : 0 < R) (hr : 0 < r) (hK : 0 ≤ K) (hrK : r*K < R/2)
    {Ω Kset : Set (EuclideanSpace ℝ (Fin m))} (himage : MapsTo G ({x | 0 ≤ x k} ∩ closedBall 0 R) Kset)
    {hΩK : Ω ⊆ Kset} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)), ‖L‖ ≤ K →
      MapsTo L {x | 0 ≤ x k} {x | 0 ≤ x k} →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 2 u → ∀ U : Rp.Hld.C2Holder (F := ℝ) hΩK α,
      (∀ x : Kset, Rp.Hld.C2Holder.value U x = u x) →
      (∀ x : Kset, Rp.Hld.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : Kset, Rp.Hld.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x, 0 ≤ x k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ Rp.Sch.radialCutoff (1/2) z*u (G (L (r • z))))) x‖ ≤ C*‖U‖) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ Rp.Sch.radialCutoff (1/2) z*u (G (L (r • z))))) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ Rp.Sch.radialCutoff (1/2) z*u (G (L (r • z))))) y‖ ≤ C*‖U‖*‖x-y‖^α) := by
  let S : Set (EuclideanSpace ℝ (Fin m)) := {x | 0 ≤ x k} ∩ closedBall 0 R
  have hHc : IsClosed ({x : (EuclideanSpace ℝ (Fin m)) | 0 ≤ x k}) := isClosed_le continuous_const (by fun_prop)
  have hHv : Convex ℝ ({x : (EuclideanSpace ℝ (Fin m)) | 0 ≤ x k}) := by
    intro x hx y hy a b ha hb _
    change 0 ≤ (a • x+b • y) k
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hSc : IsCompact S := (isCompact_closedBall (0 : (EuclideanSpace ℝ (Fin m))) R).inter_left hHc
  have hSv : Convex ℝ S := hHv.inter (convex_closedBall 0 R)
  obtain ⟨B,hB,hGB⟩ := exists_chart_jet_holder_bound G hG hSc hSv himage
    (hΩK := hΩK) hα hα1
  obtain ⟨D,hD,hcut⟩ := exists_halfspace_radial_cutoff_jet_bound k hα hα1
  let P := r*K
  have hP : 0 ≤ P := mul_nonneg hr.le hK
  let Q := affineJetConstant P α
  have hQ : 0 < Q := (affineJetConstant_bounds (α := α) hP).1
  refine ⟨D*(Q*B),by positivity,?_⟩
  intro L hL hp u hu U hU₀ hU₁ hU₂
  let A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) := r • L
  have hA : ‖A‖ ≤ P := by
    dsimp [A,P]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hL hr.le
  have hmap : MapsTo (fun z ↦ (0 : (EuclideanSpace ℝ (Fin m)))+A z) ({x | 0 ≤ x k} ∩ closedBall 0 2) S := by
    simpa only [zero_add,A,smul_apply,map_smul] using
      normalized_linear_mapsTo_halfball k L hr.le hK hL hrK hp
  let v := fun z ↦ u (G z)
  have hv : ContDiff ℝ 2 v := hu.comp (hG.of_le (by norm_num))
  have hbase : C2JetHolderBoundsOn v S α (B*‖U‖) := hGB u hu U hU₀ hU₁ hU₂
  have hpull := hbase.affine_uniform hv (mul_nonneg hB.le (norm_nonneg U)) hP hα A 0 hA hmap
  have hvc : ContDiff ℝ 2 (fun z ↦ v ((0:(EuclideanSpace ℝ (Fin m)))+A z)) := hv.comp (contDiff_const.add A.contDiff)
  have hh := hcut (fun z ↦ v ((0:(EuclideanSpace ℝ (Fin m)))+A z)) hvc (Q*(B*‖U‖)) (by positivity) hpull
  simpa only [v,zero_add,A,smul_apply,map_smul,mul_assoc] using hh
theorem exists_uniform_halfspace_equiv_chart_hessian_bound
    (k : Fin m) (G : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ 3 G)
    {R r K : ℝ} (hR : 0 < R) (hr : 0 < r) (hK : 0 ≤ K) (hrK : r*K < R/2)
    {Ω Kset : Set (EuclideanSpace ℝ (Fin m))} (himage : MapsTo G ({x | 0 ≤ x k} ∩ closedBall 0 R) Kset)
    {hΩK : Ω ⊆ Kset} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (EuclideanSpace ℝ (Fin m)), ‖L.toContinuousLinearMap‖ ≤ K →
      (∃ c : ℝ, 0 < c ∧ ∀ z : (EuclideanSpace ℝ (Fin m)), (L z) k = c*z k) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 2 u → ∀ U : Rp.Hld.C2Holder (F := ℝ) hΩK α,
      (∀ x : Kset, Rp.Hld.C2Holder.value U x = u x) →
      (∀ x : Kset, Rp.Hld.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : Kset, Rp.Hld.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x, 0 ≤ x k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ Rp.Sch.radialCutoff (1/2) z*u (G (L (r • z))))) x‖ ≤ C*‖U‖) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ Rp.Sch.radialCutoff (1/2) z*u (G (L (r • z))))) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ Rp.Sch.radialCutoff (1/2) z*u (G (L (r • z))))) y‖ ≤ C*‖U‖*‖x-y‖^α) := by
  obtain ⟨C,hC,hbound⟩ := exists_uniform_halfspace_chart_hessian_bound k G hG hR hr hK hrK
    himage (hΩK := hΩK) hα hα1
  refine ⟨C,hC,?_⟩
  intro L hL ⟨c,hc,he⟩
  apply hbound L.toContinuousLinearMap hL
  intro z hz
  change 0 ≤ (L z) k
  rw [he]
  exact mul_nonneg hc.le hz
end Rp.Dir
end
end
section
noncomputable section
open Set
namespace Rp.Ell
open Rp.Hld Rp.Dir
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance thirdSchauderFirstGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance thirdSchauderFirstSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance thirdSchauderSecondGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance thirdSchauderSecondSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
theorem third_holder_of_tangent_and_equation
    {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u) (k : I)
    (a : EuclideanSpace ℝ I → Matrix I I ℝ)
    (A : I × I → Rp.Hld.HolderMap S ℝ α) (R : Rp.Hld.HolderMap S ℝ α)
    (B : I → Rp.Hld.HolderMap S (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α)
    (hA : ∀ p (x : S), Rp.Hld.HolderMap.value (A p) x = a x p.1 p.2)
    (hB : ∀ i, i ≠ k → ∀ x : S, Rp.Hld.HolderMap.value (B i) x =
      fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1))) x)
    {M μ : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ)
    (hBn : ∀ i, i ≠ k → ‖B i‖ ≤ M) (hpos : ∀ x : S, μ ≤ a x k k)
    (heq : ∀ x : S, Rp.Dir.indexedNondivergenceOperator a
      (Rp.Dir.directionalDerivative u (EuclideanSpace.single k 1)) x = Rp.Hld.HolderMap.value R x) :
    let N := 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
      (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * M)
    ∀ x y : S,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
        (Fintype.card I : ℝ)^3 * (M+N) * ‖(x : EuclideanSpace ℝ I)-y‖^α := by
  classical
  dsimp only
  let T (p : I × I) : Rp.Hld.HolderMap S ℝ α :=
    holderEvaluate (holderEvaluate (B (if p.1 = k then p.2 else p.1))
      (EuclideanSpace.single (if p.1 = k then k else p.2) 1)) (EuclideanSpace.single k 1)
  have hT (p) (hp : p ≠ (k,k)) (x : S) :
      Rp.Hld.HolderMap.value (T p) x = tangentThirdEntry u k p.1 p.2 x := by
    have hi := tangentThirdEntry_uses_tangent k p.1 p.2 hp
    simp only [T, value_holderEvaluate, hB _ hi, tangentThirdEntry]
    split_ifs <;> rfl
  have hTn (p) (hp : p ≠ (k,k)) : ‖T p‖ ≤ M := by
    apply (holderEvaluate_norm_le _ (by simp)).trans
    apply (holderEvaluate_norm_le _ (by simp)).trans
    exact hBn _ (tangentThirdEntry_uses_tangent k p.1 p.2 hp)
  obtain ⟨H, hH, hHn⟩ := exists_pure_normal_third_holder hα hu k a A T R hA hT hμ hpos heq
  let N := 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
    (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * M)
  have hHn' : ‖H‖ ≤ N := by
    apply hHn.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_left (hTn p (Finset.mem_erase.mp hp).1) (by positivity)
  have hN : 0 ≤ N := (norm_nonneg H).trans hHn'
  intro x y
  have ht (i) (hi : i ≠ k) :
      ‖fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1))) x -
        fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1))) y‖ ≤
        M * ‖(x : EuclideanSpace ℝ I)-y‖^α := by
    rw [← hB i hi x, ← hB i hi y]
    exact (Rp.Hld.HolderMap.norm_sub_le (B i) x y).trans (by
      simpa only [Subtype.dist_eq, dist_eq_norm] using
        mul_le_mul_of_nonneg_right (hBn i hi) (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) α))
  have hn : |fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single k 1))) x
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) -
      fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single k 1))) y
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)| ≤
      N * ‖(x : EuclideanSpace ℝ I)-y‖^α := by
    rw [← hH x, ← hH y, ← Real.norm_eq_abs]
    exact (Rp.Hld.HolderMap.norm_sub_le H x y).trans (by
      simpa only [Subtype.dist_eq, dist_eq_norm] using
        mul_le_mul_of_nonneg_right hHn' (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) α))
  have hh := third_difference_le_of_tangential_and_normal hu k x y
    (mul_nonneg hM (Real.rpow_nonneg (norm_nonneg _) _))
    (mul_nonneg hN (Real.rpow_nonneg (norm_nonneg _) _)) ht hn
  convert hh using 1 ; ring
end Rp.Ell
end
end
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace Rp.Ell
open Rp.Hld Rp.Dir
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance thirdJetFirstGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance thirdJetFirstSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance thirdJetSecondGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance thirdJetSecondSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
theorem exists_third_holder_of_tangent_and_equation
    {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u) (k : I)
    (a : EuclideanSpace ℝ I → Matrix I I ℝ)
    (A : I × I → Rp.Hld.HolderMap S ℝ α) (R : Rp.Hld.HolderMap S ℝ α)
    (B : I → Rp.Hld.HolderMap S (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α)
    (hA : ∀ p (x : S), Rp.Hld.HolderMap.value (A p) x = a x p.1 p.2)
    (hB : ∀ i, i ≠ k → ∀ x : S, Rp.Hld.HolderMap.value (B i) x =
      fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1))) x)
    {M μ : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ)
    (hBn : ∀ i, i ≠ k → ‖B i‖ ≤ M) (hpos : ∀ x : S, μ ≤ a x k k)
    (heq : ∀ x : S, Rp.Dir.indexedNondivergenceOperator a
      (Rp.Dir.directionalDerivative u (EuclideanSpace.single k 1)) x = Rp.Hld.HolderMap.value R x) :
    let N := 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
      (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * M)
    ∃ T : Rp.Hld.HolderMap S
        (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α,
      (∀ x : S, Rp.Hld.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
      ‖T‖ ≤ (Fintype.card I : ℝ)^3 * (M+N) := by
  classical
  dsimp only
  let P (p : I × I) : Rp.Hld.HolderMap S ℝ α :=
    holderEvaluate (holderEvaluate (B (if p.1 = k then p.2 else p.1))
      (EuclideanSpace.single (if p.1 = k then k else p.2) 1)) (EuclideanSpace.single k 1)
  have hP (p) (hp : p ≠ (k,k)) (x : S) :
      Rp.Hld.HolderMap.value (P p) x = tangentThirdEntry u k p.1 p.2 x := by
    have hi := tangentThirdEntry_uses_tangent k p.1 p.2 hp
    simp only [P, value_holderEvaluate, hB _ hi, tangentThirdEntry]
    split_ifs <;> rfl
  have hPn (p) (hp : p ≠ (k,k)) : ‖P p‖ ≤ M := by
    apply (holderEvaluate_norm_le _ (by simp)).trans
    apply (holderEvaluate_norm_le _ (by simp)).trans
    exact hBn _ (tangentThirdEntry_uses_tangent k p.1 p.2 hp)
  obtain ⟨H, hH, hHn⟩ := exists_pure_normal_third_holder hα hu k a A P R hA hP hμ hpos heq
  let N := 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
    (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * M)
  have hHn' : ‖H‖ ≤ N := by
    apply hHn.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_left (hPn p (Finset.mem_erase.mp hp).1) (by positivity)
  have hN : 0 ≤ N := (norm_nonneg H).trans hHn'
  let C := (Fintype.card I : ℝ)^3 * (M+N)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hb (x : S) : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ C := by
    apply third_norm_le_of_tangential_and_normal hu k x hM hN
    · intro i hi
      rw [← hB i hi x]
      exact (Rp.Hld.HolderMap.norm_value_le _ _).trans (hBn i hi)
    · rw [← hH x, ← Real.norm_eq_abs]
      exact (Rp.Hld.HolderMap.norm_value_le _ _).trans hHn'
  have hh (x y : S) :
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
        C * dist x y ^ α := by
    simpa only [Subtype.dist_eq, dist_eq_norm, C, N] using
      third_holder_of_tangent_and_equation hα hu k a A R B hA hB hM hμ hBn hpos heq x y
  have hc : Continuous (fun x : S => fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) := by
    have hd₁ : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
    have hd : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
      hd₁.fderiv_right (by norm_num)
    exact (hd.continuous_fderiv one_ne_zero).comp continuous_subtype_val
  let T : S →ᵇ (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ]
      EuclideanSpace ℝ I →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hc C hb
  refine ⟨Rp.Hld.HolderMap.ofBounded hα T hh, fun _ => rfl, ?_⟩
  exact (Rp.Hld.HolderMap.norm_ofBounded_le hα T hC hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hC hb) le_rfl)
theorem exists_uniform_third_holder
    {α : ℝ} (hα : 0 ≤ α)
    {μ N : ℝ} (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ I))
      (u : EuclideanSpace ℝ I → ℝ), ContDiff ℝ 3 u → ∀ k : I,
      ∀ (a : EuclideanSpace ℝ I → Matrix I I ℝ)
        (A : I × I → Rp.Hld.HolderMap S ℝ α) (R : Rp.Hld.HolderMap S ℝ α)
        (B : I → Rp.Hld.HolderMap S (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α),
      (∀ p (x : S), Rp.Hld.HolderMap.value (A p) x = a x p.1 p.2) →
      (∀ p, ‖A p‖ ≤ N) →
      (∀ i, i ≠ k → ∀ x : S, Rp.Hld.HolderMap.value (B i) x =
        fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1))) x) →
      ∀ M Q, 0 ≤ M → 0 ≤ Q → (∀ i, i ≠ k → ‖B i‖ ≤ M) → ‖R‖ ≤ Q →
      (∀ x : S, μ ≤ a x k k) →
      (∀ x : S, Rp.Dir.indexedNondivergenceOperator a
        (Rp.Dir.directionalDerivative u (EuclideanSpace.single k 1)) x = Rp.Hld.HolderMap.value R x) →
      ∃ T : Rp.Hld.HolderMap S
          (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α,
        (∀ x : S, Rp.Hld.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
        ‖T‖ ≤ C*(M+Q) := by
  classical
  let d : ℝ := Fintype.card I
  let P := 2*(μ⁻¹+(μ*μ)⁻¹*N)
  let C := 1+d^3*(1+P*(1+2*d^2*N))
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro S u hu k a A R B hA hAn hB M Q hM hQ hBn hRn hpos heq
  obtain ⟨T, hT, hTn⟩ := exists_third_holder_of_tangent_and_equation
    hα hu k a A R B hA hB hM hμ hBn hpos heq
  refine ⟨T, hT, hTn.trans ?_⟩
  have hs : (∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2*‖A p‖*M) ≤
      d^2*(2*N*M) := by
    calc
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2*N*M := by
        apply Finset.sum_le_sum
        intro p hp
        gcongr
        exact hAn p
      _ ≤ ∑ _p : I × I, 2*N*M :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => by positivity)
      _ = d^2*(2*N*M) := by simp [d, pow_two]
  have hp : 2*(μ⁻¹+(μ*μ)⁻¹*‖A (k,k)‖) ≤ P := by
    dsimp only [P]
    gcongr
    exact hAn (k,k)
  calc
    _ ≤ d^3*(M+P*(Q+d^2*(2*N*M))) := by
      change d^3 * _ ≤ _
      gcongr
    _ ≤ C*(M+Q) := by
      dsimp only [C]
      nlinarith [mul_nonneg (pow_nonneg hd 3) hQ,
        mul_nonneg (pow_nonneg hd 3) (mul_nonneg hP hM),
        mul_nonneg (pow_nonneg hd 3)
          (mul_nonneg hP (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2*d^2) hN) hQ))]
end Rp.Ell
end
end
section
noncomputable section
open Set
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction
namespace Rp.Ell
open Rp.Hld Rp.Sch Rp.Dir
local instance thirdRecoveryFirstGroup {m : ℕ} : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance thirdRecoveryFirstSpace {m : ℕ} : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance thirdRecoverySecondGroup {m : ℕ} : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance thirdRecoverySecondSpace {m : ℕ} : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
theorem matrix_entry_holder_norm_le {X : Type*} [MetricSpace X] {m : ℕ} {α : ℝ}
    (hα : 0 ≤ α) (A : Rp.Hld.HolderMap X (Matrix (Fin m) (Fin m) ℝ) α) (i j : Fin m) :
    ‖Rp.Hld.HolderMap.mapCLM (Rp.Sch.matrixEntryCLM i j) A‖ ≤ ‖A‖ := by
  apply Rp.Hld.HolderMap.norm_le_of_bounds hα (norm_nonneg A)
  · intro x
    change ‖Rp.Hld.HolderMap.value A x i j‖ ≤ ‖A‖
    exact ((norm_le_pi_norm (Rp.Hld.HolderMap.value A x i) j).trans
      (norm_le_pi_norm (Rp.Hld.HolderMap.value A x) i)).trans (Rp.Hld.HolderMap.norm_value_le A x)
  · intro x y
    change ‖(Rp.Hld.HolderMap.value A x-Rp.Hld.HolderMap.value A y) i j‖ ≤ _
    exact ((norm_le_pi_norm ((Rp.Hld.HolderMap.value A x-Rp.Hld.HolderMap.value A y) i) j).trans
      (norm_le_pi_norm (Rp.Hld.HolderMap.value A x-Rp.Hld.HolderMap.value A y) i)).trans
        (Rp.Hld.HolderMap.norm_sub_le A x y)
theorem exists_local_third_holder {m : ℕ} {α μ N : ℝ}
    (hα : 0 ≤ α) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ (Fin m)))
      (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u → ∀ k : Fin m,
      ∀ A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      ‖A‖ ≤ N → ∀ R : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      ∀ J Q, 0 ≤ J → 0 ≤ Q → ‖R‖ ≤ Q →
      (∀ i, i ≠ k → ∀ x : S,
        ‖fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1))) x‖ ≤ J) →
      (∀ i, i ≠ k → ∀ x y : S,
        ‖fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1))) x-
          fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1))) y‖ ≤
            J*dist x y^α) →
      (∀ x : S, μ ≤ Rp.Hld.HolderMap.value A x k k) →
      (∀ x : S, Rp.Dir.indexedNondivergenceOperator (Rp.Hld.HolderMap.value A)
        (Rp.Dir.directionalDerivative u (EuclideanSpace.single k 1)) x = Rp.Hld.HolderMap.value R x) →
      ∃ T : Rp.Hld.HolderMap S
          (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ]
            EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α,
        (∀ x : S, Rp.Hld.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
        ‖T‖ ≤ C*(J+Q) := by
  classical
  obtain ⟨C, hC, hthird⟩ := exists_uniform_third_holder (I := Fin m) hα hμ hN
  refine ⟨C, hC, ?_⟩
  intro S u hu k A hAn R J Q hJ hQ hRn hbn hbh hdiag he
  let E := EuclideanSpace ℝ (Fin m)
  let w (i : Fin m) := Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1)
  let B (i : Fin m) : Rp.Hld.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α := by
    by_cases hi : i = k
    · exact 0
    · have hw : ContDiff ℝ 2 (w i) :=
        Rp.Dir.contDiff_directionalDerivative hu (m := 2) (by norm_num) _
      have hd : ContDiff ℝ 1 (fderiv ℝ (w i)) := hw.fderiv_right (by norm_num)
      have hc : Continuous (fun x : S => fderiv ℝ (fderiv ℝ (w i)) x) :=
        (hd.continuous_fderiv one_ne_zero).comp continuous_subtype_val
      let v : S →ᵇ (E →L[ℝ] E →L[ℝ] ℝ) :=
        BoundedContinuousFunction.ofNormedAddCommGroup _ hc J (hbn i hi)
      have hh : ∀ x y : S, ‖v x-v y‖ ≤ J*dist x y^α := hbh i hi
      exact Rp.Hld.HolderMap.ofBounded hα v hh
  have hB (i) (hi : i ≠ k) (x : S) : Rp.Hld.HolderMap.value (B i) x =
      fderiv ℝ (fderiv ℝ (w i)) x := by simp only [B, dif_neg hi]; rfl
  have hBn (i) (hi : i ≠ k) : ‖B i‖ ≤ J := by
    apply Rp.Hld.HolderMap.norm_le_of_bounds hα hJ
    · intro x
      rw [hB i hi]
      exact hbn i hi x
    · intro x y
      rw [hB i hi, hB i hi]
      exact hbh i hi x y
  let Ar := Rp.Sch.holderIsometricPullback hα (Subtype.val : S → E) isometry_subtype_coe A
  let Ac (p : Fin m × Fin m) := Rp.Hld.HolderMap.mapCLM (Rp.Sch.matrixEntryCLM p.1 p.2) Ar
  have hAc (p) : ‖Ac p‖ ≤ N := (matrix_entry_holder_norm_le hα Ar p.1 p.2).trans
    ((Rp.Sch.norm_holderIsometricPullback_le hα (Subtype.val : S → E) isometry_subtype_coe A).trans hAn)
  let Rr := Rp.Sch.holderIsometricPullback hα (Subtype.val : S → E) isometry_subtype_coe R
  have hRr : ‖Rr‖ ≤ Q := (Rp.Sch.norm_holderIsometricPullback_le hα
    (Subtype.val : S → E) isometry_subtype_coe R).trans hRn
  exact hthird S u hu k (Rp.Hld.HolderMap.value A) Ac Rr B (fun _ _ => rfl) hAc hB
    J Q hJ hQ hBn hRr hdiag he
end Rp.Ell
end
end
section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Sch
open Rp.Hld
variable {m : ℕ} {α : ℝ}
local instance nestedCutoffMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance nestedCutoffMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
theorem halfspace_nested_cutoff_schauder (hm : 3 ≤ m) (k : Fin m)
    {R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : (EuclideanSpace ℝ (Fin m)) → ℝ) (_ : ContDiff ℝ 3 χ) (_ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ N ε : ℝ, 0 ≤ N → 0 < ε → ∃ D > 0,
      ∀ B : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ‖Rp.Hld.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ η : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 η → HasCompactSupport η →
      (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) →
      (∀ x, 0 ≤ x k → |η x| ≤ 1) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u →
      (∀ x, x k = 0 → η x ≠ 0 → u x = 0) →
      ∀ (F : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x ∈ tsupport η, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => η z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => η z * u z)) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, 0 ≤ x k → χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - Rp.Hld.HolderMap.value B y) u x = Rp.Hld.HolderMap.value F x) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖ ^ α := by
  obtain ⟨P, hP, hlocal⟩ := halfspace_localized_hessian_interpolation hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR N ε hN hε
  obtain ⟨D, hD, hDlocal⟩ := hlocal χ hχ hχc hχR N ε hN hε
  refine ⟨D, hD, ?_⟩
  intro B hsmall hBN η hη hηc hηone hηbound u hu hz F H M hH hM hbound hh heq
  have hwzero : ∀ x, x k = 0 → η x * u x = 0 := by
    intro x hx
    by_cases hn : η x = 0
    · simp only [hn, zero_mul]
    · simp only [hz x hx hn, mul_zero]
  have hwbound : ∀ x, 0 ≤ x k → |η x * u x| ≤ M := by
    intro x hx
    by_cases hn : η x = 0
    · simpa only [hn, zero_mul, abs_zero] using hM
    · rw [abs_mul]
      exact (mul_le_mul (hηbound x hx) (hbound x (subset_closure hn) hx)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hweq : ∀ x, 0 ≤ x k → χ x ≠ 0 →
      nondivergenceOperator (fun y => 1 - Rp.Hld.HolderMap.value B y)
        (fun z => η z * u z) x = Rp.Hld.HolderMap.value F x := by
    intro x hx hn
    rw [nested_cutoff_operator hηone _ hn]
    exact heq x hx hn
  have hout := hDlocal B hsmall hBN (fun z => η z * u z) (hη.mul hu)
    hηc.mul_right hwzero F H M hH hM hwbound hh hweq
  simpa only [nested_cutoff_product hηone] using hout
end Rp.Sch
end
end
section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Sch
open Rp.Hld
variable {m : ℕ} {α : ℝ}
local instance driftCutoffMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance driftCutoffMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
theorem halfspace_nested_cutoff_schauder_with_drift (hm : 3 ≤ m) (k : Fin m)
    {R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : (EuclideanSpace ℝ (Fin m)) → ℝ) (_ : ContDiff ℝ 3 χ) (_ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ N Nb ε : ℝ, 0 ≤ N → 0 ≤ Nb → 0 < ε → ∃ D > 0,
      ∀ B : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ‖Rp.Hld.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ b : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α, ‖b‖ ≤ Nb →
      ∀ η : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 η → HasCompactSupport η →
      (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) →
      (∀ x, 0 ≤ x k → |η x| ≤ 1) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u →
      (∀ x, x k = 0 → η x ≠ 0 → u x = 0) →
      ∀ (F : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x ∈ tsupport η, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => η z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => η z * u z)) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, 0 ≤ x k → χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - Rp.Hld.HolderMap.value B y) u x =
          Rp.Hld.HolderMap.value F x + fderiv ℝ u x (Rp.Hld.HolderMap.value b x)) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖ ^ α := by
  obtain ⟨P, hP, hlocal⟩ := halfspace_nested_cutoff_schauder hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR N Nb ε hN hNb hε
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal χ hχ hχc hχR N (ε / 2) hN (by positivity)
  let δ := ε / (2 * D₀ * (2 * Nb + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨K, hK, hinterp⟩ := halfspace_lower_jet_holder_extensions k hα hα1.le hδ
  let D := D₀ * (2 * Nb * K + 1)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hDge : D₀ ≤ D := by
    dsimp only [D]
    nlinarith [mul_nonneg hNb hK.le]
  have hscaled : D₀ * (2 * Nb) * δ ≤ ε / 2 := by
    calc
      _ ≤ D₀ * (2 * Nb + 1) * δ := by gcongr; linarith
      _ = ε / 2 := by
        dsimp only [δ]
        field_simp
  refine ⟨D, hD, ?_⟩
  intro B hsmall hBN b hbn η hη hηc hηone hηbound u hu hz F H M hH hM hbound hh heq
  have hwbound : ∀ x, 0 ≤ x k → |η x * u x| ≤ M := by
    intro x hx
    by_cases hn : η x = 0
    · simpa only [hn, zero_mul, abs_zero] using hM
    · rw [abs_mul]
      exact (mul_le_mul (hηbound x hx) (hbound x (subset_closure hn) hx)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  obtain ⟨U, V, _, hV, _, hVnorm⟩ := hinterp (fun z => η z * u z)
    ((hη.mul hu).of_le (by norm_num)) hηc.mul_right H M hH hM hwbound hh
  let F' := F + Rp.Hld.HolderMap.action hα.le V b
  have hF' : ‖F'‖ ≤ ‖F‖ + 2 * Nb * (δ * H + K * M) := by
    calc
      _ ≤ ‖F‖ + ‖Rp.Hld.HolderMap.action hα.le V b‖ := norm_add_le _ _
      _ ≤ ‖F‖ + 2 * ‖V‖ * ‖b‖ :=
        add_le_add (le_refl ‖F‖) (Rp.Hld.HolderMap.norm_action_le hα.le V b)
      _ ≤ ‖F‖ + 2 * (δ * H + K * M) * Nb := by gcongr
      _ = _ := by ring
  have hF'eq : ∀ x, 0 ≤ x k → χ x ≠ 0 →
      nondivergenceOperator (fun y => 1 - Rp.Hld.HolderMap.value B y) u x = Rp.Hld.HolderMap.value F' x := by
    intro x hx hn
    change _ = Rp.Hld.HolderMap.value F x + Rp.Hld.HolderMap.value V x (Rp.Hld.HolderMap.value b x)
    rw [hV x hx, (nested_cutoff_germ (u := u) hηone hn).fderiv_eq (𝕜 := ℝ)]
    exact heq x hx hn
  have hout := hestimate B hsmall hBN η hη hηc hηone hηbound u hu hz
    F' H M hH hM hbound hh hF'eq
  have hbudget : ε / 2 * H + D₀ * (‖F'‖ + M) ≤ ε * H + D * (‖F‖ + M) := by
    calc
      _ ≤ ε / 2 * H + D₀ * (‖F‖ + 2 * Nb * (δ * H + K * M) + M) := by gcongr
      _ = (ε / 2 + D₀ * (2 * Nb) * δ) * H + D₀ * ‖F‖ + D * M := by
        dsimp only [D]
        ring
      _ ≤ ε * H + D * ‖F‖ + D * M := by gcongr; linarith
      _ = _ := by ring
  intro x hx y hy
  exact (hout x hx y hy).trans
    (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (norm_nonneg _) _))
end Rp.Sch
end
end
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Hld
private theorem boundary_nested_radial_cutoff_data {m : ℕ} :
    let E := EuclideanSpace ℝ (Fin m)
    let χ : E → ℝ := radialCutoff (1/8)
    let η : E → ℝ := radialCutoff (1/2)
    ContDiff ℝ 3 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ closedBall 0 1 ∧
    ContDiff ℝ 3 η ∧ HasCompactSupport η ∧ tsupport η ⊆ closedBall 0 1 ∧
    (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) := by
  let E := EuclideanSpace ℝ (Fin m)
  let χ : E → ℝ := radialCutoff (1/8)
  let η : E → ℝ := radialCutoff (1/2)
  have hχ : ContDiff ℝ 3 χ := (contDiff_radialCutoff _).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  have hχc : HasCompactSupport χ := hasCompactSupport_radialCutoff (by norm_num)
  have hχquarter : tsupport χ ⊆ closedBall 0 (1/4) := by
    simpa only [show (2 : ℝ)*(1/8) = 1/4 by norm_num] using
      (tsupport_radialCutoff_subset (E := E) (r := 1/8) (by norm_num))
  have hχR : tsupport χ ⊆ closedBall 0 1 := hχquarter.trans (closedBall_subset_closedBall (by norm_num))
  have hη : ContDiff ℝ 3 η := (contDiff_radialCutoff _).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  have hηc : HasCompactSupport η := hasCompactSupport_radialCutoff (by norm_num)
  have hηR : tsupport η ⊆ closedBall 0 1 := by
    simpa only [show (2 : ℝ)*(1/2) = 1 by norm_num] using
      (tsupport_radialCutoff_subset (E := E) (r := 1/2) (by norm_num))
  have hηone (x) (hx : x ∈ tsupport χ) : η =ᶠ[𝓝 x] fun _ => 1 := by
    have hxq : ‖x‖ ≤ 1/4 := by simpa only [mem_closedBall, dist_zero_right] using hχquarter hx
    have hb : ∀ᶠ y in 𝓝 x, y ∈ ball 0 (1/2) := isOpen_ball.mem_nhds (by
      simpa only [mem_ball, dist_zero_right] using (show ‖x‖ < (1/2 : ℝ) by linarith))
    filter_upwards [hb] with y hy
    exact radialCutoff_one (by norm_num) (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy))
  exact ⟨hχ, hχc, hχR, hη, hηc, hηR, hηone⟩
theorem halfspace_radial_schauder_with_drift {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ P > 0, ∀ N Nb ε : ℝ, 0 ≤ N → 0 ≤ Nb → 0 < ε → ∃ D > 0,
      ∀ B : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (3 : ℝ)^α) ≤ 1 / 2 →
      ‖Rp.Hld.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ b : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α,
      ‖b‖ ≤ Nb →
      ∀ u : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 3 u →
      (∀ x, ‖x‖ ≤ 1 → x k = 0 → u x = 0) →
      ∀ (F : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x, ‖x‖ ≤ 1 → 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u z)) y‖ ≤ H * ‖x-y‖^α) →
      (∀ x, ‖x‖ ≤ 1 → 0 ≤ x k →
        nondivergenceOperator (fun y => 1 - Rp.Hld.HolderMap.value B y) u x =
          Rp.Hld.HolderMap.value F x + fderiv ℝ u x (Rp.Hld.HolderMap.value b x)) →
      ∀ x ∈ ball 0 (1/8), 0 ≤ x k → ∀ y ∈ ball 0 (1/8), 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          (ε * H + D * (‖F‖ + M)) * ‖x-y‖^α := by
  let E := EuclideanSpace ℝ (Fin m)
  let χ : E → ℝ := radialCutoff (1/8)
  let η : E → ℝ := radialCutoff (1/2)
  obtain ⟨hχ, hχc, hχR, hη, hηc, hηR, hηone⟩ := boundary_nested_radial_cutoff_data (m := m)
  obtain ⟨P, hP, hlocal⟩ := halfspace_nested_cutoff_schauder_with_drift hm k hα hα1 (show (0 : ℝ) < 1 by norm_num)
  refine ⟨P, hP, ?_⟩
  intro N Nb ε hN hNb hε
  obtain ⟨D, hD, hestimate⟩ := hlocal χ hχ hχc hχR N Nb ε hN hNb hε
  refine ⟨D, hD, ?_⟩
  intro B hsmall hBN b hbn u hu hz F H M hH hM hbound hh heq
  have hout := hestimate B (by simpa only [show (2 : ℝ)*1+1 = 3 by norm_num] using hsmall)
    hBN b hbn η hη hηc hηone
    (fun x _ => by rw [abs_of_nonneg (radialCutoff_nonneg _ _)]; exact radialCutoff_le_one _ _)
    u hu (by
      intro x hx hn
      exact hz x (by simpa only [mem_closedBall, dist_zero_right] using hηR (subset_closure hn)) hx)
    F H M hH hM (by
      intro x hx hxk
      exact hbound x (by simpa only [mem_closedBall, dist_zero_right] using hηR hx) hxk)
    hh (by
      intro x hx hn
      exact heq x (by simpa only [mem_closedBall, dist_zero_right] using hχR (subset_closure hn)) hx)
  intro x hx hxk y hy hyk
  have hxnorm : ‖x‖ < 1/8 := by simpa only [mem_ball, dist_zero_right] using hx
  have hynorm : ‖y‖ < 1/8 := by simpa only [mem_ball, dist_zero_right] using hy
  have hxy := hout x hxk y hyk
  rw [hessian_radialCutoff_mul_eq u (by norm_num) x hxnorm,
    hessian_radialCutoff_mul_eq u (by norm_num) y hynorm] at hxy
  exact hxy
end Rp.Sch
end
end
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Hld
theorem uniform_boundary_local_schauder_with_drift {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α ell Λ N Nb ρ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hNb : 0 ≤ Nb) (hρ : 0 < ρ) :
    ∃ (r : ℝ), r > 0 ∧ r ≤ 1 ∧ r < ρ / (Real.sqrt Λ + 1) ∧ ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      ‖A‖ ≤ N → ∀ x₀ : EuclideanSpace ℝ (Fin m), x₀ k = 0 →
      (Rp.Hld.HolderMap.value A x₀).PosDef →
      (∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖^2 ≤
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (Rp.Hld.HolderMap.value A x₀) x)) →
      (∀ x : EuclideanSpace ℝ (Fin m),
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (Rp.Hld.HolderMap.value A x₀) x) ≤ Λ * ‖x‖^2) →
      ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
        (∃ c > 0, ∀ z, L z k = c * z k) ∧
        ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
        ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
        ∀ b : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α,
        ‖b‖ ≤ Nb →
        ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u →
        (∀ x ∈ ball x₀ ρ, x k = 0 → u x = 0) →
        ∀ (F : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
        (∀ x ∈ ball x₀ ρ, 0 ≤ x k → |u x| ≤ M) →
        (∀ x ∈ ball x₀ ρ, 0 ≤ x k → nondivergenceOperator (Rp.Hld.HolderMap.value A) u x =
          Rp.Hld.HolderMap.value F x + fderiv ℝ u x (Rp.Hld.HolderMap.value b x)) →
        (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) x -
            fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) y‖ ≤ H * ‖x-y‖^α) →
        ∀ x ∈ ball x₀ δ, 0 ≤ x k → ∀ y ∈ ball x₀ δ, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖^α := by
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨P, hP, hlocal⟩ := halfspace_radial_schauder_with_drift hm k hα hα1
  let ρ' := min 1 (ρ / (Real.sqrt Λ + 1))
  have hρ' : 0 < ρ' := lt_min zero_lt_one (div_pos hρ (by positivity))
  obtain ⟨r, hr, hrρ, hfrozen⟩ := exists_uniform_boundary_frozen_data
    hα hα1 hell hΛ hN hP.le hρ'
  have hrone : r ≤ 1 := (hrρ.trans_le (min_le_left _ _)).le
  have hrnear : r < ρ / (Real.sqrt Λ + 1) := hrρ.trans_le (min_le_right _ _)
  let J := r⁻¹ * (Real.sqrt ell)⁻¹
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let K := J^2 * J^α
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let δ := (1/8) / (J + 1)
  have hδ : 0 < δ := div_pos (by norm_num) (by positivity)
  let I : Rp.Hld.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α := Rp.Hld.HolderMap.constant 1
  let Q := 1 + (Real.sqrt Λ)^α
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  let Nb' := r^2 * J * Q * Nb
  have hNb' : 0 ≤ Nb' := by dsimp only [Nb']; positivity
  refine ⟨r, hr, hrone, hrnear, δ, hδ, ?_⟩
  intro ε hε
  let ε' := ε / (K + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal (‖I‖ + 1) Nb' ε' (by positivity) hNb' hε'
  let D := (K + 1) * D₀ * (Q + 1)
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro A hAn x₀ hx₀ hA hlower hupper
  obtain ⟨d⟩ := hfrozen A hAn x₀ k hA hlower hupper
  refine ⟨d.L, ⟨d.c, d.c_pos, d.normal⟩, d.norm_L, d.norm_inv, ?_⟩
  intro b hbn u hu hz F H M hH hM hbound heq hh
  let T := scaledLinearEquiv d.L hr.ne'
  let v := fun x : E => u (x₀ + d.L (r • x))
  have hT (x : E) : T x = d.L (r • x) := scaledLinearEquiv_apply _ _ x
  have hTnorm : ‖T.toContinuousLinearMap‖ ≤ Real.sqrt Λ :=
    (norm_scaledLinearEquiv_le d.L hr d.norm_L).trans (by nlinarith [Real.sqrt_nonneg Λ])
  have hTinv : ‖T.symm.toContinuousLinearMap‖ ≤ J := norm_scaledLinearEquiv_inv_le d.L hr d.norm_inv
  have hv : ContDiff ℝ 3 v := hu.comp (contDiff_const.add (d.L.contDiff.comp (contDiff_id.const_smul r)))
  have hcoord (x : E) : (x₀ + d.L (r • x)) k = (r*d.c)*x k :=
    scaled_boundary_affine_coordinate k d.L x₀ hx₀ d.normal x
  have hnear (x : E) (hx : ‖x‖ ≤ 1) : x₀ + d.L (r • x) ∈ ball x₀ ρ :=
    scaled_boundary_affine_mem_ball d.L x₀ hr (Real.sqrt_nonneg Λ) d.norm_L hrnear x hx
  let F' := (r^2) • holderLinearAffinePullback hα.le F x₀ T.toContinuousLinearMap
  have hFval (x : E) : Rp.Hld.HolderMap.value F' x = r^2 * Rp.Hld.HolderMap.value F (x₀ + d.L (r • x)) := by
    change r^2 * Rp.Hld.HolderMap.value F (x₀ + T x) = _
    rw [hT]
  have hFn : ‖F'‖ ≤ Q * ‖F‖ :=
    norm_scaled_affine_forcing_le hα.le hr.le hrone (Real.sqrt_nonneg Λ)
      F x₀ T.toContinuousLinearMap hTnorm
  let b' := affineDriftHolder hα.le b x₀ T (r^2)
  have hbn' : ‖b'‖ ≤ Nb' :=
    norm_scaled_affine_drift_le hα.le (Real.sqrt_nonneg Λ) hJ hNb
      b hbn x₀ T hTnorm hTinv
  have hb := hestimate d.B d.small_B
    ((norm_sub_le I d.B).trans (by linarith [d.norm_B])) b' hbn'
    v hv (by
      intro x hxR hx
      exact hz _ (hnear x hxR) (by rw [hcoord, hx, mul_zero]))
    F' H M hH hM (by
      intro x hxR hxk
      exact hbound _ (hnear x hxR) (by rw [hcoord]; exact mul_nonneg (mul_nonneg hr.le d.c_pos.le) hxk)) hh (by
      intro x hxR hx
      have hbval := affineDriftHolder_derivative hα.le b u (hu.differentiable (by norm_num)) x₀ T (r^2) x
      have hbval' : fderiv ℝ v x (Rp.Hld.HolderMap.value b' x) =
          r^2 * fderiv ℝ u (x₀ + d.L (r • x)) (Rp.Hld.HolderMap.value b (x₀ + d.L (r • x))) := by
        simpa only [v, b', hT] using hbval
      rw [d.equation u (hu.of_le (by norm_num)) x hxR, hFval, hbval',
        heq _ (hnear x hxR) (by rw [hcoord]; exact mul_nonneg (mul_nonneg hr.le d.c_pos.le) hx)]
      ring)
  have hsmall : ∀ x ∈ ball 0 (1/8), 0 ≤ x k → ∀ y ∈ ball 0 (1/8), 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + T z))) x - fderiv ℝ (fderiv ℝ (fun z => u (x₀ + T z))) y‖ ≤
        (ε' * H + D₀ * (‖F'‖ + M)) * ‖x-y‖^α := by
    simpa only [v, hT] using hb
  have hback := halfspace_hessian_holder_of_affine k u (hu.of_le (by norm_num)) T x₀ hx₀
    (show (0 : ℝ) < 1/8 by norm_num) hα.le (by positivity : 0 ≤ ε' * H + D₀ * (‖F'‖ + M))
    hJ hTinv (mul_pos hr d.c_pos) (by
      intro x
      rw [hT, d.normal]
      change d.c * (r * x k) = (r * d.c) * x k
      ring) hsmall
  intro x hx hxk y hy hyk
  apply (hback x hx hxk y hy hyk).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
  change K * (ε' * H + D₀ * (‖F'‖ + M)) ≤ ε * H + D * (‖F‖ + M)
  exact schauder_pullback_constant_bound hK hQ.le hD₀.le hε.le hH hM
    (norm_nonneg F) hFn
end Rp.Sch
end
end
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Hld
theorem uniform_boundary_local_jet_schauder_with_drift {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α ell Λ N Nb ρ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hNb : 0 ≤ Nb) (hρ : 0 < ρ) :
    ∃ (r : ℝ), r > 0 ∧ r ≤ 1 ∧ r < ρ / (Real.sqrt Λ + 1) ∧ ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      ‖A‖ ≤ N → ∀ x₀ : EuclideanSpace ℝ (Fin m), x₀ k = 0 →
      (Rp.Hld.HolderMap.value A x₀).PosDef →
      (∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖^2 ≤
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (Rp.Hld.HolderMap.value A x₀) x)) →
      (∀ x : EuclideanSpace ℝ (Fin m),
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (Rp.Hld.HolderMap.value A x₀) x) ≤ Λ * ‖x‖^2) →
      ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
        (∃ c > 0, ∀ z, L z k = c * z k) ∧
        ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
        ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
        ∀ b : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α,
        ‖b‖ ≤ Nb →
        ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u →
        (∀ x ∈ ball x₀ ρ, x k = 0 → u x = 0) →
        ∀ (F : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
        (∀ x ∈ ball x₀ ρ, 0 ≤ x k → |u x| ≤ M) →
        (∀ x ∈ ball x₀ ρ, 0 ≤ x k → nondivergenceOperator (Rp.Hld.HolderMap.value A) u x =
          Rp.Hld.HolderMap.value F x + fderiv ℝ u x (Rp.Hld.HolderMap.value b x)) →
        (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) x -
            fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) y‖ ≤ H * ‖x-y‖^α) →
        (∀ x ∈ ball x₀ δ, 0 ≤ x k →
          |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ ε*H+D*(‖F‖+M) ∧
            ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*H+D*(‖F‖+M)) ∧
        ∀ x ∈ ball x₀ δ, 0 ≤ x k → ∀ y ∈ ball x₀ δ, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖^α := by
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨r, hr, hrone, hrnear, δ, hδ, hlocal⟩ :=
    uniform_boundary_local_schauder_with_drift hm k hα hα1 hell hΛ hN hNb hρ
  let J := r⁻¹ * (Real.sqrt ell)⁻¹
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let δ' := min δ ((1/4)/(J+1))
  have hδ' : 0 < δ' := lt_min hδ (div_pos (by norm_num) (by positivity))
  refine ⟨r, hr, hrone, hrnear, δ', hδ', ?_⟩
  intro ε hε
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal ε hε
  obtain ⟨D₁, hD₁, hlowerjet⟩ := affine_halfspace_local_lower_jets k hα hα1.le hJ hε
  let D := D₀ + D₁ + 1
  have hD : 0 < D := by dsimp only [D]; positivity
  have hD₀D : D₀ ≤ D := by dsimp only [D]; linarith
  have hD₁D : D₁ ≤ D := by dsimp only [D]; linarith
  refine ⟨D, hD, ?_⟩
  intro A hAn x₀ hx₀ hA hlower hupper
  obtain ⟨L, ⟨c, hc, hnormal⟩, hL, hLi, hLestimate⟩ :=
    hestimate A hAn x₀ hx₀ hA hlower hupper
  refine ⟨L, ⟨c, hc, hnormal⟩, hL, hLi, ?_⟩
  intro b hbn u hu hz F H M hH hM hbound heq hh
  have hhess := hLestimate b hbn u hu hz F H M hH hM hbound heq hh
  let T := scaledLinearEquiv L hr.ne'
  have hT (x : E) : T x = L (r • x) := scaledLinearEquiv_apply _ _ x
  have hTi : ‖T.symm.toContinuousLinearMap‖ ≤ J := norm_scaledLinearEquiv_inv_le L hr hLi
  have hTnormal (x : E) : T x k = (r*c)*x k := by
    rw [hT, hnormal]
    change c*(r*x k) = (r*c)*x k
    ring
  have hcoord (x : E) : (x₀ + T x) k = (r*c)*x k := by
    simp only [PiLp.add_apply, hx₀, zero_add, hTnormal]
  have hnear (x : E) (hx : ‖x‖ ≤ 1) : x₀ + T x ∈ ball x₀ ρ := by
    rw [hT]
    exact scaled_boundary_affine_mem_ball L x₀ hr (Real.sqrt_nonneg Λ) hL hrnear x hx
  have houterbound : ∀ z, 0 ≤ z k → |radialCutoff (1/2) z * u (x₀ + T z)| ≤ M := by
    intro z hzk
    by_cases hzR : ‖z‖ ≤ 1
    · have hvb := hbound _ (hnear z hzR) (by
        rw [hcoord]
        exact mul_nonneg (mul_nonneg hr.le hc.le) hzk)
      rw [abs_mul, abs_of_nonneg (radialCutoff_nonneg _ _)]
      exact (mul_le_mul_of_nonneg_right (radialCutoff_le_one _ _) (abs_nonneg _)).trans
        (by simpa using hvb)
    · have hz0 : radialCutoff (1/2) z = 0 :=
        radialCutoff_zero (by norm_num) (by linarith [not_le.mp hzR])
      rw [hz0, zero_mul, abs_zero]
      exact hM
  have hjets := hlowerjet T hTi (r*c) (mul_pos hr hc) hTnormal x₀ hx₀
    u (hu.of_le (by norm_num)) H M hH hM houterbound (by simpa only [hT] using hh)
  constructor
  · intro x hx hxk
    have hx' : x ∈ ball x₀ ((1/4)/(J+1)) :=
      (ball_subset_ball (min_le_right _ _)) hx
    obtain ⟨hvalue, hfirst, hsecond⟩ := hjets x hx' hxk
    have hmore : D₁*M ≤ D*(‖F‖+M) :=
      (mul_le_mul_of_nonneg_right hD₁D hM).trans
        (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg F]) hD.le)
    exact ⟨hvalue, hfirst.trans (by linarith), hsecond.trans (by linarith)⟩
  · intro x hx hxk y hy hyk
    have hx' : x ∈ ball x₀ δ := (ball_subset_ball (min_le_left _ _)) hx
    have hy' : y ∈ ball x₀ δ := (ball_subset_ball (min_le_left _ _)) hy
    apply (hhess x hx' hxk y hy' hyk).trans
    gcongr
end Rp.Sch
end
end
section
noncomputable section
open Set Metric InnerProductSpace
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction
namespace Rp.Ell
open Rp.Hld Rp.Sch Rp.Dir
local instance thirdLocalFirstGroup {m : ℕ} : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance thirdLocalFirstSpace {m : ℕ} : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance thirdLocalSecondGroup {m : ℕ} : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance thirdLocalSecondSpace {m : ℕ} : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
theorem uniform_boundary_third_schauder {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α ell Λ N μ ρ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hμ : 0 < μ) (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r < ρ/(Real.sqrt Λ+1) ∧ ∃ δ > 0,
      ∀ ε > 0, ∃ D > 0,
      ∀ A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      ‖A‖ ≤ N → ∀ x₀ : EuclideanSpace ℝ (Fin m), x₀ k = 0 →
      (Rp.Hld.HolderMap.value A x₀).PosDef →
      (∀ v : EuclideanSpace ℝ (Fin m), ell*‖v‖^2 ≤
        inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (Rp.Hld.HolderMap.value A x₀) v)) →
      (∀ v : EuclideanSpace ℝ (Fin m),
        inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (Rp.Hld.HolderMap.value A x₀) v) ≤ Λ*‖v‖^2) →
      (∀ x ∈ ball x₀ ρ, 0 ≤ x k → μ ≤ Rp.Hld.HolderMap.value A x k k) →
      ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
        (∃ c > 0, ∀ z, L z k = c*z k) ∧
        ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
        ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
        ∀ u : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 4 u →
        (∀ i, i ≠ k → ∀ x ∈ ball x₀ ρ, x k = 0 →
          Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1) x = 0) →
        ∀ F : Fin m → Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
        ∀ H M Q, 0 ≤ H → 0 ≤ M → 0 ≤ Q → (∀ i, ‖F i‖ ≤ Q) →
        (∀ i, i ≠ k → ∀ x ∈ ball x₀ ρ, 0 ≤ x k →
          |Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1) x| ≤ M) →
        (∀ i, ∀ x ∈ ball x₀ ρ, 0 < x k →
          Rp.Sch.nondivergenceOperator (Rp.Hld.HolderMap.value A)
            (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1)) x = Rp.Hld.HolderMap.value (F i) x) →
        (∀ i, i ≠ k → ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ (fun z => Rp.Sch.radialCutoff (1/2) z *
              Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1) (x₀+L (r • z)))) x -
            fderiv ℝ (fderiv ℝ (fun z => Rp.Sch.radialCutoff (1/2) z *
              Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1) (x₀+L (r • z)))) y‖ ≤
                H*‖x-y‖^α) →
        (∀ x ∈ ball x₀ δ, 0 ≤ x k →
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ ε*H+D*(Q+M)) ∧
        ∀ x ∈ ball x₀ δ, 0 ≤ x k → ∀ y ∈ ball x₀ δ, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-
            fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤ (ε*H+D*(Q+M))*‖x-y‖^α := by
  classical
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨C, hC, hthird⟩ := exists_local_third_holder (m := m) hα.le hμ hN
  obtain ⟨r, hr, hrone, hrnear, δ₀, hδ₀, hlocal⟩ :=
    Rp.Sch.uniform_boundary_local_jet_schauder_with_drift hm k hα hα1 hell hΛ hN
      (Nb := 0) le_rfl hρ
  let δ := min δ₀ ρ
  have hδ : 0 < δ := lt_min hδ₀ hρ
  refine ⟨r, hr, hrone, hrnear, δ, hδ, ?_⟩
  intro ε hε
  obtain ⟨D₀, hD₀, hlocal⟩ := hlocal (ε/C) (div_pos hε hC)
  refine ⟨C*(D₀+1), mul_pos hC (by linarith), ?_⟩
  intro A hAn x₀ hx₀ hA hlo hhi hdiag
  obtain ⟨L, hLn, hL, hLi, hlocal⟩ := hlocal A hAn x₀ hx₀ hA hlo hhi
  refine ⟨L, hLn, hL, hLi, ?_⟩
  intro u hu hz F H M Q hH hM hQ hFn hb he hcut
  let w (i : Fin m) := Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1)
  have hw (i) : ContDiff ℝ 3 (w i) :=
    Rp.Dir.contDiff_directionalDerivative hu (m := 3) (by norm_num) _
  have heclosed (i) : ∀ x ∈ ball x₀ ρ, 0 ≤ x k →
      Rp.Sch.nondivergenceOperator (Rp.Hld.HolderMap.value A) (w i) x = Rp.Hld.HolderMap.value (F i) x :=
    equation_on_nonnegative_coordinate_patch k isOpen_ball
      (continuous_nondivergenceOperator (Rp.Hld.HolderMap.value A).continuous
        ((hw i).of_le (by norm_num))) (Rp.Hld.HolderMap.value (F i)).continuous (he i)
  let J := ε/C*H+D₀*(Q+M)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have htangent (i) (hi : i ≠ k) :
      (∀ x ∈ ball x₀ δ, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ (w i)) x‖ ≤ J) ∧
      ∀ x ∈ ball x₀ δ, 0 ≤ x k → ∀ y ∈ ball x₀ δ, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (w i)) x-fderiv ℝ (fderiv ℝ (w i)) y‖ ≤ J*‖x-y‖^α := by
    obtain ⟨hj, hh⟩ := hlocal 0 (by simp) (w i) (hw i) (hz i hi)
      (F i) H M hH hM (hb i hi) (by
        intro x hx hxk
        change Rp.Sch.nondivergenceOperator (Rp.Hld.HolderMap.value A) (w i) x =
          Rp.Hld.HolderMap.value (F i) x + fderiv ℝ (w i) x 0
        simpa only [map_zero, add_zero] using heclosed i x hx hxk) (hcut i hi)
    have hmore : ε/C*H+D₀*(‖F i‖+M) ≤ J := by
      dsimp only [J]
      gcongr
      exact hFn i
    constructor
    · intro x hx hxk
      exact (hj x ((ball_subset_ball (min_le_left _ _)) hx) hxk).2.2.trans hmore
    · intro x hx hxk y hy hyk
      exact (hh x ((ball_subset_ball (min_le_left _ _)) hx) hxk
        y ((ball_subset_ball (min_le_left _ _)) hy) hyk).trans
        (mul_le_mul_of_nonneg_right hmore (Real.rpow_nonneg (norm_nonneg _) _))
  let S : Set E := ball x₀ δ ∩ {x | 0 ≤ x k}
  have hSc (x : S) : (x : E) ∈ ball x₀ ρ :=
    (ball_subset_ball (min_le_right _ _)) x.property.1
  obtain ⟨T, hT, hTn⟩ := hthird S u (hu.of_le (by norm_num)) k A hAn (F k)
    J Q hJ hQ (hFn k)
    (fun i hi x => (htangent i hi).1 x x.property.1 x.property.2)
    (by
      intro i hi x y
      change _ ≤ J*dist (x : E) (y : E)^α
      rw [dist_eq_norm]
      exact (htangent i hi).2 x x.property.1 x.property.2 y y.property.1 y.property.2)
    (fun x => hdiag x (hSc x) x.property.2)
    (fun x => heclosed k x (hSc x) x.property.2)
  have hbudget : C*(J+Q) ≤ ε*H+(C*(D₀+1))*(Q+M) := by
    have hCe : C*(ε/C) = ε := by field_simp
    dsimp only [J]
    nlinarith [mul_nonneg hC.le hM]
  have hTbound : ‖T‖ ≤ ε*H+(C*(D₀+1))*(Q+M) := hTn.trans hbudget
  constructor
  · intro x hx hxk
    let xs : S := ⟨x, hx, hxk⟩
    rw [← hT xs]
    exact (Rp.Hld.HolderMap.norm_value_le T xs).trans hTbound
  · intro x hx hxk y hy hyk
    let xs : S := ⟨x, hx, hxk⟩
    let ys : S := ⟨y, hy, hyk⟩
    rw [← hT xs, ← hT ys]
    have hh := Rp.Hld.HolderMap.norm_sub_le T xs ys
    have hd : dist xs ys = ‖x-y‖ := by
      change dist x y = ‖x-y‖
      exact dist_eq_norm x y
    rw [hd] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hTbound (Real.rpow_nonneg (norm_nonneg _) α))
end Rp.Ell
end
end
section
noncomputable section
open Set Metric InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace Rp.Ell
open Rp.Hld Rp.Sch Rp.Dir
variable {m : ℕ}
local instance thirdNormFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance thirdNormFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance thirdNormSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance thirdNormSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance thirdNormThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance thirdNormThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem exists_third_directional_cutoff (k : Fin m)
    {Ω K : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ K)
    {α r M : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hr : 0 < r) (hM : 0 ≤ M)
    (hrM : r*M < (1/2 : ℝ)/2) :
    ∃ CH > 0, ∀ L : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (EuclideanSpace ℝ (Fin m)), ‖L.toContinuousLinearMap‖ ≤ M →
      (∃ c > 0, ∀ z : (EuclideanSpace ℝ (Fin m)), L z k = c*z k) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u → ∀ V, 0 ≤ V →
      ∀ T : Rp.Hld.HolderMap K ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α,
      (∀ x : K, Rp.Hld.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) →
      (∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ V) →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ V) →
      ∀ i : Fin m, ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => Rp.Sch.radialCutoff (1/2) z *
            Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1) (L (r • z)))) x -
          fderiv ℝ (fderiv ℝ (fun z => Rp.Sch.radialCutoff (1/2) z *
            Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1) (L (r • z)))) y‖ ≤
              (CH*(V+‖T‖))*‖x-y‖^α := by
  have himage : MapsTo (id : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) ({x | 0 ≤ x k} ∩ closedBall 0 (1/2)) K := by
    intro x hx
    exact hinclude ⟨hx.2, hx.1⟩
  obtain ⟨CH, hCH, hcutoff⟩ := Rp.Dir.exists_uniform_halfspace_equiv_chart_hessian_bound
    k (id : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) contDiff_id (by norm_num : (0 : ℝ) < 1/2) hr hM
      hrM himage (hΩK := hΩK) hα hα1
  refine ⟨CH, hCH, ?_⟩
  intro L hL hLplane u hu V hV T hT hDu hD₂u i
  obtain ⟨U, hUn, hU0, hU1, hU2⟩ := Rp.Sch.exists_directional_C2Holder hΩ hΩK hα hV
    u hu T hT hDu hD₂u (EuclideanSpace.single i 1) (by simp)
  have hw : ContDiff ℝ 2 (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1)) :=
    Rp.Dir.contDiff_directionalDerivative hu (m := 2) (by norm_num) _
  have hh := (hcutoff L hL hLplane _ hw U hU0 hU1 hU2).2
  intro x hx y hy
  apply (show _ ≤ CH*‖U‖*‖x-y‖^α by simpa only [id_eq] using hh x hx y hy).trans
  gcongr
theorem boundary_third_norm_schauder (hm : 3 ≤ m) (k : Fin m)
    {Ω K : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ K)
    {α ell Λ N μ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hμ : 0 < μ) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α, ‖A‖ ≤ N →
      (Rp.Hld.HolderMap.value A 0).PosDef →
      (∀ v : (EuclideanSpace ℝ (Fin m)), ell*‖v‖^2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (Rp.Hld.HolderMap.value A 0) v)) →
      (∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (Rp.Hld.HolderMap.value A 0) v) ≤ Λ*‖v‖^2) →
      (∀ x ∈ ball 0 (1/8), 0 ≤ x k → μ ≤ Rp.Hld.HolderMap.value A x k k) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 u →
      (∀ i, i ≠ k → ∀ x ∈ ball 0 (1/8), x k = 0 →
        Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1) x = 0) →
      ∀ F : Fin m → Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α, ∀ B V, 0 ≤ B → 0 ≤ V →
      (∀ i, ‖F i‖ ≤ B) →
      (∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ V) →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ V) →
      (∀ i, ∀ x ∈ ball 0 (1/8), 0 < x k →
        Rp.Sch.nondivergenceOperator (Rp.Hld.HolderMap.value A)
          (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1)) x = Rp.Hld.HolderMap.value (F i) x) →
      ∀ T : Rp.Hld.HolderMap K ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α,
      (∀ x : K, Rp.Hld.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) →
      (∀ x ∈ ball 0 δ, 0 ≤ x k →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ ε*‖T‖+D*(B+V)) ∧
      ∀ x ∈ ball 0 δ, 0 ≤ x k → ∀ y ∈ ball 0 δ, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
          (ε*‖T‖+D*(B+V))*‖x-y‖^α := by
  obtain ⟨r, hr, hrone, hrnear, δ, hδ, hlocal⟩ :=
    uniform_boundary_third_schauder hm k hα hα1 hell hΛ hN hμ (by norm_num : (0 : ℝ) < 1/8)
  have hrK : r*Real.sqrt Λ < (1/2 : ℝ)/2 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < Real.sqrt Λ+1)).mp hrnear
    nlinarith
  obtain ⟨CH, hCH, hcutoff⟩ := exists_third_directional_cutoff k hΩ hΩK hinclude
    hα.le hα1.le hr (Real.sqrt_nonneg Λ) hrK
  refine ⟨δ, hδ, ?_⟩
  intro ε hε
  obtain ⟨D₀, hD₀, hlocal⟩ := hlocal (ε/(CH+1)) (div_pos hε (by positivity))
  refine ⟨D₀+ε+1, by positivity, ?_⟩
  intro A hAn hA hlo hhi hdiag u hu hz F B V hB hV hFn hDu hD₂u he T hT
  obtain ⟨L, hLplane, hL, hLi, hestimate⟩ :=
    hlocal A hAn 0 (by simp) hA hlo hhi hdiag
  have hsmallK (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ ball 0 (1/8)) (hxk : 0 ≤ x k) : x ∈ K :=
    hinclude ⟨(closedBall_subset_closedBall (by norm_num)) (ball_subset_closedBall hx), hxk⟩
  have hcut (i : Fin m) : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fun z => Rp.Sch.radialCutoff (1/2) z *
          Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1) (0+L (r • z)))) x -
        fderiv ℝ (fderiv ℝ (fun z => Rp.Sch.radialCutoff (1/2) z *
          Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1) (0+L (r • z)))) y‖ ≤
            (CH*(V+‖T‖))*‖x-y‖^α := by
    simpa only [zero_add] using
      hcutoff L hL hLplane u (hu.of_le (by norm_num)) V hV T hT hDu hD₂u i
  have hbound (i) (hi : i ≠ k) (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ ball 0 (1/8)) (hxk : 0 ≤ x k) :
      |Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1) x| ≤ V := by
    have hh := (fderiv ℝ u x).le_opNorm (EuclideanSpace.single i 1)
    have hh' : |Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1) x| ≤ ‖fderiv ℝ u x‖ := by
      simpa only [Rp.Dir.directionalDerivative, Real.norm_eq_abs,
        PiLp.norm_single, abs_one, mul_one] using hh
    exact hh'.trans (hDu x (hsmallK x hx hxk))
  obtain ⟨hpoint, hholder⟩ := hestimate u hu hz F (CH*(V+‖T‖)) V B
    (by positivity) hV hB hFn hbound he (fun i _ => hcut i)
  have hbudget : ε/(CH+1)*(CH*(V+‖T‖))+D₀*(B+V) ≤ ε*‖T‖+(D₀+ε+1)*(B+V) := by
    have hc : CH/(CH+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hs : ε/(CH+1)*(CH*(V+‖T‖)) ≤ ε*(V+‖T‖) := by
      calc
        _ = (CH/(CH+1))*(ε*(V+‖T‖)) := by ring
        _ ≤ 1*(ε*(V+‖T‖)) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := one_mul _
    nlinarith
  constructor
  · intro x hx hxk
    exact (hpoint x hx hxk).trans hbudget
  · intro x hx hxk y hy hyk
    exact (hholder x hx hxk y hy hyk).trans
      (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (norm_nonneg _) α))
end Rp.Ell
end
end
section
open Set Metric
open scoped Topology ContDiff
noncomputable section
namespace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance returnBoundsFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance returnBoundsFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance returnBoundsSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance returnBoundsSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
public structure SchauderJetBoundsOn (u : E → ℝ) (S : Set E) (α M : ℝ) : Prop where
  value : ∀ x ∈ S, |u x| ≤ M
  first : ∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ M
  second : ∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M
  second_holder : ∀ x ∈ S, ∀ y ∈ S,
    ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ M*‖x-y‖^α
end Rp.Dir
end
end
section
open InnerProductSpace
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem pullbackEllipticOperator_uniform_bounds (J D A : E →L[ℝ] E)
    (hinv : J.comp D = ContinuousLinearMap.id ℝ E)
    {C ell Λ : ℝ} (hC : 0 < C) (hJ : ‖J‖ ≤ C) (hD : ‖D‖ ≤ C)
    (hell : 0 ≤ ell) (hΛ : 0 ≤ Λ)
    (hlo : ∀ v : E, ell * ‖v‖^2 ≤ inner ℝ v (A v))
    (hhi : ∀ v : E, inner ℝ v (A v) ≤ Λ * ‖v‖^2) (v : E) :
    (ell / C^2) * ‖v‖^2 ≤ inner ℝ v (pullbackEllipticOperator J A v) ∧
      inner ℝ v (pullbackEllipticOperator J A v) ≤ (Λ * C^2) * ‖v‖^2 := by
  have hadj : D.adjoint.comp J.adjoint = ContinuousLinearMap.id ℝ E := by
    rw [← ContinuousLinearMap.adjoint_comp, hinv, ContinuousLinearMap.adjoint_id]
  have hnormlo : ‖v‖ ≤ C * ‖J.adjoint v‖ := by
    have he : D.adjoint (J.adjoint v) = v :=
      congrArg (fun T : E →L[ℝ] E => T v) hadj
    calc
      _ = ‖D.adjoint (J.adjoint v)‖ := congrArg norm he.symm
      _ ≤ ‖D.adjoint‖ * ‖J.adjoint v‖ := D.adjoint.le_opNorm _
      _ ≤ C * ‖J.adjoint v‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; gcongr
  have hnormhi : ‖J.adjoint v‖ ≤ C * ‖v‖ := by
    apply (J.adjoint.le_opNorm v).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right hJ (norm_nonneg v)
  have hslo : ‖v‖^2 ≤ C^2 * ‖J.adjoint v‖^2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg v) hnormlo]
  have hshi : ‖J.adjoint v‖^2 ≤ C^2 * ‖v‖^2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg (J.adjoint v)) hnormhi]
  rw [pullbackEllipticOperator_form]
  constructor
  · calc
      _ = (ell * ‖v‖^2) / C^2 := by ring
      _ ≤ ell * ‖J.adjoint v‖^2 := by
        apply (div_le_iff₀ (sq_pos_of_pos hC)).mpr
        nlinarith [mul_le_mul_of_nonneg_left hslo hell]
      _ ≤ _ := hlo _
  · exact (hhi _).trans ((mul_le_mul_of_nonneg_left hshi hΛ).trans_eq (by ring))
end Rp.Ell
end
end
section
open Set Metric InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Dir
open Rp.Ell Rp.Sch Rp.Hld
variable {m : ℕ}
theorem chart_matrix_ellipticity (J D A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (hinv : J.comp D = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
    (hA : A.toLinearMap.IsSymmetric) {C ell Λ : ℝ}
    (hC : 0 < C) (hJ : ‖J‖ ≤ C) (hD : ‖D‖ ≤ C)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlo : ∀ v : (EuclideanSpace ℝ (Fin m)), ell * ‖v‖^2 ≤ inner ℝ v (A v))
    (hhi : ∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v (A v) ≤ Λ * ‖v‖^2) :
    (Rp.Sch.euclideanCoefficientMatrix (Rp.Ell.pullbackEllipticOperator J A)).PosDef ∧
      (∀ v : (EuclideanSpace ℝ (Fin m)), (ell / C^2) * ‖v‖^2 ≤ inner ℝ v
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Rp.Sch.euclideanCoefficientMatrix (Rp.Ell.pullbackEllipticOperator J A)) v)) ∧
      (∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Rp.Sch.euclideanCoefficientMatrix (Rp.Ell.pullbackEllipticOperator J A)) v) ≤
          (Λ * C^2) * ‖v‖^2) := by
  have hs := Rp.Sch.pullback_coefficient_isSymmetric J A hA
  have hb := Rp.Ell.pullbackEllipticOperator_uniform_bounds J D A hinv hC hJ hD hell.le hΛ hlo hhi
  have hp : (Rp.Sch.euclideanCoefficientMatrix (Rp.Ell.pullbackEllipticOperator J A)).PosDef := by
    apply Rp.Sch.euclideanCoefficientMatrix_posDef _ hs
    intro v hv
    rw [real_inner_comm]
    exact (mul_pos (div_pos hell (sq_pos_of_pos hC))
      (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hb v).1
  refine ⟨hp, ?_, ?_⟩
  · intro v
    rw [Rp.Sch.toEuclideanCLM_euclideanCoefficientMatrix _ hs]
    exact (hb v).1
  · intro v
    rw [Rp.Sch.toEuclideanCLM_euclideanCoefficientMatrix _ hs]
    exact (hb v).2
theorem SchauderJetBoundsOn.mono_set {u : (EuclideanSpace ℝ (Fin m)) → ℝ} {S T : Set (EuclideanSpace ℝ (Fin m))} {α M : ℝ}
    (h : SchauderJetBoundsOn u S α M) (hTS : T ⊆ S) :
    SchauderJetBoundsOn u T α M :=
  ⟨fun x hx => h.value x (hTS hx), fun x hx => h.first x (hTS hx),
    fun x hx => h.second x (hTS hx),
    fun x hx y hy => h.second_holder x (hTS hx) y (hTS hy)⟩
end Rp.Dir
end
end
section
noncomputable section
namespace Rp.Dir
open Rp.Ell InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
theorem isometryConjugate_adjoint (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    (isometryConjugate e A).adjoint = isometryConjugate e A.adjoint := by
  ext v
  apply ext_inner_right ℝ
  intro w
  calc
    inner ℝ ((isometryConjugate e A).adjoint v) w = inner ℝ v (isometryConjugate e A w) :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = inner ℝ (e v) (A (e w)) := by
      rw [← e.inner_map_map]
      simp only [isometryConjugate_apply, LinearIsometryEquiv.apply_symm_apply]
    _ = inner ℝ (A.adjoint (e v)) (e w) := (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = inner ℝ (isometryConjugate e A.adjoint v) w := (inner_isometryConjugate e A.adjoint v w).symm
theorem isometryConjugate_pullback (e : E ≃ₗᵢ[ℝ] F) (J A : F →L[ℝ] F) :
    isometryConjugate e (Rp.Ell.pullbackEllipticOperator J A) =
      Rp.Ell.pullbackEllipticOperator (isometryConjugate e J) (isometryConjugate e A) := by
  unfold Rp.Ell.pullbackEllipticOperator
  rw [isometryConjugate_adjoint]
  ext v
  simp only [ContinuousLinearMap.comp_apply, isometryConjugate_apply,
    LinearIsometryEquiv.apply_symm_apply]
end Rp.Dir
end
end
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace Rp.Ell
open Rp.Hld
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance sourceChartEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance sourceChartEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance sourceChartSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceChartSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem exists_holder_on_of_bounds {S : Set E} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (f : S → F) (hf : Continuous f)
    (hn : ∀ x, ‖f x‖ ≤ M) (hh : ∀ x y, ‖f x-f y‖ ≤ M*dist x y^α) :
    ∃ H : Rp.Hld.HolderMap S F α, (∀ x, Rp.Hld.HolderMap.value H x = f x) ∧ ‖H‖ ≤ M := by
  let b : S →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hn
  refine ⟨Rp.Hld.HolderMap.ofBounded hα b hh, fun _ => rfl, ?_⟩
  exact (Rp.Hld.HolderMap.norm_ofBounded_le hα b hM hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hf hM hn) le_rfl)
theorem exists_chart_holder_fields_on
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S K : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hGK : MapsTo G S K)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (A : E → E →L[ℝ] E)
      (a : Rp.Hld.HolderMap K (E →L[ℝ] E) α),
      (∀ x : K, Rp.Hld.HolderMap.value a x = A x) →
      ∃ (B : Rp.Hld.HolderMap S (E →L[ℝ] E) α) (V : Rp.Hld.HolderMap S E α),
        ‖B‖ ≤ C*‖a‖ ∧ ‖V‖ ≤ C*‖a‖ ∧
        (∀ x : S, Rp.Hld.HolderMap.value B x =
          pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))) ∧
        (∀ x : S, Rp.Hld.HolderMap.value V x = inverseChartDrift A G P x) := by
  obtain ⟨C₁,hC₁,hprincipal⟩ := exists_chart_coefficient_holder_constant G P
    (hG.of_le (by norm_num)) hP hS hSc hdiam hα hα1
  obtain ⟨C₂,hC₂,hdrift⟩ := exists_inverseChartDrift_holder_constant G P
    hG hP hS hSc hdiam hα hα1
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro A a ha
  have hn (x) (hx : x ∈ S) : ‖A (G x)‖ ≤ ‖a‖ := by
    rw [← ha ⟨G x,hGK hx⟩]; exact Rp.Hld.HolderMap.norm_value_le a _
  have hh (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      ‖A (G x)-A (G y)‖ ≤ ‖a‖*‖G x-G y‖^α := by
    rw [← ha ⟨G x,hGK hx⟩, ← ha ⟨G y,hGK hy⟩]
    simpa only [Subtype.dist_eq, dist_eq_norm] using Rp.Hld.HolderMap.norm_sub_le a ⟨G x,hGK hx⟩ ⟨G y,hGK hy⟩
  obtain ⟨hBn,hBh⟩ := hprincipal A ‖a‖ (norm_nonneg a) hn hh
  obtain ⟨hVn,hVh⟩ := hdrift A ‖a‖ (norm_nonneg a) hn hh
  let J : S → E →L[ℝ] E := fun x => fderiv ℝ P (G x)
  have hJ : Continuous J := (hP.continuous_fderiv (by norm_num)).comp
    (hG.continuous.comp continuous_subtype_val)
  have hAg : Continuous (fun x : S => A (G x)) := by
    have hi : Continuous (fun x : S => (⟨G x,hGK x.property⟩ : K)) := by fun_prop
    exact ((Rp.Hld.HolderMap.value a).continuous.comp hi).congr
      (fun x => ha ⟨G x,hGK x.property⟩)
  have hB : Continuous (fun x : S => pullbackEllipticOperator (J x) (A (G x))) :=
    hJ.clm_comp (hAg.clm_comp (ContinuousLinearMap.adjoint.continuous.comp hJ))
  have hH : Continuous (fun x : S => fderiv ℝ (fderiv ℝ G) x) :=
    (((hG.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).continuous).comp continuous_subtype_val
  have hV : Continuous (fun x : S => inverseChartDrift A G P x) := by
    apply hJ.clm_apply
    apply continuous_finsetSum
    intro i _
    exact (hH.clm_apply (hB.clm_apply continuous_const)).clm_apply continuous_const
  obtain ⟨B,hBval,hBnorm⟩ := exists_holder_on_of_bounds hα (mul_nonneg hC₁.le (norm_nonneg a))
    _ hB (fun x => hBn x x.property) (by
      intro x y
      simpa only [Subtype.dist_eq, dist_eq_norm] using hBh x x.property y y.property)
  obtain ⟨V,hVval,hVnorm⟩ := exists_holder_on_of_bounds hα (mul_nonneg hC₂.le (norm_nonneg a))
    _ hV (fun x => hVn x x.property) (by
      intro x y
      simpa only [Subtype.dist_eq, dist_eq_norm] using hVh x x.property y y.property)
  exact ⟨B,V,hBnorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg a)),
    hVnorm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg a)),hBval,hVval⟩
end Rp.Ell
end
end
section
noncomputable section
open Set
open scoped Matrix.Norms.Elementwise
namespace Rp.Ell
open Rp.Hld Rp.Dir Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}
theorem exists_global_chart_matrix
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S K : Set E} (hne : S.Nonempty) (hS : IsCompact S) (hconv : Convex ℝ S)
    (hGK : MapsTo G S K) (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (A : E → E →L[ℝ] E) (a : Rp.Hld.HolderMap K (E →L[ℝ] E) α),
      (∀ x : K, Rp.Hld.HolderMap.value a x = A x) →
      ∃ B : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
        ‖B‖ ≤ C*‖a‖ ∧ ∀ x, e x ∈ S → Rp.Hld.HolderMap.value B x =
          Rp.Sch.euclideanCoefficientMatrix (Rp.Dir.isometryConjugate e
            (pullbackEllipticOperator (fderiv ℝ P (G (e x))) (A (G (e x))))) := by
  obtain ⟨C,hC,hfield⟩ := exists_chart_holder_fields_on G P hG hP hS hconv hGK hdiam hα hα1
  refine ⟨C,hC,?_⟩
  intro A a ha
  obtain ⟨b,_,hbn,_,hb,_⟩ := hfield A a ha
  let T := e ⁻¹' S
  let ι : T → S := fun x => ⟨e x,x.property⟩
  have hι : Continuous ι := by fun_prop
  let f : T → Matrix (Fin m) (Fin m) ℝ := fun x =>
    Rp.Sch.euclideanCoefficientMatrix (Rp.Dir.isometryConjugate e (Rp.Hld.HolderMap.value b (ι x)))
  have hf : Continuous f := by
    apply Rp.Sch.euclideanCoefficientMatrixCLM.continuous.comp
    exact continuous_const.clm_comp (((Rp.Hld.HolderMap.value b).continuous.comp hι).clm_comp continuous_const)
  have hn (x : T) : ‖f x‖ ≤ ‖b‖ := by
    apply (Rp.Sch.norm_euclideanCoefficientMatrix_le _).trans
    rw [Rp.Dir.norm_isometryConjugate]
    exact Rp.Hld.HolderMap.norm_value_le b _
  have hh (x y : T) : ‖f x-f y‖ ≤ ‖b‖*dist x y^α := by
    change ‖Rp.Sch.euclideanCoefficientMatrix _-Rp.Sch.euclideanCoefficientMatrix _‖ ≤ _
    rw [← map_sub]
    apply (Rp.Sch.norm_euclideanCoefficientMatrix_le _).trans
    rw [← Rp.Dir.isometryConjugate_sub,Rp.Dir.norm_isometryConjugate]
    simpa only [ι, Subtype.dist_eq, e.isometry.dist_eq] using Rp.Hld.HolderMap.norm_sub_le b (ι x) (ι y)
  have hTne : T.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨e.symm x,by simpa only [T,mem_preimage,e.apply_symm_apply] using hx⟩
  have hTc : IsComplete T := (hS.isClosed.preimage e.continuous).isComplete
  have hTconv : Convex ℝ T := hconv.linear_preimage e.toLinearEquiv.toLinearMap
  obtain ⟨B,hB,hBn⟩ := exists_convex_holder_extension_of_bounds hTne hTc hTconv hα
    (norm_nonneg b) f hf hn hh
  refine ⟨B,hBn.trans hbn,?_⟩
  intro x hx
  exact (hB ⟨x,hx⟩).trans (congrArg (fun D => Rp.Sch.euclideanCoefficientMatrix (Rp.Dir.isometryConjugate e D))
    (hb (ι ⟨x,hx⟩)))
end Rp.Ell
end
end
section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace Rp.Ell
open Rp.Hld Rp.Dir Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}
theorem chart_conjugate_ellipticity (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (J D A : E →L[ℝ] E)
    (hinv : J.comp D = ContinuousLinearMap.id ℝ E)
    (hA : A.toLinearMap.IsSymmetric) {M ell Λ : ℝ}
    (hM : 0 < M) (hJ : ‖J‖ ≤ M) (hD : ‖D‖ ≤ M) (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlo : ∀ v, ell*‖v‖^2 ≤ inner ℝ v (A v))
    (hhi : ∀ v, inner ℝ v (A v) ≤ Λ*‖v‖^2) :
    let B := Rp.Sch.euclideanCoefficientMatrix (Rp.Dir.isometryConjugate e (pullbackEllipticOperator J A))
    B.PosDef ∧
      (∀ v : (EuclideanSpace ℝ (Fin m)), (ell/M^2)*‖v‖^2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) B v)) ∧
      (∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) B v) ≤ (Λ*M^2)*‖v‖^2) ∧
      (∀ k : Fin m, ell/M^2 ≤ B k k) := by
  dsimp only
  rw [Rp.Dir.isometryConjugate_pullback]
  have hi : (Rp.Dir.isometryConjugate e J).comp (Rp.Dir.isometryConjugate e D) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [Rp.Dir.isometryConjugate_comp,hinv]
    ext v
    simp only [Rp.Dir.isometryConjugate_apply,ContinuousLinearMap.id_apply,e.symm_apply_apply]
  have hl (v : (EuclideanSpace ℝ (Fin m))) : ell*‖v‖^2 ≤ inner ℝ v (Rp.Dir.isometryConjugate e A v) := by
    rw [real_inner_comm,Rp.Dir.inner_isometryConjugate,real_inner_comm]
    simpa only [e.norm_map] using hlo (e v)
  have hh (v : (EuclideanSpace ℝ (Fin m))) : inner ℝ v (Rp.Dir.isometryConjugate e A v) ≤ Λ*‖v‖^2 := by
    rw [real_inner_comm,Rp.Dir.inner_isometryConjugate,real_inner_comm]
    simpa only [e.norm_map] using hhi (e v)
  obtain ⟨hp,hlo',hhi'⟩ := Rp.Dir.chart_matrix_ellipticity (Rp.Dir.isometryConjugate e J)
    (Rp.Dir.isometryConjugate e D) (Rp.Dir.isometryConjugate e A) hi (Rp.Dir.isometryConjugate_isSymmetric e A hA)
    hM (by simpa only [Rp.Dir.norm_isometryConjugate] using hJ)
    (by simpa only [Rp.Dir.norm_isometryConjugate] using hD) hell hΛ hl hh
  refine ⟨hp,hlo',hhi',?_⟩
  intro k
  have hs := Rp.Sch.pullback_coefficient_isSymmetric (Rp.Dir.isometryConjugate e J) (Rp.Dir.isometryConjugate e A)
    (Rp.Dir.isometryConjugate_isSymmetric e A hA)
  have h := hlo' (EuclideanSpace.single k 1)
  rw [Rp.Sch.toEuclideanCLM_euclideanCoefficientMatrix _ hs] at h
  change ell/M^2 ≤ inner ℝ
    (pullbackEllipticOperator (Rp.Dir.isometryConjugate e J) (Rp.Dir.isometryConjugate e A)
      (EuclideanSpace.single k 1)) (EuclideanSpace.single k 1)
  rw [real_inner_comm]
  simpa only [PiLp.norm_single,norm_one,one_pow,mul_one] using h
theorem exists_global_elliptic_chart_matrix
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S K : Set E} (hne : S.Nonempty) (hS : IsCompact S) (hconv : Convex ℝ S)
    (hGK : MapsTo G S K) (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hinv : ∀ x ∈ S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    {α ell Λ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hell : 0 < ell) (hΛ : 0 ≤ Λ) :
    ∃ C M, 0 < C ∧ 0 < M ∧ ∀ (A : E → E →L[ℝ] E) (a : Rp.Hld.HolderMap K (E →L[ℝ] E) α),
      (∀ x : K, Rp.Hld.HolderMap.value a x = A x) →
      (∀ x ∈ K, (A x).toLinearMap.IsSymmetric) →
      (∀ x ∈ K, ∀ v, ell*‖v‖^2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ K, ∀ v, inner ℝ v (A x v) ≤ Λ*‖v‖^2) →
      ∃ B : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
        ‖B‖ ≤ C*‖a‖ ∧
        (∀ x, e x ∈ S → Rp.Hld.HolderMap.value B x = Rp.Sch.euclideanCoefficientMatrix
          (Rp.Dir.isometryConjugate e (pullbackEllipticOperator (fderiv ℝ P (G (e x))) (A (G (e x)))))) ∧
        ∀ x, e x ∈ S → (Rp.Hld.HolderMap.value B x).PosDef ∧
          (∀ v : (EuclideanSpace ℝ (Fin m)), (ell/M^2)*‖v‖^2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (Rp.Hld.HolderMap.value B x) v)) ∧
          (∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (Rp.Hld.HolderMap.value B x) v) ≤ (Λ*M^2)*‖v‖^2) ∧
          (∀ k : Fin m, ell/M^2 ≤ Rp.Hld.HolderMap.value B x k k) := by
  obtain ⟨C,hC,hfield⟩ := exists_global_chart_matrix e G P hG hP hne hS hconv hGK hdiam hα hα1
  obtain ⟨M₀,hM₀⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₁,hM₁⟩ := hS.exists_bound_of_continuousOn
    (((hP.continuous_fderiv (by norm_num)).comp hG.continuous).continuousOn)
  let M := max 1 (max M₀ M₁)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hD x (hx : x ∈ S) : ‖fderiv ℝ G x‖ ≤ M :=
    (hM₀ x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hJ x (hx : x ∈ S) : ‖fderiv ℝ P (G x)‖ ≤ M :=
    (hM₁ x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,M,hC,hM,?_⟩
  intro A a ha hs hl hh
  obtain ⟨B,hBn,hB⟩ := hfield A a ha
  refine ⟨B,hBn,hB,?_⟩
  intro x hx
  rw [hB x hx]
  have hi : (fderiv ℝ P (G (e x))).comp (fderiv ℝ G (e x)) = ContinuousLinearMap.id ℝ E :=
    clm_left_inverse_comm _ _ (inverse_jacobian_of_local_right_inverse
      (hP.differentiable (by norm_num) _) (hG.differentiable (by norm_num) _) (hinv (e x) hx))
  exact chart_conjugate_ellipticity e _ _ _ hi (hs _ (hGK hx)) hM (hJ _ hx) (hD _ hx)
    hell hΛ (hl _ (hGK hx)) (hh _ (hGK hx))
end Rp.Ell
end
end
section
noncomputable section
open Set
namespace Rp.Ell
open Rp.Hld
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω K S : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance sourceFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance sourceFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance sourceSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceFieldGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance sourceFieldSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance sourceFieldSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceFieldSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
theorem exists_chart_commutator_holder_interior (U : Rp.Hld.C2Holder (F := ℝ) hΩK α)
    (hΩ : IsOpen Ω) (hS : IsOpen S) (hconv : Convex ℝ S)
    {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (A J : Rp.Hld.HolderMap (closure S) (E →L[ℝ] E) α)
    (T₂ : Rp.Hld.HolderMap (closure S) (E →L[ℝ] E →L[ℝ] E) α)
    (a : E → E →L[ℝ] E) (T : E → E)
    (hA : ∀ x, ∀ hx : x ∈ S, Rp.Hld.HolderMap.value A ⟨x, subset_closure hx⟩ = a (G x))
    (hJ : ∀ x : closure S, Rp.Hld.HolderMap.value J x = fderiv ℝ T (G x))
    (hT₂ : ∀ x : closure S, Rp.Hld.HolderMap.value T₂ x = fderiv ℝ (fderiv ℝ T) (G x)) :
    ∃ R : Rp.Hld.HolderMap (closure S) ℝ α,
      (∀ x : E, ∀ hx : x ∈ S,
        Rp.Hld.HolderMap.value R ⟨x, subset_closure hx⟩ =
          fieldCommutator a (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value U)) T (G x)) ∧
      ‖R‖ ≤ Module.finrank ℝ E *
        (8 * (max 1 (L^α) * ‖U‖) * ‖A‖ * ‖J‖ +
          4 * (max 1 L * ‖U‖) * ‖A‖ * ‖T₂‖) := by
  obtain ⟨D, hD, hnD⟩ := U.exists_chart_first_holder hS hconv hG hGK hGΩ
    hL hDG hα hα1 hdiam
  have hLip : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖G x-G y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hG.differentiable one_ne_zero z) hDG hconv.closure hy hx
  obtain ⟨H, hH, hnH⟩ := U.exists_chart_second_holder hG.continuous hGK hL hLip hα
  refine ⟨holderFieldCommutator hα D H A J T₂, ?_, ?_⟩
  · intro x hx
    rw [value_holderFieldCommutator]
    have hj := U.genuine_derivatives hΩ (hGΩ hx)
    simp only [hD, hH, hA x hx, hJ, hT₂, fieldCommutator, hj.1, hj.2]
  · apply (holderFieldCommutator_norm_le hα D H A J T₂).trans
    gcongr
end Rp.Ell
end
end
section
noncomputable section
open Set
namespace Rp.Ell
open Rp.Hld
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}
local instance chartDriftSourceFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance chartDriftSourceFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance chartDriftSourceSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance chartDriftSourceSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance chartDriftSourceEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance chartDriftSourceEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance chartDriftSourceEndSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance chartDriftSourceEndSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
public def holderChartDirectionalDrift (hα : 0 ≤ α)
    (D : Rp.Hld.HolderMap X (E →L[ℝ] ℝ) α) (H : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : Rp.Hld.HolderMap X (E →L[ℝ] E) α) (K : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (V : Rp.Hld.HolderMap X E α) (e : E) : Rp.Hld.HolderMap X ℝ α :=
  Rp.Hld.HolderMap.action hα (Rp.Hld.HolderMap.action hα H (Rp.Hld.HolderMap.action hα J V)) (holderEvaluate J e) +
  Rp.Hld.HolderMap.action hα D (holderEvaluate (Rp.Hld.HolderMap.action hα K V) e)
omit [FiniteDimensional ℝ E] in
theorem value_holderChartDirectionalDrift (hα : 0 ≤ α)
    (D : Rp.Hld.HolderMap X (E →L[ℝ] ℝ) α) (H : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : Rp.Hld.HolderMap X (E →L[ℝ] E) α) (K : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (V : Rp.Hld.HolderMap X E α) (e : E) (x : X) :
    Rp.Hld.HolderMap.value (holderChartDirectionalDrift hα D H J K V e) x =
      Rp.Hld.HolderMap.value H x (Rp.Hld.HolderMap.value J x (Rp.Hld.HolderMap.value V x)) (Rp.Hld.HolderMap.value J x e) +
      Rp.Hld.HolderMap.value D x (Rp.Hld.HolderMap.value K x (Rp.Hld.HolderMap.value V x) e) := rfl
omit [FiniteDimensional ℝ E] in
theorem holderChartDirectionalDrift_norm_le (hα : 0 ≤ α)
    (D : Rp.Hld.HolderMap X (E →L[ℝ] ℝ) α) (H : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : Rp.Hld.HolderMap X (E →L[ℝ] E) α) (K : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (V : Rp.Hld.HolderMap X E α) {e : E} (he : ‖e‖ ≤ 1) :
    ‖holderChartDirectionalDrift hα D H J K V e‖ ≤
      8 * ‖H‖ * ‖J‖^2 * ‖V‖ + 4 * ‖D‖ * ‖K‖ * ‖V‖ := by
  unfold holderChartDirectionalDrift
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (Rp.Hld.HolderMap.norm_action_le hα _ _).trans
    calc
      _ ≤ 2 * (2 * ‖H‖ * (2 * ‖J‖ * ‖V‖)) * ‖J‖ := by
        gcongr
        · exact (Rp.Hld.HolderMap.norm_action_le hα _ _).trans
            (mul_le_mul_of_nonneg_left (Rp.Hld.HolderMap.norm_action_le hα J V) (by positivity))
        · exact holderEvaluate_norm_le J he
      _ = _ := by ring
  · apply (Rp.Hld.HolderMap.norm_action_le hα _ _).trans
    calc
      _ ≤ 2 * ‖D‖ * (2 * ‖K‖ * ‖V‖) := by
        gcongr
        exact (holderEvaluate_norm_le _ he).trans (Rp.Hld.HolderMap.norm_action_le hα K V)
      _ = _ := by ring
omit [FiniteDimensional ℝ E] in
theorem chart_directional_drift_formula {u : E → ℝ} {G : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (G x)) (hG : ContDiffAt ℝ 2 G x) (e v : E) :
    fderiv ℝ (fun z => fderiv ℝ (fun y => u (G y)) z e) x v =
      fderiv ℝ (fderiv ℝ u) (G x) (fderiv ℝ G x v) (fderiv ℝ G x e) +
      fderiv ℝ u (G x) (fderiv ℝ (fderiv ℝ G) x v e) := by
  have hh : ContDiffAt ℝ 2 (fun y => u (G y)) x := hu.comp x hG
  have hd := ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const e x)
  rw [hd.fderiv]
  simpa using
    second_fderiv_comp hu hG v e
omit [FiniteDimensional ℝ E] in
theorem exists_chart_directional_drift_holder_interior {Ω K₀ S : Set E} {hΩK : Ω ⊆ K₀}
    (U : Rp.Hld.C2Holder (F := ℝ) hΩK α) (hΩ : IsOpen Ω) (hS : IsOpen S) (hconv : Convex ℝ S)
    {G : E → E} (hG : ContDiff ℝ 2 G)
    (hGK : MapsTo G (closure S) K₀) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (J : Rp.Hld.HolderMap (closure S) (E →L[ℝ] E) α)
    (K : Rp.Hld.HolderMap (closure S) (E →L[ℝ] E →L[ℝ] E) α)
    (V : Rp.Hld.HolderMap (closure S) E α) (v : E → E)
    (hJ : ∀ x : closure S, Rp.Hld.HolderMap.value J x = fderiv ℝ G x)
    (hK : ∀ x : closure S, Rp.Hld.HolderMap.value K x = fderiv ℝ (fderiv ℝ G) x)
    (hV : ∀ x, ∀ hx : x ∈ S, Rp.Hld.HolderMap.value V ⟨x, subset_closure hx⟩ = v x)
    {e : E} (he : ‖e‖ ≤ 1) :
    ∃ R : Rp.Hld.HolderMap (closure S) ℝ α,
      (∀ x : E, ∀ hx : x ∈ S, Rp.Hld.HolderMap.value R ⟨x, subset_closure hx⟩ =
        fderiv ℝ (fun z => fderiv ℝ (fun y => Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value U) (G y)) z e) x (v x)) ∧
      ‖R‖ ≤ 8 * (max 1 (L^α) * ‖U‖) * ‖J‖^2 * ‖V‖ +
        4 * (max 1 L * ‖U‖) * ‖K‖ * ‖V‖ := by
  obtain ⟨D, hD, hnD⟩ := U.exists_chart_first_holder hS hconv (hG.of_le (by norm_num))
    hGK hGΩ hL hDG hα hα1 hdiam
  have hLip : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖G x-G y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hG.differentiable (by norm_num) z) hDG hconv.closure hy hx
  obtain ⟨H, hH, hnH⟩ := U.exists_chart_second_holder hG.continuous hGK hL hLip hα
  refine ⟨holderChartDirectionalDrift hα D H J K V e, ?_, ?_⟩
  · intro x hx
    have hu := (Rp.Hld.C2Holder.contDiffOn_value hΩ U).contDiffAt (hΩ.mem_nhds (hGΩ hx))
    rw [value_holderChartDirectionalDrift, chart_directional_drift_formula hu hG.contDiffAt]
    have hj := U.genuine_derivatives hΩ (hGΩ hx)
    simp only [hD, hH, hJ, hK, hV x hx, hj.1, hj.2]
  · apply (holderChartDirectionalDrift_norm_le hα D H J K V he).trans
    gcongr
end Rp.Ell
end
end
section
noncomputable section
open Filter Set
open scoped Topology
namespace Rp.Ell
open Rp.Dir Rp.Quat
theorem fieldDerivative_congr_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ} {T R : E → E} {x : E}
    (hu : u =ᶠ[𝓝 x] v) (hT : T =ᶠ[𝓝 x] R) :
    fieldDerivative u T =ᶠ[𝓝 x] fieldDerivative v R := by
  filter_upwards [hu.fderiv (𝕜 := ℝ), hT] with y hy hz
  simp only [fieldDerivative, hy, hz]
theorem log_equation_fieldDerivative_eq_at {n : ℕ}
    {u f : Rp.Dir.CoordinateSpace n 4 → ℝ} {T : Rp.Dir.CoordinateSpace n 4 → Rp.Dir.CoordinateSpace n 4}
    {x : Rp.Dir.CoordinateSpace n 4} (hu : ContDiffAt ℝ 3 u x) (hT : ContDiffAt ℝ 2 T x)
    (hf : DifferentiableAt ℝ f x)
    (heq : (fun y => Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y)) =ᶠ[𝓝 x] f) :
    ellipticTrace (fun y => Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y))
      (fieldDerivative u T) x = fderiv ℝ f x (T x) / f x +
        fieldCommutator (fun y => Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y)) u T x := by
  obtain ⟨v, hv, hvu⟩ := Rp.Dir.exists_contDiff_extension_near_point hu
  obtain ⟨R, hR, hRT⟩ := exists_contDiff_extension_near_compact
    (K := {x}) isCompact_singleton (fun y hy => by simpa using (mem_singleton_iff.mp hy) ▸ hT)
  have hRT := hRT x (mem_singleton x)
  have hHv := Rp.Dir.quaternionHessian_congr_germ Rp.Quat.fourSlots hvu
  have hveq : (fun y => Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots v y)) =ᶠ[𝓝 x] f := by
    filter_upwards [hvu.eventuallyEq_nhds, heq] with y hy hz
    rwa [Rp.Dir.quaternionHessian_congr_germ Rp.Quat.fourSlots hy]
  have h := log_equation_fieldDerivative_eq hv hR hf hveq
  rw [ellipticTrace_congr_germ _ (fieldDerivative_congr_germ hvu hRT)] at h
  have hD := hvu.fderiv_eq (𝕜 := ℝ)
  have hDD := (hvu.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  have hDT := hRT.fderiv_eq (𝕜 := ℝ)
  have hDDT := (hRT.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  simpa only [ellipticTrace, fieldCommutator, hHv, hD, hDD, hDT, hDDT, hRT.eq_of_nhds] using h
theorem chart_field_comp_germ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {G P : E → E} {u : E → ℝ} {y : E} (e : E)
    (hG : Differentiable ℝ G) (hu : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ u (G z))
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 y] id) :
    (fun z => fieldDerivative u (chartTangentField G P e) (G z)) =ᶠ[𝓝 y]
      (fun z => fderiv ℝ (fun q => u (G q)) z e) := by
  filter_upwards [hu, hinv] with z hz hi
  have hd : fderiv ℝ (fun q => u (G q)) z =
      (fderiv ℝ u (G z)).comp (fderiv ℝ G z) :=
    (hz.hasFDerivAt.comp z (hG z).hasFDerivAt).fderiv
  simp only [hd, fieldDerivative, chartTangentField, hi, id_eq, ContinuousLinearMap.comp_apply]
theorem log_equation_chart_tangent {n : ℕ}
    {u f : Rp.Dir.CoordinateSpace n 4 → ℝ} {G P : Rp.Dir.CoordinateSpace n 4 → Rp.Dir.CoordinateSpace n 4}
    (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P) (e y : Rp.Dir.CoordinateSpace n 4)
    (hu : ContDiffAt ℝ 3 u (G y)) (hf : DifferentiableAt ℝ f (G y))
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 y] id)
    (heq : (fun z => Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u z)) =ᶠ[𝓝 (G y)] f) :
    let A := fun z => Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u z)
    let w := fun z => fderiv ℝ (fun q => u (G q)) z e
    ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z))) w y =
      fderiv ℝ f (G y) (fderiv ℝ G y e) / f (G y) +
      fieldCommutator A u (chartTangentField G P e) (G y) +
      fderiv ℝ w y (inverseChartDrift A G P y) := by
  dsimp only
  let T := chartTangentField G P e
  let A := fun z => Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u z)
  have hT : ContDiff ℝ 2 T := contDiff_chartTangentField hG hP e
  have hW : ContDiffAt ℝ 2 (fieldDerivative u T) (G y) :=
    (hu.fderiv_right (by norm_num)).clm_apply hT.contDiffAt
  have hUn : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ u (G z) := by
    have hn : ∀ᶠ z in 𝓝 (G y), ContDiffAt ℝ 3 u z := hu.eventually (by norm_num)
    filter_upwards [hG.continuous.continuousAt.tendsto.eventually hn] with z hz
    exact hz.differentiableAt (by norm_num)
  have hw := chart_field_comp_germ e (hG.differentiable (by norm_num)) hUn hinv
  have hchange := ellipticTrace_inverse_chart_with_drift A
    (hP.differentiable (by norm_num) (G y)) (hG.of_le (by norm_num)).contDiffAt hW hinv
  rw [ellipticTrace_congr_germ _ hw, hw.fderiv_eq (𝕜 := ℝ)] at hchange
  rw [log_equation_fieldDerivative_eq_at hu hT.contDiffAt hf heq] at hchange
  have hTy : T (G y) = fderiv ℝ G y e := by
    simp only [T, chartTangentField, hinv.eq_of_nhds, id_eq]
  simpa only [hTy, T, A] using hchange
end Rp.Ell
end
end
section
noncomputable section
open Set
namespace Rp.Ell
open Rp.Hld
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}
local instance boundaryTraceHolderFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance boundaryTraceHolderFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance boundaryTraceHolderSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance boundaryTraceHolderSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance boundaryTraceHolderEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance boundaryTraceHolderEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
public def holderEllipticTrace (hα : 0 ≤ α) (A : Rp.Hld.HolderMap X (E →L[ℝ] E) α)
    (H : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) : Rp.Hld.HolderMap X ℝ α :=
  ∑ i, holderEvaluate (Rp.Hld.HolderMap.action hα H
    (holderEvaluate A (stdOrthonormalBasis ℝ E i))) (stdOrthonormalBasis ℝ E i)
theorem value_holderEllipticTrace (hα : 0 ≤ α) (A : Rp.Hld.HolderMap X (E →L[ℝ] E) α)
    (H : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) (x : X) :
    Rp.Hld.HolderMap.value (holderEllipticTrace hα A H) x =
      ∑ i, Rp.Hld.HolderMap.value H x (Rp.Hld.HolderMap.value A x (stdOrthonormalBasis ℝ E i))
        (stdOrthonormalBasis ℝ E i) := by
  change Rp.Hld.HolderMap.valueCLM (holderEllipticTrace hα A H) x = _
  simp [holderEllipticTrace, map_sum]
theorem holderEllipticTrace_norm_le (hα : 0 ≤ α) (A : Rp.Hld.HolderMap X (E →L[ℝ] E) α)
    (H : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) :
    ‖holderEllipticTrace hα A H‖ ≤ (Module.finrank ℝ E : ℝ) * (2 * ‖H‖ * ‖A‖) := by
  unfold holderEllipticTrace
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E), 2 * ‖H‖ * ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hi : ‖stdOrthonormalBasis ℝ E i‖ ≤ 1 := (stdOrthonormalBasis ℝ E).norm_eq_one i |>.le
      exact (holderEvaluate_norm_le _ hi).trans ((Rp.Hld.HolderMap.norm_action_le hα _ _).trans
        (mul_le_mul_of_nonneg_left (holderEvaluate_norm_le A hi) (by positivity)))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
theorem ellipticTrace_sub_at (A : E → E →L[ℝ] E) {u v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    ellipticTrace A (fun y => u y-v y) x = ellipticTrace A u x-ellipticTrace A v x := by
  obtain ⟨u', hu', heu⟩ := Rp.Dir.exists_contDiff_extension_near_point hu
  obtain ⟨v', hv', hev⟩ := Rp.Dir.exists_contDiff_extension_near_point hv
  have hsub : (fun y => u' y-v' y) =ᶠ[nhds x] (fun y => u y-v y) := heu.sub hev
  have hs := ellipticTrace_sub A hu' hv' x
  rw [ellipticTrace_congr_germ A hsub, ellipticTrace_congr_germ A heu,
    ellipticTrace_congr_germ A hev] at hs
  exact hs
end Rp.Ell
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace Rp.Ell
open Rp.Hld Rp.Dir Rp.Quat
theorem chart_remainder_source {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {α : ℝ} (hα : 0 ≤ α) (A : E → E →L[ℝ] E)
    (G : E → E) (f g : E → ℝ) (hf : ContDiff ℝ 3 f)
    (hg : ContDiff ℝ 3 g) (hG : ContDiff ℝ 3 G) (v : E)
    (a : Rp.Hld.HolderMap S (E →L[ℝ] E) α)
    (H : Rp.Hld.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α) (R : Rp.Hld.HolderMap S ℝ α)
    (ha : ∀ x : S, Rp.Hld.HolderMap.value a x = A x)
    (hH : ∀ x : S, Rp.Hld.HolderMap.value H x = fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative (g ∘ G) v)) x)
    (x : S) (heq : ellipticTrace A (Rp.Dir.directionalDerivative (f ∘ G) v) x = Rp.Hld.HolderMap.value R x) :
    ellipticTrace A (Rp.Dir.directionalDerivative ((fun y => f y-g y) ∘ G) v) x =
      Rp.Hld.HolderMap.value (R-holderEllipticTrace hα a H) x := by
  have he : Rp.Dir.directionalDerivative ((fun y => f y-g y) ∘ G) v =
      fun y => Rp.Dir.directionalDerivative (f ∘ G) v y-Rp.Dir.directionalDerivative (g ∘ G) v y := by
    funext y
    exact congrArg (fun L : E →L[ℝ] ℝ => L v)
      (fderiv_sub ((hf.comp hG).differentiable (by norm_num) y)
        ((hg.comp hG).differentiable (by norm_num) y))
  have hdf : ContDiff ℝ 2 (Rp.Dir.directionalDerivative (f ∘ G) v) :=
    Rp.Dir.contDiff_directionalDerivative (hf.comp hG) (by norm_num) v
  have hdg : ContDiff ℝ 2 (Rp.Dir.directionalDerivative (g ∘ G) v) :=
    Rp.Dir.contDiff_directionalDerivative (hg.comp hG) (by norm_num) v
  rw [he, ellipticTrace_sub_at _ hdf.contDiffAt hdg.contDiffAt, heq]
  change _ = Rp.Hld.HolderMap.value R x-Rp.Hld.HolderMap.value (holderEllipticTrace hα a H) x
  rw [ellipticTrace_eq_hessian_sum _ hdg.contDiffAt,value_holderEllipticTrace]
  simp only [ha,hH]
theorem actual_value_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    (U : Rp.Hld.C2Holder (F := ℝ) hΩK α) (hΩ : IsOpen Ω) (u : E → ℝ)
    (hU : ∀ x : K, Rp.Hld.C2Holder.value U x = u x) {x : E} (hx : x ∈ Ω) :
    Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value U) =ᶠ[𝓝 x] u := by
  filter_upwards [hΩ.mem_nhds hx] with y hy
  rw [Rp.Hld.boundedZeroExtension_apply _ (hΩK hy), hU]
theorem exists_actual_log_chart_tangent_source {n : ℕ}
    {Ω K S : Set (Rp.Dir.CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α : ℝ}
    (U : Rp.Hld.C2Holder (F := ℝ) hΩK α) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) {G P : Rp.Dir.CoordinateSpace n 4 → Rp.Dir.CoordinateSpace n 4}
    (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (e : Rp.Dir.CoordinateSpace n 4) (he : ‖e‖ ≤ 1)
    (A J B : Rp.Hld.HolderMap (closure S) (Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4) α)
    (C D : Rp.Hld.HolderMap (closure S)
      (Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4) α)
    (V : Rp.Hld.HolderMap (closure S) (Rp.Dir.CoordinateSpace n 4) α) (Q : Rp.Hld.HolderMap (closure S) ℝ α)
    (u f : Rp.Dir.CoordinateSpace n 4 → ℝ) (hu : ContDiff ℝ 3 u)
    (hU : ∀ x : K, Rp.Hld.C2Holder.value U x = u x)
    (hA : ∀ x, ∀ hx : x ∈ S, Rp.Hld.HolderMap.value A ⟨x, subset_closure hx⟩ =
      Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G x)))
    (hJ : ∀ x : closure S, Rp.Hld.HolderMap.value J x = fderiv ℝ (chartTangentField G P e) (G x))
    (hC : ∀ x : closure S, Rp.Hld.HolderMap.value C x =
      fderiv ℝ (fderiv ℝ (chartTangentField G P e)) (G x))
    (hB : ∀ x : closure S, Rp.Hld.HolderMap.value B x = fderiv ℝ G x)
    (hD : ∀ x : closure S, Rp.Hld.HolderMap.value D x = fderiv ℝ (fderiv ℝ G) x)
    (hV : ∀ x, ∀ hx : x ∈ S, Rp.Hld.HolderMap.value V ⟨x, subset_closure hx⟩ = inverseChartDrift
      (fun z => Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u z)) G P x)
    (hQ : ∀ x, ∀ hx : x ∈ S, Rp.Hld.HolderMap.value Q ⟨x, subset_closure hx⟩ =
      fderiv ℝ f (G x) (fderiv ℝ G x e) / f (G x))
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f (G x))
    (hinv : ∀ x ∈ S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (heq : ∀ x ∈ S,
      (fun z => Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u z)) =ᶠ[𝓝 (G x)] f) :
    ∃ R : Rp.Hld.HolderMap (closure S) ℝ α,
      (∀ x, ∀ hx : x ∈ S, ellipticTrace
        (fun z => pullbackEllipticOperator (fderiv ℝ P (G z))
          (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z))))
        (Rp.Dir.directionalDerivative (u ∘ G) e) x = Rp.Hld.HolderMap.value R ⟨x, subset_closure hx⟩) ∧
      ‖R‖ ≤ ‖Q‖ + Module.finrank ℝ (Rp.Dir.CoordinateSpace n 4) *
        (8 * (max 1 (L^α) * ‖U‖) * ‖A‖ * ‖J‖ + 4 * (max 1 L * ‖U‖) * ‖A‖ * ‖C‖) +
        (8 * (max 1 (L^α) * ‖U‖) * ‖B‖^2 * ‖V‖ + 4 * (max 1 L * ‖U‖) * ‖D‖ * ‖V‖) := by
  obtain ⟨R₁,hR₁,hn₁⟩ := exists_chart_commutator_holder_interior U hΩ hS hconv
    (hG.of_le (by norm_num)) hGK hGΩ hL hDG hα hα1 hdiam A J C
    (fun z => Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u z))
    (chartTangentField G P e) hA hJ hC
  obtain ⟨R₂,hR₂,hn₂⟩ := exists_chart_directional_drift_holder_interior U hΩ hS hconv
    (hG.of_le (by norm_num)) hGK hGΩ hL hDG hα hα1 hdiam B D V
    (inverseChartDrift (fun z => Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u z)) G P) hB hD hV he
  refine ⟨Q+R₁+R₂, ?_, ?_⟩
  · intro x hx
    have hw := actual_value_germ U hΩ u hU (hGΩ hx)
    have hc : (fun y => Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value U) (G y)) =ᶠ[𝓝 x] u ∘ G :=
      hG.continuous.continuousAt.tendsto.eventually hw
    have hd : (fun z => fderiv ℝ (fun y => Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value U) (G y)) z e)
        =ᶠ[𝓝 x] Rp.Dir.directionalDerivative (u ∘ G) e := by
      filter_upwards [hc.fderiv (𝕜 := ℝ)] with z hz
      exact congrArg (fun T => T e) hz
    have hr₁ := hR₁ x hx
    simp only [fieldCommutator, hw.fderiv_eq (𝕜 := ℝ), (hw.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)] at hr₁
    have hr₂ := hR₂ x hx
    rw [hd.fderiv_eq (𝕜 := ℝ)] at hr₂
    change _ = Rp.Hld.HolderMap.value Q ⟨x, subset_closure hx⟩ +
      Rp.Hld.HolderMap.value R₁ ⟨x, subset_closure hx⟩ + Rp.Hld.HolderMap.value R₂ ⟨x, subset_closure hx⟩
    rw [hQ x hx, hr₁, hr₂]
    exact log_equation_chart_tangent hG hP e x hu.contDiffAt (hf x hx) (hinv x hx) (heq x hx)
  · exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add le_rfl hn₁)) hn₂)
end Rp.Ell
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace Rp.Ell
open Rp.Hld Rp.Dir Rp.Quat
variable {n : ℕ}
local instance uniformSourceFirstGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance uniformSourceFirstSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance uniformSourceSecondGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance uniformSourceSecondSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance uniformSourceEndGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance uniformSourceEndSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance uniformSourceEndSecondGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance uniformSourceEndSecondSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
private theorem source_budget_le (d p l j t b d₂ h c R N Z : ℝ)
    (hd : 0 ≤ d) (hp : 0 ≤ p) (hl : 0 ≤ l) (hj : 0 ≤ j) (ht : 0 ≤ t)
    (_ : 0 ≤ b) (hd₂ : 0 ≤ d₂) (hh : 0 ≤ h) (_ : 0 ≤ c)
    (hR : 0 ≤ R) (_ : 0 ≤ N) (_ : 0 ≤ Z)
    {u a v bb q : ℝ} (_ : 0 ≤ u) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (_ : 0 ≤ bb) (huR : u ≤ R) (haN : a ≤ p*N) (hvN : v ≤ c*N)
    (hbbN : bb ≤ c*N) (hq : q ≤ 2*(p*Z)*b) :
    q+d*(8*(p*u)*a*j+4*(l*u)*a*t)+
      (8*(p*u)*b^2*v+4*(l*u)*d₂*v)+d*(2*h*bb) ≤
    2*(p*Z)*b+d*(8*(p*R)*(p*N)*j+4*(l*R)*(p*N)*t)+
      (8*(p*R)*b^2*(c*N)+4*(l*R)*d₂*(c*N))+d*(2*h*(c*N)) := by
  gcongr
theorem exists_uniform_log_chart_source
    {Ω K S : Set (Rp.Dir.CoordinateSpace n 4)} (hΩK : Ω ⊆ K) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (G P : (Rp.Dir.CoordinateSpace n 4) → (Rp.Dir.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (hinv : ∀ x ∈ S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (B₀ : (Rp.Dir.CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 4 B₀) (v : (Rp.Dir.CoordinateSpace n 4)) (hv : ‖v‖ ≤ 1)
    {α R N Z : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hZ : 0 ≤ Z) :
    ∃ C > 0, ∀ (u f : (Rp.Dir.CoordinateSpace n 4) → ℝ) (U : Rp.Hld.C2Holder (F := ℝ) hΩK α),
      ContDiff ℝ 3 u → ‖U‖ ≤ R →
      (∀ x : K, Rp.Hld.C2Holder.value U x = u x) →
      ∀ (A : Rp.Hld.HolderMap K ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) α) (W : Rp.Hld.HolderMap K ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α),
      ‖A‖ ≤ N → ‖W‖ ≤ Z →
      (∀ x : K, Rp.Hld.HolderMap.value A x = Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u x)) →
      (∀ x : K, Rp.Hld.HolderMap.value W x = (f x)⁻¹ • fderiv ℝ f x) →
      (∀ x ∈ S, DifferentiableAt ℝ f (G x)) →
      (∀ x ∈ S, (fun z => Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u z)) =ᶠ[𝓝 (G x)] f) →
      ∃ Q : Rp.Hld.HolderMap (closure S) ℝ α, ‖Q‖ ≤ C ∧
        ∀ x, ∀ hx : x ∈ S, ellipticTrace
          (fun z => pullbackEllipticOperator (fderiv ℝ P (G z))
            (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z))))
          (Rp.Dir.directionalDerivative ((fun y => u y-B₀ y) ∘ G) v) x =
            Rp.Hld.HolderMap.value Q ⟨x,subset_closure hx⟩ := by
  have hDG₃ : ContDiff ℝ 3 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hD₂G : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ G)) := hDG₃.fderiv_right (by norm_num)
  have hT : ContDiff ℝ 3 (chartTangentField G P v) :=
    (hDG₃.comp (hP.of_le (by norm_num))).clm_apply contDiff_const
  have hDT : ContDiff ℝ 2 (fderiv ℝ (chartTangentField G P v)) := hT.fderiv_right (by norm_num)
  have hD₂T : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (chartTangentField G P v))) := hDT.fderiv_right (by norm_num)
  obtain ⟨J,hJ⟩ := Rp.Hld.exists_fixed_holder_on_compact_convex hcompact hconv.closure hdiam _
    ((hDT.of_le (by norm_num)).comp (hG.of_le (by norm_num))) hα hα1
  obtain ⟨T,hTval⟩ := Rp.Hld.exists_fixed_holder_on_compact_convex hcompact hconv.closure hdiam _
    (hD₂T.comp (hG.of_le (by norm_num))) hα hα1
  obtain ⟨D,hD⟩ := Rp.Hld.exists_fixed_holder_on_compact_convex hcompact hconv.closure hdiam _
    (hDG₃.of_le (by norm_num)) hα hα1
  obtain ⟨D₂,hD₂⟩ := Rp.Hld.exists_fixed_holder_on_compact_convex hcompact hconv.closure hdiam _
    (hD₂G.of_le (by norm_num)) hα hα1
  have hback : ContDiff ℝ 3 (Rp.Dir.directionalDerivative (B₀ ∘ G) v) :=
    Rp.Dir.contDiff_directionalDerivative (hB₀.comp hG) (by norm_num) v
  have hHback : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (Rp.Dir.directionalDerivative (B₀ ∘ G) v))) :=
    (hback.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  obtain ⟨H,hH⟩ := Rp.Hld.exists_fixed_holder_on_compact_convex hcompact hconv.closure hdiam _ hHback hα hα1
  obtain ⟨C₀,hC₀,hfields⟩ := exists_chart_holder_fields_on G P (hG.of_le (by norm_num))
    (hP.of_le (by norm_num)) hcompact hconv.closure hGK hdiam hα hα1
  let L := max 1 ‖D‖
  have hL : 0 ≤ L := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  have hDG x (hx : x ∈ closure S) : ‖fderiv ℝ G x‖ ≤ L := by
    rw [← hD ⟨x,hx⟩]
    exact (Rp.Hld.HolderMap.norm_value_le D _).trans (le_max_right _ _)
  let g : closure S → K := fun x => ⟨G x,hGK x.property⟩
  have hg : Continuous g := by fun_prop
  have hLip (x y : closure S) : dist (g x) (g y) ≤ L*dist x y := by
    simpa only [g, Subtype.dist_eq, dist_eq_norm] using
      hconv.closure.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hG.differentiable (by norm_num) z) hDG y.property x.property
  let p := max 1 (L^α)
  let C := 2*(p*Z)*‖D‖ + (Module.finrank ℝ (Rp.Dir.CoordinateSpace n 4) : ℝ)*
      (8*(p*R)*(p*N)*‖J‖+4*(max 1 L*R)*(p*N)*‖T‖) +
      (8*(p*R)*‖D‖^2*(C₀*N)+4*(max 1 L*R)*‖D₂‖*(C₀*N)) +
      (Module.finrank ℝ (Rp.Dir.CoordinateSpace n 4) : ℝ)*(2*‖H‖*(C₀*N)) + 1
  have hp : 0 ≤ p := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro u f U hu hUn hU A W hAn hWn hA hW hf heq
  obtain ⟨a,ha,han⟩ := Rp.Hld.exists_holder_lipschitz_pullback hα A g hg hL hLip
  obtain ⟨w,hw,hwn⟩ := Rp.Hld.exists_holder_lipschitz_pullback hα W g hg hL hLip
  obtain ⟨b,V,hbn,hVn,hb,hV⟩ := hfields
    (fun z => Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u z)) A hA
  let q := Rp.Hld.HolderMap.action hα w (holderEvaluate D v)
  have hq x (hx : x ∈ S) : Rp.Hld.HolderMap.value q ⟨x,subset_closure hx⟩ =
      fderiv ℝ f (G x) (fderiv ℝ G x v) / f (G x) := by
    simp only [q, Rp.Hld.HolderMap.value_action, value_holderEvaluate, hw, hD, hW,
      smul_apply, smul_eq_mul]
    dsimp only [g]
    ring
  have hqn : ‖q‖ ≤ 2*(p*Z)*‖D‖ := by
    apply (Rp.Hld.HolderMap.norm_action_le hα _ _).trans
    have hw' : ‖w‖ ≤ p*Z := hwn.trans (mul_le_mul_of_nonneg_left hWn hp)
    have hd' := holderEvaluate_norm_le D hv
    gcongr
  obtain ⟨q₀,hq₀,hq₀n⟩ := exists_actual_log_chart_tangent_source U hΩ hS hconv
    (hG.of_le (by norm_num)) (hP.of_le (by norm_num)) hGK hGΩ hL hDG hα hα1 hdiam v hv
    a J D T D₂ V q u f hu hU
    (fun x hx => (ha _).trans (hA _)) hJ hTval hD hD₂
    (fun x hx => hV _) hq hf hinv heq
  refine ⟨q₀-holderEllipticTrace hα b H, ?_, ?_⟩
  · apply (norm_sub_le _ _).trans
    apply (add_le_add hq₀n (holderEllipticTrace_norm_le hα b H)).trans
    have ha' : ‖a‖ ≤ p*N := han.trans (mul_le_mul_of_nonneg_left hAn hp)
    have hb' : ‖b‖ ≤ C₀*N := hbn.trans (mul_le_mul_of_nonneg_left hAn hC₀.le)
    have hv' : ‖V‖ ≤ C₀*N := hVn.trans (mul_le_mul_of_nonneg_left hAn hC₀.le)
    exact (source_budget_le (Module.finrank ℝ (Rp.Dir.CoordinateSpace n 4)) p (max 1 L) ‖J‖ ‖T‖ ‖D‖ ‖D₂‖ ‖H‖ C₀ R N Z
      (Nat.cast_nonneg _) hp (le_trans zero_le_one (le_max_left _ _))
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      hC₀.le hR hN hZ (norm_nonneg U) (norm_nonneg a) (norm_nonneg V) (norm_nonneg b)
      hUn ha' hv' hb' hqn).trans (le_add_of_nonneg_right (by norm_num))
  · intro x hx
    exact chart_remainder_source hα _ G u B₀ hu (hB₀.of_le (by norm_num))
      (hG.of_le (by norm_num)) v b H q₀ hb hH ⟨x,subset_closure hx⟩ (hq₀ x hx)
end Rp.Ell
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace Rp.Ell
open Rp.Hld Rp.Dir Rp.Quat Rp.Sch
variable {n m : ℕ}
local instance coordinateSourceFirstGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance coordinateSourceFirstSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance coordinateSourceSecondGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance coordinateSourceSecondSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance coordinateSourceEndGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance coordinateSourceEndSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
theorem exists_uniform_coordinate_log_chart_sources
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (Rp.Dir.CoordinateSpace n 4))
    {Ω K S : Set (Rp.Dir.CoordinateSpace n 4)} (hΩK : Ω ⊆ K) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (G P : (Rp.Dir.CoordinateSpace n 4) → (Rp.Dir.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (hinv : ∀ x ∈ S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (B₀ : (Rp.Dir.CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α R N Z : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hZ : 0 ≤ Z) :
    ∃ C > 0, ∀ (u f : (Rp.Dir.CoordinateSpace n 4) → ℝ) (U : Rp.Hld.C2Holder (F := ℝ) hΩK α),
      ContDiff ℝ 3 u → ‖U‖ ≤ R →
      (∀ x : K, Rp.Hld.C2Holder.value U x = u x) →
      ∀ (A : Rp.Hld.HolderMap K ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) α) (W : Rp.Hld.HolderMap K ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α),
      ‖A‖ ≤ N → ‖W‖ ≤ Z →
      (∀ x : K, Rp.Hld.HolderMap.value A x = Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u x)) →
      (∀ x : K, Rp.Hld.HolderMap.value W x = (f x)⁻¹ • fderiv ℝ f x) →
      (∀ x ∈ S, DifferentiableAt ℝ f (G x)) →
      (∀ x ∈ S, (fun z => Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u z)) =ᶠ[𝓝 (G x)] f) →
      ∃ Q : Fin m → Rp.Hld.HolderMap (e ⁻¹' closure S) ℝ α,
        (∀ i, ‖Q i‖ ≤ C) ∧
        ∀ i x, ∀ hx : e x ∈ S, ellipticTrace
          (fun z => Rp.Dir.isometryConjugate e (pullbackEllipticOperator (fderiv ℝ P (G (e z)))
            (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G (e z))))))
          (Rp.Dir.directionalDerivative (((fun y => u y-B₀ y) ∘ G) ∘ e)
            (EuclideanSpace.single i 1)) x =
            Rp.Hld.HolderMap.value (Q i) ⟨x,subset_closure hx⟩ := by
  have hall (i : Fin m) := exists_uniform_log_chart_source hΩK hΩ hS hconv hcompact hdiam
    G P hG hP hGK hGΩ hinv B₀ hB₀ (e (EuclideanSpace.single i 1))
    (by rw [e.norm_map, PiLp.norm_single]; norm_num) hα hα1 hR hN hZ
  choose c hc hs using hall
  let C := (∑ i, c i)+1
  have hci (i : Fin m) : c i ≤ C := by
    have hsum : c i ≤ ∑ j, c j := Finset.single_le_sum (fun j _ => (hc j).le) (Finset.mem_univ i)
    exact hsum.trans (le_add_of_nonneg_right (by norm_num))
  have hcs : 0 ≤ ∑ i, c i := Finset.sum_nonneg (fun i _ => (hc i).le)
  refine ⟨C, by dsimp only [C]; linarith, ?_⟩
  intro u f U hu hUn hU A W hAn hWn hA hW hf heq
  have hq (i : Fin m) := hs i u f U hu hUn hU A W hAn hWn hA hW hf heq
  choose q hqn hqeq using hq
  let g : (e ⁻¹' closure S) → closure S := fun x => ⟨e x,x.property⟩
  have hg : Continuous g := by fun_prop
  have hgLip (x y : e ⁻¹' closure S) : dist (g x) (g y) ≤ (1:ℝ)*dist x y := by
    simpa only [g, Subtype.dist_eq, one_mul] using (e.isometry.dist_eq x y).le
  have hp (i : Fin m) := Rp.Hld.exists_holder_lipschitz_pullback hα (q i) g hg (by norm_num : (0:ℝ) ≤ 1) hgLip
  choose Q hQ hQn using hp
  refine ⟨Q, ?_, ?_⟩
  · intro i
    exact (hQn i).trans (by simpa only [Real.one_rpow, max_self, one_mul] using (hqn i).trans (hci i))
  · intro i x hx
    have hψ : ContDiff ℝ 3 ((fun y => u y-B₀ y) ∘ G) :=
      (hu.sub (hB₀.of_le (by norm_num))).comp (hG.of_le (by norm_num))
    rw [Rp.Sch.directional_isometry_comp e _ (hψ.differentiable (by norm_num)),
      Rp.Dir.ellipticTrace_isometry_pullback e
        (fun z => pullbackEllipticOperator (fderiv ℝ P (G z))
          (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z)))) _
        (Rp.Dir.contDiff_directionalDerivative hψ (by norm_num) _) x,
      hqeq i (e x) hx, hQ]
end Rp.Ell
end
end
section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace Rp.Ell
open Rp.Hld Rp.Dir Rp.Quat Rp.Sch
variable {n m : ℕ}
local instance boundarySolutionFirstGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundarySolutionFirstSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundarySolutionSecondGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundarySolutionSecondSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundarySolutionEndGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance boundarySolutionEndSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
public structure BoundaryLogSolution (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (Rp.Dir.CoordinateSpace n 4)) (k : Fin m)
    {Ω K : Set (Rp.Dir.CoordinateSpace n 4)} (hΩK : Ω ⊆ K) (S : Set (Rp.Dir.CoordinateSpace n 4)) (G : (Rp.Dir.CoordinateSpace n 4) → (Rp.Dir.CoordinateSpace n 4)) (B₀ : (Rp.Dir.CoordinateSpace n 4) → ℝ)
    (α R N Z ell Λ : ℝ) where
  u : (Rp.Dir.CoordinateSpace n 4) → ℝ
  f : (Rp.Dir.CoordinateSpace n 4) → ℝ
  U : Rp.Hld.C2Holder (F := ℝ) hΩK α
  A : Rp.Hld.HolderMap K ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) α
  W : Rp.Hld.HolderMap K ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α
  smooth : ContDiff ℝ 4 u
  norm_U : ‖U‖ ≤ R
  norm_A : ‖A‖ ≤ N
  norm_W : ‖W‖ ≤ Z
  value_U : ∀ x : K, Rp.Hld.C2Holder.value U x = u x
  first_U : ∀ x : K, Rp.Hld.C2Holder.firstDerivative U x = fderiv ℝ u x
  second_U : ∀ x : K, Rp.Hld.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x
  value_A : ∀ x : K, Rp.Hld.HolderMap.value A x = Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u x)
  value_W : ∀ x : K, Rp.Hld.HolderMap.value W x = (f x)⁻¹ • fderiv ℝ f x
  source_differentiable : ∀ x ∈ S, DifferentiableAt ℝ f (G x)
  equation : ∀ x ∈ S,
    (fun z => Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u z)) =ᶠ[𝓝 (G x)] f
  lower : ∀ x ∈ K, ∀ v, ell*‖v‖^2 ≤ inner ℝ v (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u x) v)
  upper : ∀ x ∈ K, ∀ v, inner ℝ v (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u x) v) ≤ Λ*‖v‖^2
  trace : ∀ x ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin m))) (1/2), x k = 0 → u (G (e x)) = B₀ (G (e x))
namespace BoundaryLogSolution
variable {e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] Rp.Dir.CoordinateSpace n 4} {k : Fin m}
  {Ω K S : Set (Rp.Dir.CoordinateSpace n 4)} {hΩK : Ω ⊆ K}
  {G : Rp.Dir.CoordinateSpace n 4 → Rp.Dir.CoordinateSpace n 4} {B₀ : Rp.Dir.CoordinateSpace n 4 → ℝ}
  {α R N Z ell Λ : ℝ}
public def flatFunction (p : BoundaryLogSolution e k hΩK S G B₀ α R N Z ell Λ) :
    EuclideanSpace ℝ (Fin m) → ℝ :=
  ((fun y => p.u y-B₀ y) ∘ G) ∘ e
theorem flatFunction_contDiff (p : BoundaryLogSolution e k hΩK S G B₀ α R N Z ell Λ)
    (hG : ContDiff ℝ 4 G) (hB₀ : ContDiff ℝ 4 B₀) :
    ContDiff ℝ 4 p.flatFunction :=
  ((p.smooth.sub hB₀).comp hG).comp e.contDiff
end BoundaryLogSolution
end Rp.Ell
end
end
section
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace Rp.Ell
open Rp.Hld Rp.Dir Rp.Quat Rp.Sch
variable {m n : ℕ}
public structure FlatThirdEquation (k : Fin m) (K : Set (EuclideanSpace ℝ (Fin m))) (α ell Λ N B V : ℝ) (u : (EuclideanSpace ℝ (Fin m)) → ℝ) where
  coefficient : Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α
  source : Fin m → Rp.Hld.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α
  norm_coefficient : ‖coefficient‖ ≤ N
  norm_source : ∀ i, ‖source i‖ ≤ B
  positive : (Rp.Hld.HolderMap.value coefficient 0).PosDef
  lower : ∀ v, ell*‖v‖^2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (Rp.Hld.HolderMap.value coefficient 0) v)
  upper : ∀ v, inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (Rp.Hld.HolderMap.value coefficient 0) v) ≤ Λ*‖v‖^2
  diagonal : ∀ x ∈ ball 0 (1/8), 0 ≤ x k → ell ≤ Rp.Hld.HolderMap.value coefficient x k k
  trace : ∀ i, i ≠ k → ∀ x ∈ ball 0 (1/8), x k = 0 → Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1) x = 0
  first : ∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ V
  second : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ V
  equation : ∀ i, ∀ x ∈ ball 0 (1/8), 0 < x k →
    Rp.Sch.nondivergenceOperator (Rp.Hld.HolderMap.value coefficient) (Rp.Dir.directionalDerivative u (EuclideanSpace.single i 1)) x = Rp.Hld.HolderMap.value (source i) x
theorem isometry_chart_nondivergence_eq {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] Y)
    (J A : (EuclideanSpace ℝ (Fin m)) → Y →L[ℝ] Y) (b : (EuclideanSpace ℝ (Fin m)) → Matrix (Fin m) (Fin m) ℝ)
    (u : (EuclideanSpace ℝ (Fin m)) → ℝ) (hu : ContDiff ℝ 2 u) (x : (EuclideanSpace ℝ (Fin m)))
    (hA : (A x).toLinearMap.IsSymmetric)
    (hb : b x = Rp.Sch.euclideanCoefficientMatrix (Rp.Dir.isometryConjugate e (pullbackEllipticOperator (J x) (A x)))) :
    Rp.Sch.nondivergenceOperator b u x = ellipticTrace
      (fun z => Rp.Dir.isometryConjugate e (pullbackEllipticOperator (J z) (A z))) u x := by
  have hs : (Rp.Dir.isometryConjugate e (pullbackEllipticOperator (J x) (A x))).toLinearMap.IsSymmetric := by
    rw [Rp.Dir.isometryConjugate_pullback]
    exact Rp.Sch.pullback_coefficient_isSymmetric _ _ (Rp.Dir.isometryConjugate_isSymmetric e _ hA)
  have he := Rp.Sch.ellipticTrace_eq_nondivergenceOperator
    (fun z => Rp.Dir.isometryConjugate e (pullbackEllipticOperator (J z) (A z))) u hu x hs
  apply Eq.trans _ he.symm
  simp only [Rp.Sch.nondivergenceOperator,hb]
local instance thirdDataFirstGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance thirdDataFirstSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance thirdDataSecondGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance thirdDataSecondSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance thirdDataEndGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance thirdDataEndSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
theorem exists_uniform_flat_third_equation
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (Rp.Dir.CoordinateSpace n 4)) (k : Fin m)
    {Ω K S : Set (Rp.Dir.CoordinateSpace n 4)} (hΩK : Ω ⊆ K) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure S)
    (hinterior : ∀ x ∈ ball (0 : (EuclideanSpace ℝ (Fin m))) (1/8), 0 < x k → e x ∈ S)
    (G P : (Rp.Dir.CoordinateSpace n 4) → (Rp.Dir.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (hinv : ∀ x ∈ closure S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (B₀ : (Rp.Dir.CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α R N Z ell Λ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hZ : 0 ≤ Z) (hell : 0 < ell) (hΛ : 0 ≤ Λ) :
    ∃ ell' Λ' N' B V, 0 < ell' ∧ 0 ≤ Λ' ∧ 0 ≤ N' ∧ 0 < B ∧ 0 < V ∧
      ∀ p : BoundaryLogSolution e k hΩK S G B₀ α R N Z ell Λ,
        Nonempty (FlatThirdEquation k (e ⁻¹' closure S) α ell' Λ' N' B V p.flatFunction) := by
  have hz : e (0 : (EuclideanSpace ℝ (Fin m))) ∈ closure S := hinclude ⟨by simp,by simp⟩
  have hne : (closure S).Nonempty := ⟨e 0,hz⟩
  obtain ⟨C,M,hC,hM,hcoefficient⟩ := exists_global_elliptic_chart_matrix e G P
    (hG.of_le (by norm_num)) (hP.of_le (by norm_num)) hne hcompact hconv.closure hGK hdiam hinv
    hα.le hα1.le hell hΛ
  obtain ⟨B,hB,hsource⟩ := exists_uniform_coordinate_log_chart_sources e hΩK hΩ hS
    hconv hcompact hdiam G P hG hP hGK hGΩ (fun x hx => hinv x (subset_closure hx))
    B₀ hB₀ hα.le hα1.le hR hN hZ
  obtain ⟨V,hV,hlower⟩ := exists_chart_remainder_lower_bound e G (hG.of_le (by norm_num))
    B₀ (hB₀.of_le (by norm_num)) hcompact hconv.closure hGK (hΩK := hΩK) hα.le hα1.le hR
  refine ⟨ell/M^2,Λ*M^2,C*N,B,V,by positivity,by positivity,by positivity,hB,hV,?_⟩
  intro p
  obtain ⟨a,han,ha,hap⟩ := hcoefficient
    (fun x => Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots p.u x)) p.A p.value_A
    (fun _ _ => Rp.Dir.logRealOperator_isSymmetric _) p.lower p.upper
  obtain ⟨Q,hQn,hQ⟩ := hsource p.u p.f p.U (p.smooth.of_le (by norm_num)) p.norm_U p.value_U
    p.A p.W p.norm_A p.norm_W p.value_A p.value_W p.source_differentiable p.equation
  have hflatne : (e ⁻¹' closure S).Nonempty := ⟨0,hz⟩
  have hcomplete : IsComplete (e ⁻¹' closure S) := (isClosed_closure.preimage e.continuous).isComplete
  have hflatconv : Convex ℝ (e ⁻¹' closure S) := hconv.closure.linear_preimage e.toLinearEquiv.toLinearMap
  have hext (i : Fin m) := exists_convex_holder_extension hflatne hcomplete hflatconv hα.le (Q i)
  choose F hF hFn using hext
  have hp := hap 0 hz
  have hv := hlower p.u (p.smooth.of_le (by norm_num)) p.U p.norm_U p.value_U p.first_U p.second_U
  have hψ := p.flatFunction_contDiff hG hB₀
  refine ⟨{
    coefficient := a
    source := F
    norm_coefficient := han.trans (mul_le_mul_of_nonneg_left p.norm_A hC.le)
    norm_source := fun i => (hFn i).trans (hQn i)
    positive := hp.1
    lower := hp.2.1
    upper := hp.2.2.1
    diagonal := ?_
    trace := ?_
    first := ?_
    second := ?_
    equation := ?_ }⟩
  · intro x hx hxk
    exact (hap x (hinclude ⟨(closedBall_subset_closedBall (by norm_num))
      (ball_subset_closedBall hx),hxk⟩)).2.2.2 k
  · apply coordinate_tangent_zero_of_trace k p.flatFunction (hψ.of_le (by norm_num))
    intro x hx hxk
    exact sub_eq_zero.mpr (p.trace x hx hxk)
  · intro x hx
    exact (hv x hx).1
  · intro x hx
    exact (hv x hx).2
  · intro i x hx hxk
    have hxs := hinterior x hx hxk
    rw [isometry_chart_nondivergence_eq e
      (fun z => fderiv ℝ P (G (e z)))
      (fun z => Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots p.u (G (e z))))
      (Rp.Hld.HolderMap.value a) _
      (Rp.Dir.contDiff_directionalDerivative hψ (m := 2) (by norm_num) _)
      x (Rp.Dir.logRealOperator_isSymmetric _) (ha x (subset_closure hxs))]
    exact (hQ i x hxs).trans (hF i ⟨x,subset_closure hxs⟩).symm
end Rp.Ell
end
end
section
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace Rp.Ell
open Rp.Hld Rp.Dir Rp.Quat Rp.Sch
variable {m n : ℕ}
local instance thirdEstimateFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance thirdEstimateFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance thirdEstimateSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance thirdEstimateSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance thirdEstimateThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance thirdEstimateThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem nonlinear_boundary_third_estimate
    (hm : 3 ≤ m) (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (Rp.Dir.CoordinateSpace n 4)) (k : Fin m)
    {Ω K S : Set (Rp.Dir.CoordinateSpace n 4)} (hΩK : Ω ⊆ K) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure S)
    (hinterior : ∀ x ∈ ball (0 : (EuclideanSpace ℝ (Fin m))) (1/8), 0 < x k → e x ∈ S)
    (G P : (Rp.Dir.CoordinateSpace n 4) → (Rp.Dir.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (hinv : ∀ x ∈ closure S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (B₀ : (Rp.Dir.CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α R N Z ell Λ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hZ : 0 ≤ Z) (hell : 0 < ell) (hΛ : 0 ≤ Λ) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ p : BoundaryLogSolution e k hΩK S G B₀ α R N Z ell Λ,
      ∀ T : Rp.Hld.HolderMap (e ⁻¹' closure S) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α,
      (∀ x : e ⁻¹' closure S, Rp.Hld.HolderMap.value T x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ p.flatFunction)) x) →
      (∀ x ∈ ball 0 δ, 0 ≤ x k →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ p.flatFunction)) x‖ ≤ ε*‖T‖+D) ∧
      ∀ x ∈ ball 0 δ, 0 ≤ x k → ∀ y ∈ ball 0 δ, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ p.flatFunction)) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ p.flatFunction)) y‖ ≤
            (ε*‖T‖+D)*‖x-y‖^α := by
  obtain ⟨ell',Λ',N',B,V,hell',hΛ',hN',hB,hV,hdata⟩ :=
    exists_uniform_flat_third_equation e k hΩK hΩ hS hconv hcompact hdiam hinclude hinterior
      G P hG hP hGK hGΩ hinv B₀ hB₀ hα hα1 hR hN hZ hell hΛ
  obtain ⟨δ,hδ,hestimate⟩ := boundary_third_norm_schauder hm k
    (isOpen_empty : IsOpen (∅ : Set (EuclideanSpace ℝ (Fin m)))) (empty_subset (e ⁻¹' closure S)) hinclude
    hα hα1 hell' hΛ' hN' hell'
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  obtain ⟨D,hD,he⟩ := hestimate ε hε
  refine ⟨D*(B+V),by positivity,?_⟩
  intro p T hT
  obtain ⟨d⟩ := hdata p
  exact he d.coefficient d.norm_coefficient d.positive d.lower d.upper d.diagonal
    p.flatFunction (p.flatFunction_contDiff hG hB₀) d.trace d.source B V hB.le hV.le
    d.norm_source d.first d.second d.equation T hT
end Rp.Ell
end
end
section
noncomputable section
open Set Metric
namespace Rp.Ell
open Rp.Hld Rp.Dir Rp.Sch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
local instance thirdReturnFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance thirdReturnFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance thirdReturnSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdReturnSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdReturnThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdReturnThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem third_halfball_estimate_isometry_return
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) (u : E → ℝ) (hu : ContDiff ℝ 3 u)
    {δ C α : ℝ}
    (hn : ∀ x ∈ ball 0 δ, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x‖ ≤ C)
    (hh : ∀ x ∈ ball 0 δ, 0 ≤ x k → ∀ y ∈ ball 0 δ, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x-
        fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) y‖ ≤ C*‖x-y‖^α) :
    (∀ x ∈ ball 0 δ, 0 ≤ e.symm x k → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ C) ∧
    ∀ x ∈ ball 0 δ, 0 ≤ e.symm x k → ∀ y ∈ ball 0 δ, 0 ≤ e.symm y k →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤ C*‖x-y‖^α := by
  have hi (x : E) (hx : x ∈ ball 0 δ) : e.symm x ∈ ball 0 δ := by
    simpa only [mem_ball,dist_zero_right,e.symm.norm_map] using hx
  constructor
  · intro x hx hxk
    have h := hn (e.symm x) (hi x hx) hxk
    simpa only [Rp.Sch.norm_third_isometry_comp e u hu,e.apply_symm_apply] using h
  · intro x hx hxk y hy hyk
    have h := hh (e.symm x) (hi x hx) hxk (e.symm y) (hi y hy) hyk
    simpa only [Rp.Sch.norm_third_sub_isometry_comp e u hu,e.apply_symm_apply,← map_sub,e.symm.norm_map] using h
end Rp.Ell
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Rp.Ell
open Rp.Hld Rp.Dir Rp.Quat Rp.Sch
local instance boundGenericFirstGroup (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
local instance boundGenericFirstSpace (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance
local instance boundGenericSecondGroup (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance boundGenericSecondSpace (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance boundGenericThirdGroup (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance boundGenericThirdSpace (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
public def ThirdDerivativeBound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : F → ℝ) (S : Set F) (α M : ℝ) : Prop :=
  (∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ M) ∧
  (∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤ M*‖x-y‖^α)
theorem ThirdDerivativeBound.mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : F → ℝ} {S : Set F} {α M N : ℝ} (h : ThirdDerivativeBound u S α M)
    (hMN : M ≤ N) : ThirdDerivativeBound u S α N :=
  ⟨fun x hx => (h.1 x hx).trans hMN, fun x hx y hy => (h.2 x hx y hy).trans
    (mul_le_mul_of_nonneg_right hMN (by positivity))⟩
theorem third_return_small_error {C A ε R V D T Y : ℝ}
    (hC : 0 < C) (hA : 0 < A) (hε : 0 < ε) (hY : Y ≤ A*(1+R+T)) :
    C*(1+V+(ε/(C*A)*Y+D)) ≤ ε*T+C*(1+V+ε/(C*A)*A*(1+R)+D) := by
  have hμ : 0 ≤ ε/(C*A) := by positivity
  calc
    _ ≤ C*(1+V+(ε/(C*A)*(A*(1+R+T))+D)) := by gcongr
    _ = (C*(ε/(C*A))*A)*T+C*(1+V+ε/(C*A)*A*(1+R)+D) := by ring
    _ = _ := by congr 2; field_simp
variable {m n : ℕ}
local instance physicalThirdFirstGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFirstSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdSecondGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdSecondSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdThirdGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdThirdSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFlatFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFlatFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFlatSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFlatSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFlatThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFlatThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem exists_uniform_subtracted_flat_holder
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (Rp.Dir.CoordinateSpace n 4)) {Ω K S : Set (Rp.Dir.CoordinateSpace n 4)} (hΩK : Ω ⊆ K)
    (hS : IsOpen S) (hconv : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (G : (Rp.Dir.CoordinateSpace n 4) → (Rp.Dir.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G) (hGK : MapsTo G (closure S) K)
    (hGΩ : MapsTo G S Ω) (B₀ : (Rp.Dir.CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ A > 0, ∀ u : (Rp.Dir.CoordinateSpace n 4) → ℝ, ContDiff ℝ 4 u →
      ∀ U : Rp.Hld.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, Rp.Hld.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, Rp.Hld.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      ∀ T : Rp.Hld.HolderMap K ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α,
      (∀ x : K, Rp.Hld.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) →
      ∃ Q : Rp.Hld.HolderMap (e ⁻¹' closure S) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α,
        ‖Q‖ ≤ A*(1+‖U‖+‖T‖) ∧ ∀ x : e ⁻¹' closure S,
          Rp.Hld.HolderMap.value Q x = fderiv ℝ (fderiv ℝ (fderiv ℝ
            (((fun z => u z-B₀ z) ∘ G) ∘ e))) x := by
  obtain ⟨A,hA,hforward⟩ := exists_uniform_subtracted_chart_third_holder hΩK hS hconv
    hcompact hdiam hG hGK hGΩ B₀ hB₀ hα hα1
  refine ⟨A,hA,?_⟩
  intro u hu U hU₁ hU₂ T hT
  obtain ⟨Q,hQ,hQn⟩ := hforward U u (hu.of_le (by norm_num)) hU₁ hU₂ T hT
  obtain ⟨Qf,hQfn,hQf⟩ := Rp.Sch.exists_third_holder_isometry e hα
    ((fun z => u z-B₀ z) ∘ G) ((hu.sub hB₀).comp hG) Q hQ
  exact ⟨Qf,hQfn.trans hQn,hQf⟩
theorem small_halfball_subset_chart_closure (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (Rp.Dir.CoordinateSpace n 4)) (k : Fin m)
    {S : Set (Rp.Dir.CoordinateSpace n 4)} (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure S)
    {δ : ℝ} (hδ : δ ≤ 1/2) :
    ball (0 : (Rp.Dir.CoordinateSpace n 4)) δ ∩ {z | 0 ≤ e.symm z k} ⊆ closure S := by
  intro z hz
  have hb : e.symm z ∈ closedCoordinateHalfPatch k 0 (1/2) := by
    refine ⟨?_, hz.2⟩
    have hn : ‖z‖ < δ := by simpa only [mem_ball, dist_zero_right] using hz.1
    simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hn.le.trans hδ
  simpa only [mem_preimage, e.apply_symm_apply] using hinclude hb
theorem restrict_third_lower_jets {S K : Set (Rp.Dir.CoordinateSpace n 4)} (hSK : S ⊆ K)
    {u : (Rp.Dir.CoordinateSpace n 4) → ℝ} {α M : ℝ} (h : Rp.Dir.C2JetHolderBoundsOn u K α M) :
    Rp.Dir.C2JetHolderBoundsOn u S α M :=
  ⟨fun x hx => h.value x (hSK hx), fun x hx => h.first x (hSK hx),
    fun x hx => h.second x (hSK hx),
    fun x hx y hy => h.value_sub x (hSK hx) y (hSK hy),
    fun x hx y hy => h.first_sub x (hSK hx) y (hSK hy),
    fun x hx y hy => h.second_sub x (hSK hx) y (hSK hy)⟩
theorem exists_flat_to_physical_third_return (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (Rp.Dir.CoordinateSpace n 4)) (k : Fin m)
    (r : (Rp.Dir.CoordinateSpace n 4) → ℝ) (hr : Continuous r) (a : (Rp.Dir.CoordinateSpace n 4)) (hra : r a = 0)
    {S : Set (Rp.Dir.CoordinateSpace n 4)} (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure S)
    (G P : (Rp.Dir.CoordinateSpace n 4) → (Rp.Dir.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hG0 : G 0 = a) (hinv0 : (fun z => P (G z)) =ᶠ[𝓝 (0 : (Rp.Dir.CoordinateSpace n 4))] id)
    {c : ℝ} (hc : 0 < c)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*(e.symm z) k)
    (B₀ : (Rp.Dir.CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α δ₀ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ₀ : 0 < δ₀) :
    ∃ ρ > 0, ∃ C > 0, ∀ u : (Rp.Dir.CoordinateSpace n 4) → ℝ, ContDiff ℝ 3 u →
      ∀ V M : ℝ, 0 ≤ V → 0 ≤ M →
      Rp.Dir.C2JetHolderBoundsOn (fun z => u (G z)-B₀ (G z)) (closure S) α V →
      ThirdDerivativeBound (((fun z => u z-B₀ z) ∘ G) ∘ e)
        (ball 0 δ₀ ∩ {z | 0 ≤ z k}) α M →
      ThirdDerivativeBound u (closedBall a ρ ∩ {x | r x ≤ 0}) α (C*(1+V+M)) := by
  let δ := min δ₀ (1/2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hsub := small_halfball_subset_chart_closure e k hinclude (min_le_right δ₀ (1/2))
  obtain ⟨ρ,hρ,C,hC,hreturn⟩ := exists_physical_third_return hc hr hP hG hG0
    hinv0 hlevel hra B₀ hB₀ hα hα1 hδ
  refine ⟨ρ,hρ,C,hC,?_⟩
  intro u hu V M hV hM hlo hflat
  let v : (Rp.Dir.CoordinateSpace n 4) → ℝ := fun z => u (G z)-B₀ (G z)
  have hv : ContDiff ℝ 3 v := (hu.sub (hB₀.of_le (by norm_num))).comp (hG.of_le (by norm_num))
  obtain ⟨hn,hh⟩ := third_halfball_estimate_isometry_return e k v hv
    (fun x hx hk => hflat.1 x ⟨hx,hk⟩)
    (fun x hx hk y hy hj => hflat.2 x ⟨hx,hk⟩ y ⟨hy,hj⟩)
  obtain ⟨hpn,hph⟩ := hreturn u hu V M hV hM (restrict_third_lower_jets hsub hlo)
    (fun z hz => hn z (ball_subset_ball (min_le_left δ₀ (1/2)) hz.1) hz.2)
    (fun z hz w hw => hh z (ball_subset_ball (min_le_left δ₀ (1/2)) hz.1) hz.2
      w (ball_subset_ball (min_le_left δ₀ (1/2)) hw.1) hw.2)
  exact ⟨fun x hx => hpn x hx.1 hx.2, fun x hx y hy => hph x hx.1 hx.2 y hy.1 hy.2⟩
theorem nonlinear_physical_boundary_third_estimate
    (hm : 3 ≤ m) (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (Rp.Dir.CoordinateSpace n 4)) (k : Fin m)
    (r : (Rp.Dir.CoordinateSpace n 4) → ℝ) (hr : Continuous r) (a : (Rp.Dir.CoordinateSpace n 4)) (hra : r a = 0)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {S : Set (Rp.Dir.CoordinateSpace n 4)} (hS : IsOpen S) (hconv : Convex ℝ S)
    (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure S)
    (hinterior : ∀ x ∈ ball (0 : (EuclideanSpace ℝ (Fin m))) (1/8), 0 < x k → e x ∈ S)
    (G P : (Rp.Dir.CoordinateSpace n 4) → (Rp.Dir.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hG0 : G 0 = a) (hinv0 : (fun z => P (G z)) =ᶠ[𝓝 (0 : (Rp.Dir.CoordinateSpace n 4))] id)
    (hGK : MapsTo G (closure S) {x | r x ≤ 0}) (hGΩ : MapsTo G S {x | r x < 0})
    (hinv : ∀ x ∈ closure S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    {c : ℝ} (hc : 0 < c)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*(e.symm z) k)
    (B₀ : (Rp.Dir.CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α R N Z ell Λ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hZ : 0 ≤ Z) (hell : 0 < ell) (hΛ : 0 ≤ Λ) :
    ∃ ρ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ p : BoundaryLogSolution e k hΩK S G B₀ α R N Z ell Λ,
      ∀ T : Rp.Hld.HolderMap {x | r x ≤ 0} ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α,
      (∀ x : {x | r x ≤ 0}, Rp.Hld.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ p.u)) x) →
      (∀ x ∈ closedBall a ρ, r x ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ p.u)) x‖ ≤ ε*‖T‖+D) ∧
      (∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ p.u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ p.u)) y‖ ≤
          (ε*‖T‖+D)*‖x-y‖^α) := by
  obtain ⟨V, hV, hlower⟩ := exists_chart_remainder_jet_bound G (hG.of_le (by norm_num))
    B₀ (hB₀.of_le (by norm_num)) hcompact hconv.closure hGK hα.le hα1.le hR
  obtain ⟨A, hA, hforward⟩ := exists_uniform_subtracted_flat_holder e hΩK hS hconv
    hcompact hdiam G hG hGK hGΩ B₀ hB₀ hα.le hα1.le
  obtain ⟨δ₀, hδ₀, hflat⟩ := nonlinear_boundary_third_estimate hm e k hΩK
    (isOpen_lt hr continuous_const) hS hconv hcompact hdiam hinclude hinterior
    G P hG hP hGK hGΩ hinv B₀ hB₀ hα hα1 hR hN hZ hell hΛ
  obtain ⟨ρ,hρ,C,hC,hreturn⟩ := exists_flat_to_physical_third_return e k r hr a hra
    hinclude G P hG hP hG0 hinv0 hc hlevel B₀ hB₀ hα.le hα1.le hδ₀
  refine ⟨ρ, hρ, ?_⟩
  intro ε hε
  let μ := ε/(C*A)
  have hμ : 0 < μ := by positivity
  obtain ⟨D₀, hD₀, hestimate⟩ := hflat μ hμ
  let D := C*(1+V+μ*A*(1+R)+D₀)
  refine ⟨D, by dsimp only [D]; positivity, ?_⟩
  intro p T hT
  obtain ⟨Qf, hQn, hQf⟩ := hforward p.u p.smooth p.U
    p.first_U p.second_U T hT
  obtain ⟨hn, hh⟩ := hestimate p Qf hQf
  let M := μ*‖Qf‖+D₀
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hlo := hlower p.u (p.smooth.of_le (by norm_num)) p.U p.norm_U
    p.value_U p.first_U p.second_U
  have hp := hreturn p.u (p.smooth.of_le (by norm_num)) V M hV.le hM hlo
    ⟨fun x hx => hn x hx.1 hx.2, fun x hx y hy => hh x hx.1 hx.2 y hy.1 hy.2⟩
  have hQbound : ‖Qf‖ ≤ A*(1+R+‖T‖) := hQn.trans (by gcongr; exact p.norm_U)
  have hbound : C*(1+V+M) ≤ ε*‖T‖+D := third_return_small_error hC hA hε hQbound
  have hfinal := hp.mono hbound
  exact ⟨fun x hx hrx => hfinal.1 x ⟨hx,hrx⟩,
    fun x hx hrx y hy hry => hfinal.2 x ⟨hx,hrx⟩ y ⟨hy,hry⟩⟩
end Rp.Ell
end
end
section
noncomputable section
open Set
open scoped Matrix.Norms.Elementwise
namespace Rp.Ell
open Rp.Hld Rp.Dir Rp.Quat Rp.Moore
local instance actualLogEndGroup (n : ℕ) :
    NormedAddCommGroup (Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4) := inferInstance
local instance actualLogEndSpace (n : ℕ) :
    NormedSpace ℝ (Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4) := inferInstance
theorem exists_actual_log_coefficient_bound {n : ℕ}
    {Ω K : Set (Rp.Dir.CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α R μ : ℝ}
    (hα : 0 ≤ α) (hR : 0 ≤ R) (hμ : 0 < μ) :
    ∃ N ≥ 0, ∀ (u : Rp.Dir.CoordinateSpace n 4 → ℝ) (U : Rp.Hld.C2Holder (F := ℝ) hΩK α),
      ‖U‖ ≤ R →
      (∀ x : K, Rp.Hld.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x ∈ K, μ ≤ Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u x)) →
      ∃ A : Rp.Hld.HolderMap K (Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4) α,
        ‖A‖ ≤ N ∧ ∀ x : K, Rp.Hld.HolderMap.value A x = Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u x) := by
  obtain ⟨N,hN,hfield⟩ := Rp.Dir.exists_logRealCoefficient_bound (hΩK := hΩK) hα hR hμ
  refine ⟨N,hN,?_⟩
  intro u U hUn hU₂ hdet
  have hH (x : K) : Rp.Hld.HolderMap.value (Rp.Dir.quaternionHessianField hΩK α Rp.Quat.fourSlots U) x =
      Rp.Dir.quaternionHessian Rp.Quat.fourSlots u x := by
    change Rp.Quat.hessianMap Rp.Quat.fourSlots (fun i j => Rp.Hld.C2Holder.secondDerivative U x
      (Rp.Dir.coordinateVector i) (Rp.Dir.coordinateVector j)) = _
    rw [hU₂]
    rfl
  obtain ⟨A,hA,hAn⟩ := hfield U hUn (fun x => by rw [hH]; exact hdet x x.property)
  exact ⟨A,hAn,fun x => (hA x).trans (congrArg Rp.Dir.logRealOperator (hH x))⟩
end Rp.Ell
end
end
section
noncomputable section
open Set Module InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Dir Rp.Quat Rp.Hld Rp.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem InteriorThirdPathData.closed_coefficient_bounds
    {e : (Rp.Dir.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (Rp.Dir.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (s : Rp.Dir.SmoothPathSolution e lat r B₀ F₀ F₁)
    (x : (Rp.Dir.CoordinateSpace n 4)) (hx : r x ≤ 0) (v : (Rp.Dir.CoordinateSpace n 4)) :
    d.lower*‖v‖^2 ≤ inner ℝ v (Rp.Dir.detRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (fun y => B₀ y+s.u y) x) v) ∧
    inner ℝ v (Rp.Dir.detRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (fun y => B₀ y+s.u y) x) v) ≤ d.upper*‖v‖^2 := by
  let f := fun x : (Rp.Dir.CoordinateSpace n 4) => inner ℝ v
    (Rp.Dir.detRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (fun y => B₀ y+s.u y) x) v)
  have hcA : Continuous (fun x : (Rp.Dir.CoordinateSpace n 4) => Rp.Dir.detRealOperator
      (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (fun y => B₀ y+s.u y) x)) :=
    (Rp.Dir.contDiff_detRealOperator n 1).continuous.comp
      (Rp.Dir.continuous_quaternionHessian Rp.Quat.fourSlots ((hB₀.add s.smooth).of_le (by norm_num)))
  have hcf : Continuous f := continuous_const.inner (hcA.clm_apply continuous_const)
  have hi : interior {x | r x ≤ 0} ⊆ {x | d.lower*‖v‖^2 ≤ f x ∧ f x ≤ d.upper*‖v‖^2} := by
    intro y hy
    exact d.coefficient_bounds s y (Rp.Dir.neg_of_mem_interior_regular_sublevel hreg hy) v
  exact closure_minimal hi ((isClosed_le continuous_const hcf).inter (isClosed_le hcf continuous_const))
    (Rp.Dir.sublevel_subset_closure_interior hr hreg hx)
theorem path_equation_on_closed_sublevel
    {e : (Rp.Dir.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (Rp.Dir.CoordinateSpace n 4) → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (s : Rp.Dir.SmoothPathSolution e lat r B₀ F₀ F₁) :
    ∀ x, r x ≤ 0 → Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (fun y => B₀ y+s.u y) x) =
      Rp.Dir.densityPath F₀ F₁ s.t x := by
  exact Rp.Dir.equality_on_regular_sublevel_of_interior hr hreg
    (Rp.Dir.continuous_mooreHessian Rp.Quat.fourSlots ((hB₀.add s.smooth).of_le (by norm_num)))
    (Rp.Dir.contDiff_densityPath hF₀ hF₁ s.t).continuous
    (fun x hx => s.equation x (Rp.Dir.neg_of_mem_interior_regular_sublevel hreg hx))
theorem log_bounds_of_determinant_bounds
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {a b c C : ℝ} (ha : 0 < a) (_ : 0 < b) (hc : 0 ≤ c) (_ : 0 ≤ C)
    (hdet : a ≤ Rp.Moore.mooreDet n A ∧ Rp.Moore.mooreDet n A ≤ b)
    (hcoeff : ∀ v : (Rp.Dir.CoordinateSpace n 4), c*‖v‖^2 ≤ inner ℝ v (Rp.Dir.detRealOperator A v) ∧
      inner ℝ v (Rp.Dir.detRealOperator A v) ≤ C*‖v‖^2) (v : (Rp.Dir.CoordinateSpace n 4)) :
    (c/b)*‖v‖^2 ≤ inner ℝ v (Rp.Dir.logRealOperator A v) ∧
    inner ℝ v (Rp.Dir.logRealOperator A v) ≤ (C/a)*‖v‖^2 := by
  have hd : 0 < Rp.Moore.mooreDet n A := ha.trans_le hdet.1
  rw [Rp.Dir.logRealOperator_eq_smul_detRealOperator,smul_apply,real_inner_smul_right]
  constructor
  · calc
      (c/b)*‖v‖^2 = b⁻¹*(c*‖v‖^2) := by ring
      _ ≤ (Rp.Moore.mooreDet n A)⁻¹*inner ℝ v (Rp.Dir.detRealOperator A v) :=
        mul_le_mul (inv_anti₀ hd hdet.2) (hcoeff v).1 (by positivity) (by positivity)
  · calc
      (Rp.Moore.mooreDet n A)⁻¹*inner ℝ v (Rp.Dir.detRealOperator A v) ≤ a⁻¹*(C*‖v‖^2) :=
        mul_le_mul (inv_anti₀ ha hdet.1) (hcoeff v).2
          (le_trans (by positivity) (hcoeff v).1) (by positivity)
      _ = (C/a)*‖v‖^2 := by ring
end Rp.Sch
end
end
section
noncomputable section
open Set Module
namespace Rp.Sch
open Rp.Dir Rp.Hld
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
local instance logDensityDualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance logDensityDualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
theorem densityPath_uniform_log_gradient_holder
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfp : Rp.Dir.LatticePeriodic e b f) (hgp : Rp.Dir.LatticePeriodic e b g)
    (hfpos : ∀ x, r x ≤ 0 → 0 < f x) (hgpos : ∀ x, r x ≤ 0 → 0 < g x)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ t ∈ Icc (0:ℝ) 1,
      ∃ W : Rp.Hld.HolderMap {x | r x ≤ 0} (E →L[ℝ] ℝ) α, ‖W‖ ≤ C ∧
        ∀ x : {x | r x ≤ 0}, Rp.Hld.HolderMap.value W x =
          (Rp.Dir.densityPath f g t x)⁻¹ • fderiv ℝ (Rp.Dir.densityPath f g t) x := by
  obtain ⟨p₀,hp₀⟩ := Rp.Dir.exists_periodic_holder_field e b hK hr hrp hbounded f
    (hf.of_le (by norm_num)) hfp hα hα1
  obtain ⟨p₁,hp₁⟩ := Rp.Dir.exists_periodic_holder_field e b hK hr hrp hbounded g
    (hg.of_le (by norm_num)) hgp hα hα1
  obtain ⟨q₀,hq₀⟩ := Rp.Dir.exists_periodic_holder_field e b hK hr hrp hbounded (fderiv ℝ f)
    (hf.fderiv_right (by norm_num)) hfp.fderiv hα hα1
  obtain ⟨q₁,hq₁⟩ := Rp.Dir.exists_periodic_holder_field e b hK hr hrp hbounded (fderiv ℝ g)
    (hg.fderiv_right (by norm_num)) hgp.fderiv hα hα1
  obtain ⟨μ,_,_,hμ,_,_,hbound⟩ := Rp.Dir.densityPath_uniform_bounds_lattice e b hK hr hrp
    hbounded hne hf hg hfp hgp hfpos hgpos
  let L : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.lsmul ℝ ℝ
  let C := 2*‖L‖*(μ⁻¹+(μ*μ)⁻¹*(‖p₀‖+‖p₁‖))*(‖q₀‖+‖q₁‖)+1
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro t ht
  let p := (1-t) • p₀+t • p₁
  let q := (1-t) • q₀+t • q₁
  have hp (x) : Rp.Hld.HolderMap.value p x = Rp.Dir.densityPath f g t x := by
    change (1-t)*Rp.Hld.HolderMap.value p₀ x+t*Rp.Hld.HolderMap.value p₁ x = _
    rw [hp₀,hp₁]; rfl
  have hq (x) : Rp.Hld.HolderMap.value q x = fderiv ℝ (Rp.Dir.densityPath f g t) x := by
    change (1-t) • Rp.Hld.HolderMap.value q₀ x+t • Rp.Hld.HolderMap.value q₁ x = _
    rw [hq₀,hq₁,fderiv_densityPath f g (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))]
  have hpn : ‖p‖ ≤ ‖p₀‖+‖p₁‖ := norm_affine_segment_le_sum ht
    (norm_nonneg _) (norm_nonneg _) le_rfl le_rfl
  have hqn : ‖q‖ ≤ ‖q₀‖+‖q₁‖ := norm_affine_segment_le_sum ht
    (norm_nonneg _) (norm_nonneg _) le_rfl le_rfl
  obtain ⟨pi,hpi,hpin⟩ := Rp.Hld.HolderMap.exists_positive_reciprocal hα p hμ (fun x => by
    rw [hp]; exact (hbound t ht x x.property).1)
  refine ⟨Rp.Hld.HolderMap.bilinear hα L pi q, ?_, ?_⟩
  · apply (Rp.Hld.HolderMap.norm_bilinear_le hα L pi q).trans
    have hin : ‖pi‖ ≤ μ⁻¹+(μ*μ)⁻¹*(‖p₀‖+‖p₁‖) := hpin.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpn (by positivity)))
    dsimp only [C]
    apply le_trans _ (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
    gcongr
  · intro x
    rw [Rp.Hld.HolderMap.value_bilinear,hpi,hp,hq]
    rfl
end Rp.Sch
end
end
section
noncomputable section
open Set Module InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Dir Rp.Quat Rp.Hld Rp.Moore Rp.Ell
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance boundaryPathFirstGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundaryPathFirstSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundaryPathSecondGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundaryPathSecondSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundaryPathEndGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance boundaryPathEndSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
public structure BoundaryThirdPathData
    {e : (Rp.Dir.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (Rp.Dir.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) where
  coefficientBound : ℝ
  coefficientBound_nonneg : 0 ≤ coefficientBound
  gradientBound : ℝ
  gradientBound_pos : 0 < gradientBound
  lower : ℝ
  lower_pos : 0 < lower
  upper : ℝ
  upper_nonneg : 0 ≤ upper
  coefficients : Rp.Dir.SmoothPathSolution e lat r B₀ F₀ F₁ →
    Rp.Hld.HolderMap {x | r x ≤ 0} ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) d.exponent
  gradients : Rp.Dir.SmoothPathSolution e lat r B₀ F₀ F₁ →
    Rp.Hld.HolderMap {x | r x ≤ 0} ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) d.exponent
  coefficient_norm : ∀ s, ‖coefficients s‖ ≤ coefficientBound
  gradient_norm : ∀ s, ‖gradients s‖ ≤ gradientBound
  coefficient_value : ∀ s (x : {x | r x ≤ 0}), Rp.Hld.HolderMap.value (coefficients s) x =
    Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (fun y => B₀ y+s.u y) x)
  gradient_value : ∀ s (x : {x | r x ≤ 0}), Rp.Hld.HolderMap.value (gradients s) x =
    (Rp.Dir.densityPath F₀ F₁ s.t x)⁻¹ • fderiv ℝ (Rp.Dir.densityPath F₀ F₁ s.t) x
  ellipticity : ∀ (s : Rp.Dir.SmoothPathSolution e lat r B₀ F₀ F₁) (x : (Rp.Dir.CoordinateSpace n 4)), r x ≤ 0 → ∀ v : (Rp.Dir.CoordinateSpace n 4),
    lower*‖v‖^2 ≤ inner ℝ v (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (fun y => B₀ y+s.u y) x) v) ∧
    inner ℝ v (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (fun y => B₀ y+s.u y) x) v) ≤ upper*‖v‖^2
theorem nonempty_boundaryThirdPathData
    (e : (Rp.Dir.CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (Rp.Dir.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ 1 r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : Rp.Dir.LatticePeriodic e lat r) (hp₀ : Rp.Dir.LatticePeriodic e lat F₀) (hp₁ : Rp.Dir.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    Nonempty (BoundaryThirdPathData d) := by
  obtain ⟨a,b,_,ha,hb,_,hden⟩ := Rp.Dir.densityPath_uniform_bounds_lattice e lat hK hr.continuous
    hrper hbounded hne hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨N,hN,hcoefficient⟩ := Rp.Ell.exists_actual_log_coefficient_bound (hΩK := hΩK)
    d.exponent_pos.le d.normBound_pos.le ha
  have hd (s : Rp.Dir.SmoothPathSolution e lat r B₀ F₀ F₁) (x : (Rp.Dir.CoordinateSpace n 4)) (hx : r x ≤ 0) :
      a ≤ Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (fun y => B₀ y+s.u y) x) ∧
      Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (fun y => B₀ y+s.u y) x) ≤ b := by
    rw [path_equation_on_closed_sublevel hr hreg hB₀ hF₀ hF₁ s x hx]
    exact ⟨(hden s.t s.parameter x hx).1,(hden s.t s.parameter x hx).2.1⟩
  have haField (s : Rp.Dir.SmoothPathSolution e lat r B₀ F₀ F₁) :=
    hcoefficient (fun y => B₀ y+s.u y) (d.jets s) (d.jet_norm s) (d.jet_second s)
      (fun x hx => (hd s x hx).1)
  choose A hAn hA using haField
  obtain ⟨Z,hZ,hgradient⟩ := densityPath_uniform_log_gradient_holder e lat hK hr.continuous
    hrper hbounded hne F₀ F₁ hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁ d.exponent_pos.le d.exponent_lt_one.le
  have hwField (s : Rp.Dir.SmoothPathSolution e lat r B₀ F₀ F₁) := hgradient s.t s.parameter
  choose W hWn hW using hwField
  refine ⟨{
    coefficientBound := N
    coefficientBound_nonneg := hN
    gradientBound := Z
    gradientBound_pos := hZ
    lower := d.lower/b
    lower_pos := div_pos d.lower_pos hb
    upper := d.upper/a
    upper_nonneg := div_nonneg d.upper_nonneg ha.le
    coefficients := A
    gradients := W
    coefficient_norm := hAn
    gradient_norm := hWn
    coefficient_value := hA
    gradient_value := hW
    ellipticity := ?_ }⟩
  intro s x hx v
  exact log_bounds_of_determinant_bounds _ ha hb d.lower_pos.le d.upper_nonneg
    (hd s x hx) (d.closed_coefficient_bounds hr hreg hB₀ s x hx) v
end Rp.Sch
end
end
section
noncomputable section
open Set Filter Module
open scoped Topology
namespace Rp.Sch
open Rp.Dir Rp.Quat Rp.Hld Rp.Ell
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance pathSolutionFirstGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathSolutionFirstSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathSolutionSecondGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathSolutionSecondSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
public def BoundaryThirdPathData.toBoundaryLogSolution
    {e : (Rp.Dir.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (Rp.Dir.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK} (b : BoundaryThirdPathData d)
    (hr : Continuous r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    {m : ℕ} (e₀ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] (Rp.Dir.CoordinateSpace n 4)) (k : Fin m)
    (S : Set (Rp.Dir.CoordinateSpace n 4)) (G : (Rp.Dir.CoordinateSpace n 4) → (Rp.Dir.CoordinateSpace n 4)) (hGΩ : MapsTo G S {x | r x < 0})
    (hboundary : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (1/2),
      x k = 0 → r (G (e₀ x)) = 0)
    (s : Rp.Dir.SmoothPathSolution e lat r B₀ F₀ F₁) :
    Rp.Ell.BoundaryLogSolution e₀ k hΩK S G B₀ d.exponent d.normBound
      b.coefficientBound b.gradientBound b.lower b.upper where
  u := fun y => B₀ y+s.u y
  f := Rp.Dir.densityPath F₀ F₁ s.t
  U := d.jets s
  A := b.coefficients s
  W := b.gradients s
  smooth := hB₀.add s.smooth
  norm_U := d.jet_norm s
  norm_A := b.coefficient_norm s
  norm_W := b.gradient_norm s
  value_U := d.jet_value s
  first_U := d.jet_first s
  second_U := d.jet_second s
  value_A := b.coefficient_value s
  value_W := b.gradient_value s
  source_differentiable := fun x _ => (Rp.Dir.contDiff_densityPath hF₀ hF₁ s.t).differentiable (by norm_num) (G x)
  equation := by
    intro x hx
    filter_upwards [(isOpen_lt hr continuous_const).mem_nhds (hGΩ hx)] with y hy
    exact s.equation y hy
  lower := fun x hx v => (b.ellipticity s x hx v).1
  upper := fun x hx v => (b.ellipticity s x hx v).2
  trace := by
    intro x hx hxk
    rw [s.zero _ (hboundary x hx hxk),add_zero]
end Rp.Sch
end
end
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace Rp.Sch
open Rp.Dir Rp.Quat Rp.Hld Rp.Ell
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance boundaryPathThirdFirstGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundaryPathThirdFirstSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundaryPathThirdSecondGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundaryPathThirdSecondSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundaryPathThirdThirdGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundaryPathThirdThirdSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
private theorem physical_positive_chart_properties (e₀ : (EuclideanSpace ℝ (Fin (n*4))) ≃ₗᵢ[ℝ] (Rp.Dir.CoordinateSpace n 4)) (k : Fin (n*4))
    {r : (Rp.Dir.CoordinateSpace n 4) → ℝ} {a : (Rp.Dir.CoordinateSpace n 4)} (hra : r a = 0) {c : ℝ} (hc : 0 < c) (G : (Rp.Dir.CoordinateSpace n 4) → (Rp.Dir.CoordinateSpace n 4))
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*(e₀.symm z) k) :
    (closure (Rp.Ell.positiveIsometryHalfPatch e₀ k) ⊆ closedBall 0 2) ∧
    MapsTo G (closure (Rp.Ell.positiveIsometryHalfPatch e₀ k)) {x | r x ≤ 0} ∧
    MapsTo G (Rp.Ell.positiveIsometryHalfPatch e₀ k) {x | r x < 0} ∧
    (∀ x ∈ ball (0 : (EuclideanSpace ℝ (Fin (n*4)))) (1/2), x k = 0 → r (G (e₀ x)) = 0) := by
  have hclosed (z : (Rp.Dir.CoordinateSpace n 4)) (hz : z ∈ closure (Rp.Ell.positiveIsometryHalfPatch e₀ k)) :
      e₀.symm z ∈ Rp.Ell.closedCoordinateHalfPatch k 0 (1/2) := by
    rw [Rp.Ell.closure_positiveIsometryHalfPatch] at hz
    exact hz
  have hball (z : (Rp.Dir.CoordinateSpace n 4)) (hz : z ∈ closure (Rp.Ell.positiveIsometryHalfPatch e₀ k)) : z ∈ closedBall 0 2 := by
    have hnz : ‖z‖ ≤ (1/2 : ℝ) := by
      simpa only [mem_closedBall, dist_zero_right, e₀.symm.norm_map] using (hclosed z hz).1
    simpa only [mem_closedBall, dist_zero_right] using hnz.trans (by norm_num)
  refine ⟨fun z hz => hball z hz, ?_, ?_, ?_⟩
  · intro z hz
    have h := hlevel z (hball z hz)
    have hp : 0 ≤ e₀.symm z k := (hclosed z hz).2
    change r (G z) ≤ 0
    rw [hra, sub_zero] at h
    nlinarith
  · intro z hz
    have hp : 0 < e₀.symm z k := hz.2
    have h := hlevel z (hball z (subset_closure hz))
    change r (G z) < 0
    rw [hra, sub_zero] at h
    nlinarith
  · intro x hx hxk
    have hxnorm : ‖x‖ < (1/2 : ℝ) := by simpa only [mem_ball, dist_zero_right] using hx
    have hb : e₀ x ∈ closedBall 0 2 := by
      simpa only [mem_closedBall, dist_zero_right, e₀.norm_map] using
        hxnorm.le.trans (by norm_num : (1/2 : ℝ) ≤ 2)
    simpa only [hra, sub_zero, e₀.symm_apply_apply, hxk, mul_zero] using hlevel (e₀ x) hb
theorem BoundaryThirdPathData.boundary_estimate
    {e : (Rp.Dir.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (Rp.Dir.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK} (b : BoundaryThirdPathData d)
    (hn : 3 ≤ n*4) (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) : BoundaryThirdPathEstimate d := by
  intro a hra
  let e₀ : (EuclideanSpace ℝ (Fin (n*4))) ≃ₗᵢ[ℝ] (Rp.Dir.CoordinateSpace n 4) := (Rp.Dir.flattenFourSlots n).symm
  let k : Fin (n*4) := ⟨0, by omega⟩
  obtain ⟨c,G,Q,hc,hG,hQ,hG0,hchart⟩ :=
    Rp.Ell.exists_physical_smooth_coordinate_chart e₀ k hr a (hreg a hra)
  let S : Set (Rp.Dir.CoordinateSpace n 4) := Rp.Ell.positiveIsometryHalfPatch e₀ k
  have hSC : IsCompact (closure S) := Rp.Ell.isCompact_closure_positiveIsometryHalfPatch e₀ k
  obtain ⟨hball,hGK,hGΩ,hboundary⟩ := physical_positive_chart_properties e₀ k hra hc G
    (fun z hz => (hchart z hz).2)
  obtain ⟨ρ,hρ,hestimate⟩ := Rp.Ell.nonlinear_physical_boundary_third_estimate hn e₀ k r hr.continuous a hra
    hΩK (Rp.Ell.isOpen_positiveIsometryHalfPatch e₀ k) (Rp.Ell.convex_positiveIsometryHalfPatch e₀ k)
    hSC (Rp.Ell.diameter_positiveIsometryHalfPatch e₀ k) (Rp.Ell.halfPatch_subset_isometry_closure e₀ k)
    (fun x hx hxk => Rp.Ell.positive_halfBall_mem_isometry_patch e₀ k hx hxk)
    G Q (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hQ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hG0
    (hchart 0 (mem_closedBall_self (by norm_num))).1 hGK hGΩ
    (fun z hz => (hchart z (hball hz)).1) hc (fun z hz => (hchart z hz).2)
    B₀ hB₀ d.exponent_pos d.exponent_lt_one d.normBound_pos.le b.coefficientBound_nonneg
    b.gradientBound_pos.le b.lower_pos b.upper_nonneg
  refine ⟨ρ,hρ,?_⟩
  intro ε hε
  obtain ⟨D,hD,hbound⟩ := hestimate ε hε
  refine ⟨D,hD,?_⟩
  intro s T hT
  let p := b.toBoundaryLogSolution hr.continuous hB₀ hF₀ hF₁ e₀ k S G hGΩ hboundary s
  have hpu : p.u = fun y => B₀ y+s.u y := rfl
  obtain ⟨hval,hholder⟩ := hbound p T hT
  exact ⟨hval, fun x hx hrx y hy hry => by
    simpa only [hpu, dist_eq_norm] using hholder x hx hrx y hy hry⟩
end Rp.Sch
end
end
section
noncomputable section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace Rp.Sch
open Rp.Dir Rp.Quat Rp.Hld Rp.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance uniformThird1Group : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance uniformThird1Space : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance uniformThird2Group : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance uniformThird2Space : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance uniformThird3Group : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance uniformThird3Space : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
theorem InteriorThirdPathData.boundary_third_estimate
    (e : (Rp.Dir.CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (Rp.Dir.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (hn : 3 ≤ n*4)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : Rp.Dir.LatticePeriodic e lat r)
    (hp₀ : Rp.Dir.LatticePeriodic e lat F₀) (hp₁ : Rp.Dir.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    BoundaryThirdPathEstimate d := by
  obtain ⟨b⟩ := nonempty_boundaryThirdPathData e lat hK d (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hB₀ hF₀ hF₁
    hrper hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
  exact b.boundary_estimate hn hr hB₀ hF₀ hF₁ hreg
end Rp.Sch
end
end
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem contDiff_initialDensity_infty {n : ℕ}
    {B₀ r : CoordinateSpace n 4 → ℝ} (hB₀ : ContDiff ℝ ∞ B₀) (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (initialDensity B₀ r) := by
  exact (Rp.Moore.contDiff_mooreDet n ∞).comp
    (Rp.Green.contDiff_quaternionHessian_infty Rp.Quat.fourSlots (hB₀.add hr))
end Rp.Dir
end
end
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder
namespace Rp.Dir
open Rp.Quat Rp.Sch Rp.Moore
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5500 in
theorem nonempty_initialPathData [hPath : Fact HypPath]
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ ∞ B₀) (hF : ContDiff ℝ ∞ F)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hFp : LatticePeriodic e lat F)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef)
    (hbase : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → Rp.Moore.mooreDet (n+1) (quaternionHessian Rp.Quat.fourSlots B₀ x) = 0)
    (hpos : ∀ x, r x ≤ 0 → 0 < F x) :
    Nonempty (Rp.Sch.InteriorThirdPathData e lat r B₀ (initialDensity B₀ r) F hΩK) := by
  obtain ⟨⟨α,R,l,L,M⟩,hd⟩ := hPath.out n P V ι e lat K r B₀ F
    (((dirichletData e lat).exists.choose_spec _).mpr
      ⟨Nat.succ_pos _,hK,hbounded,hr,hB₀,hF,hrp,hBp,hFp,hreg,hrpos,hbase,hdet,hpos⟩) hne
  obtain ⟨hα,hα1,hR,hl,hL,hM,hjets,hcoeff,hdn,hdh⟩ := ((pathBounds e lat r B₀ F).exists.choose_spec _).mp hd
  have mem (s : SmoothPathSolution e lat r B₀ (initialDensity B₀ r) F) :
      (s.t,s.u) ∈ (pathSolutions e lat r B₀ F).exists.choose :=
    ((pathSolutions e lat r B₀ F).exists.choose_spec _).mpr
      ⟨s.parameter,s.smooth,s.periodic,s.zero,s.positive,s.equation⟩
  let J := fun s => (hjets _ _ (mem s)).choose
  have hJ := fun s => (hjets _ _ (mem s)).choose_spec
  refine ⟨⟨α,hα,hα1,R,hR,l,hl,L,hL,M,hM,J,fun s => (hJ s).1,fun s => (hJ s).2.1,
    fun s => (hJ s).2.2.1,fun s => (hJ s).2.2.2,?_,hdn,hdh⟩⟩
  intro s x hx v
  rw [detRealOperator_symbol]
  exact hcoeff _ _ (mem s) x hx v
end Rp.Dir
end
end

open Rp.Dir
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
theorem OMA.solution : OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro p0
  letI : Fact HypPath := ⟨p0⟩
  intro n P V ι _ _ _ _ _
  dsimp only
  intro e lat K r B₀ F hd hne
  obtain ⟨_,hK,hbounded,hr,hB₀,hF,hrp,hBp,hFp,hreg,hrpos,hbase,hdet,hpos⟩ := ((dirichletData e lat).exists.choose_spec _).mp hd
  have spec := (pathSolutions e lat r B₀ F).exists.choose_spec
  let : Nonempty {x | r x ≤ 0} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0} := fun x hx => (show r x < 0 from hx).le
  have hF₀ := contDiff_initialDensity_infty hB₀ hr
  have hp₀ := initialDensity_periodic e lat hBp hrp
  have hpos₀ : ∀ x, r x ≤ 0 → 0 < initialDensity B₀ r x := fun x hx =>
    initialDensity_pos (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hbase x hx) (hrpos x hx)
  obtain ⟨d⟩ := nonempty_initialPathData (hΩK := hΩD) e lat hK hr hB₀ hF
    hrp hBp hFp hbounded hne hreg hrpos hbase hdet hpos
  refine ⟨d.exponent,d.normBound,d.lower,d.upper,d.densityBound,
    ((pathBounds e lat r B₀ F).exists.choose_spec _).mpr
    ⟨d.exponent_pos,d.exponent_lt_one,d.normBound_pos,d.lower_pos,d.upper_nonneg,
      d.densityBound_nonneg,?_,?_,d.density_norm,d.density_holder⟩,?_⟩
  · intro t u hs
    obtain ⟨ht,hu,hup,hzero,hpd,he⟩ := (spec (t,u)).mp hs
    let s : SmoothPathSolution e lat r B₀ (initialDensity B₀ r) F := ⟨t,ht,u,hu,hup,hzero,hpd,he⟩
    exact ⟨d.jets s,d.jet_norm s,d.jet_value s,d.jet_first s,d.jet_second s⟩
  · intro t u hs x hx v
    obtain ⟨ht,hu,hup,hzero,hpd,he⟩ := (spec (t,u)).mp hs
    let s : SmoothPathSolution e lat r B₀ (initialDensity B₀ r) F := ⟨t,ht,u,hu,hup,hzero,hpd,he⟩
    have h := d.coefficient_bounds s x hx v
    rw [detRealOperator_symbol] at h
    exact h
  · intro x₀ hx₀
    obtain ⟨δ,hδ,H⟩ := d.boundary_third_estimate e lat hK (by omega) hr
      (hB₀.of_le (by exact WithTop.coe_le_coe.mpr le_top))
      (hF₀.of_le (by exact WithTop.coe_le_coe.mpr le_top))
      (hF.of_le (by exact WithTop.coe_le_coe.mpr le_top))
      hrp hp₀ hFp hbounded hne hreg hpos₀ hpos x₀ hx₀
    refine ⟨δ, ((boundaryRadii e lat r B₀ F d.exponent x₀).exists.choose_spec _).mpr ⟨hδ,?_⟩⟩
    intro ε hε
    obtain ⟨C,hC,h⟩ := H ε hε
    refine ⟨C,hC,?_⟩
    intro t u hs
    obtain ⟨ht,hu,hup,hzero,hpd,he⟩ := (spec (t,u)).mp hs
    let s : SmoothPathSolution e lat r B₀ (initialDensity B₀ r) F := ⟨t,ht,u,hu,hup,hzero,hpd,he⟩
    exact h s
