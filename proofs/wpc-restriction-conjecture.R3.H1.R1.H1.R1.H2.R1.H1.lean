import OMAReductions.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1
/-
改编自 OpenAI 的 Local smoothing for the Euclidean wave equation
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI
及 @laurilehtinen 的 Lean 4.33.1 移植 https://github.com/lefttosolve2/open-math-agents/pull/383245
Apache-2.0。按内核依赖重组，改写方程与估计之间的接口。
-/
open OMA.R_wpc_restriction_conjecture_R3_H1_R1 OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1 OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1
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
private theorem re_sum {ι : Type*} (t : Finset ι) (f : ι → Q) :
    (∑ i ∈ t, f i).re = ∑ i ∈ t, (f i).re := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]
private theorem coe_sum {ι : Type*} (t : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ t, f i : ℝ) : Q) = ∑ i ∈ t, (f i : Q) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih, Quaternion.coe_add]
public def fourSlots : Fin 4 → Q := ![1, OAI.QCompat.mkQ 0 1 0 0, OAI.QCompat.mkQ 0 0 1 0, OAI.QCompat.mkQ 0 0 0 1]
private theorem re_mul_star_q (a b : Q) :
    (a * star b).re = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  rw [_root_.Quaternion.re_mul]
  simp only [_root_.Quaternion.re_star, _root_.Quaternion.imI_star,
    _root_.Quaternion.imJ_star, _root_.Quaternion.imK_star]
  ring
theorem fourSlots_orthonormal (α β : Fin 4) :
    (fourSlots α * star (fourSlots β)).re = if α = β then 1 else 0 := by
  rw [re_mul_star_q]
  fin_cases α <;> fin_cases β <;>
    simp [fourSlots]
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
theorem hessianMap_diagonal_re {m s : Type*} [Fintype s] [DecidableEq s]
    (e : s → Q) (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (H : Matrix (m × s) (m × s) ℝ) (a : m) :
    (hessianMap e H a a).re = ∑ α, H (a, α) (a, α) := by
  simp only [hessianMap, re_sum, Quaternion.re_smul, smul_eq_mul, he]
  simp
theorem outer_isHermitian {m : Type*} (g : m → Q) :
    (outer g).IsHermitian := by
  apply Matrix.ext
  intro a b
  simp [Matrix.conjTranspose_apply, outer]
theorem hessianMap_isHermitian {m s : Type*} [Fintype s] (e : s → Q)
    (H : Matrix (m × s) (m × s) ℝ) (hH : H.IsSymm) :
    (hessianMap e H).IsHermitian := by
  apply Matrix.ext
  intro a b
  simp only [Matrix.conjTranspose_apply, hessianMap, star_sum,
    Quaternion.star_smul, star_mul, star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rw [hH.apply]
theorem hessianMap_trace {m s : Type*} [Fintype m] [Fintype s] [DecidableEq s]
    (e : s → Q) (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (H : Matrix (m × s) (m × s) ℝ) (hH : H.IsSymm) :
    Matrix.trace (hessianMap e H) = ((Matrix.trace H : ℝ) : Q) := by
  have hd (a : m) : hessianMap e H a a =
      ((∑ α, H (a, α) (a, α) : ℝ) : Q) := by
    have hh := (hessianMap_isHermitian e H hH).apply a a
    rw [Quaternion.star_eq_self] at hh
    rw [hh, hessianMap_diagonal_re e he]
  simp only [Matrix.trace, Matrix.diag, hd, Fintype.sum_prod_type]
  rw [coe_sum]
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
theorem hessianMap_tensor {m s : Type*} [Fintype s] (e : s → Q)
    (ξ η : m × s → ℝ) :
    hessianMap e (Matrix.of (fun a b => ξ a * η b)) =
      Matrix.of (fun a b => gradientMap e ξ a * star (gradientMap e η b)) := by
  apply Matrix.ext
  intro a b
  simp only [hessianMap, Matrix.of_apply, gradientMap, star_sum, Quaternion.star_smul,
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
theorem outer_mulVec {m : Type*} [Fintype m] (g x : m → Q) (a : m) :
    (outer g *ᵥ x) a = g a * ∑ b, star (g b) * x b := by
  simp [Matrix.mulVec, dotProduct, outer, Finset.mul_sum, mul_assoc]
theorem outer_quadratic {m : Type*} [Fintype m] (g x : m → Q) :
    ∑ a, star (x a) * (outer g *ᵥ x) a =
      star (∑ a, star (g a) * x a) * (∑ a, star (g a) * x a) := by
  simp only [outer_mulVec, star_sum, star_mul, star_star, Finset.sum_mul, mul_assoc]
theorem outer_quadratic_nonneg {m : Type*} [Fintype m] (g x : m → Q) :
    0 ≤ (∑ a, star (x a) * (outer g *ᵥ x) a).re := by
  rw [outer_quadratic]
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  nlinarith [sq_nonneg (∑ a, star (g a) * x a).re,
    sq_nonneg (∑ a, star (g a) * x a).imI,
    sq_nonneg (∑ a, star (g a) * x a).imJ,
    sq_nonneg (∑ a, star (g a) * x a).imK]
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
open Filter Set
open scoped Topology
noncomputable section
namespace Rp.Dir
theorem second_deriv_nonpos_of_localMax {f : ℝ → ℝ} {a : ℝ}
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f a) :
    deriv (deriv f) a ≤ 0 := by
  have htaylor (x : ℝ) : taylorWithinEval f 2 univ a x =
      f a + (x - a) ^ 2 / 2 * deriv (deriv f) a := by
    simp [taylorWithinEval_succ, iteratedDerivWithin_univ, iteratedDeriv_succ,
      hmax.deriv_eq_zero]
    ring_nf
    simp
  have hlim := (taylor_isLittleO_univ (x₀ := a) hf).tendsto_div_nhds_zero
  have hlim' : Tendsto (fun x ↦ (f x - f a) / (x - a) ^ 2)
      (𝓝[≠] a) (𝓝 (deriv (deriv f) a / 2)) := by
    have hadd := (hlim.mono_left (show 𝓝[≠] a ≤ 𝓝 a from nhdsWithin_le_nhds)).add_const
      (deriv (deriv f) a / 2)
    simp only [zero_add] at hadd
    apply hadd.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x - a ≠ 0 := sub_ne_zero.mpr hx
    rw [htaylor]
    field_simp
    ring
  have hle : ∀ᶠ x in 𝓝[≠] a, (f x - f a) / (x - a) ^ 2 ≤ 0 := by
    filter_upwards [hmax.filter_mono nhdsWithin_le_nhds] with x hx
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sq_nonneg _)
  have h := le_of_tendsto hlim' hle
  linarith
theorem hessian_nonpos_of_localMax
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) (v : E) :
    (fderiv ℝ (fderiv ℝ f) x v) v ≤ 0 := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • v)
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hg (t : ℝ) : HasDerivAt g (fderiv ℝ f (x + t • v) v) t :=
    ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (hline t)
  have hgd : deriv g = fun t ↦ fderiv ℝ f (x + t • v) v :=
    funext fun t ↦ (hg t).deriv
  have hf' : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hsecond : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x + t • v) v)
      ((fderiv ℝ (fderiv ℝ f) x v) v) 0 := by
    have hh := hf'.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (hline 0)
    simpa [Function.comp_def] using HasDerivAt.clm_apply hh (hasDerivAt_const 0 v)
  have hgcont : ContDiff ℝ 2 g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hlinecont : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
  have hlinet : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using hlinecont.tendsto 0
  have hmaxg : IsLocalMax g 0 := by
    change ∀ᶠ t in 𝓝 0, g t ≤ g 0
    simpa [g] using hlinet.eventually hmax
  have h := second_deriv_nonpos_of_localMax hgcont hmaxg
  rw [hgd, hsecond.deriv] at h
  exact h
end Rp.Dir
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
public def realGradient {m s : ℕ} (f : CoordinateSpace m s → ℝ) (x : CoordinateSpace m s) :
    Fin m × Fin s → ℝ :=
  fun i ↦ fderiv ℝ f x (coordinateVector i)
public def realHessian {m s : ℕ} (f : CoordinateSpace m s → ℝ) (x : CoordinateSpace m s) :
    Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ :=
  fun i j ↦ (fderiv ℝ (fderiv ℝ f) x (coordinateVector i)) (coordinateVector j)
public def quaternionHessian {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : CoordinateSpace m s → ℝ) (x : CoordinateSpace m s) :
    Matrix (Fin m) (Fin m) (Quaternion ℝ) :=
  Rp.Quat.hessianMap e (realHessian f x)
public def quaternionGradient {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : CoordinateSpace m s → ℝ) (x : CoordinateSpace m s) : Fin m → Quaternion ℝ :=
  Rp.Quat.gradientMap e (realGradient f x)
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
theorem realHessian_isSymm {m s : ℕ} {f : CoordinateSpace m s → ℝ}
    {x : CoordinateSpace m s} (hf : ContDiffAt ℝ 2 f x) :
    (realHessian f x).IsSymm := by
  apply Matrix.ext
  intro i j
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq (coordinateVector j) (coordinateVector i)
theorem quaternionHessian_isHermitian {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace m s → ℝ} {x : CoordinateSpace m s}
    (hf : ContDiffAt ℝ 2 f x) :
    (quaternionHessian e f x).IsHermitian :=
  Rp.Quat.hessianMap_isHermitian e _ (realHessian_isSymm hf)
theorem realHessian_trace {m s : ℕ} (f : CoordinateSpace m s → ℝ)
    (x : CoordinateSpace m s) :
    Matrix.trace (realHessian f x) = Laplacian.laplacian f x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin m × Fin s) ℝ)]
  simp [Matrix.trace, Matrix.diag, realHessian, coordinateVector, iteratedFDeriv_two_apply]
theorem quaternionHessian_trace {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    {f : CoordinateSpace m s → ℝ} {x : CoordinateSpace m s}
    (hf : ContDiffAt ℝ 2 f x) :
    Matrix.trace (quaternionHessian e f x) =
      ((Laplacian.laplacian f x : ℝ) : Quaternion ℝ) := by
  rw [quaternionHessian, Rp.Quat.hessianMap_trace e he _ (realHessian_isSymm hf), realHessian_trace]
theorem hessian_norm_sq_bilinear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v w : E) : (fderiv ℝ (fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2)) x v) w =
      2 * inner ℝ v w := by
  rw [fderiv_norm_sq, fderiv_const_smul (innerSL ℝ).differentiableAt]
  simp only [ContinuousLinearMap.fderiv, smul_apply]
  change (2 : ℕ) • (inner ℝ v w) = 2 * inner ℝ v w
  simp [two_smul, two_mul]
theorem realHessian_norm_sq {m s : ℕ} (x : CoordinateSpace m s) :
    realHessian (fun y : CoordinateSpace m s ↦ ‖y‖ ^ 2) x =
      (2 : ℝ) • (1 : Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ) := by
  ext i j
  simp [realHessian, hessian_norm_sq_bilinear, coordinateVector,
    EuclideanSpace.inner_single_left, PiLp.single_apply, Matrix.one_apply]
theorem realHessian_bilinear {m s : ℕ} (f : CoordinateSpace m s → ℝ)
    (x v w : CoordinateSpace m s) :
    (∑ i, ∑ j, v i * realHessian f x i j * w j) =
      (fderiv ℝ (fderiv ℝ f) x v) w := by
  have hv : (∑ i, v i • coordinateVector i) = v := by
    simpa [coordinateVector] using (EuclideanSpace.basisFun (Fin m × Fin s) ℝ).sum_repr v
  have hw : (∑ i, w i • coordinateVector i) = w := by
    simpa [coordinateVector] using (EuclideanSpace.basisFun (Fin m × Fin s) ℝ).sum_repr w
  symm
  calc
    (fderiv ℝ (fderiv ℝ f) x v) w =
        (fderiv ℝ (fderiv ℝ f) x (∑ i, v i • coordinateVector i))
          (∑ j, w j • coordinateVector j) := by rw [hv, hw]
    _ = _ := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold realHessian
      ring
theorem realHessian_neg_posSemidef_of_localMax {m s : ℕ}
    {f : CoordinateSpace m s → ℝ} {x : CoordinateSpace m s}
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) :
    (-realHessian f x).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, ?_⟩
  · exact (Matrix.isHermitian_iff_isSymm.mpr (realHessian_isSymm hf.contDiffAt)).neg
  · intro z
    let v : CoordinateSpace m s := WithLp.toLp 2 z
    have h := hessian_nonpos_of_localMax hf hmax v
    rw [← realHessian_bilinear f x v v] at h
    have heq : star z ⬝ᵥ (-realHessian f x *ᵥ z) =
        -(∑ i, ∑ j, v i * realHessian f x i j * v j) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum, neg_mul, mul_neg, Finset.sum_neg_distrib]
      simp only [v, mul_assoc]
    rw [heq]
    exact neg_nonneg.mpr h
end Rp.Dir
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
theorem quaternionForm_add {m : ℕ} (A B : Matrix (Fin m) (Fin m) (Quaternion ℝ))
    (z : Fin m → Quaternion ℝ) : quaternionForm (A + B) z =
      quaternionForm A z + quaternionForm B z := by
  simp [quaternionForm, mul_add, add_mul, Finset.sum_add_distrib]
theorem quaternionForm_sum {m : ℕ} {ι : Type*} (t : Finset ι)
    (A : ι → Matrix (Fin m) (Fin m) (Quaternion ℝ)) (z : Fin m → Quaternion ℝ) :
    quaternionForm (∑ k ∈ t, A k) z = ∑ k ∈ t, quaternionForm (A k) z := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [quaternionForm]
  | @insert k t hk ih => simp [hk, quaternionForm_add, ih]
theorem hessianMap_sum {m s : ℕ} {ι : Type*} (t : Finset ι)
    (e : Fin s → Quaternion ℝ) (A : ι → Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ) :
    Rp.Quat.hessianMap e (∑ k ∈ t, A k) = ∑ k ∈ t, Rp.Quat.hessianMap e (A k) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Matrix.ext
    intro i j
    simp [Rp.Quat.hessianMap]
  | @insert k t hk ih => simp [hk, Rp.Quat.hessianMap_add, ih]
theorem quaternionForm_outer_nonneg {m : ℕ} (g z : Fin m → Quaternion ℝ) :
    0 ≤ (quaternionForm (Rp.Quat.outer g) z).re := by
  simpa only [quaternionForm, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    using Rp.Quat.outer_quadratic_nonneg g z
theorem hessianMap_nonneg {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {H : Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ} (hH : H.PosSemidef)
    (z : Fin m → Quaternion ℝ) : 0 ≤ (quaternionForm (Rp.Quat.hessianMap e H) z).re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  rw [Matrix.star_eq_conjTranspose]
  have hC : Cᴴ * C = ∑ k, Matrix.of (fun i j ↦ C k i * C k j) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply]
  rw [hC, hessianMap_sum]
  have hrow (k : Fin m × Fin s) :
      Rp.Quat.hessianMap e (Matrix.of (fun i j ↦ C k i * C k j)) =
        Rp.Quat.outer (Rp.Quat.gradientMap e (fun i ↦ C k i)) := Rp.Quat.hessianMap_rankOne e (fun i ↦ C k i)
  simp_rw [hrow]
  rw [quaternionForm_sum]
  have hre : (∑ k, quaternionForm (Rp.Quat.outer (Rp.Quat.gradientMap e (fun i ↦ C k i))) z).re =
      ∑ k, (quaternionForm (Rp.Quat.outer (Rp.Quat.gradientMap e (fun i ↦ C k i))) z).re := by
    let F : Fin m × Fin s → Quaternion ℝ := fun k ↦
      quaternionForm (Rp.Quat.outer (Rp.Quat.gradientMap e (fun i ↦ C k i))) z
    change (∑ k, F k).re = ∑ k, (F k).re
    generalize (Finset.univ : Finset (Fin m × Fin s)) = t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert k t hk ih => simp [hk, ih]
  rw [hre]
  exact Finset.sum_nonneg fun k _ ↦ quaternionForm_outer_nonneg _ _
theorem hessianMap_one {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α, e α * star (e α) = 1) :
    Rp.Quat.hessianMap (m := Fin m) e (1 : Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ) =
      s • (1 : Matrix (Fin m) (Fin m) (Quaternion ℝ)) := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    simp [Rp.Quat.hessianMap, Matrix.one_apply, he]
  · simp [Rp.Quat.hessianMap, hij]
theorem quaternionHessian_four_norm_sq {m : ℕ} (x : CoordinateSpace m 4) :
    quaternionHessian Rp.Quat.fourSlots (fun y : CoordinateSpace m 4 ↦ ‖y‖ ^ 2) x =
      (8 : ℝ) • (1 : Matrix (Fin m) (Fin m) (Quaternion ℝ)) := by
  have he (α : Fin 4) : Rp.Quat.fourSlots α * star (Rp.Quat.fourSlots α) = 1 := by
    fin_cases α <;> ext <;> norm_num [Rp.Quat.fourSlots, Quaternion.re_mul]
  unfold quaternionHessian
  rw [realHessian_norm_sq, Rp.Quat.hessianMap_smul, hessianMap_one Rp.Quat.fourSlots he]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num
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
theorem pfaffian_smul (n : ℕ) (c : ℂ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffian n (c • M) = c ^ n * pfaffian n M := by
  unfold pfaffian
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [mul_left_comm _ (c ^ n)]
  rw [← Finset.mul_sum]
  ring
theorem skewQuaternion_smul (c : ℝ) (q : Quaternion ℝ) :
    skewQuaternion (c • q) = (c : ℂ) • skewQuaternion q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [skewQuaternion, quaternionMatrix, symplecticUnit, Matrix.mul_apply,
      Fin.sum_univ_two]
theorem mooreDet_smul (n : ℕ) (c : ℝ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDet n (c • A) = c ^ n * mooreDet n A := by
  have h : skewComplexify (c • A) = (c : ℂ) • skewComplexify A := by
    ext ⟨i, a⟩ ⟨j, b⟩
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
      (skewQuaternion_smul c (A i j))
  unfold mooreDet
  rw [h, pfaffian_smul, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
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
theorem prod_affine_of_sparse {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] (f g : I → R)
    (hg : ∀ i j, i ≠ j → g i = 0 ∨ g j = 0) (t : R) :
    (∏ i, (f i + t * g i)) =
      (∏ i, f i) + t * ((∏ i, (f i + g i)) - ∏ i, f i) := by
  classical
  by_cases hz : ∀ i, g i = 0
  · simp [hz]
  · obtain ⟨k, hk⟩ := not_forall.mp hz
    have hzero (i : I) (hi : i ≠ k) : g i = 0 := (hg i k hi).resolve_right hk
    have hp (s : R) : (∏ i, (f i + s * g i)) =
        (f k + s * g k) * ∏ i ∈ Finset.univ.erase k, f i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [hzero i (Finset.ne_of_mem_erase hi), mul_zero, add_zero]
    have hbase : (∏ i, f i) = f k * ∏ i ∈ Finset.univ.erase k, f i :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
    have hone := hp 1
    simp only [one_mul] at hone
    rw [hp, hone, hbase]
    ring
public def pairedPerturbation (n : ℕ) (k : Fin n) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  fun i j => if i = (k, 0) ∧ j = (k, 1) then 1
    else if i = (k, 1) ∧ j = (k, 0) then -1 else 0
theorem pairedPerturbation_support (n : ℕ) (k : Fin n)
    (i j : Fin n × Fin 2) (h : pairedPerturbation n k i j ≠ 0) :
    i = (k, 0) ∨ j = (k, 0) := by
  by_contra hh
  simp only [not_or] at hh
  simp [pairedPerturbation, hh.1, hh.2] at h
theorem pairedPerturbation_sparse (n : ℕ) (k : Fin n)
    (σ : Equiv.Perm (Fin n × Fin 2)) (i j : Fin n) (hij : i ≠ j) :
    pairedPerturbation n k (σ (i, 0)) (σ (i, 1)) = 0 ∨
      pairedPerturbation n k (σ (j, 0)) (σ (j, 1)) = 0 := by
  by_contra hh
  simp only [not_or] at hh
  have hi := pairedPerturbation_support n k _ _ hh.1
  have hj := pairedPerturbation_support n k _ _ hh.2
  rcases hi with hi | hi <;> rcases hj with hj | hj
  all_goals
    have he := σ.injective (hi.trans hj.symm)
    exact hij (congrArg Prod.fst he)
theorem pfaffian_add_paired (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) (k : Fin n) (t : ℂ) :
    pfaffian n (M + t • pairedPerturbation n k) =
      pfaffian n M + t * (pfaffian n (M + pairedPerturbation n k) - pfaffian n M) := by
  unfold pfaffian
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [prod_affine_of_sparse _ _ (pairedPerturbation_sparse n k _)]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [mul_left_comm _ t]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring
public noncomputable def coordinateProjector (n : ℕ) (k : Fin n) : Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  fun i j => if i = k ∧ j = k then 1 else 0
theorem skewComplexify_coordinateProjector (n : ℕ) (k : Fin n) :
    skewComplexify (coordinateProjector n k) = pairedPerturbation n k := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    fin_cases a <;> fin_cases b <;>
    simp [coordinateProjector, pairedPerturbation, skewComplexify, skewQuaternion,
      quaternionMatrix, symplecticUnit, Matrix.mul_apply, Fin.sum_univ_two, hi, hj] <;> rfl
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
theorem mooreDet_add_coordinate (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (k : Fin n) (t : ℝ) :
    mooreDet n (A + t • coordinateProjector n k) =
      mooreDet n A + t * (mooreDet n (A + coordinateProjector n k) - mooreDet n A) := by
  unfold mooreDet
  rw [skewComplexify_add, skewComplexify_real_smul, skewComplexify_coordinateProjector,
    pfaffian_add_paired]
  rw [skewComplexify_add, skewComplexify_coordinateProjector]
  simp
theorem hasDerivAt_mooreDet_coordinate (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (k : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mooreDet n (A + s • coordinateProjector n k))
      (mooreDet n (A + coordinateProjector n k) - mooreDet n A) t := by
  have hf : (fun s : ℝ => mooreDet n (A + s • coordinateProjector n k)) =
      fun s => mooreDet n A + s *
        (mooreDet n (A + coordinateProjector n k) - mooreDet n A) := by
    funext s
    exact mooreDet_add_coordinate n A k s
  rw [hf]
  convert! ((hasDerivAt_id t).mul_const
    (mooreDet n (A + coordinateProjector n k) - mooreDet n A)).const_add
      (mooreDet n A) using 1
  simp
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
theorem mooreDet_gram (n : ℕ) (B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDet n (B * Bᴴ) = (complexify B).det.re := by
  simpa only [Matrix.mul_one, mooreDet_identity, mul_one] using
    mooreDet_congruence n (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) B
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
theorem complex_trace_mul_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same C).trace_nonneg).1
theorem complexify_inverse_posDef (n : ℕ)
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hAC : A * C = 1) :
    (complexify C).PosDef := by
  have h : complexify A * complexify C = 1 := by
    rw [← complexify_mul, hAC, complexify_one]
  rw [← Matrix.inv_eq_right_inv h]
  exact hA.inv
theorem mooreDifferential_nonneg (n : ℕ)
    (A D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : (complexify D).PosSemidef)
    (hAC : A * C = 1) (hCA : C * A = 1) (hdet : 0 ≤ mooreDet n A) :
    0 ≤ mooreDifferential n A D := by
  rw [mooreDifferential_inverse n A D C (isHermitian_of_complexify hA.isHermitian)
    (isHermitian_of_complexify hD.isHermitian) hAC hCA]
  apply mul_nonneg hdet
  have hC := (complexify_inverse_posDef n A C hA hAC).posSemidef
  have h := complex_trace_mul_nonneg hC hD
  rw [← complexify_mul, complexify_trace_real] at h
  linarith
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
theorem complexify_posSemidef_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian) :
    (complexify A).PosSemidef ↔ ∀ z, 0 ≤ (Rp.Dir.quaternionForm A z).re := by
  constructor
  · intro h z
    have hz := h.dotProduct_mulVec_nonneg (complexVector z)
    have hre := (Complex.nonneg_iff.mp hz).1
    simpa only [complexVector_quadratic_re] using hre
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (complexify_isHermitian hA) ?_
    intro v
    apply Complex.nonneg_iff.mpr
    constructor
    · have hz := h (quaternionVector v)
      rwa [← complexVector_quadratic_re, complexVector_quaternionVector] at hz
    · exact (hermitian_quadratic_im (complexify_isHermitian hA) v).symm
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
theorem complexify_hessianMap_posSemidef {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ} (hH : H.PosSemidef) :
    (complexify (Rp.Quat.hessianMap e H)).PosSemidef := by
  apply (complexify_posSemidef_iff (Rp.Quat.hessianMap_isHermitian e H (show H.IsSymm by change Hᵀ = H; simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH.isHermitian))).mpr
  exact Rp.Dir.hessianMap_nonneg e hH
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
open Matrix Set
open scoped MatrixOrder ComplexOrder
theorem complexify_zero {m n : Type*} :
    complexify (0 : Matrix m n (Quaternion ℝ)) = 0 := by
  apply Matrix.ext
  intro ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M a b) quaternionMatrix_zero
theorem complex_congruence_diag {ι : Type*} [Fintype ι]
    (A C : Matrix ι ι ℂ) (i : ι) :
    (C * A * Cᴴ) i i =
      star (fun j ↦ star (C i j)) ⬝ᵥ A *ᵥ (fun j ↦ star (C i j)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
    Pi.star_apply, star_star, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
theorem complex_trace_mul_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosSemidef) (hB0 : B ≠ 0) :
    0 < (A * B).trace.re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [star_eq_conjTranspose] at hB0 ⊢
  have hC0 : C ≠ 0 := by
    intro h
    apply hB0
    simp [h]
  obtain ⟨i, j, hij⟩ : ∃ i j, C i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hC0 (Matrix.ext h)
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hP := hA.posSemidef.mul_mul_conjTranspose_same C
  have heq : (C * A * Cᴴ).trace.re = ∑ k, ((C * A * Cᴴ) k k).re := by
    simp [Matrix.trace]
  rw [heq]
  apply Finset.sum_pos'
  · intro k _
    exact (Complex.nonneg_iff.mp (hP.diag_nonneg (i := k))).1
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [complex_congruence_diag]
    apply (Complex.pos_iff.mp (hA.dotProduct_mulVec_pos ?_)).1
    intro h
    have he := congrFun h j
    simp only [Pi.zero_apply, star_eq_zero] at he
    exact hij he
theorem mooreDifferential_nonneg_of_posDef {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : (complexify D).PosSemidef) :
    0 ≤ mooreDifferential n A D := by
  obtain ⟨C, hAC, hCA⟩ := exists_quaternion_inverse_of_complexify_posDef A hA
  exact mooreDifferential_nonneg n A D C hA hD hAC hCA
    (mooreDet_pos_of_complexify_posDef A hA).le
theorem mooreDifferential_pos_of_posDef {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : (complexify D).PosSemidef) (hD0 : D ≠ 0) :
    0 < mooreDifferential n A D := by
  rw [mooreDifferential_eq_complex_inverse A D hA (isHermitian_of_complexify hD.isHermitian)]
  apply mul_pos (mooreDet_pos_of_complexify_posDef A hA)
  apply div_pos _ (by norm_num)
  apply complex_trace_mul_pos hA.inv hD
  intro he
  apply hD0
  apply complexify_injective
  exact he.trans complexify_zero.symm
theorem hasDerivAt_mooreDet_affine {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ) :
    HasDerivAt (fun s ↦ mooreDet n (A + s • D)) (mooreDifferential n (A + t • D) D) t := by
  apply hasDerivAt_mooreDet_path
  intro i j
  convert! (hasDerivAt_const t (A i j)).add ((hasDerivAt_id t).smul_const (D i j)) using 1
  simp
theorem mooreDet_le_of_posSemidef_difference {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : (complexify (B - A)).PosSemidef) :
    mooreDet n A ≤ mooreDet n B := by
  let D := B - A
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (complexify (A + t • D)).PosDef := by
    rw [complexify_add, complexify_real_smul]
    exact hA.add_posSemidef (hD.smul ht.1)
  have hcont : ContinuousOn (fun t ↦ mooreDet n (A + t • D)) (Icc (0 : ℝ) 1) :=
    fun t _ ↦ (hasDerivAt_mooreDet_affine A D t).continuousAt.continuousWithinAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1) hcont
    (fun t _ ↦ (hasDerivAt_mooreDet_affine A D t).hasDerivWithinAt)
    (fun t ht ↦ mooreDifferential_nonneg_of_posDef _ _ (hpos t (interior_subset ht)) hD)
  simpa [D] using hm (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) zero_le_one
theorem mooreDet_lt_of_posSemidef_difference {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : (complexify (B - A)).PosSemidef) (hBA : B ≠ A) :
    mooreDet n A < mooreDet n B := by
  let D := B - A
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hBA
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (complexify (A + t • D)).PosDef := by
    rw [complexify_add, complexify_real_smul]
    exact hA.add_posSemidef (hD.smul ht.1)
  have hcont : ContinuousOn (fun t ↦ mooreDet n (A + t • D)) (Icc (0 : ℝ) 1) :=
    fun t _ ↦ (hasDerivAt_mooreDet_affine A D t).continuousAt.continuousWithinAt
  have hm := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (0 : ℝ) 1) hcont
    (fun t _ ↦ (hasDerivAt_mooreDet_affine A D t).hasDerivWithinAt)
    (fun t ht ↦ mooreDifferential_pos_of_posDef _ _ (hpos t (interior_subset ht)) hD hD0)
  simpa [D] using hm (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) zero_lt_one
end Rp.Moore
end
end
section
noncomputable section
namespace Rp.Moore
open Matrix Set Filter
open scoped MatrixOrder ComplexOrder Topology
theorem complexify_add_pos_identity {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) {t : ℝ} (ht : 0 < t) :
    (complexify (A + t • 1)).PosDef := by
  rw [complexify_add, complexify_real_smul, complexify_one]
  exact Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul ht)
theorem mooreDet_nonneg_of_complexify_posSemidef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) : 0 ≤ mooreDet n A := by
  have hc := (hasDerivAt_mooreDet_affine A 1 0).continuousAt
  have ht : Tendsto (fun t : ℝ ↦ mooreDet n (A + t • 1)) (𝓝[>] 0)
      (𝓝 (mooreDet n (A + (0 : ℝ) • 1))) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ mooreDet n (A + t • 1) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (mooreDet_pos_of_complexify_posDef _ (complexify_add_pos_identity A hA ht)).le
  simpa only [zero_smul, add_zero] using ge_of_tendsto ht hpos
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
theorem continuous_mooreDifferential (n : ℕ) :
    Continuous (fun p : Matrix (Fin n) (Fin n) (Quaternion ℝ) ×
      Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ mooreDifferential n p.1 p.2) := by
  unfold mooreDifferential pfaffianDifferential
  apply Complex.continuous_re.comp
  apply continuous_const.mul
  apply continuous_finsetSum
  intro σ _
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  apply Continuous.mul
  · apply continuous_finsetProd
    intro j _
    exact (continuous_skewComplexify_entry (σ (j, 0)) (σ (j, 1))).comp continuous_fst
  · exact (continuous_skewComplexify_entry (σ (i, 0)) (σ (i, 1))).comp continuous_snd
end Rp.Moore
end
end
section
noncomputable section
namespace Rp.Moore
open Matrix Rp.Dir Rp.Quat
open scoped MatrixOrder ComplexOrder
public def quaternionDualVector (L : Quaternion ℝ →ₗ[ℝ] ℝ) : Quaternion ℝ :=
  OAI.QCompat.mkQ (L 1) (L (OAI.QCompat.mkQ 0 1 0 0)) (L (OAI.QCompat.mkQ 0 0 1 0)) (L (OAI.QCompat.mkQ 0 0 0 1))
theorem quaternionDualVector_apply (L : Quaternion ℝ →ₗ[ℝ] ℝ) (q : Quaternion ℝ) :
    (star (quaternionDualVector L) * q).re = L q := by
  have hq : q = q.re • (1 : Quaternion ℝ) + q.imI • OAI.QCompat.mkQ 0 1 0 0 +
      q.imJ • OAI.QCompat.mkQ 0 0 1 0 + q.imK • OAI.QCompat.mkQ 0 0 0 1 := by
    ext <;> simp
  have hL : L q = q.re * L 1 + q.imI * L (OAI.QCompat.mkQ 0 1 0 0) +
      q.imJ * L (OAI.QCompat.mkQ 0 0 1 0) + q.imK * L (OAI.QCompat.mkQ 0 0 0 1) := by
    conv_lhs => rw [hq]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hL]
  simp [quaternionDualVector]
  ring
public def quaternionEntryLinear {n : ℕ} (i j : Fin n) :
    Quaternion ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) (Quaternion ℝ) where
  toFun := Matrix.single i j
  map_add' := Matrix.single_add i j
  map_smul' := fun c q ↦ (Matrix.smul_single c i j q).symm
public def mooreDifferentialLinear (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] ℝ where
  toFun := mooreDifferential n A
  map_add' := mooreDifferential_add n A
  map_smul' := fun c D ↦ mooreDifferential_smul n c A D
public def rawCofactor (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  fun i j ↦ star (quaternionDualVector ((mooreDifferentialLinear n A).comp
    (quaternionEntryLinear j i)))
public def realTrace {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : ℝ := A.trace.re
theorem quaternion_re_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (s.sum f).re = s.sum (fun i ↦ (f i).re) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]
theorem realTrace_mul_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (A * B) = realTrace (B * A) := by
  change (∑ i, (A * B) i i).re = (∑ i, (B * A) i i).re
  simpa only [quaternion_re_sum] using quaternionRealTrace_mul_comm n A B
theorem realTrace_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace Aᴴ = realTrace A := by
  simp [realTrace, Matrix.trace_conjTranspose]
theorem realTrace_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (A + B) = realTrace A + realTrace B := by simp [realTrace]
theorem realTrace_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (c • A) = c * realTrace A := by simp [realTrace]
theorem rawCofactor_pairing (n : ℕ) (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (rawCofactor n A * D) = mooreDifferential n A D := by
  change (∑ i, (rawCofactor n A * D) i i).re = mooreDifferentialLinear n A D
  conv_rhs => rw [Matrix.matrix_eq_sum_single D]
  simp only [map_sum, quaternion_re_sum, Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact quaternionDualVector_apply ((mooreDifferentialLinear n A).comp (quaternionEntryLinear i j))
    (D i j)
public def mooreCofactor (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  (1 / 2 : ℝ) • (rawCofactor n A + (rawCofactor n A)ᴴ)
theorem realTrace_star_left {n : ℕ} (C D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : D.IsHermitian) : realTrace (Cᴴ * D) = realTrace (C * D) := by
  have hDe : Dᴴ = D := hD
  calc
    realTrace (Cᴴ * D) = realTrace (D * C)ᴴ := by rw [Matrix.conjTranspose_mul, hDe]
    _ = realTrace (D * C) := realTrace_conjTranspose _
    _ = realTrace (C * D) := realTrace_mul_comm _ _
theorem mooreCofactor_pairing (n : ℕ) (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : D.IsHermitian) : realTrace (mooreCofactor n A * D) = mooreDifferential n A D := by
  rw [mooreCofactor, Matrix.smul_mul, Matrix.add_mul, realTrace_smul, realTrace_add,
    realTrace_star_left _ _ hD, rawCofactor_pairing]
  ring
end Rp.Moore
end
end
section
namespace Rp.Moore
open Matrix
theorem mooreDet_zero_of_normalized_kernel (n : ℕ)
    (H : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hH : H.IsHermitian)
    (v : Fin n → Quaternion ℝ) (k : Fin n) (hvk : v k = 1)
    (hv : H *ᵥ v = 0) : mooreDet n H = 0 := by
  let e : Fin n → Quaternion ℝ := Pi.single k 1
  let R : Matrix (Fin n) (Fin n) (Quaternion ℝ) := 1 - vecMulVec v e
  have hHeq : Hᴴ = H := hH
  have hright : H * R = H := by
    dsimp only [R]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, hv]
    simp
  have hleft : Rᴴ * H = H := by
    simpa only [Matrix.conjTranspose_mul, hHeq] using congrArg Matrix.conjTranspose hright
  have hcong : Rᴴ * H * (Rᴴ)ᴴ = H := by
    rw [Matrix.conjTranspose_conjTranspose, hleft, hright]
  have hdet : (complexify R).det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero (k, 0)
    rintro ⟨j, b⟩
    have hrow : R k j = 0 := by
      simp [R, e, Matrix.one_apply, vecMulVec_apply, hvk, Pi.single_apply, eq_comm]
    change quaternionMatrix (R k j) 0 b = 0
    rw [hrow, quaternionMatrix_zero]
    rfl
  have h := mooreDet_congruence n H Rᴴ
  rw [hcong, complexify_star, Matrix.det_conjTranspose, hdet] at h
  simpa using h
end Rp.Moore
end
section
noncomputable section
namespace Rp.Moore
open Matrix
theorem realTrace_mul_single {n : ℕ} (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (i j : Fin n) (q : Quaternion ℝ) :
    realTrace (C * Matrix.single i j q) = (C j i * q).re := by
  change (∑ k, ∑ l, C k l * Matrix.single i j q l k).re = (C j i * q).re
  simp [Matrix.single, ite_and, mul_ite]
end Rp.Moore
end
end
section
noncomputable section
namespace Rp.Moore
open Matrix Rp.Dir
open scoped MatrixOrder ComplexOrder
theorem coordinateProjector_eq_single (n : ℕ) (k : Fin n) :
    coordinateProjector n k = Matrix.single k k (1 : Quaternion ℝ) := by
  apply Matrix.ext
  intro i j
  simp [coordinateProjector, Matrix.single, eq_comm]
theorem coordinateProjector_isHermitian (n : ℕ) (k : Fin n) :
    (coordinateProjector n k).IsHermitian := by
  apply Matrix.ext
  intro i j
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [Matrix.conjTranspose_apply, coordinateProjector, hi, hj]
theorem mooreCofactor_diag (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (k : Fin n) :
    (mooreCofactor n A k k).re =
      mooreDet n (A + coordinateProjector n k) - mooreDet n A := by
  have hd := (hasDerivAt_mooreDet_affine A (coordinateProjector n k) 0).unique
    (hasDerivAt_mooreDet_coordinate n A k 0)
  simp only [zero_smul, add_zero] at hd
  calc
    (mooreCofactor n A k k).re = realTrace (mooreCofactor n A * coordinateProjector n k) := by
      rw [coordinateProjector_eq_single, realTrace_mul_single, mul_one]
    _ = mooreDifferential n A (coordinateProjector n k) :=
      mooreCofactor_pairing n A _ (coordinateProjector_isHermitian n k)
    _ = _ := hd
end Rp.Moore
end
end
section
noncomputable section
namespace Rp.Moore
open Matrix Rp.Quat
theorem exists_right_inverse_of_mulVec_injective {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hi : Function.Injective A.mulVec) :
    ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ), A * C = 1 := by
  have hs : Function.Surjective (quaternionMulVecLinear A) :=
    LinearMap.surjective_of_injective hi
  choose v hv using hs
  let C : Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun i j ↦ v (Pi.single j 1) i
  refine ⟨C, ?_⟩
  apply Matrix.ext
  intro i j
  have h := congrFun (hv (Pi.single j 1)) i
  change (A *ᵥ v (Pi.single j 1)) i = (Pi.single j (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i at h
  change (A *ᵥ v (Pi.single j 1)) i = (1 : Matrix _ _ _) i j
  simpa only [Matrix.one_apply, Pi.single_apply, eq_comm] using h
public def columnExtension {n : ℕ} (v : Fin n → Quaternion ℝ) (k : Fin n) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  1 + vecMulVec (v - Pi.single k 1) (Pi.single k 1)
theorem columnExtension_mulVec {n : ℕ} (v x : Fin n → Quaternion ℝ) (k : Fin n) :
    columnExtension v k *ᵥ x = fun i ↦ x i +
      (v i - (Pi.single k (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i) * x k := by
  funext i
  rw [columnExtension, Matrix.add_mulVec, Matrix.one_mulVec]
  change x i + (∑ j, ((v i - (Pi.single k (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i) *
    (Pi.single k (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) j) * x j) = _
  simp [Pi.single_apply, mul_ite, ite_mul]
theorem columnExtension_mulVec_injective {n : ℕ} (v : Fin n → Quaternion ℝ)
    (k : Fin n) (hk : v k ≠ 0) : Function.Injective (columnExtension v k).mulVec := by
  change Function.Injective (quaternionMulVecLinear (columnExtension v k))
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have he : columnExtension v k *ᵥ x = 0 := hx
  have hh := congrFun he k
  rw [columnExtension_mulVec] at hh
  simp only [Pi.single_eq_same, Pi.zero_apply] at hh
  have hvx : v k * x k = 0 := by
    calc
      v k * x k = x k + (v k - 1) * x k := by noncomm_ring
      _ = 0 := hh
  have hxk : x k = 0 := (mul_eq_zero.mp hvx).resolve_left hk
  funext i
  have hi := congrFun he i
  rw [columnExtension_mulVec] at hi
  simpa only [hxk, mul_zero, add_zero] using hi
theorem columnExtension_column {n : ℕ} (v : Fin n → Quaternion ℝ) (k : Fin n) :
    columnExtension v k *ᵥ Pi.single k 1 = v := by
  rw [columnExtension_mulVec]
  funext i
  simp
theorem outer_congruence {n : ℕ} (B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (v : Fin n → Quaternion ℝ) : B * Rp.Quat.outer v * Bᴴ = Rp.Quat.outer (B *ᵥ v) := by
  change B * vecMulVec v (star v) * Bᴴ = vecMulVec (B *ᵥ v) (star (B *ᵥ v))
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
theorem coordinateProjector_eq_outer {n : ℕ} (k : Fin n) :
    coordinateProjector n k = Rp.Quat.outer (Pi.single k (1 : Quaternion ℝ)) := by
  apply Matrix.ext
  intro i j
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [coordinateProjector, Rp.Quat.outer, hi, hj]
theorem columnExtension_projector {n : ℕ} (v : Fin n → Quaternion ℝ) (k : Fin n) :
    columnExtension v k * coordinateProjector n k * (columnExtension v k)ᴴ = Rp.Quat.outer v := by
  rw [coordinateProjector_eq_outer, outer_congruence, columnExtension_column]
theorem mooreDet_add_outer {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreDet n (A + t • Rp.Quat.outer v) = mooreDet n A +
      t * (mooreDet n (A + Rp.Quat.outer v) - mooreDet n A) := by
  by_cases hv : v = 0
  · subst v
    have hz : Rp.Quat.outer (0 : Fin n → Quaternion ℝ) = 0 := by ext i j <;> simp [Rp.Quat.outer]
    simp only [hz, smul_zero, add_zero, sub_self, mul_zero]
  · obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    let B := columnExtension v k
    obtain ⟨C, hBC⟩ := exists_right_inverse_of_mulVec_injective B
      (columnExtension_mulVec_injective v k hk)
    let D := C * A * Cᴴ
    have hstar : Cᴴ * Bᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hBC, Matrix.conjTranspose_one]
    have hbase : B * D * Bᴴ = A := by
      calc
        B * D * Bᴴ = (B * C) * A * (Cᴴ * Bᴴ) := by simp only [D, Matrix.mul_assoc]
        _ = A := by rw [hBC, hstar, Matrix.one_mul, Matrix.mul_one]
    have hproj : B * coordinateProjector n k * Bᴴ = Rp.Quat.outer v := columnExtension_projector v k
    have hrep (s : ℝ) : B * (D + s • coordinateProjector n k) * Bᴴ = A + s • Rp.Quat.outer v := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hbase, hproj]
    have hf (s : ℝ) : mooreDet n (A + s • Rp.Quat.outer v) = (complexify B).det.re *
        (mooreDet n D + s * (mooreDet n (D + coordinateProjector n k) - mooreDet n D)) := by
      rw [← hrep s, mooreDet_congruence, mooreDet_add_coordinate]
    have h0 := hf 0
    have h1 := hf 1
    simp only [zero_smul, add_zero, zero_mul] at h0
    simp only [one_smul, one_mul] at h1
    linear_combination hf t - (1 - t) * h0 - t * h1
theorem mooreDifferential_outer {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) :
    mooreDifferential n A (Rp.Quat.outer v) = mooreDet n (A + Rp.Quat.outer v) - mooreDet n A := by
  have hc : HasDerivAt (fun s : ℝ ↦ mooreDet n (A + s • Rp.Quat.outer v))
      (mooreDet n (A + Rp.Quat.outer v) - mooreDet n A) 0 := by
    simp_rw [mooreDet_add_outer]
    convert! ((hasDerivAt_id (0 : ℝ)).mul_const
      (mooreDet n (A + Rp.Quat.outer v) - mooreDet n A)).const_add (mooreDet n A) using 1
    simp
  have hd := hasDerivAt_mooreDet_affine A (Rp.Quat.outer v) 0
  simpa only [zero_smul, add_zero] using hd.unique hc
theorem mooreDet_add_outer_differential {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreDet n (A + t • Rp.Quat.outer v) = mooreDet n A + t * mooreDifferential n A (Rp.Quat.outer v) := by
  rw [mooreDet_add_outer, mooreDifferential_outer]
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
open Filter Set
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
public def mooreLinearization {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (f : CoordinateSpace n 4 → ℝ) (x : CoordinateSpace n 4) : ℝ :=
  Rp.Moore.mooreDifferential n (A x) (quaternionHessian Rp.Quat.fourSlots f x)
theorem mooreLinearization_add_smul {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f g : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (c : ℝ) (x : CoordinateSpace n 4) :
    mooreLinearization A (fun y ↦ f y + c • g y) x =
      mooreLinearization A f x + c * mooreLinearization A g x := by
  simp only [mooreLinearization, quaternionHessian_add_smul Rp.Quat.fourSlots hf hg,
    Rp.Moore.mooreDifferential_add, Rp.Moore.mooreDifferential_smul]
theorem mooreLinearization_nonpos_of_localMax {n : ℕ}
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (Rp.Moore.complexify (A x)).PosDef) (hAC : A x * C = 1) (hCA : C * A x = 1)
    (hdet : 0 ≤ Rp.Moore.mooreDet n (A x)) (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) :
    mooreLinearization A f x ≤ 0 := by
  have hH := Rp.Moore.complexify_hessianMap_posSemidef Rp.Quat.fourSlots
    (realHessian_neg_posSemidef_of_localMax hf hmax)
  have h := Rp.Moore.mooreDifferential_nonneg n (A x) _ C hA hH hAC hCA hdet
  have hn : Rp.Quat.hessianMap Rp.Quat.fourSlots (-realHessian f x) =
      (-1 : ℝ) • quaternionHessian Rp.Quat.fourSlots f x := by
    rw [← neg_one_smul ℝ (realHessian f x), Rp.Quat.hessianMap_smul]
    rfl
  rw [hn, Rp.Moore.mooreDifferential_smul] at h
  unfold mooreLinearization
  linarith
theorem mooreDifferential_one_pos {n : ℕ} (hn : 1 ≤ n)
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (Rp.Moore.complexify A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < Rp.Moore.mooreDet n A) : 0 < Rp.Moore.mooreDifferential n A 1 := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hC := Rp.Moore.complexify_inverse_posDef n A C hA hAC
  have ht := (Complex.pos_iff.mp hC.trace_pos).1
  rw [Rp.Moore.complexify_trace_real] at ht
  rw [Rp.Moore.mooreDifferential_inverse n A 1 C (Rp.Moore.isHermitian_of_complexify hA.isHermitian)
    (by simp) hAC hCA, Matrix.mul_one]
  exact mul_pos hdet (by linarith)
theorem mooreLinearization_norm_sq_pos {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (x : CoordinateSpace n 4) (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (Rp.Moore.complexify (A x)).PosDef) (hAC : A x * C = 1) (hCA : C * A x = 1)
    (hdet : 0 < Rp.Moore.mooreDet n (A x)) :
    0 < mooreLinearization A (fun y ↦ ‖y‖ ^ 2) x := by
  rw [mooreLinearization, quaternionHessian_four_norm_sq, Rp.Moore.mooreDifferential_smul]
  exact mul_pos (by norm_num) (mooreDifferential_one_pos hn (A x) C hA hAC hCA hdet)
theorem moore_strict_maximum_principle {n : ℕ}
    {A C : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (hA : ∀ x ∈ interior K, (Rp.Moore.complexify (A x)).PosDef)
    (hAC : ∀ x ∈ interior K, A x * C x = 1)
    (hCA : ∀ x ∈ interior K, C x * A x = 1)
    (hdet : ∀ x ∈ interior K, 0 ≤ Rp.Moore.mooreDet n (A x))
    (hL : ∀ x ∈ interior K, 0 < mooreLinearization A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hf.continuous.continuousOn
  by_cases hyi : y ∈ interior K
  · have hlocal := hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hyi)
    have hnonpos := mooreLinearization_nonpos_of_localMax (C y)
      (hA y hyi) (hAC y hyi) (hCA y hyi) (hdet y hyi) hf hlocal
    exact False.elim (not_lt_of_ge hnonpos (hL y hyi))
  · exact (hmax hx).trans (hbd y hy hyi)
theorem moore_maximum_principle {n : ℕ} (hn : 1 ≤ n)
    {A C : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (hA : ∀ x ∈ interior K, (Rp.Moore.complexify (A x)).PosDef)
    (hAC : ∀ x ∈ interior K, A x * C x = 1)
    (hCA : ∀ x ∈ interior K, C x * A x = 1)
    (hdet : ∀ x ∈ interior K, 0 < Rp.Moore.mooreDet n (A x))
    (hL : ∀ x ∈ interior K, 0 ≤ mooreLinearization A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  intro x hx
  let b : CoordinateSpace n 4 → ℝ := fun y ↦ ‖y‖ ^ 2
  have hb : ContDiff ℝ 2 b := contDiff_norm_sq ℝ
  obtain ⟨z, hz, hbmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hb.continuous.continuousOn
  have hε (ε : ℝ) (hε : 0 < ε) : f x + ε * b x ≤ M + ε * b z := by
    apply moore_strict_maximum_principle hK (hf.add (hb.const_smul ε)) hA hAC hCA
      (fun y hy ↦ (hdet y hy).le) ?_ ?_ x hx
    · intro y hy
      rw [mooreLinearization_add_smul A hf hb]
      exact add_pos_of_nonneg_of_pos (hL y hy) (mul_pos hε
        (mooreLinearization_norm_sq_pos hn y (C y) (hA y hy) (hAC y hy) (hCA y hy) (hdet y hy)))
    · intro y hy hyi
      exact add_le_add (hbd y hy hyi) (mul_le_mul_of_nonneg_left (hbmax hy) hε.le)
  have ht : Tendsto (fun ε : ℝ ↦ f x + ε * b x - (M + ε * b z))
      (𝓝[>] 0) (𝓝 (f x - M)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x + ε * b x - (M + ε * b z)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ ε : ℝ in 𝓝[>] 0, f x + ε * b x - (M + ε * b z) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hpos
    exact sub_nonpos.mpr (hε ε hpos)
  have := le_of_tendsto ht hle
  linarith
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
theorem continuous_mooreAffineDifferential {X : Type*} [TopologicalSpace X]
    {n : ℕ} (A R : X → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : Continuous A) (hR : Continuous R) :
    Continuous (fun p : X × ℝ ↦ ‖Rp.Moore.mooreDifferential n (A p.1 + p.2 • R p.1) (R p.1)‖) := by
  have hc : Continuous (fun p : X × ℝ ↦ (A p.1 + p.2 • R p.1, R p.1)) := by fun_prop
  exact ((Rp.Moore.continuous_mooreDifferential n).comp
    (f := fun p : X × ℝ ↦ (A p.1 + p.2 • R p.1, R p.1)) hc).norm
end Rp.Dir
end
end
section
open Set
open scoped Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem mooreDet_add_smul_lower {n : ℕ}
    (A R : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (Rp.Moore.complexify A).PosSemidef) (hR : (Rp.Moore.complexify R).PosDef)
    {b : ℝ} (hb : 0 < b) : b ^ n * Rp.Moore.mooreDet n R ≤ Rp.Moore.mooreDet n (A + b • R) := by
  have hbR : (Rp.Moore.complexify (b • R)).PosDef := by
    rw [Rp.Moore.complexify_real_smul]
    exact hR.smul hb
  have h := Rp.Moore.mooreDet_le_of_posSemidef_difference (b • R) (A + b • R) hbR (by simpa using hA)
  simpa only [Rp.Moore.mooreDet_smul] using h
theorem moore_barrier_matrix_posDef {n : ℕ}
    (A R : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (Rp.Moore.complexify A).PosSemidef) (hR : (Rp.Moore.complexify R).PosDef)
    {b : ℝ} (hb : 0 < b) : (Rp.Moore.complexify (A + b • R)).PosDef := by
  rw [Rp.Moore.complexify_add, Rp.Moore.complexify_real_smul]
  exact Matrix.PosDef.posSemidef_add hA (hR.smul hb)
theorem exists_uniform_large_moore_barrier {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 1 ≤ n) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (A R : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (F : X → ℝ)
    (hA : ∀ x ∈ K, (Rp.Moore.complexify (A x)).PosSemidef)
    (hR : ∀ x ∈ K, (Rp.Moore.complexify (R x)).PosDef)
    (hRcont : ContinuousOn (fun x ↦ Rp.Moore.mooreDet n (R x)) K) (hF : ContinuousOn F K) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ x ∈ K, F x < Rp.Moore.mooreDet n (A x + b • R x) := by
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hKne hRcont
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hKne hF
  let d : ℝ := Rp.Moore.mooreDet n (R y)
  have hd : 0 < d := Rp.Moore.mooreDet_pos_of_complexify_posDef (R y) (hR y hy)
  let b : ℝ := max 1 ((F z + 1) / d)
  have hb : 1 ≤ b := le_max_left _ _
  have hbpos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hbd : F z < b * d := by
    have h := mul_le_mul_of_nonneg_right (le_max_right 1 ((F z + 1) / d)) hd.le
    change (F z + 1) / d * d ≤ b * d at h
    rw [div_mul_cancel₀ _ hd.ne'] at h
    linarith
  have hbpow : b ≤ b ^ n := le_self_pow₀ hb (by omega)
  refine ⟨b, hb, ?_⟩
  intro x hx
  calc
    F x ≤ F z := hmax hx
    _ < b * d := hbd
    _ ≤ b ^ n * Rp.Moore.mooreDet n (R x) :=
      mul_le_mul hbpow (hmin hx) hd.le (pow_nonneg hbpos.le _)
    _ ≤ Rp.Moore.mooreDet n (A x + b • R x) := mooreDet_add_smul_lower (A x) (R x) (hA x hx) (hR x hx) hbpos
theorem exists_uniform_small_moore_barrier {X : Type*} [TopologicalSpace X]
    {n : ℕ} {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (A R : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (F : X → ℝ)
    (hzero : ∀ x ∈ K, Rp.Moore.mooreDet n (A x) = 0)
    (hF : ContinuousOn F K) (hFpos : ∀ x ∈ K, 0 < F x)
    (hD : ContinuousOn (fun p : X × ℝ ↦
      ‖Rp.Moore.mooreDifferential n (A p.1 + p.2 • R p.1) (R p.1)‖) (K ×ˢ Icc 0 1)) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ x ∈ K, Rp.Moore.mooreDet n (A x + b • R x) < F x := by
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hKne hF
  obtain ⟨p, hp, hmax⟩ := (hK.prod (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))).exists_isMaxOn
    (hKne.prod (nonempty_Icc.mpr zero_le_one)) hD
  let d : ℝ := F y
  let C : ℝ := ‖Rp.Moore.mooreDifferential n (A p.1 + p.2 • R p.1) (R p.1)‖ + 1
  have hd : 0 < d := hFpos y hy
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound : ∀ x ∈ K, ∀ t ∈ Ico (0 : ℝ) 1,
      ‖Rp.Moore.mooreDifferential n (A x + t • R x) (R x)‖ ≤ C := by
    intro x hx t ht
    have h := hmax (show (x, t) ∈ K ×ˢ Icc 0 1 from ⟨hx, ht.1, ht.2.le⟩)
    exact h.trans (by dsimp [C]; linarith)
  let b : ℝ := min (1 / 2) (d / (2 * (C + 1)))
  have hbpos : 0 < b := by dsimp [b]; positivity
  have hble : b ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hCb : C * b < d := by
    have hbsecond : b ≤ d / (2 * (C + 1)) := min_le_right _ _
    have hmul := (le_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp hbsecond
    nlinarith
  refine ⟨b, hbpos, hble, ?_⟩
  intro x hx
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ Rp.Moore.mooreDet n (A x + s • R x))
        (Rp.Moore.mooreDifferential n (A x + t • R x) (R x)) (Icc (0 : ℝ) 1) t := by
    intro t ht
    exact (Rp.Moore.hasDerivAt_mooreDet_affine (A x) (R x) t).hasDerivWithinAt
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hder (hbound x hx) b ⟨hbpos.le, hble⟩
  simp only [zero_smul, add_zero, hzero x hx, sub_zero, Real.norm_eq_abs] at hmv
  calc
    Rp.Moore.mooreDet n (A x + b • R x) ≤ |Rp.Moore.mooreDet n (A x + b • R x)| := le_abs_self _
    _ ≤ C * b := hmv
    _ < d := hCb
    _ ≤ F x := hmin hx
end Rp.Dir
end
end
section
open Set
open scoped ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem moore_maximum_principle_posDef {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (hA : ∀ x ∈ interior K, (Rp.Moore.complexify (A x)).PosDef)
    (hL : ∀ x ∈ interior K, 0 ≤ mooreLinearization A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  classical
  have hi : ∀ x, ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ),
      x ∈ interior K → A x * C = 1 ∧ C * A x = 1 := by
    intro x
    by_cases hx : x ∈ interior K
    · obtain ⟨C, hC⟩ := Rp.Moore.exists_quaternion_inverse_of_complexify_posDef (A x) (hA x hx)
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ (hx h).elim⟩
  choose C hC using hi
  exact moore_maximum_principle hn hK hf hA
    (fun x hx ↦ (hC x hx).1) (fun x hx ↦ (hC x hx).2)
    (fun x hx ↦ Rp.Moore.mooreDet_pos_of_complexify_posDef (A x) (hA x hx)) hL hbd
theorem quaternionHessian_const {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (c : ℝ) (x : CoordinateSpace n s) : quaternionHessian e (fun _ ↦ c) x = 0 := by
  unfold quaternionHessian realHessian Rp.Quat.hessianMap
  funext a b
  simp
theorem quaternionHessian_smul {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : CoordinateSpace n s) :
    quaternionHessian e (fun y ↦ c • f y) x = c • quaternionHessian e f x := by
  simpa only [zero_add, quaternionHessian_const] using
    quaternionHessian_add_smul e (show ContDiff ℝ 2 (fun _ : CoordinateSpace n s ↦ (0 : ℝ)) from contDiff_const) hf c x
theorem mooreLinearization_smul {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : CoordinateSpace n 4) :
    mooreLinearization A (fun y ↦ c • f y) x = c * mooreLinearization A f x := by
  simp only [mooreLinearization, quaternionHessian_smul Rp.Quat.fourSlots hf, Rp.Moore.mooreDifferential_smul]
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
theorem mooreLinearization_directional_eq_on_open {n : ℕ} {f F : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) {Ω : Set (CoordinateSpace n 4)} (hΩ : IsOpen Ω)
    (hF : DifferentiableOn ℝ F Ω)
    (heq : ∀ x ∈ Ω, Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots f x) = F x)
    (v : CoordinateSpace n 4) {x : CoordinateSpace n 4} (hx : x ∈ Ω) :
    mooreLinearization (quaternionHessian Rp.Quat.fourSlots f) (directionalDerivative f v) x =
      directionalDerivative F v x := by
  apply mooreLinearization_directional_eq hf v ((hF x hx).differentiableAt (hΩ.mem_nhds hx))
  filter_upwards [hΩ.mem_nhds hx] with y hy
  exact heq y hy
end Rp.Dir
end
end
section
open scoped Matrix
noncomputable section
namespace Rp.Dir
public abbrev Q := Quaternion ℝ
public def quaternionPairing {ι : Type*} [Fintype ι] (x y : ι → Q) : Q :=
  ∑ i, star (x i) * y i
public def rigidMotionMatrix {ι : Type*} [Fintype ι] (ν v : ι → Q) : Matrix ι ι Q :=
  fun a b ↦ v a * star (ν b) - ν a * star (v b) -
    ν a * quaternionPairing ν v * star (ν b)
theorem star_quaternionPairing {ι : Type*} [Fintype ι] (x y : ι → Q) :
    star (quaternionPairing x y) = quaternionPairing y x := by
  simp [quaternionPairing, star_sum, star_mul]
theorem star_of_re_eq_zero (q : Q) (h : q.re = 0) : star q = -q := by
  ext <;> simp [h]
theorem rigidMotionMatrix_skew {ι : Type*} [Fintype ι] (ν v : ι → Q)
    (htangent : (quaternionPairing ν v).re = 0) :
    (rigidMotionMatrix ν v)ᴴ = -rigidMotionMatrix ν v := by
  have ha := star_of_re_eq_zero (quaternionPairing ν v) htangent
  apply Matrix.ext
  intro a b
  simp only [Matrix.conjTranspose_apply, rigidMotionMatrix, Matrix.neg_apply,
    star_sub, star_mul, star_star, ha]
  noncomm_ring
theorem rigidMotionMatrix_normal {ι : Type*} [Fintype ι] (ν v : ι → Q)
    (hunit : quaternionPairing ν ν = 1)
    (htangent : (quaternionPairing ν v).re = 0) :
    rigidMotionMatrix ν v *ᵥ ν = v := by
  have ha := star_of_re_eq_zero (quaternionPairing ν v) htangent
  have hswap : quaternionPairing v ν = -quaternionPairing ν v := by
    rw [← star_quaternionPairing, ha]
  funext a
  simp only [Matrix.mulVec, dotProduct, rigidMotionMatrix, sub_mul,
    Finset.sum_sub_distrib, mul_assoc]
  simp only [← Finset.mul_sum]
  change v a * quaternionPairing ν ν -
    ν a * quaternionPairing v ν -
    ν a * (quaternionPairing ν v * quaternionPairing ν ν) = v a
  rw [hunit, hswap]
  noncomm_ring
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
open scoped Matrix
noncomputable section
namespace Rp.Dir
open Rp.Quat
public def realMatrixAction {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B
public def realRepresentation {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  fun i j ↦ (star (Rp.Quat.fourSlots i.2) * A i.1 j.1 * Rp.Quat.fourSlots j.2).re
public def slotMatrix (n s : ℕ) (e : Fin s → Q) : Matrix (Fin n) (Fin n × Fin s) Q :=
  fun a j ↦ if a = j.1 then e j.2 else 0
public def realLift {ι κ : Type*} (H : Matrix ι κ ℝ) : Matrix ι κ Q :=
  H.map (algebraMap ℝ Q)
theorem realLift_apply {ι κ : Type*} (H : Matrix ι κ ℝ) (i : ι) (j : κ) :
    realLift H i j = H i j • (1 : Q) := by
  simp only [realLift, Matrix.map_apply, Algebra.algebraMap_eq_smul_one]
theorem realLift_mul {ι κ η : Type*} [Fintype κ]
    (H : Matrix ι κ ℝ) (B : Matrix κ η ℝ) : realLift (H * B) = realLift H * realLift B := by
  apply Matrix.ext
  intro i j
  simp only [realLift, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
theorem slotMatrix_mul_apply {n s : ℕ} {ι : Type*} (e : Fin s → Q)
    (B : Matrix (Fin n × Fin s) ι Q) (a : Fin n) (j : ι) :
    (slotMatrix n s e * B) a j = ∑ α, e α * B (a, α) j := by
  classical
  simp [slotMatrix, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul]
theorem mul_starSlot_apply {n s : ℕ} {ι : Type*} (e : Fin s → Q)
    (B : Matrix ι (Fin n × Fin s) Q) (i : ι) (a : Fin n) :
    (B * (slotMatrix n s e)ᴴ) i a = ∑ α, B i (a, α) * star (e α) := by
  classical
  simp [slotMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, apply_ite]
theorem fourSlots_right_reconstruction (q : Q) (α : Fin 4) :
    (∑ β, (star (Rp.Quat.fourSlots α) * q * Rp.Quat.fourSlots β).re • star (Rp.Quat.fourSlots β)) =
      star (Rp.Quat.fourSlots α) * q := by
  fin_cases α <;> ext <;> simp [Rp.Quat.fourSlots, Fin.sum_univ_four]
theorem hessianMap_eq_slotMatrix {n s : ℕ} (e : Fin s → Q)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    Rp.Quat.hessianMap e H = slotMatrix n s e * realLift H * (slotMatrix n s e)ᴴ := by
  classical
  apply Matrix.ext
  intro a b
  rw [mul_starSlot_apply]
  simp_rw [slotMatrix_mul_apply, realLift_apply, mul_smul_comm, mul_one,
    Finset.sum_mul, smul_mul_assoc]
  unfold Rp.Quat.hessianMap
  rw [Finset.sum_comm]
theorem realRepresentation_mul_starSlot {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    realLift (realRepresentation A) * (slotMatrix n 4 Rp.Quat.fourSlots)ᴴ =
      (slotMatrix n 4 Rp.Quat.fourSlots)ᴴ * A := by
  classical
  apply Matrix.ext
  rintro ⟨a, α⟩ b
  rw [mul_starSlot_apply]
  have hr : ((slotMatrix n 4 Rp.Quat.fourSlots)ᴴ * A) (a, α) b = star (Rp.Quat.fourSlots α) * A a b := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, slotMatrix, apply_ite, ite_mul]
  rw [hr]
  simp_rw [realLift_apply, smul_mul_assoc, one_mul]
  exact fourSlots_right_reconstruction (A a b) α
theorem hessianMap_mul_realRepresentation {n : ℕ}
    (H : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ)
    (A : Matrix (Fin n) (Fin n) Q) :
    Rp.Quat.hessianMap Rp.Quat.fourSlots (H * realRepresentation A) = Rp.Quat.hessianMap Rp.Quat.fourSlots H * A := by
  rw [hessianMap_eq_slotMatrix, hessianMap_eq_slotMatrix]
  rw [realLift_mul, Matrix.mul_assoc, Matrix.mul_assoc, realRepresentation_mul_starSlot]
  simp only [Matrix.mul_assoc]
theorem realLift_transpose {ι κ : Type*} (H : Matrix ι κ ℝ) :
    realLift Hᵀ = (realLift H)ᴴ := by
  apply Matrix.ext
  intro i j
  simp [realLift, Matrix.conjTranspose_apply]
theorem hessianMap_transpose {n s : ℕ} (e : Fin s → Q)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    Rp.Quat.hessianMap e Hᵀ = (Rp.Quat.hessianMap e H)ᴴ := by
  rw [hessianMap_eq_slotMatrix, hessianMap_eq_slotMatrix]
  simp only [realLift_transpose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
theorem hessian_toEuclideanCLM_right {n s : ℕ} (f : CoordinateSpace n s → ℝ)
    (B : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) (x : CoordinateSpace n s)
    (i j : Fin n × Fin s) :
    (fderiv ℝ (fderiv ℝ f) x (coordinateVector i))
      (realMatrixAction B (coordinateVector j)) = (realHessian f x * B) i j := by
  classical
  have hB (k : Fin n × Fin s) : (realMatrixAction B (coordinateVector j)) k = B k j := by
    simp [realMatrixAction, coordinateVector, Matrix.mulVec, dotProduct]
  rw [← realHessian_bilinear]
  simp_rw [hB]
  simp [coordinateVector, Matrix.mul_apply]
theorem realHessian_affineDerivative {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 3 f) (e x : CoordinateSpace n s)
    (B : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    realHessian (affineDerivative f e (realMatrixAction B)) x =
      realHessian (directionalDerivative f (e + realMatrixAction B x)) x +
        realHessian f x * B + (realHessian f x * B)ᵀ := by
  apply Matrix.ext
  intro i j
  change (fderiv ℝ (fderiv ℝ (affineDerivative f e (realMatrixAction B))) x
      (coordinateVector i)) (coordinateVector j) =
    (fderiv ℝ (fderiv ℝ (directionalDerivative f (e + realMatrixAction B x))) x
      (coordinateVector i)) (coordinateVector j) +
        (realHessian f x * B) i j + (realHessian f x * B) j i
  rw [hessian_affineDerivative hf, hessian_directionalDerivative hf,
    hessian_toEuclideanCLM_right, hessian_toEuclideanCLM_right]
theorem quaternionHessian_affineDerivative {n : ℕ} {f : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) (e x : CoordinateSpace n 4)
    (A : Matrix (Fin n) (Fin n) Q) :
    quaternionHessian Rp.Quat.fourSlots (affineDerivative f e (realMatrixAction (realRepresentation A))) x =
      quaternionHessian Rp.Quat.fourSlots
        (directionalDerivative f (e + realMatrixAction (realRepresentation A) x)) x +
          quaternionHessian Rp.Quat.fourSlots f x * A + Aᴴ * quaternionHessian Rp.Quat.fourSlots f x := by
  unfold quaternionHessian
  rw [realHessian_affineDerivative hf, Rp.Quat.hessianMap_add, Rp.Quat.hessianMap_add,
    hessianMap_transpose]
  simp_rw [hessianMap_mul_realRepresentation]
  rw [Matrix.conjTranspose_mul]
  rw [Rp.Quat.hessianMap_isHermitian Rp.Quat.fourSlots _ (realHessian_isSymm (hf.of_le (by norm_num)).contDiffAt)]
end Rp.Dir
end
end
section
noncomputable section
namespace Rp.Moore
open Matrix Set
open scoped MatrixOrder ComplexOrder
theorem hasDerivAt_complexDet_invertible {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ)
    (hdet : (M t).det ≠ 0)
    (h : ∀ i j, HasDerivAt (fun s ↦ M s i j) (N i j) t) :
    HasDerivAt (fun s ↦ (M s).det) ((M t).det * ((M t)⁻¹ * N).trace) t := by
  let F : ℝ → Matrix I I ℂ := fun s ↦ (M t)⁻¹ * M s
  have hF : F t = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hdF (i j : I) : HasDerivAt (fun s ↦ F s i j) (((M t)⁻¹ * N) i j) t := by
    simpa only [F, Matrix.mul_apply] using
      HasDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦ (h k j).const_mul ((M t)⁻¹ i k))
  have hd := (hasDerivAt_complexDet_identity F _ t hF hdF).const_mul (M t).det
  have he (s : ℝ) : (M t).det * (F s).det = (M s).det := by
    rw [← Matrix.det_mul]
    simp only [F, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
  simpa only [he] using hd
theorem mooreDet_sq_eq_complexify_det_of_posDef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (complexify A).PosDef) :
    mooreDet n A ^ 2 = (complexify A).det.re := by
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
  let f : ℝ → ℝ := fun t ↦ mooreDet n (B t) ^ 2 / (complexify (B t)).det.re
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f 0 t := by
    have hm : HasDerivAt (fun s ↦ mooreDet n (B s))
        (mooreDet n (B t) * (((complexify (B t))⁻¹ * complexify D).trace.re / 2)) t := by
      convert! hasDerivAt_mooreDet_affine 1 D t using 1
      exact (mooreDifferential_eq_complex_inverse (B t) D (hBpos t ht) hD).symm
    have he (i j : Fin n × Fin 2) :
        HasDerivAt (fun s ↦ complexify (B s) i j) (complexify D i j) t := by
      simp only [B, complexify_add, complexify_real_smul, Matrix.add_apply, Matrix.smul_apply]
      convert! (hasDerivAt_const t (complexify (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j)).add
        ((hasDerivAt_id t).smul_const (complexify D i j)) using 1
      simp
    have hc := hasDerivAt_complexDet_invertible (fun s ↦ complexify (B s))
      (complexify D) t (hBpos t ht).det_pos.ne' he
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
    change HasDerivAt (fun s ↦ (complexify (B s)).det.re)
      ((complexify (B t)).det * ((complexify (B t))⁻¹ * complexify D).trace).re t at hr
    rw [Complex.mul_re, complexify_det_real, zero_mul, sub_zero] at hr
    have hden : (complexify (B t)).det.re ≠ 0 := (hBpos t ht).det_pos.1.ne'
    change HasDerivAt (fun s ↦ mooreDet n (B s) ^ 2 / (complexify (B s)).det.re) 0 t
    convert! (hm.pow 2).div hr hden using 1
    simp only [Pi.pow_apply]
    field_simp
    ; ring
  have hnorm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (x := 0) (y := 1)
    (fun t ht ↦ (hf t ht).hasDerivWithinAt)
    (C := 0) (fun _ _ ↦ by simp) (by simp) (by simp)
  have h10 : f 1 = f 0 := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by simpa using hnorm) (norm_nonneg _)))
  have hratio : mooreDet n A ^ 2 / (complexify A).det.re = 1 := by
    simpa [f, B, D, mooreDet_identity, complexify_one] using h10
  exact (div_eq_one_iff_eq (hA.det_pos.1.ne')).mp hratio
end Rp.Moore
end
end
section
noncomputable section
namespace Rp.Moore
open Matrix Rp.Dir
open scoped MatrixOrder ComplexOrder
public def normalSplit (n : ℕ) : Fin (n + 1) ≃ Unit ⊕ Fin n where
  toFun := Fin.cases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ ↦ 0) Fin.succ
  left_inv := by intro i; refine Fin.cases rfl (fun _ ↦ rfl) i
  right_inv := by rintro (a | i); cases a; rfl; rfl
public def complexNormalSplit (n : ℕ) :
    Fin (n + 1) × Fin 2 ≃ (Unit × Fin 2) ⊕ (Fin n × Fin 2) :=
  (Equiv.prodCongr (normalSplit n) (Equiv.refl (Fin 2))).trans
    (Equiv.sumProdDistrib Unit (Fin n) (Fin 2))
public def normalBlock {n : ℕ} (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) :=
  (Matrix.fromBlocks A B C D).submatrix (normalSplit n) (normalSplit n)
@[simp] theorem normalBlock_zero_zero {n : ℕ} (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ)) (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : normalBlock A B C D 0 0 = A () () := rfl
@[simp] theorem normalBlock_zero_succ {n : ℕ} (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ)) (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (j : Fin n) :
    normalBlock A B C D 0 j.succ = B () j := rfl
@[simp] theorem normalBlock_succ_zero {n : ℕ} (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ)) (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (i : Fin n) :
    normalBlock A B C D i.succ 0 = C i () := rfl
@[simp] theorem normalBlock_succ_succ {n : ℕ} (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ)) (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (i j : Fin n) :
    normalBlock A B C D i.succ j.succ = D i j := rfl
theorem complexify_one_generic {I : Type*} [DecidableEq I] :
    complexify (1 : Matrix I I (Quaternion ℝ)) = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hij : i = j
  · subst j
    simp [complexify, Matrix.one_apply, quaternionMatrix_one]
  · simp [complexify, hij, quaternionMatrix_zero]
theorem normalBlock_mul {n : ℕ}
    (A E : Matrix Unit Unit (Quaternion ℝ))
    (B F : Matrix Unit (Fin n) (Quaternion ℝ))
    (C G : Matrix (Fin n) Unit (Quaternion ℝ))
    (D H : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    normalBlock A B C D * normalBlock E F G H =
      normalBlock (A * E + B * G) (A * F + B * H)
        (C * E + D * G) (C * F + D * H) := by
  unfold normalBlock
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
theorem normalBlock_star {n : ℕ}
    (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (normalBlock A B C D)ᴴ = normalBlock Aᴴ Cᴴ Bᴴ Dᴴ := by
  simp only [normalBlock, Matrix.conjTranspose_submatrix,
    Matrix.fromBlocks_conjTranspose]
theorem complexify_normalBlock {n : ℕ}
    (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    complexify (normalBlock A B C D) =
      (Matrix.fromBlocks (complexify A) (complexify B) (complexify C) (complexify D)).submatrix
        (complexNormalSplit n) (complexNormalSplit n) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  refine Fin.cases ?_ (fun i ↦ ?_) i <;>
    refine Fin.cases ?_ (fun j ↦ ?_) j <;> rfl
theorem complexify_normalBlock_det {n : ℕ}
    (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (complexify (normalBlock A B C D)).det =
      (Matrix.fromBlocks (complexify A) (complexify B) (complexify C) (complexify D)).det := by
  rw [complexify_normalBlock, Matrix.det_submatrix_equiv_self]
theorem complexify_normalBlock_upper_det {n : ℕ}
    (B : Matrix Unit (Fin n) (Quaternion ℝ)) :
    (complexify (normalBlock (1 : Matrix Unit Unit (Quaternion ℝ)) B 0
      (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).det = 1 := by
  rw [complexify_normalBlock_det, complexify_one_generic, complexify_one_generic,
    complexify_zero, Matrix.det_fromBlocks_zero₂₁]
  simp
public def normalDiagonal {n : ℕ} (s : ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  normalBlock (s • (1 : Matrix Unit Unit (Quaternion ℝ))) 0 0 D
theorem normalDiagonal_isHermitian {n : ℕ} (s : ℝ)
    {D : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hD : D.IsHermitian) :
    (normalDiagonal s D).IsHermitian := by
  rw [Matrix.IsHermitian, normalDiagonal, normalBlock_star]
  simp only [quaternionMatrix_conjTranspose_real_smul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_zero]
  rw [hD]
theorem normalDiagonal_quaternionForm {n : ℕ} (s : ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin (n + 1) → Quaternion ℝ) :
    (Rp.Dir.quaternionForm (normalDiagonal s D) z).re =
      s * Quaternion.normSq (z 0) + (Rp.Dir.quaternionForm D (fun i ↦ z i.succ)).re := by
  have h : Rp.Dir.quaternionForm (normalDiagonal s D) z =
      star (z 0) * (s • (1 : Quaternion ℝ)) * z 0 +
        Rp.Dir.quaternionForm D (fun i ↦ z i.succ) := by
    simp [Rp.Dir.quaternionForm, Fin.sum_univ_succ, normalDiagonal]
  rw [h]
  change (star (z 0) * (s • (1 : Quaternion ℝ)) * z 0).re + _ = _
  congr 1
  simp [Quaternion.star_mul_self]
theorem complexify_normalDiagonal_posDef {n : ℕ} {s : ℝ}
    (hs : 0 < s) (D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : (complexify D).PosDef) : (complexify (normalDiagonal s D)).PosDef := by
  have hDH := isHermitian_of_complexify hD.isHermitian
  apply (complexify_posDef_iff (normalDiagonal_isHermitian s hDH)).mpr
  intro z hz
  rw [normalDiagonal_quaternionForm]
  have hn : 0 ≤ s * Quaternion.normSq (z 0) := mul_nonneg hs.le Quaternion.normSq_nonneg
  have ht := (complexify_posSemidef_iff hDH).mp hD.posSemidef (fun i ↦ z i.succ)
  by_cases htail : (fun i : Fin n ↦ z i.succ) = 0
  · have hz0 : z 0 ≠ 0 := by
      intro he
      apply hz
      funext i
      refine Fin.cases he (fun j ↦ ?_) i
      exact congrFun htail j
    have hp : 0 < Quaternion.normSq (z 0) :=
      lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (Quaternion.normSq_ne_zero.mpr hz0))
    exact add_pos_of_pos_of_nonneg (mul_pos hs hp) ht
  · exact add_pos_of_nonneg_of_pos hn ((complexify_posDef_iff hDH).mp hD _ htail)
theorem complexify_normalDiagonal_one_det {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (complexify (normalDiagonal 1 D)).det = (complexify D).det := by
  unfold normalDiagonal
  rw [one_smul, complexify_normalBlock_det, complexify_one_generic,
    complexify_zero, complexify_zero, Matrix.det_fromBlocks_zero₂₁]
  simp
theorem mooreDet_normalDiagonal_one {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (complexify D).PosDef) :
    mooreDet (n + 1) (normalDiagonal 1 D) = mooreDet n D := by
  have hp := complexify_normalDiagonal_posDef (by norm_num : (0 : ℝ) < 1) D hD
  have hsq := mooreDet_sq_eq_complexify_det_of_posDef (normalDiagonal 1 D) hp
  rw [complexify_normalDiagonal_one_det] at hsq
  have hsqD := mooreDet_sq_eq_complexify_det_of_posDef D hD
  have ha := mooreDet_pos_of_complexify_posDef (normalDiagonal 1 D) hp
  have hb := mooreDet_pos_of_complexify_posDef D hD
  nlinarith
theorem normalDiagonal_add_coordinate {n : ℕ} (s : ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    normalDiagonal s D = normalDiagonal 0 D + s • coordinateProjector (n + 1) 0 := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;>
    refine Fin.cases ?_ (fun j ↦ ?_) j <;>
    simp [normalDiagonal, coordinateProjector]
theorem mooreDet_normalDiagonal_zero {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : D.IsHermitian) :
    mooreDet (n + 1) (normalDiagonal 0 D) = 0 := by
  apply mooreDet_zero_of_normalized_kernel (n + 1) (normalDiagonal 0 D)
    (normalDiagonal_isHermitian 0 hD) (Pi.single 0 1) 0 (by simp)
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, normalDiagonal]
theorem mooreDet_normalDiagonal {n : ℕ} (s : ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (complexify D).PosDef) :
    mooreDet (n + 1) (normalDiagonal s D) = s * mooreDet n D := by
  have h0 := mooreDet_normalDiagonal_zero D (isHermitian_of_complexify hD.isHermitian)
  have h1 : normalDiagonal 0 D + coordinateProjector (n + 1) 0 = normalDiagonal 1 D := by
    simpa using (normalDiagonal_add_coordinate 1 D).symm
  rw [normalDiagonal_add_coordinate, mooreDet_add_coordinate, h0, h1,
    mooreDet_normalDiagonal_one D hD]
  ring
end Rp.Moore
end
end
section
noncomputable section
namespace Rp.Moore
open Matrix Rp.Dir
open scoped MatrixOrder ComplexOrder
public def quaternionColumn {n : ℕ} (c : Fin n → Quaternion ℝ) :
    Matrix (Fin n) Unit (Quaternion ℝ) := fun i _ ↦ c i
public def hermitianBlock {n : ℕ} (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  normalBlock (ell • (1 : Matrix Unit Unit (Quaternion ℝ)))
    (quaternionColumn c)ᴴ (quaternionColumn c) D
public def normalShear {n : ℕ} (B : Matrix Unit (Fin n) (Quaternion ℝ)) :=
  normalBlock (1 : Matrix Unit Unit (Quaternion ℝ)) B 0
    (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ))
theorem hermitianBlock_reconstruct {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) (hA : A.IsHermitian) :
    A = hermitianBlock (A 0 0).re (fun i ↦ A i.succ 0) (A.submatrix Fin.succ Fin.succ) := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
  · change A 0 0 = (A 0 0).re • (1 : Quaternion ℝ)
    rw [← Quaternion.coe_mul_eq_smul, mul_one]
    exact Quaternion.star_eq_self.mp (congrFun (congrFun hA 0) 0)
  · change A 0 j.succ = star (A j.succ 0)
    exact (congrFun (congrFun hA 0) j.succ).symm
  · rfl
  · rfl
theorem normalShear_congruence {n : ℕ} (s : ℝ)
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    normalShear B * normalDiagonal s D * (normalShear B)ᴴ =
      normalBlock (s • 1 + B * D * Bᴴ) (B * D) (D * Bᴴ) D := by
  simp only [normalShear, normalDiagonal, normalBlock_star, normalBlock_mul,
    Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
theorem quaternionColumn_pairing {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (c : Fin n → Quaternion ℝ) :
    ((quaternionColumn c)ᴴ * C * quaternionColumn c) () () = Rp.Dir.quaternionForm C c := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, quaternionColumn,
    Rp.Dir.quaternionForm, Finset.sum_mul]
  rw [Finset.sum_comm]
theorem singleton_hermitian_eq_real (A : Matrix Unit Unit (Quaternion ℝ))
    (hA : A.IsHermitian) : A = (A () ()).re • 1 := by
  have hs : star (A () ()) = A () () := congrFun (congrFun hA ()) ()
  apply Matrix.ext
  rintro ⟨⟩ ⟨⟩
  change A () () = (A () ()).re • (1 : Quaternion ℝ)
  rw [← Quaternion.coe_mul_eq_smul, mul_one]
  exact Quaternion.star_eq_self.mp hs
theorem quaternionColumn_pairing_real {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : C.IsHermitian)
    (c : Fin n → Quaternion ℝ) :
    (quaternionColumn c)ᴴ * C * quaternionColumn c = (Rp.Dir.quaternionForm C c).re • 1 := by
  rw [← quaternionColumn_pairing]
  apply singleton_hermitian_eq_real
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hC, Matrix.mul_assoc]
theorem hermitianBlock_schur_congruence {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hC : C.IsHermitian) (hDC : D * C = 1) (hCD : C * D = 1) :
    normalShear ((quaternionColumn c)ᴴ * C) *
      normalDiagonal (ell - (Rp.Dir.quaternionForm C c).re) D *
        (normalShear ((quaternionColumn c)ᴴ * C))ᴴ = hermitianBlock ell c D := by
  rw [normalShear_congruence]
  have hr : ((quaternionColumn c)ᴴ * C) * D = (quaternionColumn c)ᴴ := by
    rw [Matrix.mul_assoc, hCD, Matrix.mul_one]
  have hl : D * ((quaternionColumn c)ᴴ * C)ᴴ = quaternionColumn c := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hC,
      ← Matrix.mul_assoc, hDC, Matrix.one_mul]
  rw [hr, hl, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hC,
    ← Matrix.mul_assoc, quaternionColumn_pairing_real C hC c]
  rw [← add_smul, sub_add_cancel]
  rfl
theorem mooreDet_hermitianBlock {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : (complexify D).PosDef) (hDC : D * C = 1) (hCD : C * D = 1) :
    mooreDet (n + 1) (hermitianBlock ell c D) =
      (ell - (Rp.Dir.quaternionForm C c).re) * mooreDet n D := by
  have hC := isHermitian_of_complexify (complexify_inverse_posDef n D C hD hDC).isHermitian
  have h := mooreDet_congruence (n + 1)
    (normalDiagonal (ell - (Rp.Dir.quaternionForm C c).re) D)
    (normalShear ((quaternionColumn c)ᴴ * C))
  rw [hermitianBlock_schur_congruence ell c D C hC hDC hCD] at h
  rw [normalShear, complexify_normalBlock_upper_det, Complex.one_re, one_mul,
    mooreDet_normalDiagonal _ D hD] at h
  exact h
theorem hermitianBlock_add_coordinate {n : ℕ} (ell t : ℝ)
    (c : Fin n → Quaternion ℝ) (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    hermitianBlock ell c D + t • coordinateProjector (n + 1) 0 =
      hermitianBlock (ell + t) c D := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;>
    refine Fin.cases ?_ (fun j ↦ ?_) j <;>
    simp [hermitianBlock, coordinateProjector, add_smul]
theorem mooreCofactor_hermitianBlock_normal {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (complexify D).PosDef) :
    (mooreCofactor (n + 1) (hermitianBlock ell c D) 0 0).re = mooreDet n D := by
  obtain ⟨C,hDC,hCD⟩ := exists_quaternion_inverse_of_complexify_posDef D hD
  rw [mooreCofactor_diag]
  have he := hermitianBlock_add_coordinate ell 1 c D
  simp only [one_smul] at he
  rw [he, mooreDet_hermitianBlock _ _ D C hD hDC hCD,
    mooreDet_hermitianBlock _ _ D C hD hDC hCD]
  ring
end Rp.Moore
end
end
section
open scoped ComplexOrder
noncomputable section
namespace Rp.Dir
theorem complex_det_le_trace_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    A.det.re ≤ A.trace.re ^ Fintype.card ι := by
  have hd : A.det.re = ∏ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    rfl
  have ht : A.trace.re = ∑ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum]
    rfl
  rw [hd, ht]
  calc
    ∏ i, hA.isHermitian.eigenvalues i ≤ ∏ _i : ι, ∑ j, hA.isHermitian.eigenvalues j :=
      Finset.prod_le_prod (fun i _ ↦ hA.eigenvalues_nonneg i)
        (fun i _ ↦ Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i))
    _ = (∑ i, hA.isHermitian.eigenvalues i) ^ Fintype.card ι := by simp
theorem complex_inverse_trace_lower {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℂ) (hA : A.PosDef) (hB : B.PosDef) (hAB : A * B = 1)
    {M : ℝ} (hM : A.det.re ≤ M) : 1 / (M + 1) ≤ B.trace.re := by
  have ha : 0 < A.det.re := (Complex.pos_iff.mp hA.det_pos).1
  have hS : 0 < B.trace.re := (Complex.pos_iff.mp hB.trace_pos).1
  have hm : 0 < M := ha.trans_le hM
  have hdet : A.det.re * B.det.re = 1 := by
    have h := congrArg Complex.re (congrArg Matrix.det hAB)
    have hai : A.det.im = 0 := by
      rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
      rfl
    simpa only [Matrix.det_mul, Matrix.det_one, Complex.mul_re, hai, zero_mul,
      sub_zero, Complex.one_re] using h
  by_contra hnot
  have hlt : B.trace.re < 1 / (M + 1) := lt_of_not_ge hnot
  have hS1 : B.trace.re ≤ 1 := hlt.le.trans ((div_le_iff₀ (by linarith : 0 < M + 1)).mpr (by linarith))
  have hp1 (k : ℕ) : B.trace.re ^ k ≤ 1 := by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right hk hS.le).trans (by simpa using hS1)
  have hp : B.trace.re ^ Fintype.card ι ≤ B.trace.re := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero : Fintype.card ι ≠ 0)
    rw [hk, pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hp1 k) hS.le
  have hdb : B.det.re ≤ B.trace.re := (complex_det_le_trace_pow B hB.posSemidef).trans hp
  have hle : 1 ≤ M * B.trace.re := by
    calc
      1 = A.det.re * B.det.re := hdet.symm
      _ ≤ A.det.re * B.trace.re := mul_le_mul_of_nonneg_left hdb ha.le
      _ ≤ M * B.trace.re := mul_le_mul_of_nonneg_right hM hS.le
  have hlt' := (lt_div_iff₀ (by linarith : 0 < M + 1)).mp hlt
  nlinarith
end Rp.Dir
end
end
section
open Set
open scoped Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem mooreDifferential_one_lower {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (Rp.Moore.complexify A).PosDef)
    {M : ℝ} (hM : Rp.Moore.mooreDet n A ≤ M) :
    Rp.Moore.mooreDet n A / (2 * (M ^ 2 + 1)) ≤ Rp.Moore.mooreDifferential n A 1 := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨C, hAC, hCA⟩ := Rp.Moore.exists_quaternion_inverse_of_complexify_posDef A hA
  have hC := Rp.Moore.complexify_inverse_posDef n A C hA hAC
  have hac : Rp.Moore.complexify A * Rp.Moore.complexify C = 1 := by
    rw [← Rp.Moore.complexify_mul, hAC, Rp.Moore.complexify_one]
  have hpos := Rp.Moore.mooreDet_pos_of_complexify_posDef A hA
  have hmb : (Rp.Moore.complexify A).det.re ≤ M ^ 2 := by
    rw [← Rp.Moore.mooreDet_sq_eq_complexify_det_of_posDef A hA]
    nlinarith
  have ht := complex_inverse_trace_lower (Rp.Moore.complexify A) (Rp.Moore.complexify C) hA hC hac hmb
  rw [Rp.Moore.complexify_trace_real] at ht
  rw [Rp.Moore.mooreDifferential_inverse n A 1 C (Rp.Moore.isHermitian_of_complexify hA.isHermitian)
    (by simp) hAC hCA, Matrix.mul_one]
  have hden : 0 < M ^ 2 + 1 := by positivity
  have ht' := (div_le_iff₀ hden).mp ht
  have hm := mul_le_mul_of_nonneg_left ht' hpos.le
  apply (div_le_iff₀ (by positivity : 0 < 2 * (M ^ 2 + 1))).mpr
  nlinarith
theorem mooreDifferential_defining_lower {n : ℕ} (hn : 1 ≤ n)
    (A R : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (Rp.Moore.complexify A).PosDef)
    {m M r₀ : ℝ} (hr₀ : 0 < r₀) (hmin : m ≤ Rp.Moore.mooreDet n A) (hmax : Rp.Moore.mooreDet n A ≤ M)
    (hR : (Rp.Moore.complexify (R - r₀ • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef) :
    r₀ * (m / (2 * (M ^ 2 + 1))) ≤ Rp.Moore.mooreDifferential n A R := by
  have hI := mooreDifferential_one_lower hn A hA hmax
  have hquot : m / (2 * (M ^ 2 + 1)) ≤ Rp.Moore.mooreDet n A / (2 * (M ^ 2 + 1)) :=
    div_le_div_of_nonneg_right hmin (by positivity)
  have hbound := mul_le_mul_of_nonneg_left (hquot.trans hI) hr₀.le
  have hdiff := Rp.Moore.mooreDifferential_nonneg_of_posDef A (R - r₀ • 1) hA hR
  have hsplit : Rp.Moore.mooreDifferential n A R =
      Rp.Moore.mooreDifferential n A (R - r₀ • 1) + r₀ * Rp.Moore.mooreDifferential n A 1 := by
    calc
      Rp.Moore.mooreDifferential n A R = Rp.Moore.mooreDifferential n A ((R - r₀ • 1) + r₀ • 1) := by
        rw [sub_add_cancel]
      _ = _ := by rw [Rp.Moore.mooreDifferential_add, Rp.Moore.mooreDifferential_smul]
  rw [hsplit]
  linarith
end Rp.Dir
end
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace Rp.Dir
section NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem inward_derivative_bound {u r : E → ℝ} {x v : E} {C : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0)
    (hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → |u y| ≤ C * |r y|)
    (hinward : fderiv ℝ r x v < 0) :
    |fderiv ℝ u x v| ≤ C * |fderiv ℝ r x v| := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hu' : DifferentiableAt ℝ u (x + (0 : ℝ) • v) := by simpa using hu
  have hr' : DifferentiableAt ℝ r (x + (0 : ℝ) • v) := by simpa using hr
  have hDu := hu'.hasFDerivAt.comp_hasDerivAt 0 hline
  have hDr := hr'.hasFDerivAt.comp_hasDerivAt 0 hline
  have htu : Tendsto (fun t : ℝ ↦ u (x + t • v) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ u x v)) := by
    simpa [hux, div_eq_inv_mul] using hDu.tendsto_slope_zero_right
  have htr : Tendsto (fun t : ℝ ↦ r (x + t • v) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ r x v)) := by
    simpa [hrx, div_eq_inv_mul] using hDr.tendsto_slope_zero_right
  have hpoint : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, r (x + t • v) / t < 0 :=
    htr.eventually (eventually_lt_nhds hinward)
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |u (x + t • v) / t| ≤ C * |r (x + t • v) / t| := by
    filter_upwards [hpoint.eventually hcontrol, hneg, self_mem_nhdsWithin] with t hc hn ht
    have htpos : 0 < t := ht
    have hrneg : r (x + t • v) < 0 := by
      simpa using (div_lt_iff₀ htpos).mp hn
    have hb := div_le_div_of_nonneg_right (hc hrneg) htpos.le
    simpa only [abs_div, abs_of_pos htpos, mul_div_assoc] using hb
  exact le_of_tendsto_of_tendsto htu.abs (tendsto_const_nhds.mul htr.abs) hle
theorem linear_form_bound_of_halfspace (f g : E →L[ℝ] ℝ) (hg : g ≠ 0) (C : ℝ)
    (hbound : ∀ v, g v < 0 → |f v| ≤ C * |g v|) :
    ∀ v, |f v| ≤ C * |g v| := by
  have hw : ∃ w, g w < 0 := by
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
  obtain ⟨w, hw⟩ := hw
  intro v
  by_cases hn : g v < 0
  · exact hbound v hn
  by_cases hp : 0 < g v
  · simpa only [map_neg, abs_neg] using hbound (-v) (by simpa using neg_neg_of_pos hp)
  have hz : g v = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, |f (v + ε • w)| ≤ C * |g (v + ε • w)| := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    apply hbound
    simp only [map_add, map_smul, smul_eq_mul, hz, zero_add]
    exact mul_neg_of_pos_of_neg hε hw
  have hfT : Tendsto (fun ε : ℝ ↦ |f (v + ε • w)|) (𝓝[>] 0) (𝓝 |f v|) := by
    have hc : Continuous (fun ε : ℝ ↦ |f (v + ε • w)|) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hgT : Tendsto (fun ε : ℝ ↦ C * |g (v + ε • w)|) (𝓝[>] 0) (𝓝 (C * |g v|)) := by
    have hc : Continuous (fun ε : ℝ ↦ C * |g (v + ε • w)|) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hfT hgT hε
theorem boundary_derivative_bound {u r : E → ℝ} {x : E} {C : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → |u y| ≤ C * |r y|) :
    ∀ v, |fderiv ℝ u x v| ≤ C * |fderiv ℝ r x v| := by
  apply linear_form_bound_of_halfspace _ _ hrne C
  intro v hv
  exact inward_derivative_bound hu hr hux hrx hcontrol hv
theorem boundary_gradient_norm_bound {u r : E → ℝ} {x : E} {C : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0) (hC : 0 ≤ C)
    (hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → |u y| ≤ C * |r y|) :
    ‖fderiv ℝ u x‖ ≤ C * ‖fderiv ℝ r x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _))
  intro v
  calc
    ‖fderiv ℝ u x v‖ ≤ C * ‖fderiv ℝ r x v‖ := by
      simpa only [Real.norm_eq_abs] using boundary_derivative_bound hu hr hux hrx hrne hcontrol v
    _ ≤ C * (‖fderiv ℝ r x‖ * ‖v‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hC
    _ = _ := by ring
theorem boundary_gradient_norm_of_barriers {u r : E → ℝ} {K : Set E} {x : E} {b B : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hb : 0 ≤ b) (hbB : b ≤ B)
    (hbarriers : ∀ y ∈ K, B * r y ≤ u y ∧ u y ≤ b * r y)
    (hnear : ∀ᶠ y in 𝓝 x, r y < 0 → y ∈ K) :
    ‖fderiv ℝ u x‖ ≤ B * ‖fderiv ℝ r x‖ := by
  apply boundary_gradient_norm_bound hu hr hux hrx hrne (hb.trans hbB)
  filter_upwards [hnear] with y hy
  intro hry
  obtain ⟨hl, hu⟩ := hbarriers y (hy hry)
  have hnonpos : u y ≤ 0 := hu.trans (mul_nonpos_of_nonneg_of_nonpos hb hry.le)
  rw [abs_of_nonpos hnonpos, abs_of_neg hry]
  nlinarith
theorem boundary_gradient_norm_add_of_barriers {f u r : E → ℝ}
    {K : Set E} {x : E} {b B : ℝ}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hb : 0 ≤ b) (hbB : b ≤ B)
    (hbarriers : ∀ y ∈ K, B * r y ≤ u y ∧ u y ≤ b * r y)
    (hnear : ∀ᶠ y in 𝓝 x, r y < 0 → y ∈ K) :
    ‖fderiv ℝ (fun y ↦ f y + u y) x‖ ≤ ‖fderiv ℝ f x‖ + B * ‖fderiv ℝ r x‖ := by
  have hd : fderiv ℝ (fun y ↦ f y + u y) x = fderiv ℝ f x + fderiv ℝ u x :=
    (hf.hasFDerivAt.add hu.hasFDerivAt).fderiv
  rw [hd]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    (boundary_gradient_norm_of_barriers hu hr hux hrx hrne hb hbB hbarriers hnear))
end NormedSpace
end Rp.Dir
end
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem inward_barrier_derivatives {u r : E → ℝ} {x v : E} {b B : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0)
    (hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → B * r y ≤ u y ∧ u y ≤ b * r y)
    (hinward : fderiv ℝ r x v < 0) :
    B * fderiv ℝ r x v ≤ fderiv ℝ u x v ∧
      fderiv ℝ u x v ≤ b * fderiv ℝ r x v := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hu' : DifferentiableAt ℝ u (x + (0 : ℝ) • v) := by simpa using hu
  have hr' : DifferentiableAt ℝ r (x + (0 : ℝ) • v) := by simpa using hr
  have hDu := hu'.hasFDerivAt.comp_hasDerivAt 0 hline
  have hDr := hr'.hasFDerivAt.comp_hasDerivAt 0 hline
  have htu : Tendsto (fun t : ℝ ↦ u (x + t • v) / t) (𝓝[>] 0)
      (𝓝 (fderiv ℝ u x v)) := by
    simpa [hux, div_eq_inv_mul] using hDu.tendsto_slope_zero_right
  have htr : Tendsto (fun t : ℝ ↦ r (x + t • v) / t) (𝓝[>] 0)
      (𝓝 (fderiv ℝ r x v)) := by
    simpa [hrx, div_eq_inv_mul] using hDr.tendsto_slope_zero_right
  have hpoint : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, r (x + t • v) / t < 0 :=
    htr.eventually (eventually_lt_nhds hinward)
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0,
      B * (r (x + t • v) / t) ≤ u (x + t • v) / t ∧
      u (x + t • v) / t ≤ b * (r (x + t • v) / t) := by
    filter_upwards [hpoint.eventually hcontrol, hneg, self_mem_nhdsWithin] with t hc hn ht
    have htpos : 0 < t := ht
    have hrneg : r (x + t • v) < 0 := by
      simpa using (div_lt_iff₀ htpos).mp hn
    constructor
    · simpa only [mul_div_assoc] using
        div_le_div_of_nonneg_right (hc hrneg).1 htpos.le
    · simpa only [mul_div_assoc] using
        div_le_div_of_nonneg_right (hc hrneg).2 htpos.le
  exact ⟨le_of_tendsto_of_tendsto (tendsto_const_nhds.mul htr) htu (hle.mono fun _ h ↦ h.1),
    le_of_tendsto_of_tendsto htu (tendsto_const_nhds.mul htr) (hle.mono fun _ h ↦ h.2)⟩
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
theorem boundary_gradient_factor_of_barriers {u r : E → ℝ} {K : Set E}
    {x : E} {b B : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hb : 0 ≤ b) (_ : b ≤ B)
    (hbarriers : ∀ y ∈ K, B * r y ≤ u y ∧ u y ≤ b * r y)
    (hnear : ∀ᶠ y in 𝓝 x, r y < 0 → y ∈ K) :
    ∃ a : ℝ, b ≤ a ∧ a ≤ B ∧ fderiv ℝ u x = a • fderiv ℝ r x := by
  have hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → B * r y ≤ u y ∧ u y ≤ b * r y := by
    filter_upwards [hnear] with y hy
    exact fun h ↦ hbarriers y (hy h)
  have habs : ∀ᶠ y in 𝓝 x, r y < 0 → |u y| ≤ B * |r y| := by
    filter_upwards [hcontrol] with y hy
    intro hry
    obtain ⟨hl, hu⟩ := hy hry
    have hnonpos : u y ≤ 0 := hu.trans (mul_nonpos_of_nonneg_of_nonpos hb hry.le)
    rw [abs_of_nonpos hnonpos, abs_of_neg hry]
    nlinarith
  have hbound := boundary_derivative_bound hu hr hux hrx hrne habs
  obtain ⟨a, ha⟩ := linear_form_factor_of_kernel (fderiv ℝ u x) (fderiv ℝ r x) hrne
    (fun v hv ↦ by simpa only [hv, abs_zero, mul_zero, abs_nonpos_iff] using hbound v)
  obtain ⟨w, hw⟩ := linear_form_exists_negative (fderiv ℝ r x) hrne
  have hineq := inward_barrier_derivatives hu hr hux hrx hcontrol hw
  simp only [ha, smul_apply, smul_eq_mul] at hineq
  exact ⟨a, (mul_le_mul_right_of_neg hw).mp hineq.2,
    (mul_le_mul_right_of_neg hw).mp hineq.1, ha⟩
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
open Filter Set
open scoped Topology
noncomputable section
namespace Rp.Dir
open Rp.Quat
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem bilinear_hyperplane_decomposition (H : E →L[ℝ] E →L[ℝ] ℝ)
    (g : E →L[ℝ] ℝ) (hg : g ≠ 0)
    (hsymm : ∀ v w, H v w = H w v)
    (htan : ∀ v w, g v = 0 → g w = 0 → H v w = 0) :
    ∃ l : E →L[ℝ] ℝ, ∀ v w, H v w = g v * l w + l v * g w := by
  obtain ⟨e₀, he₀⟩ := linear_form_exists_negative g hg
  let e := (g e₀)⁻¹ • e₀
  have he : g e = 1 := by simp [e, he₀.ne]
  refine ⟨H e - (H e e / 2) • g, ?_⟩
  intro v w
  have h := htan (v - g v • e) (w - g w • e) (by simp [he]) (by simp [he])
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at h ⊢
  rw [hsymm e v]
  nlinarith [h]
theorem boundary_hessian_decomposition [CompleteSpace E]
    {r u : E → ℝ} {x : E} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x) :
    ∃ l : E →L[ℝ] ℝ, ∀ v w,
      fderiv ℝ (fderiv ℝ u) x v w = a * fderiv ℝ (fderiv ℝ r) x v w +
        fderiv ℝ r x v * l w + l v * fderiv ℝ r x w := by
  let H := fderiv ℝ (fderiv ℝ u) x - a • fderiv ℝ (fderiv ℝ r) x
  have hs : ∀ v w, H v w = H w v := by
    intro v w
    simp only [H, sub_apply, smul_apply, smul_eq_mul]
    rw [(hu.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w,
      (hr.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w]
  have ht : ∀ v w, fderiv ℝ r x v = 0 → fderiv ℝ r x w = 0 → H v w = 0 := by
    intro v w hv hw
    simp only [H, sub_apply, smul_apply, smul_eq_mul]
    rw [level_set_tangent_hessian hr hu hrne hzero hfactor hv hw]
    ring
  obtain ⟨l, hl⟩ := bilinear_hyperplane_decomposition H (fderiv ℝ r x) hrne hs ht
  refine ⟨l, fun v w ↦ ?_⟩
  have h := hl v w
  simp only [H, sub_apply, smul_apply, smul_eq_mul] at h
  linarith
end Normed
theorem boundary_realHessian_decomposition {n s : ℕ}
    {r u : CoordinateSpace n s → ℝ} {x : CoordinateSpace n s} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x) :
    ∃ l : Fin n × Fin s → ℝ, realHessian u x = a • realHessian r x +
      Matrix.of (fun i j ↦ realGradient r x i * l j) +
      Matrix.of (fun i j ↦ l i * realGradient r x j) := by
  obtain ⟨l, hl⟩ := boundary_hessian_decomposition hr hu hrne hzero hfactor
  refine ⟨fun i ↦ l (coordinateVector i), ?_⟩
  ext i j
  exact hl (coordinateVector i) (coordinateVector j)
theorem boundary_quaternionHessian_decomposition {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u : CoordinateSpace n s → ℝ} {x : CoordinateSpace n s} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x) :
    ∃ l : Fin n → Quaternion ℝ, quaternionHessian e u x = a • quaternionHessian e r x +
      Matrix.of (fun i j ↦ quaternionGradient e r x i * star (l j)) +
      Matrix.of (fun i j ↦ l i * star (quaternionGradient e r x j)) := by
  obtain ⟨l, hl⟩ := boundary_realHessian_decomposition hr hu hrne hzero hfactor
  refine ⟨Rp.Quat.gradientMap e l, ?_⟩
  simp only [quaternionHessian, quaternionGradient, hl, Rp.Quat.hessianMap_add,
    Rp.Quat.hessianMap_smul, Rp.Quat.hessianMap_tensor]
theorem quaternionForm_smul_matrix {n : ℕ} (a : ℝ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (z : Fin n → Quaternion ℝ) :
    quaternionForm (a • A) z = a • quaternionForm A z := by
  simp [quaternionForm, Finset.smul_sum]
theorem quaternionForm_tensor {n : ℕ} (g l z : Fin n → Quaternion ℝ) :
    quaternionForm (Matrix.of (fun i j ↦ g i * star (l j))) z =
      (∑ i, star (z i) * g i) * (∑ j, star (l j) * z j) := by
  simp only [quaternionForm, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem boundary_quaternionHessian_tangent {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u : CoordinateSpace n s → ℝ} {x : CoordinateSpace n s} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (z : Fin n → Quaternion ℝ)
    (hz : ∑ i, star (quaternionGradient e r x i) * z i = 0) :
    quaternionForm (quaternionHessian e u x) z =
      a • quaternionForm (quaternionHessian e r x) z := by
  obtain ⟨l, hl⟩ := boundary_quaternionHessian_decomposition e hr hu hrne hzero hfactor
  have hz' : ∑ i, star (z i) * quaternionGradient e r x i = 0 := by
    simpa only [star_sum, star_mul, star_star, star_zero] using congrArg star hz
  rw [hl, quaternionForm_add, quaternionForm_add, quaternionForm_smul_matrix,
    quaternionForm_tensor, quaternionForm_tensor, hz', hz]
  simp
end Rp.Dir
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
end Rp.Dir
end
end
section
open Set Metric
open scoped Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem uniform_positive_quadratic_lower
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (hsphere : (sphere (0 : E) 1).Nonempty) (q : X → E → ℝ)
    (hq : ContinuousOn (fun p : X × E ↦ q p.1 p.2) (K ×ˢ sphere 0 1))
    (hpos : ∀ x ∈ K, ∀ v ≠ 0, 0 < q x v)
    (hscale : ∀ x ∈ K, ∀ (r : ℝ) v, q x (r • v) = r ^ 2 * q x v) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ q x v := by
  obtain ⟨p, hp, hmin⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_isMinOn
    (hKne.prod hsphere) hq
  have hpnorm : ‖p.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hp.2
  have hpne : p.2 ≠ 0 := by intro h; simp [h] at hpnorm
  refine ⟨q p.1 p.2, hpos p.1 hp.1 p.2 hpne, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · subst v
    have hz := hscale x hx 0 (0 : E)
    simpa using hz.ge
  · let u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hv]
    have hvu : ‖v‖ • u = v := by simp [u, smul_smul, norm_ne_zero_iff.mpr hv]
    have hqu : q p.1 p.2 ≤ q x u :=
      hmin (show (x, u) ∈ K ×ˢ sphere 0 1 from
        ⟨hx, by simpa only [mem_sphere, dist_zero_right] using hu⟩)
    calc
      q p.1 p.2 * ‖v‖ ^ 2 ≤ q x u * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hqu (sq_nonneg _)
      _ = q x (‖v‖ • u) := (mul_comm _ _).trans (hscale x hx ‖v‖ u).symm
      _ = q x v := by rw [hvu]
theorem uniform_quadratic_upper
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (hsphere : (sphere (0 : E) 1).Nonempty) (q : X → E → ℝ)
    (hq : ContinuousOn (fun p : X × E ↦ q p.1 p.2) (K ×ˢ sphere 0 1))
    (hscale : ∀ x ∈ K, ∀ (r : ℝ) v, q x (r • v) = r ^ 2 * q x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ v, q x v ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨p, hp, hmax⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_isMaxOn
    (hKne.prod hsphere) hq
  refine ⟨|q p.1 p.2| + 1, by positivity, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · subst v
    have hz := hscale x hx 0 (0 : E)
    simpa using hz.le
  · let u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hv]
    have hvu : ‖v‖ • u = v := by simp [u, smul_smul, norm_ne_zero_iff.mpr hv]
    have hqu : q x u ≤ |q p.1 p.2| + 1 :=
      (hmax (show (x, u) ∈ K ×ˢ sphere 0 1 from
        ⟨hx, by simpa only [mem_sphere, dist_zero_right] using hu⟩)).trans
        ((le_abs_self _).trans (by linarith))
    calc
      q x v = q x (‖v‖ • u) := by rw [hvu]
      _ = ‖v‖ ^ 2 * q x u := hscale x hx ‖v‖ u
      _ ≤ ‖v‖ ^ 2 * (|q p.1 p.2| + 1) := mul_le_mul_of_nonneg_left hqu (sq_nonneg _)
      _ = (|q p.1 p.2| + 1) * ‖v‖ ^ 2 := mul_comm _ _
public def inversePrincipalSymbol {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (ξ : CoordinateSpace n s) : ℝ :=
  (quaternionForm C (Rp.Quat.gradientMap e ξ)).re
theorem gradientMap_real_smul {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (r : ℝ) (ξ : CoordinateSpace n s) :
    Rp.Quat.gradientMap e (r • ξ) = r • Rp.Quat.gradientMap e ξ := by
  funext a
  simp [Rp.Quat.gradientMap, Finset.smul_sum, smul_smul, PiLp.smul_apply]
theorem quaternionForm_smul_vector {n : ℕ} (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (r : ℝ) (g : Fin n → Quaternion ℝ) :
    quaternionForm C (r • g) = r ^ 2 • quaternionForm C g := by
  simp [quaternionForm, Pi.smul_apply, smul_smul, Finset.smul_sum, pow_two]
theorem inversePrincipalSymbol_smul {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (r : ℝ) (ξ : CoordinateSpace n s) :
    inversePrincipalSymbol e C (r • ξ) = r ^ 2 * inversePrincipalSymbol e C ξ := by
  simp only [inversePrincipalSymbol, gradientMap_real_smul, quaternionForm_smul_vector]
  rfl
theorem inversePrincipalSymbol_pos {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : Function.Injective (Rp.Quat.gradientMap (m := Fin n) e))
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : (Rp.Moore.complexify C).PosDef)
    (ξ : CoordinateSpace n s) (hξ : ξ ≠ 0) : 0 < inversePrincipalSymbol e C ξ := by
  apply (Rp.Moore.complexify_posDef_iff (Rp.Moore.isHermitian_of_complexify hC.isHermitian)).mp hC
  intro hg
  have hzero : Rp.Quat.gradientMap e (0 : Fin n × Fin s → ℝ) = 0 := by
    funext a
    simp [Rp.Quat.gradientMap]
  have hfun : (ξ : Fin n × Fin s → ℝ) = 0 := he (hg.trans hzero.symm)
  exact hξ (by ext i; exact congrFun hfun i)
theorem fourSlot_unitSphere_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (sphere (0 : CoordinateSpace n 4) 1).Nonempty := by
  let i : Fin n × Fin 4 := (⟨0, by omega⟩, 0)
  refine ⟨coordinateVector i, ?_⟩
  simp [coordinateVector]
theorem continuous_inversePrincipalSymbol_field {X : Type*} [TopologicalSpace X]
    {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (C : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : Continuous C) :
    Continuous (fun p : X × CoordinateSpace n s ↦ inversePrincipalSymbol e (C p.1) p.2) := by
  unfold inversePrincipalSymbol quaternionForm Rp.Quat.gradientMap
  apply Quaternion.continuous_re.comp
  fun_prop
theorem inversePrincipalSymbol_uniform_bound {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 1 ≤ n) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (C : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : Continuous C)
    (hpos : ∀ x ∈ K, (Rp.Moore.complexify (C x)).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ ξ : CoordinateSpace n 4,
      c * ‖ξ‖ ^ 2 ≤ inversePrincipalSymbol Rp.Quat.fourSlots (C x) ξ := by
  let q : X → CoordinateSpace n 4 → ℝ := fun x ξ ↦ inversePrincipalSymbol Rp.Quat.fourSlots (C x) ξ
  have hq : ContinuousOn (fun p : X × CoordinateSpace n 4 ↦ q p.1 p.2)
      (K ×ˢ sphere 0 1) := (continuous_inversePrincipalSymbol_field Rp.Quat.fourSlots C hC).continuousOn
  have hp : ∀ x ∈ K, ∀ ξ ≠ 0, 0 < q x ξ := by
    intro x hx ξ hξ
    exact inversePrincipalSymbol_pos Rp.Quat.fourSlots Rp.Quat.gradientMap_fourSlots_injective (C x) (hpos x hx) ξ hξ
  have hs : ∀ x ∈ K, ∀ (r : ℝ) ξ, q x (r • ξ) = r ^ 2 * q x ξ := by
    intro x hx r ξ
    exact inversePrincipalSymbol_smul Rp.Quat.fourSlots (C x) r ξ
  exact uniform_positive_quadratic_lower hK hKne (fourSlot_unitSphere_nonempty hn) q hq hp hs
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
open Set Filter
open scoped Topology
noncomputable section
namespace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NormedSpace ℝ E] in
theorem localMax_of_compact_representatives {r f : E → ℝ} {K : Set E} (p : E → E)
    (hr : Continuous r) (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    {y : E} (hy : r y < 0) (hmax : IsMaxOn f K y) : IsLocalMax f y := by
  have hnear : ∀ᶠ z in 𝓝 y, r z < 0 := (isOpen_lt hr continuous_const).mem_nhds hy
  filter_upwards [hnear] with z hz
  rw [← hfp z hz.le]
  exact hmax (hrep z hz.le)
end Rp.Dir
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
open Filter Set
open scoped Topology
noncomputable section
namespace Rp.Dir
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem inward_absolute_derivative_bound {u w r : E → ℝ} {x v : E}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x)
    (hr : DifferentiableAt ℝ r x) (hux : u x = 0) (hwx : w x = 0) (hrx : r x = 0)
    (hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → |u y| ≤ w y)
    (hinward : fderiv ℝ r x v < 0) : |fderiv ℝ u x v| ≤ fderiv ℝ w x v := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hslope (f : E → ℝ) (hf : DifferentiableAt ℝ f x) (hfx : f x = 0) :
      Tendsto (fun t : ℝ ↦ f (x + t • v) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ f x v)) := by
    have hf' : DifferentiableAt ℝ f (x + (0 : ℝ) • v) := by simpa using hf
    simpa [hfx, div_eq_inv_mul] using
      (hf'.hasFDerivAt.comp_hasDerivAt 0 hline).tendsto_slope_zero_right
  have hpoint : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, r (x + t • v) / t < 0 :=
    (hslope r hr hrx).eventually (eventually_lt_nhds hinward)
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, |u (x + t • v) / t| ≤ w (x + t • v) / t := by
    filter_upwards [hpoint.eventually hcontrol, hneg, self_mem_nhdsWithin] with t hc hn ht
    have htpos : 0 < t := ht
    have hrneg : r (x + t • v) < 0 := by simpa using (div_lt_iff₀ htpos).mp hn
    simpa only [abs_div, abs_of_pos htpos] using
      div_le_div_of_nonneg_right (hc hrneg) htpos.le
  exact le_of_tendsto_of_tendsto (hslope u hu hux).abs (hslope w hw hwx) hle
end Normed
section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem boundary_derivative_of_quadratic_barrier {u r : E → ℝ} {v : E} {M c : ℝ}
    (hu : DifferentiableAt ℝ u 0) (hr : DifferentiableAt ℝ r 0)
    (hu0 : u 0 = 0) (hr0 : r 0 = 0)
    (hcontrol : ∀ᶠ y in 𝓝 (0 : E), r y < 0 → |u y| ≤ M * ‖y‖ ^ 2 - c * r y)
    (hinward : fderiv ℝ r 0 v < 0) : |fderiv ℝ u 0 v| ≤ -c * fderiv ℝ r 0 v := by
  let w : E → ℝ := fun y ↦ M • ‖y‖ ^ 2 + (-c) • r y
  have hq : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ 2) 0 :=
    ((contDiff_norm_sq ℝ : ContDiff ℝ 1 (fun y : E ↦ ‖y‖ ^ 2)).differentiable (by norm_num)) 0
  have hw := (hq.hasFDerivAt.const_smul M).add (hr.hasFDerivAt.const_smul (-c))
  have hw0 : w 0 = 0 := by simp [w, hr0]
  have hwD : fderiv ℝ w 0 v = -c * fderiv ℝ r 0 v := by
    have heq : fderiv ℝ w 0 = M • fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) 0 +
        (-c) • fderiv ℝ r 0 := hw.fderiv
    rw [heq, fderiv_norm_sq_apply]
    simp
  have hbound : |fderiv ℝ u 0 v| ≤ fderiv ℝ w 0 v := by
    apply inward_absolute_derivative_bound (w := w) hu hw.differentiableAt hr hu0 hw0 hr0 ?_ hinward
    simpa only [w, smul_eq_mul, neg_mul, ← sub_eq_add_neg] using hcontrol
  simpa only [hwD] using hbound
theorem boundary_mixed_hessian_of_affine_barrier {u r : E → ℝ} {e v : E}
    {A : E →L[ℝ] E} {a M c : ℝ}
    (hu : ContDiff ℝ 2 u) (hr : DifferentiableAt ℝ r 0) (hr0 : r 0 = 0)
    (hfactor : fderiv ℝ u 0 = a • fderiv ℝ r 0)
    (he : fderiv ℝ r 0 e = 0) (hAv : fderiv ℝ r 0 (A v) = 0)
    (hinward : fderiv ℝ r 0 v < 0)
    (hcontrol : ∀ᶠ y in 𝓝 (0 : E), r y < 0 →
      |affineDerivative u e A y| ≤ M * ‖y‖ ^ 2 - c * r y) :
    |fderiv ℝ (fderiv ℝ u) 0 v e| ≤ -c * fderiv ℝ r 0 v := by
  have hX : ContDiff ℝ 1 (affineDerivative u e A) :=
    contDiff_affineDerivative hu (by norm_num) e A
  have hX0 : affineDerivative u e A 0 = 0 := by
    simp [affineDerivative, hfactor, he]
  have hDX : fderiv ℝ (affineDerivative u e A) 0 v = fderiv ℝ (fderiv ℝ u) 0 v e := by
    have h := directionalDerivative_affineDerivative hu e A v (0 : E)
    simpa only [directionalDerivative, map_zero, add_zero, hfactor, smul_apply,
      smul_eq_mul, hAv, mul_zero, zero_add] using h
  have hb := boundary_derivative_of_quadratic_barrier
    ((hX.differentiable (by norm_num)) 0) hr hX0 hr0 hcontrol hinward
  simpa only [hDX] using hb
end InnerProduct
end Rp.Dir
end
end
section
open Set
open scoped ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem moore_linearized_absolute_comparison {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f w : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hw : ContDiff ℝ 2 w)
    (hA : ∀ x ∈ interior K, (Rp.Moore.complexify (A x)).PosDef)
    (hL : ∀ x ∈ interior K, |mooreLinearization A f x| ≤ -mooreLinearization A w x)
    (hbd : ∀ x ∈ K, x ∉ interior K → |f x| ≤ w x) :
    ∀ x ∈ K, |f x| ≤ w x := by
  have hp : ∀ x ∈ K, f x + (-1 : ℝ) • w x ≤ 0 := by
    apply moore_maximum_principle_posDef hn hK (hf.add (hw.const_smul (-1 : ℝ))) hA
    · intro x hx
      rw [mooreLinearization_add_smul A hf hw]
      have := (abs_le.mp (hL x hx)).1
      linarith
    · intro x hx hxi
      have := (le_abs_self (f x)).trans (hbd x hx hxi)
      simp only [smul_eq_mul]
      linarith
  have hm : ∀ x ∈ K, (-1 : ℝ) • f x + (-1 : ℝ) • w x ≤ 0 := by
    apply moore_maximum_principle_posDef hn hK
      ((hf.const_smul (-1 : ℝ)).add (hw.const_smul (-1 : ℝ))) hA
    · intro x hx
      rw [mooreLinearization_add_smul A (hf.const_smul (-1 : ℝ)) hw,
        mooreLinearization_smul A hf]
      have := (abs_le.mp (hL x hx)).2
      linarith
    · intro x hx hxi
      have := (neg_le_abs (f x)).trans (hbd x hx hxi)
      simp only [smul_eq_mul]
      linarith
  intro x hx
  have hp' := hp x hx
  have hm' := hm x hx
  simp only [smul_eq_mul] at hp' hm'
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem mooreDifferential_ge_identity {n : ℕ}
    (A R : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (Rp.Moore.complexify A).PosDef)
    (r₀ : ℝ)
    (hR : (Rp.Moore.complexify (R - r₀ • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef) :
    r₀ * Rp.Moore.mooreDifferential n A 1 ≤ Rp.Moore.mooreDifferential n A R := by
  have hpos := Rp.Moore.mooreDifferential_nonneg_of_posDef A (R - r₀ • 1) hA hR
  have hsplit : Rp.Moore.mooreDifferential n A R =
      Rp.Moore.mooreDifferential n A (R - r₀ • 1) + r₀ * Rp.Moore.mooreDifferential n A 1 := by
    calc
      _ = Rp.Moore.mooreDifferential n A ((R - r₀ • 1) + r₀ • 1) := by rw [sub_add_cancel]
      _ = _ := by rw [Rp.Moore.mooreDifferential_add, Rp.Moore.mooreDifferential_smul]
  linarith
theorem moore_linearized_quadratic_barrier {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f r : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)}
    {C M r₀ : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hr₀ : 0 < r₀)
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hr : ContDiff ℝ 2 r)
    (hA : ∀ x ∈ interior K, (Rp.Moore.complexify (A x)).PosDef)
    (hR : ∀ x ∈ interior K, (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x -
      r₀ • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hL : ∀ x ∈ interior K, |mooreLinearization A f x| ≤ C * Rp.Moore.mooreDifferential n (A x) 1)
    (hbd : ∀ x ∈ K, x ∉ interior K →
      |f x| ≤ M * ‖x‖ ^ 2 - ((C + 8 * M) / r₀) * r x) :
    ∀ x ∈ K, |f x| ≤ M * ‖x‖ ^ 2 - ((C + 8 * M) / r₀) * r x := by
  let c := (C + 8 * M) / r₀
  have hc : 0 ≤ c := div_nonneg (by positivity) hr₀.le
  have hcr : c * r₀ = C + 8 * M := div_mul_cancel₀ _ hr₀.ne'
  let w : CoordinateSpace n 4 → ℝ := fun x ↦ M • ‖x‖ ^ 2 + (-c) • r x
  have hq : ContDiff ℝ 2 (fun x : CoordinateSpace n 4 ↦ ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hw : ContDiff ℝ 2 w := (hq.const_smul M).add (hr.const_smul (-c))
  have hresult := moore_linearized_absolute_comparison hn hK hf hw hA
    (fun x hx ↦ ?_) (fun x hx hxi ↦ ?_)
  · simpa only [w, c, smul_eq_mul, neg_mul, ← sub_eq_add_neg] using hresult
  · have hrLower := mooreDifferential_ge_identity (A x) (quaternionHessian Rp.Quat.fourSlots r x)
      (hA x hx) r₀ (hR x hx)
    have hscaled := mul_le_mul_of_nonneg_left hrLower hc
    have hcancel : c * (r₀ * Rp.Moore.mooreDifferential n (A x) 1) =
        (C + 8 * M) * Rp.Moore.mooreDifferential n (A x) 1 := by rw [← mul_assoc, hcr]
    rw [hcancel] at hscaled
    have hwL : mooreLinearization A w x =
        M * (8 * Rp.Moore.mooreDifferential n (A x) 1) - c * mooreLinearization A r x := by
      rw [show w = (fun y ↦ M • ‖y‖ ^ 2 + (-c) • r y) from rfl,
        mooreLinearization_add_smul A (hq.const_smul M) hr,
        mooreLinearization_smul A hq]
      simp only [mooreLinearization, quaternionHessian_four_norm_sq, Rp.Moore.mooreDifferential_smul]
      ring
    rw [hwL]
    have hforce := hL x hx
    change (C + 8 * M) * Rp.Moore.mooreDifferential n (A x) 1 ≤ c * mooreLinearization A r x at hscaled
    nlinarith
  · simpa only [w, c, smul_eq_mul, neg_mul, ← sub_eq_add_neg] using hbd x hx hxi
end Rp.Dir
end
end
section
open Set Filter Metric
open scoped Topology ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def sublevelPatch (r : E → ℝ) (R : ℝ) : Set E :=
  {x | r x ≤ 0} ∩ closedBall 0 R
omit [NormedSpace ℝ E] in
theorem isCompact_sublevelPatch [ProperSpace E] {r : E → ℝ} (hr : Continuous r) (R : ℝ) :
    IsCompact (sublevelPatch r R) := by
  apply (isCompact_closedBall (0 : E) R).of_isClosed_subset
    ((isClosed_le hr continuous_const).inter isClosed_closedBall)
  exact fun _ h ↦ h.2
omit [NormedSpace ℝ E] in
theorem mem_interior_sublevelPatch {r : E → ℝ} (hr : Continuous r)
    {R : ℝ} {x : E} (hrx : r x < 0) (hx : ‖x‖ < R) :
    x ∈ interior (sublevelPatch r R) := by
  apply mem_interior_iff_mem_nhds.mpr
  have ho : IsOpen ({y | r y < 0} ∩ ball (0 : E) R) :=
    (isOpen_lt hr continuous_const).inter isOpen_ball
  have hm : x ∈ {y | r y < 0} ∩ ball (0 : E) R := ⟨hrx, by simpa using hx⟩
  apply Filter.mem_of_superset (ho.mem_nhds hm)
  intro y hy
  have hry : r y < 0 := hy.1
  exact ⟨hry.le, ball_subset_closedBall hy.2⟩
omit [NormedSpace ℝ E] in
theorem sublevelPatch_boundary_cases {r : E → ℝ} (hr : Continuous r)
    {R : ℝ} {x : E} (hx : x ∈ sublevelPatch r R)
    (hxi : x ∉ interior (sublevelPatch r R)) : r x = 0 ∨ ‖x‖ = R := by
  by_cases h : r x = 0
  · exact Or.inl h
  right
  by_contra hn
  have hnorm : ‖x‖ ≤ R := by simpa using hx.2
  exact hxi (mem_interior_sublevelPatch hr (lt_of_le_of_ne hx.1 h)
    (lt_of_le_of_ne hnorm hn))
omit [NormedSpace ℝ E] in
theorem eventually_in_sublevelPatch {r : E → ℝ} {R : ℝ} (hR : 0 < R) :
    ∀ᶠ y in 𝓝 (0 : E), r y < 0 → y ∈ sublevelPatch r R := by
  filter_upwards [ball_mem_nhds (0 : E) hR] with y hy
  exact fun hry ↦ ⟨hry.le, ball_subset_closedBall hy⟩
omit [NormedSpace ℝ E] in
theorem quadratic_barrier_patch_boundary {r f : E → ℝ} {R C D c : ℝ}
    (hr : Continuous r) (hR : 0 < R) (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : 0 ≤ c)
    (hlevel : ∀ x ∈ sublevelPatch r R, r x = 0 → |f x| ≤ C * ‖x‖ ^ 2)
    (hsize : ∀ x ∈ sublevelPatch r R, |f x| ≤ D) :
    ∀ x ∈ sublevelPatch r R, x ∉ interior (sublevelPatch r R) →
      |f x| ≤ (C + D / R ^ 2) * ‖x‖ ^ 2 - c * r x := by
  intro x hx hxi
  have hrad : 0 < R ^ 2 := sq_pos_of_pos hR
  have hDC : 0 ≤ D / R ^ 2 := div_nonneg hD hrad.le
  have hrterm : c * r x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hx.1
  rcases sublevelPatch_boundary_cases hr hx hxi with hrx | hnorm
  · have h := hlevel x hx hrx
    have hm : C * ‖x‖ ^ 2 ≤ (C + D / R ^ 2) * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hDC) (sq_nonneg ‖x‖)
    exact (h.trans hm).trans (by linarith)
  · have h := hsize x hx
    have hcancel : (D / R ^ 2) * R ^ 2 = D := div_mul_cancel₀ _ hrad.ne'
    have hpos : 0 ≤ C * R ^ 2 := mul_nonneg hC hrad.le
    rw [hnorm]
    nlinarith
theorem moore_quadratic_estimate_on_patch {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f r : CoordinateSpace n 4 → ℝ} {R C D F r₀ : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F) (hr₀ : 0 < r₀)
    (hf : ContDiff ℝ 2 f) (hr : ContDiff ℝ 2 r)
    (hA : ∀ x ∈ interior (sublevelPatch r R), (Rp.Moore.complexify (A x)).PosDef)
    (hconvex : ∀ x ∈ interior (sublevelPatch r R),
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hL : ∀ x ∈ interior (sublevelPatch r R),
      |mooreLinearization A f x| ≤ F * Rp.Moore.mooreDifferential n (A x) 1)
    (hlevel : ∀ x ∈ sublevelPatch r R, r x = 0 → |f x| ≤ C * ‖x‖ ^ 2)
    (hsize : ∀ x ∈ sublevelPatch r R, |f x| ≤ D) :
    ∀ x ∈ sublevelPatch r R, |f x| ≤ (C + D / R ^ 2) * ‖x‖ ^ 2 -
      ((F + 8 * (C + D / R ^ 2)) / r₀) * r x := by
  have hM : 0 ≤ C + D / R ^ 2 := add_nonneg hC (div_nonneg hD (sq_nonneg _))
  apply moore_linearized_quadratic_barrier hn hF hM hr₀
    (isCompact_sublevelPatch hr.continuous R) hf hr hA hconvex hL
  exact quadratic_barrier_patch_boundary hr.continuous hR hC hD
    (div_nonneg (by positivity) hr₀.le) hlevel hsize
theorem boundary_mixed_hessian_on_patch {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {u r : CoordinateSpace n 4 → ℝ} {e v : CoordinateSpace n 4}
    {B : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4} {a R C D F r₀ : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F) (hr₀ : 0 < r₀)
    (hu : ContDiff ℝ 3 u) (hr : ContDiff ℝ 2 r) (hr0 : r 0 = 0)
    (hfactor : fderiv ℝ u 0 = a • fderiv ℝ r 0)
    (he : fderiv ℝ r 0 e = 0) (hBv : fderiv ℝ r 0 (B v) = 0)
    (hinward : fderiv ℝ r 0 v < 0)
    (hA : ∀ x ∈ interior (sublevelPatch r R), (Rp.Moore.complexify (A x)).PosDef)
    (hconvex : ∀ x ∈ interior (sublevelPatch r R),
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hL : ∀ x ∈ interior (sublevelPatch r R),
      |mooreLinearization A (affineDerivative u e B) x| ≤ F * Rp.Moore.mooreDifferential n (A x) 1)
    (hlevel : ∀ x ∈ sublevelPatch r R, r x = 0 →
      |affineDerivative u e B x| ≤ C * ‖x‖ ^ 2)
    (hsize : ∀ x ∈ sublevelPatch r R, |affineDerivative u e B x| ≤ D) :
    |fderiv ℝ (fderiv ℝ u) 0 v e| ≤
      -((F + 8 * (C + D / R ^ 2)) / r₀) * fderiv ℝ r 0 v := by
  have hbound := moore_quadratic_estimate_on_patch hn hR hC hD hF hr₀
    (contDiff_affineDerivative hu (by norm_num) e B) hr hA hconvex hL hlevel hsize
  apply boundary_mixed_hessian_of_affine_barrier (hu.of_le (by norm_num))
    ((hr.differentiable (by norm_num)) 0) hr0 hfactor he hBv hinward
  filter_upwards [eventually_in_sublevelPatch (r := r) hR] with y hy
  exact fun hry ↦ hbound y (hy hry)
end Rp.Dir
end
end
section
noncomputable section
namespace Rp.Dir
open Rp.Quat
section Normed
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem second_fderiv_translation (f : E → F) (a x : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f (a + y))) x = fderiv ℝ (fderiv ℝ f) (a + x) := by
  have hD : fderiv ℝ (fun y ↦ f (a + y)) = fun y ↦ fderiv ℝ f (a + y) :=
    funext fun y ↦ fderiv_comp_add_left a
  rw [hD, fderiv_comp_add_left]
theorem affineDerivative_translation (f : E → ℝ) (a e x : E) (A : E →L[ℝ] E) :
    affineDerivative (fun y ↦ f (a + y)) e A x =
      affineDerivative f (e - A a) A (a + x) := by
  simp only [affineDerivative, fderiv_comp_add_left]
  have heq : e - A a + A (a + x) = e + A x := by rw [map_add]; abel
  rw [heq]
end Normed
theorem quaternionHessian_translation {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : CoordinateSpace n s → ℝ) (a x : CoordinateSpace n s) :
    quaternionHessian e (fun y ↦ f (a + y)) x = quaternionHessian e f (a + x) := by
  have heq : realHessian (fun y ↦ f (a + y)) x = realHessian f (a + x) := by
    apply Matrix.ext
    intro i j
    change fderiv ℝ (fderiv ℝ (fun y ↦ f (a + y))) x (coordinateVector i) (coordinateVector j) = _
    rw [second_fderiv_translation]
    rfl
  exact congrArg (Rp.Quat.hessianMap e) heq
theorem mooreLinearization_translation {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (f : CoordinateSpace n 4 → ℝ) (a x : CoordinateSpace n 4) :
    mooreLinearization (fun y ↦ A (a + y)) (fun y ↦ f (a + y)) x =
      mooreLinearization A f (a + x) := by
  simp only [mooreLinearization, quaternionHessian_translation]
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
omit [Fintype ι] in
theorem LatticePeriodic.smul {f : E → ℝ} (hf : LatticePeriodic e b f) (c : ℝ) :
    LatticePeriodic e b (fun x ↦ c • f x) := hf.comp (fun y ↦ c • y)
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
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem quaternionHessian_gap_posDef_of_barrier {n : ℕ}
    {f g r : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r)
    {ε : ℝ} (hε : 0 < ε) {x : CoordinateSpace n 4}
    (hrpos : (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef)
    (hmax : IsLocalMax (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) x) :
    (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots g x - quaternionHessian Rp.Quat.fourSlots f x)).PosDef := by
  let F : CoordinateSpace n 4 → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y
  have hF : ContDiff ℝ 2 F := (hf.add (hg.const_smul (-1 : ℝ))).add (hr.const_smul ε)
  have hN := Rp.Moore.complexify_hessianMap_posSemidef Rp.Quat.fourSlots
    (realHessian_neg_posSemidef_of_localMax hF hmax)
  have hn : Rp.Quat.hessianMap Rp.Quat.fourSlots (-realHessian F x) = -quaternionHessian Rp.Quat.fourSlots F x := by
    rw [← neg_one_smul ℝ (realHessian F x), Rp.Quat.hessianMap_smul]
    simp only [quaternionHessian, neg_one_smul]
  rw [hn] at hN
  have hHF : quaternionHessian Rp.Quat.fourSlots F x =
      quaternionHessian Rp.Quat.fourSlots f x + (-1 : ℝ) • quaternionHessian Rp.Quat.fourSlots g x +
        ε • quaternionHessian Rp.Quat.fourSlots r x := by
    dsimp only [F]
    rw [quaternionHessian_add_smul Rp.Quat.fourSlots (hf.add (hg.const_smul (-1 : ℝ))) hr,
      quaternionHessian_add_smul Rp.Quat.fourSlots hf hg]
  have hgap : quaternionHessian Rp.Quat.fourSlots g x - quaternionHessian Rp.Quat.fourSlots f x =
      -quaternionHessian Rp.Quat.fourSlots F x + ε • quaternionHessian Rp.Quat.fourSlots r x := by
    rw [hHF]
    simp only [neg_one_smul]
    abel
  rw [hgap, Rp.Moore.complexify_add, Rp.Moore.complexify_real_smul]
  exact Matrix.PosDef.posSemidef_add hN (hrpos.smul hε)
theorem quaternionic_dirichlet_comparison_representatives {n : ℕ} (hn : 1 ≤ n)
    {f g r : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)}
    (p : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0})
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r)
    (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hrp : ∀ x, r x ≤ 0 → r (p x) = r x)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (hgp : ∀ x, r x ≤ 0 → g (p x) = g x)
    (hrpos : ∀ x, r x < 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots f x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots g x) ≤ Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots f x))
    (hbd : ∀ x, r x = 0 → f x ≤ g x) : ∀ x, r x ≤ 0 → f x ≤ g x := by
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : f x - g x + ε * r x ≤ 0 := by
    let F : CoordinateSpace n 4 → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y
    have hF : ContDiff ℝ 2 F := (hf.add (hg.const_smul (-1 : ℝ))).add (hr.const_smul ε)
    have hFp : ∀ z, r z ≤ 0 → F (p z) = F z := by
      intro z hz
      simp only [F, hfp z hz, hgp z hz, hrp z hz]
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ hF.continuous.continuousOn
    by_cases hyz : r y = 0
    · have hxy : F (p x) ≤ F y := hmax (hrep x hx)
      rw [hFp x hx] at hxy
      have hby := hbd y hyz
      dsimp only [F, smul_eq_mul] at hxy
      rw [hyz] at hxy
      linarith
    · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
      have hlocal := localMax_of_compact_representatives p hr.continuous hrep hFp hyneg hmax
      have hgap := quaternionHessian_gap_posDef_of_barrier hf hg hr hε (hrpos y hyneg) hlocal
      have hne : quaternionHessian Rp.Quat.fourSlots g y ≠ quaternionHessian Rp.Quat.fourSlots f y := by
        intro heq
        have hd := hgap.diag_pos (i := ((⟨0, by omega⟩ : Fin n), (0 : Fin 2)))
        have hr := (Complex.pos_iff.mp hd).1
        simp [heq, Rp.Moore.complexify, Rp.Moore.quaternionMatrix] at hr
      have hlt := Rp.Moore.mooreDet_lt_of_posSemidef_difference
        (quaternionHessian Rp.Quat.fourSlots f y) (quaternionHessian Rp.Quat.fourSlots g y)
        (hfpos y hyneg) hgap.posSemidef hne
      exact False.elim (not_lt_of_ge (hdet y hyneg) hlt)
  have ht : Tendsto (fun ε : ℝ ↦ f x - g x + ε * r x)
      (𝓝[>] 0) (𝓝 (f x - g x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x - g x + ε * r x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : f x - g x ≤ 0 :=
    le_of_tendsto ht (Filter.Eventually.mono self_mem_nhdsWithin (fun ε hε ↦ heps ε hε))
  exact sub_nonpos.mp hle
section Lattice
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem quaternionic_dirichlet_comparison_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {f g r : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : LatticePeriodic e b r) (hfper : LatticePeriodic e b f)
    (hgper : LatticePeriodic e b g)
    (hrpos : ∀ x, r x < 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots f x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots g x) ≤ Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots f x))
    (hbd : ∀ x, r x = 0 → f x ≤ g x) : ∀ x, r x ≤ 0 → f x ≤ g x := by
  exact quaternionic_dirichlet_comparison_representatives hn (latticeRepresentative e b)
    (isCompact_latticeSublevelCell e b hC hr.continuous) inter_subset_right hf hg hr
    (fun x hx ↦ latticeRepresentative_mem_sublevelCell e b hrper hbounded hx)
    (fun x _ ↦ hrper.representative x) (fun x _ ↦ hfper.representative x)
    (fun x _ ↦ hgper.representative x) hrpos hfpos hdet hbd
end Lattice
end Rp.Dir
end
end
section
open Set Filter
open scoped Topology
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem exists_support_point_of_small_tilt {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContinuousOn f K) {x₀ : E} (hx₀ : x₀ ∈ K)
    (_hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (_hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R)
    (l : E →L[ℝ] ℝ) (hl : ‖l‖ * R < -f x₀) :
    ∃ y ∈ interior K, ∀ z ∈ K, f y + l (z - y) ≤ f z := by
  let g : E → ℝ := fun x ↦ f x - l (x - x₀)
  have hg : ContinuousOn g K := hf.sub (l.continuous.comp (continuous_id.sub continuous_const)).continuousOn
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn ⟨x₀, hx₀⟩ hg
  have hyi : y ∈ interior K := by
    by_contra hyn
    have hb := hboundary y hy hyn
    have hmy : f y - l (y - x₀) ≤ f x₀ := by
      have h : g y ≤ g x₀ := hmin hx₀
      simpa only [g, sub_self, map_zero, sub_zero] using h
    have hly : l (y - x₀) ≤ ‖l‖ * R :=
      (le_abs_self _).trans ((l.le_opNorm (y - x₀)).trans
        (mul_le_mul_of_nonneg_left (hradius y hy) (norm_nonneg l)))
    linarith
  refine ⟨y, hyi, ?_⟩
  intro z hz
  have h : f y - l (y - x₀) ≤ f z - l (z - x₀) := hmin hz
  simp only [map_sub] at h ⊢
  linarith
theorem fderiv_eq_of_support {K : Set E} {f : E → ℝ} {y : E}
    (hy : y ∈ interior K) (hf : DifferentiableAt ℝ f y) (l : E →L[ℝ] ℝ)
    (hsupport : ∀ z ∈ K, f y + l (z - y) ≤ f z) : fderiv ℝ f y = l := by
  have hmin : IsLocalMin (fun z ↦ f z - l z) y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with z hz
    have h := hsupport z hz
    rw [map_sub] at h
    linarith
  have hd := hf.hasFDerivAt.sub l.hasFDerivAt
  have hz : fderiv ℝ f y - l = 0 := hd.fderiv.symm.trans hmin.fderiv_eq_zero
  exact sub_eq_zero.mp hz
public def lowerContactSet (K : Set E) (f : E → ℝ) : Set E :=
  {y | y ∈ interior K ∧ ∀ z ∈ K, f y + fderiv ℝ f y (z - y) ≤ f z}
theorem hessian_nonneg_of_mem_lowerContactSet {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {y : E} (hy : y ∈ lowerContactSet K f) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) y v v := by
  let l := fderiv ℝ f y
  have hmax : IsLocalMax (fun z ↦ l z - f z) y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hy.1] with z hz
    have h := hy.2 z hz
    change f y + l (z - y) ≤ f z at h
    rw [map_sub] at h
    linarith
  have hf₁ := hf.differentiable (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : fderiv ℝ (fun z ↦ l z - f z) = fun z ↦ l - fderiv ℝ f z := by
    funext z
    exact (l.hasFDerivAt.sub (hf₁ z).hasFDerivAt).fderiv
  have hD₂ : fderiv ℝ (fun z ↦ l - fderiv ℝ f z) y = -fderiv ℝ (fderiv ℝ f) y := by
    have hd : HasFDerivAt (fun z ↦ l - fderiv ℝ f z)
        (0 - fderiv ℝ (fderiv ℝ f) y) y :=
      (hasFDerivAt_const l y).sub (hf₂ y).hasFDerivAt
    simpa only [zero_sub] using hd.fderiv
  have h := Rp.Dir.hessian_nonpos_of_localMax (l.contDiff.sub hf) hmax v
  rw [hD, hD₂] at h
  simpa using h
theorem isClosed_supporting_tangent_set {K : Set E} {f : E → ℝ}
    (hf : Continuous f) (hDf : Continuous (fderiv ℝ f)) :
    IsClosed {y | ∀ z ∈ K, f y + fderiv ℝ f y (z - y) ≤ f z} := by
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro z
  apply isClosed_iInter
  intro _
  exact isClosed_le (hf.add (hDf.clm_apply (continuous_const.sub continuous_id))) continuous_const
theorem ball_subset_fderiv_image_lowerContactSet {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : Differentiable ℝ f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    Metric.ball (0 : E →L[ℝ] ℝ) (-f x₀ / R) ⊆ fderiv ℝ f '' lowerContactSet K f := by
  intro l hl
  have hl' : ‖l‖ * R < -f x₀ := (lt_div_iff₀ hR).mp (by simpa using hl)
  obtain ⟨y, hy, hsupport⟩ := exists_support_point_of_small_tilt hK hf.continuous.continuousOn
    hx₀ hnegative hboundary hR hradius l hl'
  have heq := fderiv_eq_of_support hy (hf y) l hsupport
  exact ⟨y, ⟨hy, by simpa only [heq] using hsupport⟩, heq⟩
end Rp.Ell
end
end
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [FiniteDimensional ℝ E] in
theorem measurableSet_lowerContactSet {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) : MeasurableSet (lowerContactSet K f) := by
  have hDf : Continuous (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous
  exact isOpen_interior.measurableSet.inter
    (isClosed_supporting_tangent_set hf.continuous hDf).measurableSet
omit [MeasurableSpace E] [BorelSpace E] in
theorem ball_subset_gradient_image_lowerContactSet {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : Differentiable ℝ f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    Metric.ball (0 : E) (-f x₀ / R) ⊆ gradient f '' lowerContactSet K f := by
  intro v hv
  have hl : InnerProductSpace.toDual ℝ E v ∈ Metric.ball 0 (-f x₀ / R) := by
    simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hv
  obtain ⟨y, hy, heq⟩ := ball_subset_fderiv_image_lowerContactSet hK hf hx₀ hnegative
    hboundary hR hradius hl
  refine ⟨y, hy, ?_⟩
  simp only [gradient, heq, LinearIsometryEquiv.symm_apply_apply]
end Rp.Ell
end
end
section
open Matrix
noncomputable section
namespace Rp.Ell
theorem abs_det_le_trace_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    |A.det| ≤ A.trace ^ Fintype.card ι := by
  rw [abs_of_nonneg hA.det_nonneg, hA.isHermitian.det_eq_prod_eigenvalues,
    hA.isHermitian.trace_eq_sum_eigenvalues]
  calc
    ∏ i, hA.isHermitian.eigenvalues i ≤
        ∏ _i : ι, ∑ j, hA.isHermitian.eigenvalues j := by
      apply Finset.prod_le_prod
      · intro i _
        exact hA.eigenvalues_nonneg i
      · intro i _
        exact Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i)
    _ = _ := by simp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem abs_det_le_trace_pow_operator (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsPositive) :
    |A.det| ≤ (LinearMap.trace ℝ E A.toLinearMap) ^ Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have hM := (LinearMap.posSemidef_toMatrix_iff b).mpr hA
  have h := abs_det_le_trace_pow hM
  simpa only [LinearMap.det_toMatrix, ← LinearMap.trace_eq_matrix_trace,
    Fintype.card_fin] using h
end Rp.Ell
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
theorem fderiv_gradient_isPositive_of_contact {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {x : E} (hx : x ∈ lowerContactSet K f) :
    (fderiv ℝ (gradient f) x).toLinearMap.IsPositive := by
  refine ⟨fderiv_gradient_isSymmetric hf x, ?_⟩
  intro v
  change 0 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v
  rw [inner_fderiv_gradient hf]
  exact hessian_nonneg_of_mem_lowerContactSet hf hx v
theorem trace_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (gradient f) x).toLinearMap = Laplacian.laplacian f x := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm]
  change inner ℝ (fderiv ℝ (gradient f) x (b i)) (b i) = _
  rw [inner_fderiv_gradient hf]
  simp [iteratedFDeriv_two_apply]
theorem abs_det_fderiv_gradient_le_laplacian_pow {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {x : E} (hx : x ∈ lowerContactSet K f) :
    |(fderiv ℝ (gradient f) x).det| ≤ Laplacian.laplacian f x ^ Module.finrank ℝ E := by
  have h := abs_det_le_trace_pow_operator _ (fderiv_gradient_isPositive_of_contact hf hx)
  rwa [trace_fderiv_gradient hf] at h
end Rp.Ell
end
end
section
open InnerProductSpace
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem trace_comp_lower_of_positive (A H : E →L[ℝ] E)
    (hH : H.toLinearMap.IsPositive) {lam : ℝ}
    (hA : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A v)) :
    lam * LinearMap.trace ℝ E H.toLinearMap ≤
      LinearMap.trace ℝ E (A.comp H).toLinearMap := by
  let b := hH.isSymmetric.eigenvectorBasis rfl
  let e := hH.isSymmetric.eigenvalues rfl
  have he (i : Fin (Module.finrank ℝ E)) : 0 ≤ e i := by
    exact eigenvalue_nonneg_of_nonneg (hH.isSymmetric.hasEigenvalue_eigenvalues rfl i)
      hH.re_inner_nonneg_right
  have hHb (i : Fin (Module.finrank ℝ E)) : H (b i) = e i • b i :=
    hH.isSymmetric.apply_eigenvectorBasis rfl i
  rw [hH.isSymmetric.trace_eq_sum_eigenvalues rfl, LinearMap.trace_eq_sum_inner _ b]
  change lam * (∑ i, e i) ≤ ∑ i, inner ℝ (b i) (A (H (b i)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change lam * e i ≤ inner ℝ (b i) (A (H (b i)))
  rw [hHb, map_smul, real_inner_smul_right]
  have ha : lam ≤ inner ℝ (b i) (A (b i)) := by
    simpa only [b.orthonormal.norm_eq_one i, one_pow, mul_one] using hA (b i)
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left ha (he i)
public def ellipticTrace (A : E → E →L[ℝ] E) (f : E → ℝ) (x : E) : ℝ :=
  LinearMap.trace ℝ E ((A x).comp (fderiv ℝ (gradient f) x)).toLinearMap
theorem laplacian_le_ellipticTrace_div_of_contact {K : Set E}
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (A : E → E →L[ℝ] E)
    {x : E} (hx : x ∈ lowerContactSet K f) {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) :
    Laplacian.laplacian f x ≤ ellipticTrace A f x / lam := by
  have h := trace_comp_lower_of_positive (A x) (fderiv ℝ (gradient f) x)
    (fderiv_gradient_isPositive_of_contact hf hx) hA
  rw [trace_fderiv_gradient hf] at h
  exact (le_div_iff₀ hlam).mpr (by simpa only [ellipticTrace, mul_comm] using h)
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
theorem gradient_const_sub {f : E → ℝ} (hf : Differentiable ℝ f) (c : ℝ) (x : E) :
    gradient (fun y ↦ c - f y) x = -gradient f x := by
  simp only [gradient, ((hf x).hasFDerivAt.const_sub c).fderiv, map_neg]
theorem ellipticTrace_const_sub (A : E → E →L[ℝ] E) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (c : ℝ) (x : E) :
    ellipticTrace A (fun y ↦ c - f y) x = -ellipticTrace A f x := by
  have hg : gradient (fun y ↦ c - f y) = fun y ↦ -gradient f y :=
    funext (gradient_const_sub (hf.differentiable (by norm_num)) c)
  have hD : fderiv ℝ (gradient (fun y ↦ c - f y)) x = -fderiv ℝ (gradient f) x := by
    rw [hg]
    exact ((differentiable_gradient hf x).hasFDerivAt.neg).fderiv
  unfold ellipticTrace
  rw [hD, ContinuousLinearMap.comp_neg, ContinuousLinearMap.toLinearMap_neg, map_neg]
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
theorem trace_le_of_quadratic_upper (A : E →L[ℝ] E) {L : ℝ}
    (hA : ∀ v : E, inner ℝ v (A v) ≤ L * ‖v‖ ^ 2) :
    LinearMap.trace ℝ E A.toLinearMap ≤ L * Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  calc
    ∑ i, inner ℝ (b i) (A (b i)) ≤ ∑ _i : Fin (Module.finrank ℝ E), L := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [b.orthonormal.norm_eq_one i, one_pow, mul_one] using hA (b i)
    _ = _ := by simp [mul_comm]
end Rp.Ell
end
end
section
open InnerProductSpace
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def rescalePoint (z : E) (r : ℝ) (x : E) : E := z + r • x
omit [FiniteDimensional ℝ E] in
theorem rescalePoint_contDiff (z : E) (r : ℝ) :
    ContDiff ℝ ⊤ (rescalePoint z r) := contDiff_const.add (contDiff_id.const_smul r)
omit [FiniteDimensional ℝ E] in
theorem hasFDerivAt_rescalePoint (z : E) (r : ℝ) (x : E) :
    HasFDerivAt (rescalePoint z r) (r • ContinuousLinearMap.id ℝ E) x := by
  change HasFDerivAt (fun y : E ↦ z + r • y) _ x
  have h : HasFDerivAt (fun y : E ↦ z + r • y)
      (0 + r • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_const z x).add ((hasFDerivAt_id x).const_smul r)
  simpa only [zero_add] using h
theorem gradient_rescalePoint {f : E → ℝ} (hf : Differentiable ℝ f)
    (z : E) (r : ℝ) (x : E) :
    gradient (fun y ↦ f (rescalePoint z r y)) x = r • gradient f (rescalePoint z r x) := by
  have hd : fderiv ℝ (fun y ↦ f (rescalePoint z r y)) x =
      (fderiv ℝ f (rescalePoint z r x)).comp (r • ContinuousLinearMap.id ℝ E) :=
    ((hf (rescalePoint z r x)).hasFDerivAt.comp x (hasFDerivAt_rescalePoint z r x)).fderiv
  have heq : (fderiv ℝ f (rescalePoint z r x)).comp (r • ContinuousLinearMap.id ℝ E) =
      r • fderiv ℝ f (rescalePoint z r x) := by
    ext v
    simp
  rw [gradient, hd, heq, map_smul]
  rfl
theorem fderiv_gradient_rescalePoint {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (z : E) (r : ℝ) (x : E) :
    fderiv ℝ (gradient (fun y ↦ f (rescalePoint z r y))) x =
      r ^ 2 • fderiv ℝ (gradient f) (rescalePoint z r x) := by
  have hg : gradient (fun y ↦ f (rescalePoint z r y)) =
      fun y ↦ r • gradient f (rescalePoint z r y) :=
    funext (gradient_rescalePoint (hf.differentiable (by norm_num)) z r)
  have hd : HasFDerivAt (fun y ↦ r • gradient f (rescalePoint z r y))
      (r • (fderiv ℝ (gradient f) (rescalePoint z r x)).comp
        (r • ContinuousLinearMap.id ℝ E)) x :=
    (((differentiable_gradient hf (rescalePoint z r x)).hasFDerivAt.comp x
      (hasFDerivAt_rescalePoint z r x)).const_smul r)
  rw [hg, hd.fderiv]
  ext v
  simp [smul_smul, pow_two]
theorem ellipticTrace_rescalePoint (A : E → E →L[ℝ] E) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (z : E) (r : ℝ) (x : E) :
    ellipticTrace (fun y ↦ A (rescalePoint z r y)) (fun y ↦ f (rescalePoint z r y)) x =
      r ^ 2 * ellipticTrace A f (rescalePoint z r x) := by
  unfold ellipticTrace
  rw [fderiv_gradient_rescalePoint hf, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.toLinearMap_smul, map_smul]
  rfl
theorem ellipticTrace_zero (A : E → E →L[ℝ] E) (x : E) :
    ellipticTrace A (fun _ ↦ 0) x = 0 := by
  simp [ellipticTrace]
theorem ellipticTrace_smul (A : E → E →L[ℝ] E) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (c : ℝ) (x : E) :
    ellipticTrace A (fun y ↦ c • f y) x = c * ellipticTrace A f x := by
  simpa only [zero_add, ellipticTrace_zero] using
    (ellipticTrace_add_smul A (f := fun _ ↦ 0) contDiff_const hf c x)
end Rp.Ell
end
end
section
open InnerProductSpace
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem gradient_norm_sq (x : E) : gradient (fun y : E ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
  rw [gradient, (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]
  change (toDual ℝ E).symm ((2 : ℕ) • (toDual ℝ E) x) = _
  rw [map_nsmul, LinearIsometryEquiv.symm_apply_apply]
  simp only [two_smul]
omit [FiniteDimensional ℝ E] in
theorem norm_sq_sub_contDiff (z : E) : ContDiff ℝ ⊤ (fun y : E ↦ ‖y - z‖ ^ 2) :=
  (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
theorem gradient_norm_sq_sub (z x : E) :
    gradient (fun y : E ↦ ‖y - z‖ ^ 2) x = (2 : ℝ) • (x - z) := by
  have hd : Differentiable ℝ (fun y : E ↦ ‖y‖ ^ 2) :=
    (contDiff_norm_sq ℝ : ContDiff ℝ ⊤ (fun y : E ↦ ‖y‖ ^ 2)).differentiable (by simp)
  have h := gradient_rescalePoint hd (-z) 1 x
  simpa only [rescalePoint, one_smul, gradient_norm_sq, sub_eq_add_neg, add_comm] using h
theorem fderiv_gradient_norm_sq_sub (z x : E) :
    fderiv ℝ (gradient (fun y : E ↦ ‖y - z‖ ^ 2)) x =
      (2 : ℝ) • ContinuousLinearMap.id ℝ E := by
  have hg : gradient (fun y : E ↦ ‖y - z‖ ^ 2) = fun y ↦ (2 : ℝ) • (y - z) :=
    funext (gradient_norm_sq_sub z)
  rw [hg]
  exact (((hasFDerivAt_id x).sub_const z).const_smul (2 : ℝ)).fderiv
theorem ellipticTrace_norm_sq_sub (A : E → E →L[ℝ] E) (z x : E) :
    ellipticTrace A (fun y : E ↦ ‖y - z‖ ^ 2) x =
      2 * LinearMap.trace ℝ E (A x).toLinearMap := by
  rw [ellipticTrace, fderiv_gradient_norm_sq_sub]
  have he : (A x).comp ((2 : ℝ) • ContinuousLinearMap.id ℝ E) = (2 : ℝ) • A x := by
    ext v
    simp
  rw [he, ContinuousLinearMap.toLinearMap_smul, map_smul]
  rfl
public def quadraticBarrier (z : E) (R : ℝ) (x : E) : ℝ := R ^ 2 - ‖x - z‖ ^ 2
omit [FiniteDimensional ℝ E] in
theorem quadraticBarrier_contDiff (z : E) (R : ℝ) :
    ContDiff ℝ ⊤ (quadraticBarrier z R) := contDiff_const.sub (norm_sq_sub_contDiff z)
theorem ellipticTrace_quadraticBarrier (A : E → E →L[ℝ] E) (z x : E) (R : ℝ) :
    ellipticTrace A (quadraticBarrier z R) x =
      -2 * LinearMap.trace ℝ E (A x).toLinearMap := by
  change ellipticTrace A (fun y ↦ R ^ 2 - ‖y - z‖ ^ 2) x = _
  rw [ellipticTrace_const_sub A ((norm_sq_sub_contDiff z).of_le (by simp)),
    ellipticTrace_norm_sq_sub]
  ring
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem quadraticBarrier_nonneg {z x : E} {R : ℝ} (hR : 0 ≤ R)
    (hx : x ∈ Metric.closedBall z R) : 0 ≤ quadraticBarrier z R x := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  dsimp [quadraticBarrier]
  nlinarith [norm_nonneg (x - z)]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem quadraticBarrier_le (z x : E) (R : ℝ) : quadraticBarrier z R x ≤ R ^ 2 := by
  dsimp [quadraticBarrier]
  nlinarith [sq_nonneg ‖x - z‖]
theorem trace_ge_of_quadratic_lower (A : E →L[ℝ] E) {lam : ℝ}
    (hA : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A v)) :
    lam * Module.finrank ℝ E ≤ LinearMap.trace ℝ E A.toLinearMap := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  calc
    lam * Module.finrank ℝ E = ∑ _i : Fin (Module.finrank ℝ E), lam := by simp [mul_comm]
    _ ≤ ∑ i, inner ℝ (b i) (A (b i)) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [b.orthonormal.norm_eq_one i, one_pow, mul_one] using hA (b i)
theorem ellipticTrace_quadratic_correction (A : E → E →L[ℝ] E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (z x : E) (R : ℝ) {lam K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hLu : ellipticTrace A u x ≤ 2 * K * lam * Module.finrank ℝ E) :
    ellipticTrace A (fun y ↦ u y + K • quadraticBarrier z R y) x ≤ 0 := by
  rw [ellipticTrace_add_smul A hu ((quadraticBarrier_contDiff z R).of_le (by simp)),
    ellipticTrace_quadraticBarrier]
  have htr := mul_le_mul_of_nonneg_left (trace_ge_of_quadratic_lower (A x) hA) hK
  nlinarith
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem ellipticTrace_nonpos_of_localMax
    (A : E → E →L[ℝ] E) {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x : E}
    (hmax : IsLocalMax f x) (hA : ∀ v : E, 0 ≤ inner ℝ v (A x v)) :
    ellipticTrace A f x ≤ 0 := by
  have hH : (-fderiv ℝ (gradient f) x).toLinearMap.IsPositive := by
    constructor
    · intro v w
      change inner ℝ (-(fderiv ℝ (gradient f) x v)) w = inner ℝ v (-(fderiv ℝ (gradient f) x w))
      rw [inner_neg_left, inner_neg_right]
      exact congrArg (fun t : ℝ => -t) (fderiv_gradient_isSymmetric hf x v w)
    · intro v
      change 0 ≤ inner ℝ (-(fderiv ℝ (gradient f) x v)) v
      rw [inner_neg_left, inner_fderiv_gradient hf]
      exact neg_nonneg.mpr (Rp.Dir.hessian_nonpos_of_localMax hf hmax v)
  have ht := trace_comp_lower_of_positive (A x) (-fderiv ℝ (gradient f) x) hH
    (lam := 0) (fun v => by simpa using hA v)
  simpa only [zero_mul, ContinuousLinearMap.comp_neg, ContinuousLinearMap.toLinearMap_neg,
    map_neg, neg_nonneg, ellipticTrace] using ht
theorem ellipticTrace_strict_maximum
    (A : E → E →L[ℝ] E) {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hA : ∀ x ∈ interior K, ∀ v : E, 0 ≤ inner ℝ v (A x v))
    (hL : ∀ x ∈ interior K, 0 < ellipticTrace A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hf.continuous.continuousOn
  by_cases hyi : y ∈ interior K
  · exact False.elim ((not_lt_of_ge (ellipticTrace_nonpos_of_localMax A hf
      (hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hyi)) (hA y hyi))) (hL y hyi))
  · exact (hmax hx).trans (hbd y hy hyi)
theorem ellipticTrace_maximum
    (A : E → E →L[ℝ] E) {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hA : ∀ x ∈ interior K, ∀ v : E, 0 ≤ inner ℝ v (A x v))
    (htrace : ∀ x ∈ interior K, 0 < LinearMap.trace ℝ E (A x).toLinearMap)
    (hL : ∀ x ∈ interior K, 0 ≤ ellipticTrace A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  intro x hx
  let b := fun y : E => ‖y‖ ^ 2
  have hb : ContDiff ℝ 2 b := contDiff_norm_sq ℝ
  obtain ⟨z, hz, hbmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hb.continuous.continuousOn
  have hbL (y : E) : ellipticTrace A b y = 2 * LinearMap.trace ℝ E (A y).toLinearMap := by
    simpa only [sub_zero] using ellipticTrace_norm_sq_sub A (0 : E) y
  have hε (ε : ℝ) (hε : 0 < ε) : f x + ε * b x ≤ M + ε * b z := by
    apply ellipticTrace_strict_maximum A hK (hf.add (hb.const_smul ε)) hA _ _ x hx
    · intro y hy
      rw [ellipticTrace_add_smul A hf hb, hbL]
      exact add_pos_of_nonneg_of_pos (hL y hy) (mul_pos hε (mul_pos (by norm_num) (htrace y hy)))
    · intro y hy hyi
      exact add_le_add (hbd y hy hyi) (mul_le_mul_of_nonneg_left (hbmax hy) hε.le)
  have ht : Tendsto (fun ε : ℝ => f x + ε * b x - (M + ε * b z))
      (𝓝[>] 0) (𝓝 (f x - M)) := by
    have hc : Continuous (fun ε : ℝ => f x + ε * b x - (M + ε * b z)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, f x + ε * b x - (M + ε * b z) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hpos
    exact sub_nonpos.mpr (hε ε hpos)
  exact sub_nonpos.mp (le_of_tendsto ht he)
theorem ellipticTrace_comparison
    (A : E → E →L[ℝ] E) {K : Set E} (hK : IsCompact K)
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hA : ∀ x ∈ interior K, ∀ v : E, 0 ≤ inner ℝ v (A x v))
    (htrace : ∀ x ∈ interior K, 0 < LinearMap.trace ℝ E (A x).toLinearMap)
    (hL : ∀ x ∈ interior K, ellipticTrace A g x ≤ ellipticTrace A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ g x) : ∀ x ∈ K, f x ≤ g x := by
  have hh := ellipticTrace_maximum A hK (hf.add (hg.const_smul (-1 : ℝ)))
    (M := 0) hA htrace (fun x hx => ?_) (fun x hx hxi => ?_)
  · intro x hx
    simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_nonpos] using hh x hx
  · rw [ellipticTrace_add_smul A hf hg]
    linarith [hL x hx]
  · simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_nonpos] using hbd x hx hxi
end Rp.Ell
end
end
section
open InnerProductSpace
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def radialGaussian (a : ℝ) (x : E) : ℝ := Real.exp (-a * ‖x‖ ^ 2)
omit [FiniteDimensional ℝ E] in
theorem radialGaussian_contDiff (a : ℝ) : ContDiff ℝ ⊤ (radialGaussian (E := E) a) := by
  exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem radialGaussian_pos (a : ℝ) (x : E) : 0 < radialGaussian a x := Real.exp_pos _
omit [FiniteDimensional ℝ E] in
theorem hasFDerivAt_radialGaussian (a : ℝ) (x : E) :
    HasFDerivAt (radialGaussian a) ((-2 * a * radialGaussian a x) • innerSL ℝ x) x := by
  have h : HasFDerivAt (radialGaussian a)
      (radialGaussian a x • (-a • ((2 : ℕ) • innerSL ℝ x))) x :=
    (Real.hasDerivAt_exp (-a * ‖x‖ ^ 2)).comp_hasFDerivAt x
      (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (-a))
  have heq : radialGaussian a x • (-a • ((2 : ℕ) • innerSL ℝ x)) =
      (-2 * a * radialGaussian a x) • innerSL ℝ x := by
    ext v
    simp only [smul_apply, smul_eq_mul, two_smul, add_apply]
    ring
  rwa [heq] at h
theorem gradient_radialGaussian (a : ℝ) (x : E) :
    gradient (radialGaussian a) x = (-2 * a * radialGaussian a x) • x := by
  rw [gradient, (hasFDerivAt_radialGaussian a x).fderiv]
  change (toDual ℝ E).symm ((-2 * a * radialGaussian a x) • (toDual ℝ E) x) = _
  rw [map_smul, LinearIsometryEquiv.symm_apply_apply]
theorem fderiv_gradient_radialGaussian (a : ℝ) (x : E) :
    fderiv ℝ (gradient (radialGaussian a)) x =
      (-2 * a * radialGaussian a x) • ContinuousLinearMap.id ℝ E +
        (4 * a ^ 2 * radialGaussian a x) • rankOne ℝ x x := by
  have hgrad : gradient (radialGaussian (E := E) a) =
      fun y ↦ (-2 * a * radialGaussian a y) • y := funext (gradient_radialGaussian a)
  rw [hgrad]
  have h : HasFDerivAt (fun y : E ↦ (-2 * a * radialGaussian a y) • y)
      ((-2 * a * radialGaussian a x) • ContinuousLinearMap.id ℝ E +
        ((-2 * a) • ((-2 * a * radialGaussian a x) • innerSL ℝ x)).smulRight x) x :=
    ((hasFDerivAt_radialGaussian a x).const_mul (-2 * a)).smul (hasFDerivAt_id x)
  rw [h.fderiv]
  ext v
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, rankOne_apply, smul_smul, smul_eq_mul]
  congr 2; ring
theorem trace_comp_scalar_id_rankOne (A : E →L[ℝ] E) (x : E) (c d : ℝ) :
    LinearMap.trace ℝ E (A.comp
      (c • ContinuousLinearMap.id ℝ E + d • rankOne ℝ x x)).toLinearMap =
      c * LinearMap.trace ℝ E A.toLinearMap + d * inner ℝ x (A x) := by
  have hop : A.comp (c • ContinuousLinearMap.id ℝ E + d • rankOne ℝ x x) =
      c • A + d • rankOne ℝ (A x) x := by
    ext v
    simp [ContinuousLinearMap.comp_apply, rankOne_apply]
  rw [hop]
  change LinearMap.trace ℝ E
    (c • A.toLinearMap + d • (rankOne ℝ (A x) x).toLinearMap) = _
  rw [map_add, map_smul, map_smul, trace_rankOne]
  rfl
theorem ellipticTrace_radialGaussian (A : E → E →L[ℝ] E) (a : ℝ) (x : E) :
    ellipticTrace A (radialGaussian a) x =
      2 * a * radialGaussian a x *
        (2 * a * inner ℝ x (A x x) - LinearMap.trace ℝ E (A x).toLinearMap) := by
  rw [ellipticTrace, fderiv_gradient_radialGaussian, trace_comp_scalar_id_rankOne]
  ring
end Rp.Ell
end
end
section
open InnerProductSpace
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def gaussianBarrier (a R : ℝ) (x : E) : ℝ := Real.exp (-a * R ^ 2) - radialGaussian a x
omit [FiniteDimensional ℝ E] in
theorem gaussianBarrier_contDiff (a R : ℝ) :
    ContDiff ℝ ⊤ (gaussianBarrier (E := E) a R) :=
  contDiff_const.sub (radialGaussian_contDiff a)
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem gaussianBarrier_zero (a R : ℝ) {x : E} (hx : ‖x‖ = R) :
    gaussianBarrier a R x = 0 := by simp [gaussianBarrier, radialGaussian, hx]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem radialGaussian_le_one {a : ℝ} (ha : 0 ≤ a) (x : E) :
    radialGaussian a x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _)
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem gaussianBarrier_lower {a : ℝ} (ha : 0 ≤ a) (R : ℝ) (x : E) :
    -1 ≤ gaussianBarrier a R x := by
  have h := radialGaussian_le_one ha x
  have hpos := Real.exp_pos (-a * R ^ 2)
  dsimp [gaussianBarrier]
  linarith
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem gaussianBarrier_inner_gap {a r R : ℝ} (ha : 0 < a)
    (hr : 0 ≤ r) (hrR : r < R) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ x : E, ‖x‖ ≤ r → gaussianBarrier a R x ≤ -eta := by
  refine ⟨Real.exp (-a * r ^ 2) - Real.exp (-a * R ^ 2), ?_, ?_⟩
  · apply sub_pos.mpr
    apply Real.exp_lt_exp.mpr
    have hs : r ^ 2 < R ^ 2 := by nlinarith
    nlinarith
  · intro x hx
    have hs : ‖x‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg x]
    have he : Real.exp (-a * r ^ 2) ≤ radialGaussian a x := by
      apply Real.exp_le_exp.mpr
      nlinarith
    dsimp [gaussianBarrier]
    linarith
theorem ellipticTrace_gaussianBarrier (A : E → E →L[ℝ] E) (a R : ℝ) (x : E) :
    ellipticTrace A (gaussianBarrier a R) x =
      2 * a * radialGaussian a x *
        (LinearMap.trace ℝ E (A x).toLinearMap - 2 * a * inner ℝ x (A x x)) := by
  change ellipticTrace A (fun y ↦ Real.exp (-a * R ^ 2) - radialGaussian a y) x = _
  rw [ellipticTrace_const_sub A ((radialGaussian_contDiff a).of_le (by simp)),
    ellipticTrace_radialGaussian]
  ring
theorem ellipticTrace_gaussianBarrier_nonpos
    (A : E → E →L[ℝ] E) {a lam L r : ℝ} (R : ℝ) (ha : 0 ≤ a) (hlam : 0 ≤ lam)
    (hscale : L * Module.finrank ℝ E ≤ 2 * a * lam * r ^ 2)
    (x : E) (hx : r ^ 2 ≤ ‖x‖ ^ 2)
    (hlo : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hhi : ∀ v : E, inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) :
    ellipticTrace A (gaussianBarrier a R) x ≤ 0 := by
  rw [ellipticTrace_gaussianBarrier]
  apply mul_nonpos_of_nonneg_of_nonpos
  · exact mul_nonneg (by positivity) (radialGaussian_pos a x).le
  · have htr := trace_le_of_quadratic_upper (A x) hhi
    have hq := mul_le_mul_of_nonneg_left (hlo x) (show 0 ≤ 2 * a by positivity)
    have hr := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2 * a * lam by positivity)
    nlinarith
theorem ellipticTrace_gaussianBarrier_upper
    (A : E → E →L[ℝ] E) {a lam L : ℝ} (R : ℝ) (ha : 0 ≤ a) (hlam : 0 ≤ lam)
    (hL : 0 ≤ L) (x : E)
    (hlo : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hhi : ∀ v : E, inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) :
    ellipticTrace A (gaussianBarrier a R) x ≤ 2 * a * (L * Module.finrank ℝ E) := by
  rw [ellipticTrace_gaussianBarrier]
  have htr := trace_le_of_quadratic_upper (A x) hhi
  have hq : 0 ≤ inner ℝ x (A x x) :=
    (mul_nonneg hlam (sq_nonneg _)).trans (hlo x)
  have hterm : LinearMap.trace ℝ E (A x).toLinearMap - 2 * a * inner ℝ x (A x x) ≤
      L * Module.finrank ℝ E := by nlinarith
  calc
    _ ≤ (2 * a * radialGaussian a x) * (L * Module.finrank ℝ E) :=
      mul_le_mul_of_nonneg_left hterm
        (mul_nonneg (by positivity) (radialGaussian_pos a x).le)
    _ ≤ _ := by
      have hg := mul_le_mul_of_nonneg_left (radialGaussian_le_one ha x)
        (show 0 ≤ (2 * a) * (L * (Module.finrank ℝ E : ℝ)) by positivity)
      nlinarith only [hg]
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def hopfBarrier (a R l k : ℝ) (x : E) : ℝ :=
  (-l) • gaussianBarrier a R x + (-k) • quadraticBarrier 0 R x
omit [FiniteDimensional ℝ E] in
theorem hopfBarrier_contDiff (a R l k : ℝ) : ContDiff ℝ 2 (hopfBarrier (E := E) a R l k) :=
  ((gaussianBarrier_contDiff a R).of_le (by simp)).const_smul (-l) |>.add
    (((quadraticBarrier_contDiff 0 R).of_le (by simp)).const_smul (-k))
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem hopfBarrier_zero (a R l k : ℝ) {x : E} (hx : ‖x‖ = R) :
    hopfBarrier a R l k x = 0 := by
  simp [hopfBarrier, gaussianBarrier_zero a R hx, quadraticBarrier, hx]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem hopfBarrier_le_level {a R l k : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R)
    (hl : 0 ≤ l) (hk : 0 ≤ k) {x : E} (hx : ‖x‖ ≤ R) : hopfBarrier a R l k x ≤ l := by
  have hg := mul_le_mul_of_nonneg_left (gaussianBarrier_lower ha R x) hl
  have hq := mul_nonneg hk (quadraticBarrier_nonneg hR
    (show x ∈ Metric.closedBall (0 : E) R by simpa using hx))
  dsimp only [hopfBarrier, smul_eq_mul]
  linarith
theorem ellipticTrace_hopfBarrier (A : E → E →L[ℝ] E) (a R l k : ℝ) (x : E) :
    ellipticTrace A (hopfBarrier a R l k) x =
      -l * ellipticTrace A (gaussianBarrier a R) x +
        2 * k * LinearMap.trace ℝ E (A x).toLinearMap := by
  unfold hopfBarrier
  rw [ellipticTrace_add_smul A
    (((gaussianBarrier_contDiff a R).of_le (by simp)).const_smul (-l))
    ((quadraticBarrier_contDiff 0 R).of_le (by simp)),
    ellipticTrace_smul A ((gaussianBarrier_contDiff a R).of_le (by simp)),
    ellipticTrace_quadraticBarrier]
  ring
theorem hopfBarrier_subsolution (A : E → E →L[ℝ] E)
    {a R l k lam L r : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hk : 0 ≤ k) (hlam : 0 ≤ lam)
    (hscale : L * Module.finrank ℝ E ≤ 2 * a * lam * r ^ 2)
    (x : E) (hx : r ^ 2 ≤ ‖x‖ ^ 2)
    (hlo : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hhi : ∀ v : E, inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) :
    2 * k * lam * Module.finrank ℝ E ≤ ellipticTrace A (hopfBarrier a R l k) x := by
  rw [ellipticTrace_hopfBarrier]
  have hg := ellipticTrace_gaussianBarrier_nonpos A R ha hlam hscale x hx hlo hhi
  have ht := mul_le_mul_of_nonneg_left (trace_ge_of_quadratic_lower (A x) hlo)
    (show 0 ≤ 2 * k by positivity)
  have hp : 0 ≤ -l * ellipticTrace A (gaussianBarrier a R) x := mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr hl) hg
  nlinarith only [ht, hp]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem hopfBarrier_gap_lower {a R l k : ℝ} (hl : 0 ≤ l) (x : E) :
    (l * a * Real.exp (-a * R ^ 2) - k) * (R ^ 2 - ‖x‖ ^ 2) ≤ hopfBarrier a R l k x := by
  have he : Real.exp (-a * ‖x‖ ^ 2) =
      Real.exp (-a * R ^ 2) * Real.exp (a * (R ^ 2 - ‖x‖ ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a * (R ^ 2 - ‖x‖ ^ 2)))
    (Real.exp_pos (-a * R ^ 2)).le
  rw [← he] at hh
  have hlh := mul_le_mul_of_nonneg_left hh hl
  dsimp only [hopfBarrier, gaussianBarrier, radialGaussian, quadraticBarrier, smul_eq_mul]
  simp only [sub_zero]
  nlinarith only [hlh]
omit [FiniteDimensional ℝ E] in
theorem hopfBarrier_normal_lower {a R l k : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hk : 0 ≤ k)
    (v : E) (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) :
    (l * a * R * Real.exp (-a * R ^ 2) - 2 * k * R) * t ≤
      hopfBarrier a R l k ((t - R) • v) := by
  have hn : ‖(t - R) • v‖ ^ 2 = (R - t) ^ 2 := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hg := hopfBarrier_gap_lower (a := a) (R := R) (k := k) hl ((t - R) • v)
  rw [hn] at hg
  have hc : 0 ≤ l * a * Real.exp (-a * R ^ 2) := by positivity
  have hgaplo : R * t ≤ R ^ 2 - (R - t) ^ 2 := by nlinarith
  have hgaphi : R ^ 2 - (R - t) ^ 2 ≤ 2 * R * t := by nlinarith
  have hp := mul_le_mul_of_nonneg_left hgaplo hc
  have hq := mul_le_mul_of_nonneg_left hgaphi hk
  nlinarith only [hg, hp, hq]
theorem gaussian_hopf_annulus [Nontrivial E]
    (A : E → E →L[ℝ] E) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    {a R r l k lam L : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hrR : r < R)
    (hl : 0 ≤ l) (hk : 0 ≤ k) (hlam : 0 < lam)
    (hscale : L * Module.finrank ℝ E ≤ 2 * a * lam * r ^ 2)
    (hlo : ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ R → ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hhi : ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ R → ∀ v : E, inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2)
    (hLu : ∀ x, r ≤ ‖x‖ → ‖x‖ < R → ellipticTrace A u x ≤ 2 * k * lam * Module.finrank ℝ E)
    (hinner : ∀ x, ‖x‖ = r → l ≤ u x) (houter : ∀ x, ‖x‖ = R → 0 ≤ u x) :
    ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ R → hopfBarrier a R l k x ≤ u x := by
  let K : Set E := {x | r ≤ ‖x‖} ∩ Metric.closedBall 0 R
  have hK : IsCompact K := by
    simpa only [K, inter_comm] using (isCompact_closedBall (0 : E) R).inter_right
      (isClosed_le (f := fun _ : E => r) continuous_const continuous_norm)
  have hmem (x : E) : x ∈ K ↔ r ≤ ‖x‖ ∧ ‖x‖ ≤ R := by simp [K]
  have hi (x : E) (hx : x ∈ interior K) : ‖x‖ < R := by
    have hiBall : x ∈ interior (Metric.closedBall (0 : E) R) :=
      interior_mono (show K ⊆ Metric.closedBall 0 R from inter_subset_right) hx
    simpa only [interior_closedBall', Metric.mem_ball, dist_zero_right] using hiBall
  have hcompare := ellipticTrace_comparison A hK (hopfBarrier_contDiff a R l k) hu
    (fun x hx v => (mul_nonneg hlam.le (sq_nonneg ‖v‖)).trans
      (hlo x ((hmem x).mp (interior_subset hx)).1 ((hmem x).mp (interior_subset hx)).2 v))
    (fun x hx => (mul_pos hlam (by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E))).trans_le
      (trace_ge_of_quadratic_lower (A x)
        (hlo x ((hmem x).mp (interior_subset hx)).1 ((hmem x).mp (interior_subset hx)).2)))
    (fun x hx => (hLu x ((hmem x).mp (interior_subset hx)).1 (hi x hx)).trans
      (hopfBarrier_subsolution A ha hl hk hlam.le hscale x
        (by nlinarith [(hmem x).mp (interior_subset hx)])
        (hlo x ((hmem x).mp (interior_subset hx)).1 ((hmem x).mp (interior_subset hx)).2)
        (hhi x ((hmem x).mp (interior_subset hx)).1 ((hmem x).mp (interior_subset hx)).2)))
    (fun x hx hxi => ?_)
  · intro x hrx hxR
    exact hcompare x ((hmem x).mpr ⟨hrx, hxR⟩)
  · have hx' := (hmem x).mp hx
    by_cases hxr : ‖x‖ = r
    · exact (hopfBarrier_le_level ha (hr.trans hrR.le) hl hk hx'.2).trans (hinner x hxr)
    by_cases hxR : ‖x‖ = R
    · rw [hopfBarrier_zero a R l k hxR]
      exact houter x hxR
    apply False.elim ∘ hxi
    have hU : IsOpen {y : E | r < ‖y‖ ∧ ‖y‖ < R} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (hU.mem_nhds
      (show r < ‖x‖ ∧ ‖x‖ < R from ⟨lt_of_le_of_ne hx'.1 (Ne.symm hxr), lt_of_le_of_ne hx'.2 hxR⟩))
    intro y hy
    exact (hmem y).mpr ⟨hy.1.le, hy.2.le⟩
end Rp.Ell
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
omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem norm_tangential_part_le (v x : E) (hv : ‖v‖ = 1) :
    ‖x - (inner ℝ v x) • v‖ ≤ ‖x‖ := by
  have he : ‖x - (inner ℝ v x) • v‖ ^ 2 = ‖x‖ ^ 2 - (inner ℝ v x) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hv, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_comm x v]
    ring
  nlinarith [norm_nonneg x, norm_nonneg (x - (inner ℝ v x) • v), sq_nonneg (inner ℝ v x)]
theorem half_ball_hopf_lower
    (v : E) (hv : ‖v‖ = 1) (A : E → E →L[ℝ] E) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    {a R r l k lam L : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (hRsmall : R ≤ 1 / 4)
    (hr : 0 < r) (hrsmall : r ≤ R / 4) (hl : 0 ≤ l) (hk : 0 ≤ k) (hlam : 0 < lam)
    (hscale : L * Module.finrank ℝ E ≤ 2 * a * lam * r ^ 2)
    (hpos : ∀ y ∈ closedHalfBall v, 0 ≤ u y)
    (hlo : ∀ y ∈ closedHalfBall v, ∀ w : E, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A y w))
    (hhi : ∀ y ∈ closedHalfBall v, ∀ w : E, inner ℝ w (A y w) ≤ L * ‖w‖ ^ 2)
    (hLu : ∀ y ∈ openHalfBall v, ellipticTrace A u y ≤ 2 * k * lam * Module.finrank ℝ E)
    (hinner : ∀ y ∈ Metric.closedBall (R • v) (2 * r), l ≤ u y) :
    ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      (l * a * R * Real.exp (-a * R ^ 2) - 2 * k * R) * inner ℝ v x ≤ u x := by
  intro x hxr ht
  let t := inner ℝ v x
  let w := x - t • v
  let z := w + R • v
  have ht_norm : t ≤ ‖x‖ := by
    simpa only [hv, one_mul] using real_inner_le_norm v x
  have ht_le : t ≤ r := ht_norm.trans hxr
  have hw : ‖w‖ ≤ r := (norm_tangential_part_le v x hv).trans hxr
  have hwv : inner ℝ v w = 0 := by simp [w, t, inner_sub_right, real_inner_smul_right,
    hv]
  have hzv : inner ℝ v z = R := by simp [z, inner_add_right, hwv, real_inner_smul_right,
    hv]
  have hznorm : ‖z‖ ≤ r + R := by
    exact (norm_add_le w (R • v)).trans (add_le_add hw (by simp [norm_smul, hv, abs_of_pos hR]))
  have hheight (y : E) : -‖y‖ ≤ inner ℝ v y := by
    have hh := abs_real_inner_le_norm v y
    rw [hv, one_mul, abs_le] at hh
    exact hh.1
  have hclosed (y : E) (hy : ‖y‖ ≤ R) : z + y ∈ closedHalfBall v := by
    constructor
    · have hn := (norm_add_le z y).trans (add_le_add hznorm hy)
      nlinarith
    · rw [inner_add_right, hzv]
      linarith [hheight y]
  have hopen (y : E) (hy : ‖y‖ < R) : z + y ∈ openHalfBall v := by
    constructor
    · have hn := (norm_add_le z y).trans (add_le_add hznorm hy.le)
      nlinarith
    · rw [inner_add_right, hzv]
      linarith [hheight y]
  have hutrans : ContDiff ℝ 2 (fun y => u (z + y)) :=
    hu.comp (contDiff_const.add contDiff_id)
  have htrace (y : E) : ellipticTrace (fun q => A (z + q)) (fun q => u (z + q)) y =
      ellipticTrace A u (z + y) := by
    simpa only [rescalePoint, one_smul, one_pow, one_mul] using ellipticTrace_rescalePoint A hu z 1 y
  have hcomp := gaussian_hopf_annulus (fun y => A (z + y)) hutrans ha hr.le
    (by linarith : r < R) hl hk hlam hscale
    (fun y _ hy => hlo (z + y) (hclosed y hy))
    (fun y _ hy => hhi (z + y) (hclosed y hy))
    (fun y _ hy => by rw [htrace]; exact hLu (z + y) (hopen y hy))
    (fun y hy => hinner (z + y) (by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have he : z + y - R • v = w + y := by dsimp [z]; module
      rw [he]
      exact (norm_add_le w y).trans (by linarith)))
    (fun y hy => hpos (z + y) (hclosed y hy.le))
  have hynorm : ‖(t - R) • v‖ = R - t := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith : t - R ≤ 0)]
    ring
  have hylo : r ≤ ‖(t - R) • v‖ := by rw [hynorm]; linarith
  have hyhi : ‖(t - R) • v‖ ≤ R := by rw [hynorm]; linarith
  have hux := hcomp ((t - R) • v) hylo hyhi
  have he : z + (t - R) • v = x := by dsimp [z, w]; module
  rw [he] at hux
  exact (hopfBarrier_normal_lower ha hl hk v hv ht (by linarith : t ≤ R)).trans hux
end Rp.Ell
end
end
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def negativeContactSet (K : Set E) (f : E → ℝ) : Set E :=
  lowerContactSet K f ∩ {x | f x < 0}
omit [FiniteDimensional ℝ E] in
theorem measurableSet_negativeContactSet {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) : MeasurableSet (negativeContactSet K f) :=
  (measurableSet_lowerContactSet hf).inter (isOpen_lt hf.continuous continuous_const).measurableSet
omit [MeasurableSpace E] [BorelSpace E] in
theorem ball_subset_gradient_image_negativeContactSet {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : Differentiable ℝ f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    Metric.ball (0 : E) (-f x₀ / R) ⊆ gradient f '' negativeContactSet K f := by
  intro v hv
  obtain ⟨y, hy, heq⟩ := ball_subset_gradient_image_lowerContactSet hK hf hx₀ hnegative
    hboundary hR hradius hv
  refine ⟨y, ⟨hy, ?_⟩, heq⟩
  have hs := hy.2 x₀ hx₀
  have hnorm : ‖fderiv ℝ f y‖ = ‖v‖ := by
    rw [← toDual_gradient, heq, LinearIsometryEquiv.norm_map]
  have hsmall : ‖v‖ * R < -f x₀ := (lt_div_iff₀ hR).mp (by simpa using hv)
  have hl : fderiv ℝ f y (y - x₀) ≤ ‖v‖ * R := by
    calc
      _ ≤ ‖fderiv ℝ f y‖ * ‖y - x₀‖ := (le_abs_self _).trans ((fderiv ℝ f y).le_opNorm _)
      _ ≤ ‖v‖ * R := by
        rw [hnorm]
        exact mul_le_mul_of_nonneg_left
          (hradius y (interior_subset hy.1)) (norm_nonneg v)
  rw [map_sub] at hs hl
  change f y < 0
  linarith
theorem negative_contact_measure_le_hessian_determinant
    (μ : Measure E) [IsAddHaarMeasure μ] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    μ (Metric.ball (0 : E) (-f x₀ / R)) ≤
      ∫⁻ x in negativeContactSet K f, ENNReal.ofReal |(fderiv ℝ (gradient f) x).det| ∂μ := by
  have hgrad : Differentiable ℝ (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.differentiable.comp
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
  exact (measure_mono (ball_subset_gradient_image_negativeContactSet hK
    (hf.differentiable (by norm_num)) hx₀ hnegative hboundary hR hradius)).trans
      (addHaar_image_le_lintegral_abs_det_fderiv μ (measurableSet_negativeContactSet hf)
        (fun x _ ↦ (hgrad x).hasFDerivAt.hasFDerivWithinAt))
theorem abp_negative_contact_bound
    (μ : Measure E) [IsAddHaarMeasure μ] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R)
    (A : E → E →L[ℝ] E) {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ x ∈ negativeContactSet K f, ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (g : E → ℝ) (hg : ∀ x ∈ negativeContactSet K f, ellipticTrace A f x ≤ g x) :
    μ (Metric.ball (0 : E) (-f x₀ / R)) ≤
      ∫⁻ x in negativeContactSet K f,
        ENNReal.ofReal ((max (g x) 0 / lam) ^ Module.finrank ℝ E) ∂μ := by
  refine (negative_contact_measure_le_hessian_determinant μ hK hf hx₀ hnegative
    hboundary hR hradius).trans ?_
  apply setLIntegral_mono' (measurableSet_negativeContactSet hf)
  intro x hx
  apply ENNReal.ofReal_le_ofReal
  refine (abs_det_fderiv_gradient_le_laplacian_pow hf hx.1).trans ?_
  have hnonneg : 0 ≤ Laplacian.laplacian f x := by
    have h := (fderiv_gradient_isPositive_of_contact hf hx.1).trace_nonneg
    rwa [trace_fderiv_gradient hf] at h
  have hupper : Laplacian.laplacian f x ≤ max (g x) 0 / lam :=
    (laplacian_le_ellipticTrace_div_of_contact hf A hx.1 hlam (hA x hx)).trans
      (div_le_div_of_nonneg_right ((hg x hx).trans (le_max_left _ _)) hlam.le)
  exact pow_le_pow_left₀ hnonneg hupper _
end Rp.Ell
end
end
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
theorem abp_localized_forcing
    (μ : Measure E) [IsAddHaarMeasure μ] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R)
    (A : E → E →L[ℝ] E) {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ x ∈ negativeContactSet K f, ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    {S : Set E} (hS : MeasurableSet S) {B : ℝ} (hB : 0 ≤ B)
    (hinside : ∀ x ∈ negativeContactSet K f, x ∈ S → ellipticTrace A f x ≤ B)
    (houtside : ∀ x ∈ negativeContactSet K f, x ∉ S → ellipticTrace A f x ≤ 0) :
    μ (Metric.ball (0 : E) (-f x₀ / R)) ≤
      ENNReal.ofReal (B / lam) ^ Module.finrank ℝ E * μ (negativeContactSet K f ∩ S) := by
  classical
  let g : E → ℝ := fun x ↦ if x ∈ S then B else 0
  have hg : ∀ x ∈ negativeContactSet K f, ellipticTrace A f x ≤ g x := by
    intro x hx
    by_cases hs : x ∈ S
    · simpa only [g, if_pos hs] using hinside x hx hs
    · simpa only [g, if_neg hs] using houtside x hx hs
  have h := abp_negative_contact_bound μ hK hf hx₀ hnegative hboundary hR hradius A hlam hA g hg
  have hn : Module.finrank ℝ E ≠ 0 := (Module.finrank_pos (R := ℝ) (M := E)).ne'
  have heq : (fun x ↦ ENNReal.ofReal ((max (g x) 0 / lam) ^ Module.finrank ℝ E)) =
      S.indicator (fun _ ↦ ENNReal.ofReal (B / lam) ^ Module.finrank ℝ E) := by
    funext x
    by_cases hs : x ∈ S
    · simp only [g, if_pos hs, max_eq_left hB, indicator_of_mem hs,
        ENNReal.ofReal_pow (div_nonneg hB hlam.le)]
    · simp only [g, if_neg hs, max_self, zero_div, zero_pow hn,
        ENNReal.ofReal_zero, indicator_of_notMem hs]
  rw [heq, lintegral_indicator hS, lintegral_const] at h
  simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Measure.restrict_apply hS, inter_comm S] using h
end Rp.Ell
end
end
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
theorem uniform_sublevel_growth_large (μ : Measure E) [IsAddHaarMeasure μ]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) {R : ℝ} (hR : 1 ≤ R) :
    ∃ M C : ℝ, 1 < M ∧ 0 < C ∧
      ∀ (A : E → E →L[ℝ] E) (u : E → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), ∀ v : E,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), ∀ v : E,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ interior (Metric.closedBall (0 : E) (2 * R)), ellipticTrace A u x ≤ 0) →
      ∀ x₀ ∈ Metric.closedBall (0 : E) R, u x₀ ≤ 1 →
        μ (Metric.ball (0 : E) (1 / (4 * R))) ≤
          ENNReal.ofReal C * μ {x : E | ‖x‖ < 1 ∧ u x ≤ M} := by
  have hRpos : 0 < R := by linarith
  let d : ℝ := Module.finrank ℝ E
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  let a : ℝ := L * d / (2 * lam) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hscale : L * Module.finrank ℝ E ≤ 2 * a * lam * (1 : ℝ) ^ 2 := by
    have ht : L * d ≤ a * (2 * lam) := (div_le_iff₀ (by positivity)).mp (by dsimp [a]; linarith)
    dsimp [d] at ht
    nlinarith
  obtain ⟨eta, heta, hgap⟩ := gaussianBarrier_inner_gap (E := E) ha (r := R) (R := 2 * R)
    hRpos.le (by linarith)
  let c : ℝ := 2 / eta
  have hc : 0 < c := by dsimp [c]; positivity
  have hceta : c * eta = 2 := by dsimp [c]; field_simp
  let D : ℝ := c * (2 * a * (L * d))
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨c + 1, (D / lam) ^ Module.finrank ℝ E, by linarith, by positivity, ?_⟩
  intro A u hu hunonneg hlow hupp hLu x₀ hx₀ hux₀
  let K : Set E := Metric.closedBall 0 (2 * R)
  let w : E → ℝ := gaussianBarrier a (2 * R)
  let f : E → ℝ := fun x ↦ u x + c • w x
  have hw : ContDiff ℝ 2 w := (gaussianBarrier_contDiff a (2 * R)).of_le (by simp)
  have hf : ContDiff ℝ 2 f := hu.add (hw.const_smul c)
  have hxnorm : ‖x₀‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx₀
  have hxK : x₀ ∈ K := by
    change dist x₀ 0 ≤ 2 * R
    simpa only [dist_zero_right] using hxnorm.trans (by linarith)
  have hfsmall : f x₀ ≤ -1 := by
    have hg := mul_le_mul_of_nonneg_left (hgap x₀ hxnorm) hc.le
    change u x₀ + c * gaussianBarrier a (2 * R) x₀ ≤ -1
    nlinarith
  have hbd : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x := by
    intro x hx hxi
    have hxn : ‖x‖ ≤ 2 * R := by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx
    have hxe : ‖x‖ = 2 * R := by
      apply le_antisymm hxn
      by_contra hn
      have hxb : x ∈ Metric.ball (0 : E) (2 * R) := by
        simpa only [Metric.mem_ball, dist_zero_right] using lt_of_not_ge hn
      exact hxi ((interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball) hxb)
    have hwz : w x = 0 := gaussianBarrier_zero a (2 * R) hxe
    simpa only [f, hwz, smul_zero, add_zero] using hunonneg x hx
  have hrad : ∀ x ∈ K, ‖x - x₀‖ ≤ 4 * R := by
    intro x hx
    have hxn : ‖x‖ ≤ 2 * R := by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx
    exact (norm_sub_le x x₀).trans (by linarith)
  have hLf (x : E) : ellipticTrace A f x = ellipticTrace A u x + c * ellipticTrace A w x :=
    ellipticTrace_add_smul A hu hw c x
  have hinside : ∀ x ∈ negativeContactSet K f, x ∈ Metric.ball (0 : E) 1 →
      ellipticTrace A f x ≤ D := by
    intro x hx _
    have hxK' : x ∈ K := interior_subset hx.1.1
    have hwupper := ellipticTrace_gaussianBarrier_upper A (2 * R) ha.le hlam.le hL.le x
      (hlow x hxK') (hupp x hxK')
    have h := mul_le_mul_of_nonneg_left hwupper hc.le
    rw [hLf]
    have hLu' := hLu x hx.1.1
    change ellipticTrace A u x + c * ellipticTrace A (gaussianBarrier a (2 * R)) x ≤ D
    dsimp [D, d]
    linarith
  have houtside : ∀ x ∈ negativeContactSet K f, x ∉ Metric.ball (0 : E) 1 →
      ellipticTrace A f x ≤ 0 := by
    intro x hx hxs
    have hxK' : x ∈ K := interior_subset hx.1.1
    have hxn : 1 ≤ ‖x‖ := by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hxs
    have hwneg := ellipticTrace_gaussianBarrier_nonpos A (2 * R) ha.le hlam.le hscale x
      (by nlinarith : (1 : ℝ) ^ 2 ≤ ‖x‖ ^ 2) (hlow x hxK') (hupp x hxK')
    rw [hLf]
    exact add_nonpos (hLu x hx.1.1) (mul_nonpos_of_nonneg_of_nonpos hc.le hwneg)
  have habp := abp_localized_forcing μ (isCompact_closedBall (0 : E) (2 * R)) hf hxK
    (by linarith : f x₀ < 0) hbd (by positivity : (0 : ℝ) < 4 * R) hrad A hlam
    (fun x hx ↦ hlow x (interior_subset hx.1.1)) Metric.isOpen_ball.measurableSet hD.le hinside houtside
  have hsub : negativeContactSet K f ∩ Metric.ball (0 : E) 1 ⊆
      {x : E | ‖x‖ < 1 ∧ u x ≤ c + 1} := by
    intro x hx
    refine ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hx.2, ?_⟩
    have hfneg : u x + c * w x < 0 := hx.1.2
    have hwlower := mul_le_mul_of_nonneg_left (gaussianBarrier_lower ha.le (2 * R) x) hc.le
    change c * (-1) ≤ c * w x at hwlower
    nlinarith
  calc
    μ (Metric.ball (0 : E) (1 / (4 * R))) ≤ μ (Metric.ball (0 : E) (-f x₀ / (4 * R))) :=
      measure_mono (Metric.ball_subset_ball (by gcongr; linarith))
    _ ≤ _ := habp
    _ ≤ ENNReal.ofReal (D / lam) ^ Module.finrank ℝ E * μ {x : E | ‖x‖ < 1 ∧ u x ≤ c + 1} :=
      mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
    _ = _ := by rw [ENNReal.ofReal_pow (div_pos hD hlam).le]
end Rp.Ell
end
end
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
theorem uniform_sublevel_growth_fraction_large (μ : Measure E) [IsAddHaarMeasure μ]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) {R : ℝ} (hR : 1 ≤ R) :
    ∃ M delta : ℝ, 1 < M ∧ 0 < delta ∧ delta < 1 ∧
      ∀ (A : E → E →L[ℝ] E) (u : E → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), ∀ v : E,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), ∀ v : E,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ interior (Metric.closedBall (0 : E) (2 * R)), ellipticTrace A u x ≤ 0) →
      ∀ x₀ ∈ Metric.closedBall (0 : E) R, u x₀ ≤ 1 →
        delta * μ.real (Metric.ball (0 : E) 1) ≤ μ.real {x : E | ‖x‖ < 1 ∧ u x ≤ M} := by
  obtain ⟨M, C, hM, hC, hest⟩ := uniform_sublevel_growth_large μ hlam hL hR
  have hRpos : 0 < R := by linarith
  let q : ℝ := (1 / (4 * R) : ℝ) ^ Module.finrank ℝ E
  have hq : 0 < q := by dsimp [q]; positivity
  let delta : ℝ := min (1 / 2) (q / C)
  have hd : 0 < delta := lt_min (by norm_num) (div_pos hq hC)
  refine ⟨M, delta, hM, hd, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro A u hu hnonneg hlo hhi hLu x₀ hx₀ hux₀
  have h := hest A u hu hnonneg hlo hhi hLu x₀ hx₀ hux₀
  let S : Set E := {x | ‖x‖ < 1 ∧ u x ≤ M}
  have hSsub : S ⊆ Metric.ball (0 : E) 1 := by
    intro x hx
    simpa only [Metric.mem_ball, dist_zero_right] using hx.1
  have hSfinite : μ S ≠ ⊤ := ne_of_lt ((measure_mono hSsub).trans_lt measure_ball_lt_top)
  have hfinite : ENNReal.ofReal C * μ S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfinite
  have hr : μ.real (Metric.ball (0 : E) (1 / (4 * R))) ≤ C * μ.real S := by
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] using
      ENNReal.toReal_mono hfinite h
  have hscale : μ.real (Metric.ball (0 : E) (1 / (4 * R))) = q * μ.real (Metric.ball (0 : E) 1) := by
    have he := congrArg ENNReal.toReal (addHaar_ball_of_pos μ (0 : E)
      (by positivity : (0 : ℝ) < 1 / (4 * R)))
    simpa only [measureReal_def, q, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.le] using he
  rw [hscale] at hr
  calc
    delta * μ.real (Metric.ball (0 : E) 1) ≤ (q / C) * μ.real (Metric.ball (0 : E) 1) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (measureReal_nonneg)
    _ ≤ μ.real S := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hC).mpr (by nlinarith only [hr])
end Rp.Ell
end
end
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Pointwise
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem rescalePoint_inverse (z x : E) {r : ℝ} (hr : r ≠ 0) :
    rescalePoint z r (r⁻¹ • (x - z)) = x := by
  simp [rescalePoint, smul_smul, hr]
omit [FiniteDimensional ℝ E] in
theorem rescalePoint_surjective (z : E) {r : ℝ} (hr : r ≠ 0) :
    Function.Surjective (rescalePoint z r) :=
  fun x ↦ ⟨r⁻¹ • (x - z), rescalePoint_inverse z x hr⟩
omit [FiniteDimensional ℝ E] in
theorem dist_rescalePoint (z x : E) {r : ℝ} (hr : 0 ≤ r) :
    dist (rescalePoint z r x) z = r * ‖x‖ := by
  simp [dist_eq_norm, rescalePoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
omit [FiniteDimensional ℝ E] in
theorem rescalePoint_image_ball (z : E) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    rescalePoint z r '' Metric.ball (0 : E) R = Metric.ball z (r * R) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_rescalePoint z x hr.le]
    exact mul_lt_mul_of_pos_left (by simpa using hx) hr
  · intro hy
    obtain ⟨x, rfl⟩ := rescalePoint_surjective z hr.ne' y
    refine ⟨x, ?_, rfl⟩
    rw [Metric.mem_ball, dist_rescalePoint z x hr.le] at hy
    have hx : ‖x‖ < R := by nlinarith
    simpa using hx
variable [MeasurableSpace E] [BorelSpace E]
theorem measure_rescalePoint_image (μ : Measure E) [IsAddHaarMeasure μ]
    (z : E) {r : ℝ} (hr : 0 ≤ r) (S : Set E) :
    μ (rescalePoint z r '' S) = ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ S := by
  have heq : rescalePoint z r '' S = (fun y : E ↦ -z + y) ⁻¹' (r • S) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change -z + (z + r • x) ∈ r • S
      simpa using smul_mem_smul_set hx
    · intro hy
      obtain ⟨x, hx, hxy⟩ := hy
      refine ⟨x, hx, ?_⟩
      change z + r • x = y
      change r • x = -z + y at hxy
      rw [hxy]
      abel
  rw [heq, measure_preimage_add, addHaar_smul_of_nonneg μ hr]
theorem measureReal_rescalePoint_image (μ : Measure E) [IsAddHaarMeasure μ]
    (z : E) {r : ℝ} (hr : 0 ≤ r) (S : Set E) :
    μ.real (rescalePoint z r '' S) = r ^ Module.finrank ℝ E * μ.real S := by
  simp only [measureReal_def, measure_rescalePoint_image μ z hr,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _)]
end Rp.Ell
end
end
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
theorem uniform_sublevel_growth_balls_large (μ : Measure E) [IsAddHaarMeasure μ]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) {R : ℝ} (hR : 1 ≤ R) :
    ∃ M delta : ℝ, 1 < M ∧ 0 < delta ∧ delta < 1 ∧
      ∀ (z : E) (r t : ℝ), 0 < r → 0 < t →
      ∀ (A : E → E →L[ℝ] E) (u : E → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall z (2 * R * r), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall z (2 * R * r), ∀ v : E,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall z (2 * R * r), ∀ v : E,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball z (2 * R * r), ellipticTrace A u x ≤ 0) →
      ∀ x₀ ∈ Metric.closedBall z (R * r), u x₀ ≤ t →
        delta * μ.real (Metric.ball z r) ≤
          μ.real {x : E | dist x z < r ∧ u x ≤ t * M} := by
  obtain ⟨M, delta, hM, hd, hd1, hg⟩ := uniform_sublevel_growth_fraction_large μ hlam hL hR
  have hRpos : 0 < R := by linarith
  refine ⟨M, delta, hM, hd, hd1, ?_⟩
  intro z r t hr ht A u hu hnonneg hlo hhi hLu x₀ hx₀ hux₀
  let v : E → ℝ := fun y ↦ t⁻¹ • u (rescalePoint z r y)
  let B : E → E →L[ℝ] E := fun y ↦ A (rescalePoint z r y)
  have hcomp : ContDiff ℝ 2 (fun y ↦ u (rescalePoint z r y)) :=
    hu.comp ((rescalePoint_contDiff z r).of_le (by simp))
  have hv : ContDiff ℝ 2 v := hcomp.const_smul t⁻¹
  have hmap (y : E) (hy : y ∈ Metric.closedBall (0 : E) (2 * R)) :
      rescalePoint z r y ∈ Metric.closedBall z (2 * R * r) := by
    rw [Metric.mem_closedBall, dist_rescalePoint z y hr.le]
    have hn : ‖y‖ ≤ 2 * R := by simpa using hy
    nlinarith
  have hmap' (y : E) (hy : y ∈ interior (Metric.closedBall (0 : E) (2 * R))) :
      rescalePoint z r y ∈ Metric.ball z (2 * R * r) := by
    rw [interior_closedBall _ (by positivity : 2 * R ≠ 0)] at hy
    rw [Metric.mem_ball, dist_rescalePoint z y hr.le]
    have hn : ‖y‖ < 2 * R := by simpa using hy
    nlinarith
  obtain ⟨y₀, hy₀⟩ := rescalePoint_surjective z hr.ne' x₀
  have hy₀ball : y₀ ∈ Metric.closedBall (0 : E) R := by
    have hdist := dist_rescalePoint z y₀ hr.le
    rw [hy₀] at hdist
    have hnorm : ‖y₀‖ ≤ R := by
      have hh : dist x₀ z ≤ R * r := hx₀
      nlinarith
    simpa using hnorm
  have hv₀ : v y₀ ≤ 1 := by
    dsimp [v]
    rw [hy₀]
    calc
      t⁻¹ * u x₀ ≤ t⁻¹ * t := mul_le_mul_of_nonneg_left hux₀ (inv_nonneg.mpr ht.le)
      _ = 1 := inv_mul_cancel₀ ht.ne'
  have hest := hg B v hv
    (fun y hy ↦ mul_nonneg (inv_nonneg.mpr ht.le) (hnonneg _ (hmap y hy)))
    (fun y hy w ↦ hlo _ (hmap y hy) w)
    (fun y hy w ↦ hhi _ (hmap y hy) w)
    (fun y hy ↦ by
      change ellipticTrace B (fun y ↦ t⁻¹ • u (rescalePoint z r y)) y ≤ 0
      rw [ellipticTrace_smul B hcomp]
      change t⁻¹ * ellipticTrace (fun y ↦ A (rescalePoint z r y))
        (fun y ↦ u (rescalePoint z r y)) y ≤ 0
      rw [ellipticTrace_rescalePoint A hu]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (hLu _ (hmap' y hy))))
    y₀ hy₀ball hv₀
  let S : Set E := {y | ‖y‖ < 1 ∧ v y ≤ M}
  have himage : rescalePoint z r '' S = {x : E | dist x z < r ∧ u x ≤ t * M} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [dist_rescalePoint z y hr.le]
        nlinarith [hy.1]
      · have hh : u (rescalePoint z r y) / t ≤ M := by
          simpa only [v, smul_eq_mul, div_eq_mul_inv, mul_comm] using hy.2
        have hh' := (div_le_iff₀ ht).mp hh
        simpa only [mul_comm] using hh'
    · intro hx
      obtain ⟨y, rfl⟩ := rescalePoint_surjective z hr.ne' x
      change dist (rescalePoint z r y) z < r ∧ u (rescalePoint z r y) ≤ t * M at hx
      refine ⟨y, ⟨?_, ?_⟩, rfl⟩
      · rw [dist_rescalePoint z y hr.le] at hx
        nlinarith [hx.1]
      · have hh : u (rescalePoint z r y) / t ≤ M :=
          (div_le_iff₀ ht).mpr (by simpa only [mul_comm] using hx.2)
        simpa only [v, smul_eq_mul, div_eq_mul_inv, mul_comm] using hh
  calc
    delta * μ.real (Metric.ball z r) =
        r ^ Module.finrank ℝ E * (delta * μ.real (Metric.ball (0 : E) 1)) := by
      have hh := measureReal_rescalePoint_image μ z hr.le (Metric.ball (0 : E) 1)
      rw [rescalePoint_image_ball z hr, mul_one] at hh
      rw [hh]
      ring
    _ ≤ r ^ Module.finrank ℝ E * μ.real S :=
      mul_le_mul_of_nonneg_left hest (pow_nonneg hr.le _)
    _ = μ.real {x : E | dist x z < r ∧ u x ≤ t * M} := by
      rw [← measureReal_rescalePoint_image μ z hr.le S, himage]
end Rp.Ell
end
end
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace Rp.Ell
variable {X I : Type*}
public def maximalMembers (Q : I → Set X) (S : Set I) : Set I :=
  {i | i ∈ S ∧ ∀ j ∈ S, Q i ⊆ Q j → j = i}
theorem exists_maximal_member (Q : I → Set X) (rank : I → ℕ) (S : Set I)
    (hrank : ∀ i j, Q i ⊆ Q j → j ≠ i → rank j < rank i)
    {i : I} (hi : i ∈ S) :
    ∃ j ∈ maximalMembers Q S, Q i ⊆ Q j := by
  suffices h : ∀ n i, rank i = n → i ∈ S → ∃ j ∈ maximalMembers Q S, Q i ⊆ Q j by
    exact h (rank i) i rfl hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hir hi
    by_cases hm : ∀ j ∈ S, Q i ⊆ Q j → j = i
    · exact ⟨i, ⟨hi, hm⟩, Subset.rfl⟩
    · push Not at hm
      obtain ⟨j, hj, hij, hji⟩ := hm
      have hlt : rank j < n := hir ▸ hrank i j hij hji
      obtain ⟨k, hk, hjk⟩ := ih (rank j) hlt j rfl hj
      exact ⟨k, hk, hij.trans hjk⟩
theorem maximalMembers_pairwiseDisjoint (Q : I → Set X) (S : Set I)
    (hlaminar : ∀ i j, Disjoint (Q i) (Q j) ∨ Q i ⊆ Q j ∨ Q j ⊆ Q i) :
    (maximalMembers Q S).PairwiseDisjoint Q := by
  intro i hi j hj hne
  rcases hlaminar i j with hdisj | hij | hji
  · exact hdisj
  · exact (hne (hi.2 j hj.1 hij).symm).elim
  · exact (hne (hj.2 i hi.1 hji)).elim
theorem maximalMembers_cover (Q : I → Set X) (rank : I → ℕ) (S : Set I)
    (hrank : ∀ i j, Q i ⊆ Q j → j ≠ i → rank j < rank i)
    {A : Set X} (hcover : A ⊆ ⋃ i ∈ S, Q i) :
    A ⊆ ⋃ i : maximalMembers Q S, Q i := by
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover hx)
  obtain ⟨j, hj, hij⟩ := exists_maximal_member Q rank S hrank hi
  exact mem_iUnion.mpr ⟨⟨j, hj⟩, hij hxi⟩
theorem measure_le_mul_of_ranked_laminar_cover [MeasurableSpace X] [Countable I]
    (μ : Measure X) (Q : I → Set X) (rank : I → ℕ) (S : Set I)
    (hrank : ∀ i j, Q i ⊆ Q j → j ≠ i → rank j < rank i)
    (hlaminar : ∀ i j, Disjoint (Q i) (Q j) ∨ Q i ⊆ Q j ∨ Q j ⊆ Q i)
    (hmeas : ∀ i, MeasurableSet (Q i)) {A B : Set X} {theta : ℝ≥0∞}
    (hcover : A ⊆ ⋃ i ∈ S, Q i)
    (hsub : ∀ i ∈ S, Q i ⊆ B)
    (hdensity : ∀ i ∈ S, μ (A ∩ Q i) ≤ theta * μ (Q i)) :
    μ A ≤ theta * μ B := by
  let M := maximalMembers Q S
  have hc : A ⊆ ⋃ i : M, A ∩ Q i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (maximalMembers_cover Q rank S hrank hcover hx)
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  have hp : Pairwise (fun i j : M ↦ Disjoint (Q i) (Q j)) := by
    intro i j hij
    exact maximalMembers_pairwiseDisjoint Q S hlaminar i.property j.property
      (fun h ↦ hij (Subtype.ext h))
  have hU : (⋃ i : M, Q i) ⊆ B := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hsub i i.property.1 hi
  calc
    μ A ≤ μ (⋃ i : M, A ∩ Q i) := measure_mono hc
    _ ≤ ∑' i : M, μ (A ∩ Q i) := measure_iUnion_le _
    _ ≤ ∑' i : M, theta * μ (Q i) := ENNReal.tsum_le_tsum fun i ↦ hdensity i i.property.1
    _ = theta * (∑' i : M, μ (Q i)) := ENNReal.tsum_mul_left
    _ = theta * μ (⋃ i : M, Q i) := by rw [measure_iUnion hp (fun i ↦ hmeas i)]
    _ ≤ theta * μ B := mul_le_mul_of_nonneg_left (measure_mono hU) zero_le
end Rp.Ell
end
end
section
open Set BoxIntegral
noncomputable section
namespace Rp.Ell
variable {ι : Type*}
public def dyadicBox (B : Box ι) : List (Set ι) → Box ι
  | [] => B
  | s :: w => dyadicBox (B.splitCenterBox s) w
theorem dyadicBox_le (B : Box ι) (w : List (Set ι)) : dyadicBox B w ≤ B := by
  induction w generalizing B with
  | nil => exact le_rfl
  | cons s w ih => exact (ih _).trans (B.splitCenterBox_le s)
theorem dyadicBox_width (B : Box ι) (w : List (Set ι)) (i : ι) :
    (dyadicBox B w).upper i - (dyadicBox B w).lower i =
      (B.upper i - B.lower i) / 2 ^ w.length := by
  induction w generalizing B with
  | nil => simp [dyadicBox]
  | cons s w ih =>
    simp only [dyadicBox, ih, Box.upper_sub_lower_splitCenterBox, List.length_cons,
      pow_succ, div_div]
    rw [mul_comm (2 : ℝ)]
theorem not_le_splitCenterBox [Nonempty ι] (B : Box ι) (s : Set ι) :
    ¬B ≤ B.splitCenterBox s := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hl := (Box.le_iff_bounds.mp h).1 i
  have hu := (Box.le_iff_bounds.mp h).2 i
  have hw := B.upper_sub_lower_splitCenterBox s i
  have hp := B.lower_lt_upper i
  linarith
theorem dyadicBox_disjoint_of_first_ne (B : Box ι) {s t : Set ι}
    (hst : s ≠ t) (v w : List (Set ι)) :
    Disjoint (dyadicBox B (s :: v) : Set (ι → ℝ)) (dyadicBox B (t :: w)) :=
  (B.disjoint_splitCenterBox hst).mono (dyadicBox_le _ v) (dyadicBox_le _ w)
theorem dyadicBox_laminar (B : Box ι) (v w : List (Set ι)) :
    Disjoint (dyadicBox B v : Set (ι → ℝ)) (dyadicBox B w) ∨
      dyadicBox B v ≤ dyadicBox B w ∨ dyadicBox B w ≤ dyadicBox B v := by
  induction v generalizing B w with
  | nil => exact Or.inr (Or.inr (dyadicBox_le B w))
  | cons s v ih =>
    cases w with
    | nil => exact Or.inr (Or.inl (dyadicBox_le B (s :: v)))
    | cons t w =>
      by_cases hst : s = t
      · subst t
        exact ih (B.splitCenterBox s) w
      · exact Or.inl (dyadicBox_disjoint_of_first_ne B hst v w)
theorem dyadicBox_subset_length_lt [Nonempty ι] (B : Box ι)
    (v w : List (Set ι)) (hsub : dyadicBox B v ≤ dyadicBox B w) (hne : w ≠ v) :
    w.length < v.length := by
  induction v generalizing B w with
  | nil =>
    cases w with
    | nil => exact (hne rfl).elim
    | cons t w =>
      exact (not_le_splitCenterBox B t (hsub.trans (dyadicBox_le _ w))).elim
  | cons s v ih =>
    cases w with
    | nil => simp
    | cons t w =>
      by_cases hst : s = t
      · subst t
        exact Nat.succ_lt_succ (ih (B.splitCenterBox s) w hsub
          (fun h ↦ hne (congrArg (List.cons s) h)))
      · have hd := dyadicBox_disjoint_of_first_ne B hst v w
        obtain ⟨x, hx⟩ := (dyadicBox B (s :: v)).nonempty_coe
        exact (Set.disjoint_left.mp hd hx (hsub hx)).elim
theorem exists_dyadic_good_parent (P : Box ι → Prop) (B : Box ι)
    (w : List (Set ι)) (hroot : P B) (hleaf : ¬P (dyadicBox B w)) :
    ∃ (v : List (Set ι)) (s : Set ι), P (dyadicBox B v) ∧
      ¬P ((dyadicBox B v).splitCenterBox s) ∧
      dyadicBox B w ≤ (dyadicBox B v).splitCenterBox s := by
  induction w generalizing B with
  | nil => exact (hleaf hroot).elim
  | cons s w ih =>
    by_cases hs : P (B.splitCenterBox s)
    · obtain ⟨v, t, hv, ht, hsub⟩ := ih (B.splitCenterBox s) hs hleaf
      exact ⟨s :: v, t, hv, ht, hsub⟩
    · exact ⟨[], s, hroot, hs, dyadicBox_le _ w⟩
end Rp.Ell
end
end
section
open Set BoxIntegral Filter
open scoped Topology
noncomputable section
namespace Rp.Ell
variable {ι : Type*}
theorem exists_dyadicBox_mem_length (B : Box ι) {x : ι → ℝ} (hx : x ∈ B) (n : ℕ) :
    ∃ w : List (Set ι), w.length = n ∧ x ∈ dyadicBox B w := by
  induction n generalizing B with
  | zero => exact ⟨[], rfl, hx⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := Box.exists_mem_splitCenterBox.mpr hx
    obtain ⟨w, hw, hxw⟩ := ih (B.splitCenterBox s) hs
    exact ⟨s :: w, by simp [hw], hxw⟩
theorem dyadicBox_distortion [Fintype ι] (B : Box ι) (w : List (Set ι)) :
    (dyadicBox B w).distortion = B.distortion :=
  Box.distortion_eq_of_sub_eq_div (dyadicBox_width B w)
theorem dyadicBox_dist_le [Fintype ι] (B : Box ι) (w : List (Set ι)) (i : ι)
    {x y : ι → ℝ} (hx : x ∈ dyadicBox B w) (hy : y ∈ dyadicBox B w) :
    dist x y ≤ (B.distortion : ℝ) * ((B.upper i - B.lower i) / 2 ^ w.length) := by
  calc
    dist x y ≤ dist (dyadicBox B w).lower (dyadicBox B w).upper :=
      Real.dist_le_of_mem_pi_Icc (Box.coe_subset_Icc hx) (Box.coe_subset_Icc hy)
    _ ≤ (dyadicBox B w).distortion *
        ((dyadicBox B w).upper i - (dyadicBox B w).lower i) :=
      (dyadicBox B w).dist_le_distortion_mul i
    _ = _ := by rw [dyadicBox_distortion, dyadicBox_width]
theorem exists_dyadicBox_subset_open [Fintype ι] [Nonempty ι]
    (B : Box ι) {U : Set (ι → ℝ)} (hU : IsOpen U) {x : ι → ℝ}
    (hx : x ∈ B) (hxU : x ∈ U) :
    ∃ w : List (Set ι), x ∈ dyadicBox B w ∧ (dyadicBox B w : Set (ι → ℝ)) ⊆ U := by
  obtain ⟨eps, heps, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨i⟩ := ‹Nonempty ι›
  have ht : Tendsto (fun n : ℕ ↦ (B.distortion : ℝ) * ((B.upper i - B.lower i) / 2 ^ n))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds heps)).exists
  obtain ⟨w, hw, hxw⟩ := exists_dyadicBox_mem_length B hx n
  refine ⟨w, hxw, ?_⟩
  intro y hy
  apply hball
  rw [Metric.mem_ball]
  have hd := dyadicBox_dist_le B w i hy hxw
  rw [hw] at hd
  exact hd.trans_lt hn
end Rp.Ell
end
end
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace Rp.Ell
variable {ι : Type*}
theorem ennreal_mul_lt_self_of_lt_one {a b : ℝ≥0∞}
    (ha : a < 1) (hb : b ≠ 0) (hbt : b ≠ ⊤) : a * b < b := by
  have hat : a ≠ ⊤ := ne_of_lt (ha.trans (by simp))
  apply (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top hat hbt) hbt).mp
  rw [ENNReal.toReal_mul]
  have hbpos : 0 < b.toReal := ENNReal.toReal_pos hb hbt
  have ha' : a.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hat (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mpr ha
  nlinarith
theorem dyadic_open_cover_measure [Fintype ι] [Nonempty ι]
    (μ : Measure (ι → ℝ)) [IsLocallyFiniteMeasure μ] (B : Box ι)
    {A D : Set (ι → ℝ)} (hA : IsOpen A) {theta : ℝ≥0∞} (htheta : theta < 1)
    (hpos : ∀ w : List (Set ι), μ (dyadicBox B w : Set (ι → ℝ)) ≠ 0)
    (hroot : μ (A ∩ (B : Set (ι → ℝ))) ≤ theta * μ B)
    (hparent : ∀ (w : List (Set ι)) (s : Set ι),
      theta * μ ((dyadicBox B w).splitCenterBox s : Set (ι → ℝ)) <
        μ (A ∩ ((dyadicBox B w).splitCenterBox s : Set (ι → ℝ))) →
      (dyadicBox B w : Set (ι → ℝ)) ⊆ D) :
    μ (A ∩ (B : Set (ι → ℝ))) ≤ theta * μ D := by
  let P : Box ι → Prop := fun Q ↦ μ (A ∩ (Q : Set (ι → ℝ))) ≤ theta * μ Q
  let S : Set (List (Set ι)) :=
    {w | P (dyadicBox B w) ∧ ∃ s : Set ι, ¬P ((dyadicBox B w).splitCenterBox s)}
  have hcover : A ∩ (B : Set (ι → ℝ)) ⊆ ⋃ w ∈ S, (dyadicBox B w : Set (ι → ℝ)) := by
    intro x hx
    obtain ⟨w, hxw, hwA⟩ := exists_dyadicBox_subset_open B hA hx.2 hx.1
    have hbad : ¬P (dyadicBox B w) := by
      dsimp [P]
      rw [inter_eq_right.mpr hwA]
      exact not_le_of_gt (ennreal_mul_lt_self_of_lt_one htheta (hpos w)
        ((dyadicBox B w).measure_coe_lt_top μ).ne)
    obtain ⟨v, s, hv, hs, hsub⟩ := exists_dyadic_good_parent P B w hroot hbad
    exact mem_iUnion₂.mpr ⟨v, ⟨hv, s, hs⟩,
      (dyadicBox B v).splitCenterBox_le s (hsub hxw)⟩
  apply measure_le_mul_of_ranked_laminar_cover μ
    (fun w : List (Set ι) ↦ (dyadicBox B w : Set (ι → ℝ))) List.length S
    (fun v w hsub hne ↦ dyadicBox_subset_length_lt B v w hsub hne)
    (dyadicBox_laminar B) (fun w ↦ (dyadicBox B w).measurableSet_coe) hcover
  · intro w hw
    obtain ⟨s, hs⟩ := hw.2
    exact hparent w s (lt_of_not_ge hs)
  · intro w hw
    have heq : (A ∩ (B : Set (ι → ℝ))) ∩ (dyadicBox B w : Set (ι → ℝ)) =
        A ∩ (dyadicBox B w : Set (ι → ℝ)) := by
      ext x
      exact ⟨fun hx ↦ ⟨hx.1.1, hx.2⟩,
        fun hx ↦ ⟨⟨hx.1, dyadicBox_le B w hx.2⟩, hx.2⟩⟩
    rw [heq]
    exact hw.1
theorem box_volume_ne_zero [Fintype ι] (B : Box ι) :
    volume (B : Set (ι → ℝ)) ≠ 0 := by
  have hp : 0 < (volume (B : Set (ι → ℝ))).toReal := by
    rw [Box.volume_apply']
    exact Finset.prod_pos fun i _ ↦ sub_pos.mpr (B.lower_lt_upper i)
  intro hz
  simp [hz] at hp
theorem dyadic_open_cover_volume [Fintype ι] [Nonempty ι] (B : Box ι)
    {A D : Set (ι → ℝ)} (hA : IsOpen A) {theta : ℝ≥0∞} (htheta : theta < 1)
    (hroot : volume (A ∩ (B : Set (ι → ℝ))) ≤ theta * volume (B : Set (ι → ℝ)))
    (hparent : ∀ (w : List (Set ι)) (s : Set ι),
      theta * volume ((dyadicBox B w).splitCenterBox s : Set (ι → ℝ)) <
        volume (A ∩ ((dyadicBox B w).splitCenterBox s : Set (ι → ℝ))) →
      (dyadicBox B w : Set (ι → ℝ)) ⊆ D) :
    volume (A ∩ (B : Set (ι → ℝ))) ≤ theta * volume D :=
  dyadic_open_cover_measure volume B hA htheta
    (fun w ↦ box_volume_ne_zero (dyadicBox B w)) hroot hparent
end Rp.Ell
end
end
section
open Set BoxIntegral _root_.MeasureTheory
noncomputable section
namespace Rp.Ell
variable {ι : Type*} [Fintype ι] [Nonempty ι]
public def euclideanBox (B : Box ι) : Set (EuclideanSpace ℝ ι) := WithLp.ofLp ⁻¹' (B : Set (ι → ℝ))
public def cubeCenter (B : Box ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ (B.lower i + B.upper i) / 2)
theorem norm_euclidean_le_card_mul (x : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ i, ‖x i‖ ≤ r) : ‖x‖ ≤ (Fintype.card ι : ℝ) * r := by
  have hd : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := ι)))
  have hs : ‖x‖ ^ 2 ≤ (Fintype.card ι : ℝ) * r ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : ι, r ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
      _ = _ := by simp
  have hdd : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hdd (sq_nonneg r)
  have hp : 0 ≤ (Fintype.card ι : ℝ) * r := by positivity
  nlinarith [norm_nonneg x]
omit [Nonempty ι] in
theorem ball_subset_euclideanBox (B : Box ι) {r : ℝ}
    (hwidth : ∀ i, B.upper i - B.lower i = 2 * r) :
    Metric.ball (cubeCenter B) r ⊆ euclideanBox B := by
  intro x hx
  have hn : ‖x - cubeCenter B‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
  change ∀ i, B.lower i < x i ∧ x i ≤ B.upper i
  intro i
  have ha := PiLp.norm_apply_le (x - cubeCenter B) i
  change |x i - (B.lower i + B.upper i) / 2| ≤ ‖x - cubeCenter B‖ at ha
  have hab := abs_lt.mp (ha.trans_lt hn)
  constructor <;> linarith [hwidth i, hab.1, hab.2]
theorem euclideanBox_subset_closedBall (B : Box ι) {r : ℝ} (hr : 0 ≤ r)
    (hwidth : ∀ i, B.upper i - B.lower i = 2 * r) :
    euclideanBox B ⊆ Metric.closedBall (cubeCenter B) ((Fintype.card ι : ℝ) * r) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  apply norm_euclidean_le_card_mul _ hr
  intro i
  change |x i - (B.lower i + B.upper i) / 2| ≤ r
  have hxi : B.lower i < x i ∧ x i ≤ B.upper i := hx i
  rw [abs_le]
  constructor <;> linarith [hwidth i, hxi.1, hxi.2]
omit [Nonempty ι] in
theorem volume_euclideanBox (B : Box ι) :
    volume (euclideanBox B) = volume (B : Set (ι → ℝ)) :=
  (PiLp.volume_preserving_ofLp ι).measure_preimage B.measurableSet_coe.nullMeasurableSet
end Rp.Ell
end
end
section
open Set BoxIntegral
noncomputable section
namespace Rp.Ell
variable {ι : Type*} [Fintype ι] [Nonempty ι]
omit [Fintype ι] [Nonempty ι] in
theorem euclideanBox_mono {B C : Box ι} (h : B ≤ C) : euclideanBox B ⊆ euclideanBox C :=
  fun _ hx ↦ h hx
omit [Fintype ι] [Nonempty ι] in
theorem cubeCenter_mem_euclideanBox (B : Box ι) : cubeCenter B ∈ euclideanBox B := by
  change ∀ i, B.lower i < (B.lower i + B.upper i) / 2 ∧
    (B.lower i + B.upper i) / 2 ≤ B.upper i
  intro i
  constructor <;> linarith [B.lower_lt_upper i]
omit [Fintype ι] in
theorem cube_halfwidth_le_of_le {B C : Box ι} {r R : ℝ} (h : B ≤ C)
    (hB : ∀ i, B.upper i - B.lower i = 2 * r)
    (hC : ∀ i, C.upper i - C.lower i = 2 * R) : r ≤ R := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hlo := (Box.le_iff_bounds.mp h).1 i
  have hhi := (Box.le_iff_bounds.mp h).2 i
  linarith [hB i, hC i]
omit [Fintype ι] [Nonempty ι] in
theorem splitCenterBox_halfwidth (B : Box ι) {r : ℝ}
    (hB : ∀ i, B.upper i - B.lower i = 4 * r) (s : Set ι) (i : ι) :
    (B.splitCenterBox s).upper i - (B.splitCenterBox s).lower i = 2 * r := by
  rw [Box.upper_sub_lower_splitCenterBox, hB]
  ring
theorem parent_subset_child_ball (B : Box ι) {r : ℝ} (hr : 0 ≤ r)
    (hB : ∀ i, B.upper i - B.lower i = 4 * r) (s : Set ι) :
    euclideanBox B ⊆ Metric.closedBall (cubeCenter (B.splitCenterBox s))
      (3 * (Fintype.card ι : ℝ) * r) := by
  intro x hx
  have hn : ‖x - cubeCenter (B.splitCenterBox s)‖ ≤
      (Fintype.card ι : ℝ) * (3 * r) := by
    apply norm_euclidean_le_card_mul _ (by positivity)
    intro i
    change |x i - ((B.splitCenterBox s).lower i + (B.splitCenterBox s).upper i) / 2| ≤ 3 * r
    have hxi : B.lower i < x i ∧ x i ≤ B.upper i := hx i
    by_cases hi : i ∈ s
    · simp only [Box.splitCenterBox, Set.piecewise, hi, ite_true]
      rw [abs_le]
      constructor <;> linarith [hB i, hxi.1, hxi.2]
    · simp only [Box.splitCenterBox, Set.piecewise, hi, ite_false]
      rw [abs_le]
      constructor <;> linarith [hB i, hxi.1, hxi.2]
  rw [Metric.mem_closedBall, dist_eq_norm]
  nlinarith
end Rp.Ell
end
end
section
open Set BoxIntegral
noncomputable section
namespace Rp.Ell
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem cube_growth_domain_subset {B C : Box ι} {r R : ℝ} (hCB : C ≤ B)
    (_ : 0 < r) (hR : 0 < R)
    (hC : ∀ i, C.upper i - C.lower i = 2 * r)
    (hB : ∀ i, B.upper i - B.lower i = 2 * R) :
    Metric.closedBall (cubeCenter C) (2 * (3 * (Fintype.card ι : ℝ)) * r) ⊆
      Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R) := by
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hcenter := euclideanBox_subset_closedBall B hR.le hB
    (euclideanBox_mono hCB (cubeCenter_mem_euclideanBox C))
  have hrr := cube_halfwidth_le_of_le hCB hC hB
  have hscale := mul_le_mul_of_nonneg_left hrr
    (show 0 ≤ 6 * (Fintype.card ι : ℝ) by positivity)
  intro x hx
  rw [Metric.mem_ball]
  rw [Metric.mem_closedBall] at hx hcenter
  have htri := dist_triangle x (cubeCenter C) (cubeCenter B)
  have hdR := mul_pos hd hR
  nlinarith
omit [Fintype ι] [Nonempty ι] in
theorem dyadicBox_halfwidth (B : Box ι) {r : ℝ}
    (hB : ∀ i, B.upper i - B.lower i = 2 * r) (w : List (Set ι)) (i : ι) :
    (dyadicBox B w).upper i - (dyadicBox B w).lower i =
      2 * (r / (2 : ℝ) ^ w.length) := by
  rw [dyadicBox_width, hB]
  ring
omit [Fintype ι] [Nonempty ι] in
theorem dyadicBox_parent_halfwidth (B : Box ι) {r : ℝ}
    (hB : ∀ i, B.upper i - B.lower i = 2 * r) (w : List (Set ι)) (i : ι) :
    (dyadicBox B w).upper i - (dyadicBox B w).lower i =
      4 * (r / (2 : ℝ) ^ (w.length + 1)) := by
  rw [dyadicBox_halfwidth B hB, pow_succ]
  ring
end Rp.Ell
end
end
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace Rp.Ell
variable {ι : Type*} [Fintype ι] [Nonempty ι]
omit [Nonempty ι] in
theorem measurableSet_euclideanBox (B : Box ι) : MeasurableSet (euclideanBox B) :=
  B.measurableSet_coe.preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).continuous.measurable
omit [Nonempty ι] in
theorem volume_coordinate_intersection (B : Box ι) {A : Set (EuclideanSpace ℝ ι)}
    (hA : MeasurableSet A) :
    volume ((WithLp.toLp 2 ⁻¹' A) ∩ (B : Set (ι → ℝ))) = volume (A ∩ euclideanBox B) := by
  have heq : WithLp.toLp 2 ⁻¹' (A ∩ euclideanBox B) =
      (WithLp.toLp 2 ⁻¹' A) ∩ (B : Set (ι → ℝ)) := by
    ext x
    simp [euclideanBox]
  rw [← heq]
  exact (PiLp.volume_preserving_toLp ι).measure_preimage
    (hA.inter (measurableSet_euclideanBox B)).nullMeasurableSet
theorem euclidean_dyadic_open_cover (B : Box ι)
    {A D : Set (EuclideanSpace ℝ ι)} (hA : IsOpen A) (hD : MeasurableSet D)
    {theta : ℝ≥0∞} (htheta : theta < 1)
    (hroot : volume (A ∩ euclideanBox B) ≤ theta * volume (euclideanBox B))
    (hparent : ∀ (w : List (Set ι)) (s : Set ι),
      theta * volume (euclideanBox ((dyadicBox B w).splitCenterBox s)) <
        volume (A ∩ euclideanBox ((dyadicBox B w).splitCenterBox s)) →
      euclideanBox (dyadicBox B w) ⊆ D) :
    volume (A ∩ euclideanBox B) ≤ theta * volume D := by
  have ht : Continuous (@WithLp.toLp 2 (ι → ℝ)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.continuous
  have hroot' : volume ((WithLp.toLp 2 ⁻¹' A) ∩ (B : Set (ι → ℝ))) ≤
      theta * volume (B : Set (ι → ℝ)) := by
    rw [volume_coordinate_intersection B hA.measurableSet, ← volume_euclideanBox B]
    exact hroot
  have h := dyadic_open_cover_volume B (hA.preimage ht) htheta hroot'
    (D := WithLp.toLp 2 ⁻¹' D) (fun w s hd ↦ by
      rw [volume_coordinate_intersection _ hA.measurableSet, ← volume_euclideanBox] at hd
      intro x hx
      exact hparent w s hd hx)
  rw [volume_coordinate_intersection B hA.measurableSet,
    (PiLp.volume_preserving_toLp ι).measure_preimage hD.nullMeasurableSet] at h
  exact h
end Rp.Ell
end
end
section
open Set BoxIntegral _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace Rp.Ell
variable {ι : Type*} [Fintype ι] [Nonempty ι]
omit [Nonempty ι] in
theorem real_volume_euclideanBox (B : Box ι) {r : ℝ}
    (hwidth : ∀ i, B.upper i - B.lower i = 2 * r) :
    volume.real (euclideanBox B) = (2 * r) ^ Fintype.card ι := by
  simp only [measureReal_def, volume_euclideanBox, Box.volume_apply', hwidth,
    Finset.prod_const, Finset.card_univ]
omit [Nonempty ι] in
theorem exists_cube_measure_fraction {delta : ℝ} (hd : 0 < delta) :
    ∃ eta : ℝ, 0 < eta ∧ eta < 1 ∧ ∀ (B : Box ι) (r : ℝ), 0 < r →
      (∀ i, B.upper i - B.lower i = 2 * r) →
      eta * volume.real (euclideanBox B) ≤
        delta * volume.real (Metric.ball (cubeCenter B) r) := by
  let omega : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ ι) 1)
  have hw : 0 < omega := ENNReal.toReal_pos
    (ne_of_gt (Metric.measure_ball_pos volume _ (by norm_num))) measure_ball_lt_top.ne
  let c : ℝ := (2 : ℝ) ^ Fintype.card ι
  have hc : 0 < c := by dsimp [c]; positivity
  let eta : ℝ := min (1 / 2) (delta * omega / c)
  have he : 0 < eta := lt_min (by norm_num) (div_pos (mul_pos hd hw) hc)
  refine ⟨eta, he, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro B r hr hwidth
  have hcoef : eta * c ≤ delta * omega :=
    (le_div_iff₀ hc).mp (min_le_right _ _)
  have hball : volume.real (Metric.ball (cubeCenter B) r) =
      r ^ Fintype.card ι * omega := by
    have h := congrArg ENNReal.toReal (addHaar_ball_of_pos volume (cubeCenter B) hr)
    simpa only [measureReal_def, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _), finrank_euclideanSpace, omega] using h
  rw [real_volume_euclideanBox B hwidth, hball]
  calc
    eta * (2 * r) ^ Fintype.card ι = (eta * c) * r ^ Fintype.card ι := by
      dsimp [c]
      rw [mul_pow]
      ring
    _ ≤ (delta * omega) * r ^ Fintype.card ι :=
      mul_le_mul_of_nonneg_right hcoef (pow_nonneg hr.le _)
    _ = delta * (r ^ Fintype.card ι * omega) := by ring
end Rp.Ell
end
end
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
theorem small_sublevel_forces_lower_bound (μ : Measure E) [IsAddHaarMeasure μ]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) {R : ℝ} (hR : 1 ≤ R) :
    ∃ M delta : ℝ, 1 < M ∧ 0 < delta ∧ delta < 1 ∧
      ∀ (z : E) (r t : ℝ), 0 < r → 0 < t →
      ∀ (A : E → E →L[ℝ] E) (u : E → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall z (2 * R * r), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall z (2 * R * r), ∀ v : E,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall z (2 * R * r), ∀ v : E,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball z (2 * R * r), ellipticTrace A u x ≤ 0) →
      μ.real {x : E | dist x z < r ∧ u x ≤ t * M} < delta * μ.real (Metric.ball z r) →
      ∀ x ∈ Metric.closedBall z (R * r), t < u x := by
  obtain ⟨M, delta, hM, hd, hd1, hg⟩ := uniform_sublevel_growth_balls_large μ hlam hL hR
  refine ⟨M, delta, hM, hd, hd1, ?_⟩
  intro z r t hr ht A u hu hnonneg hlo hhi hLu hsmall x hx
  apply lt_of_not_ge
  intro hux
  exact (not_le_of_gt hsmall) (hg z r t hr ht A u hu hnonneg hlo hhi hLu x hx hux)
end Rp.Ell
end
end
section
open Set _root_.MeasureTheory
noncomputable section
namespace Rp.Ell
variable {X : Type*} [MeasurableSpace X]
theorem sublevel_add_superlevel (μ : Measure X) {S : Set X} (hS : MeasurableSet S)
    (hfinite : μ S ≠ ⊤) {u : X → ℝ} (hu : Measurable u) (t : ℝ) :
    μ.real (S ∩ {x | u x ≤ t}) + μ.real (S ∩ {x | t < u x}) = μ.real S := by
  have hd : Disjoint (S ∩ {x | u x ≤ t}) (S ∩ {x | t < u x}) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact not_lt_of_ge (show u x ≤ t from hx.2) (show t < u x from hy.2)
  have hU : (S ∩ {x | u x ≤ t}) ∪ (S ∩ {x | t < u x}) = S := by
    ext x
    constructor
    · rintro (hx | hx) <;> exact hx.1
    · intro hx
      by_cases ht : t < u x
      · exact Or.inr ⟨hx, ht⟩
      · exact Or.inl ⟨hx, le_of_not_gt ht⟩
  have hlow : μ (S ∩ {x | u x ≤ t}) ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hfinite))
  have hhigh : μ (S ∩ {x | t < u x}) ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hfinite))
  have h := measureReal_union hd (hS.inter (measurableSet_lt measurable_const hu)) hlow hhigh
  rw [hU] at h
  exact h.symm
theorem sublevel_lt_of_superlevel_gt (μ : Measure X) {S T : Set X}
    (hS : MeasurableSet S) (hfinite : μ S ≠ ⊤) (hTS : T ⊆ S)
    {u : X → ℝ} (hu : Measurable u) {t eta : ℝ}
    (hhigh : (1 - eta) * μ.real S < μ.real (S ∩ {x | t < u x})) :
    μ.real (T ∩ {x | u x ≤ t}) < eta * μ.real S := by
  have hadd := sublevel_add_superlevel μ hS hfinite hu t
  have hlow : μ (S ∩ {x | u x ≤ t}) ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hfinite))
  have hmono := measureReal_mono (inter_subset_inter_left _ hTS) hlow
  linarith
end Rp.Ell
end
end
section
open Set BoxIntegral _root_.MeasureTheory
noncomputable section
namespace Rp.Ell
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem cube_superlevel_ball {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ M eta : ℝ, 1 < M ∧ 0 < eta ∧ eta < 1 ∧
      ∀ (B : Box ι) (r t : ℝ), 0 < r → 0 < t →
      (∀ i, B.upper i - B.lower i = 2 * r) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (cubeCenter B)
        (2 * (3 * (Fintype.card ι : ℝ)) * r), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (cubeCenter B)
        (2 * (3 * (Fintype.card ι : ℝ)) * r), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B)
        (2 * (3 * (Fintype.card ι : ℝ)) * r), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (cubeCenter B)
        (2 * (3 * (Fintype.card ι : ℝ)) * r), ellipticTrace A u x ≤ 0) →
      (1 - eta) * volume.real (euclideanBox B) <
        volume.real (euclideanBox B ∩ {x | t * M < u x}) →
      ∀ x ∈ Metric.closedBall (cubeCenter B) (3 * (Fintype.card ι : ℝ) * r), t < u x := by
  have hd : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := ι)))
  have hR : 1 ≤ 3 * (Fintype.card ι : ℝ) := by linarith
  obtain ⟨M, delta, hM, hdelta, _, hg⟩ := small_sublevel_forces_lower_bound
    (volume : Measure (EuclideanSpace ℝ ι)) hlam hL hR
  obtain ⟨eta, heta, heta1, he⟩ := exists_cube_measure_fraction (ι := ι) hdelta
  refine ⟨M, eta, hM, heta, heta1, ?_⟩
  intro B r t hr ht hwidth A u hu hnonneg hlo hhi hLu hhigh
  let C := B
  have hCwidth : ∀ i, C.upper i - C.lower i = 2 * r := hwidth
  have hCfinite : volume (euclideanBox C) ≠ ⊤ := by
    rw [volume_euclideanBox]
    exact (C.measure_coe_lt_top volume).ne
  have hsmall := sublevel_lt_of_superlevel_gt volume (measurableSet_euclideanBox C) hCfinite
    (ball_subset_euclideanBox C hCwidth) hu.continuous.measurable hhigh
  have hsmall' : volume.real {x : EuclideanSpace ℝ ι |
      dist x (cubeCenter C) < r ∧ u x ≤ t * M} <
      delta * volume.real (Metric.ball (cubeCenter C) r) :=
    hsmall.trans_le (he C r hr hCwidth)
  exact hg (cubeCenter C) r t hr ht A u hu hnonneg hlo hhi hLu hsmall'
end Rp.Ell
end
end
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace Rp.Ell
variable {ι : Type*} [Fintype ι] [Nonempty ι]
omit [Nonempty ι] in
theorem cube_density_toReal (B : Box ι) {theta : ℝ} (htheta : 0 ≤ theta)
    {S : Set (EuclideanSpace ℝ ι)} (hS : S ⊆ euclideanBox B)
    (h : ENNReal.ofReal theta * volume (euclideanBox B) < volume S) :
    theta * volume.real (euclideanBox B) < volume.real S := by
  have hB : volume (euclideanBox B) ≠ ⊤ := by
    rw [volume_euclideanBox]
    exact (B.measure_coe_lt_top volume).ne
  have hSf : volume S ≠ ⊤ := ne_of_lt ((measure_mono hS).trans_lt hB.lt_top)
  have hprod : ENNReal.ofReal theta * volume (euclideanBox B) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB
  have hreal := (ENNReal.toReal_lt_toReal hprod hSf).mpr h
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal htheta] using hreal
theorem uniform_superlevel_measure_decay {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ M theta : ℝ, 1 < M ∧ 0 < theta ∧ theta < 1 ∧
      ∀ (B : Box ι) (R : ℝ), 0 < R →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
        ellipticTrace A u x ≤ 0) →
      (∃ x ∈ euclideanBox B, u x ≤ 1) →
      ∀ t : ℝ, 1 ≤ t →
      volume ({x | t * M < u x} ∩ euclideanBox B) ≤
        ENNReal.ofReal theta * volume ({x | t < u x} ∩ euclideanBox B) := by
  obtain ⟨M, eta, hM, heta, heta1, hg⟩ := cube_superlevel_ball (ι := ι) hlam hL
  have htpos : 0 < 1 - eta := sub_pos.mpr heta1
  have htlt : 1 - eta < 1 := by linarith
  refine ⟨M, 1 - eta, hM, htpos, htlt, ?_⟩
  intro B R hR hB A u hu hnonneg hlo hhi hLu hx0 t ht
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hdomain := cube_growth_domain_subset (B := B) (C := B) le_rfl hR hR hB hB
  have hroot : volume ({x | t * M < u x} ∩ euclideanBox B) ≤
      ENNReal.ofReal (1 - eta) * volume (euclideanBox B) := by
    by_contra hn
    have hdensity := cube_density_toReal B htpos.le inter_subset_right (lt_of_not_ge hn)
    rw [inter_comm] at hdensity
    have hpoint := hg B R t hR ht' hB A u hu
      (fun x hx ↦ hnonneg x (Metric.ball_subset_closedBall (hdomain hx)))
      (fun x hx ↦ hlo x (Metric.ball_subset_closedBall (hdomain hx)))
      (fun x hx ↦ hhi x (Metric.ball_subset_closedBall (hdomain hx)))
      (fun x hx ↦ hLu x (hdomain (Metric.ball_subset_closedBall hx))) hdensity
    obtain ⟨x0, hx0, hu0⟩ := hx0
    have hrad : (Fintype.card ι : ℝ) * R ≤ 3 * (Fintype.card ι : ℝ) * R := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) hR.le]
    have hmem := Metric.closedBall_subset_closedBall hrad
      (euclideanBox_subset_closedBall B hR.le hB hx0)
    exact (not_lt_of_ge (hu0.trans ht)) (hpoint x0 hmem)
  apply euclidean_dyadic_open_cover B (isOpen_lt continuous_const hu.continuous)
    ((isOpen_lt continuous_const hu.continuous).measurableSet.inter (measurableSet_euclideanBox B))
    (ENNReal.ofReal_lt_one.mpr htlt) hroot
  intro w s hdensity x hx
  let P := dyadicBox B w
  let C := P.splitCenterBox s
  let r : ℝ := R / 2 ^ (w.length + 1)
  have hr : 0 < r := div_pos hR (by positivity)
  have hP : ∀ i, P.upper i - P.lower i = 4 * r := dyadicBox_parent_halfwidth B hB w
  have hC : ∀ i, C.upper i - C.lower i = 2 * r := splitCenterBox_halfwidth P hP s
  have hCB : C ≤ B := (P.splitCenterBox_le s).trans (dyadicBox_le B w)
  have hdom := cube_growth_domain_subset hCB hr hR hC hB
  have hreal := cube_density_toReal C htpos.le inter_subset_right hdensity
  rw [inter_comm] at hreal
  have hpoint := hg C r t hr ht' hC A u hu
    (fun x hx ↦ hnonneg x (Metric.ball_subset_closedBall (hdom hx)))
    (fun x hx ↦ hlo x (Metric.ball_subset_closedBall (hdom hx)))
    (fun x hx ↦ hhi x (Metric.ball_subset_closedBall (hdom hx)))
    (fun x hx ↦ hLu x (hdom (Metric.ball_subset_closedBall hx))) hreal
  exact ⟨hpoint x (parent_subset_child_ball P hr.le hP s hx),
    euclideanBox_mono (dyadicBox_le B w) hx⟩
end Rp.Ell
end
end
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace Rp.Ell
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem uniform_superlevel_geometric_tail {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ M theta : ℝ, 1 < M ∧ 0 < theta ∧ theta < 1 ∧
      ∀ (B : Box ι) (R : ℝ), 0 < R →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
        ellipticTrace A u x ≤ 0) →
      (∃ x ∈ euclideanBox B, u x ≤ 1) →
      ∀ k : ℕ, volume ({x | M ^ k < u x} ∩ euclideanBox B) ≤
        ENNReal.ofReal theta ^ k * volume (euclideanBox B) := by
  obtain ⟨M, theta, hM, htheta, htheta1, hdecay⟩ :=
    uniform_superlevel_measure_decay (ι := ι) hlam hL
  refine ⟨M, theta, hM, htheta, htheta1, ?_⟩
  intro B R hR hB A u hu hnonneg hlo hhi hLu hpoint k
  induction k with
  | zero => simpa only [pow_zero, one_mul] using (measure_mono inter_subset_right :
      volume ({x | (1 : ℝ) < u x} ∩ euclideanBox B) ≤ volume (euclideanBox B))
  | succ k ih =>
      have hstep := hdecay B R hR hB A u hu hnonneg hlo hhi hLu hpoint
        (M ^ k) (one_le_pow₀ hM.le)
      calc
        volume ({x | M ^ (k + 1) < u x} ∩ euclideanBox B) ≤
            ENNReal.ofReal theta * volume ({x | M ^ k < u x} ∩ euclideanBox B) := by
          simpa only [pow_succ] using hstep
        _ ≤ ENNReal.ofReal theta * (ENNReal.ofReal theta ^ k * volume (euclideanBox B)) :=
          mul_le_mul_of_nonneg_left ih zero_le
        _ = ENNReal.ofReal theta ^ (k + 1) * volume (euclideanBox B) := by
          rw [pow_succ]
          ac_rfl
end Rp.Ell
end
end
section
open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Rp.Ell
theorem exists_power_strict_lower {M t : ℝ} (hM : 1 < M) (ht : 1 < t) :
    ∃ k : ℕ, M ^ k < t ∧ t ≤ M ^ (k + 1) := by
  have hex : ∃ n : ℕ, t ≤ M ^ n := by
    obtain ⟨n, _, hn⟩ := exists_nat_pow_near ht.le hM
    exact ⟨n + 1, hn.le⟩
  have hn0 : Nat.find hex ≠ 0 := by
    intro hn
    have hs := Nat.find_spec hex
    rw [hn, pow_zero] at hs
    exact not_le_of_gt ht hs
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  refine ⟨k, lt_of_not_ge (Nat.find_min hex (by omega)), ?_⟩
  simpa only [hk] using Nat.find_spec hex
theorem exists_moment_exponent {M theta : ℝ} (hM : 1 < M) (htheta : theta < 1) :
    ∃ p : ℝ, 0 < p ∧ theta * M ^ p < 1 := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hc : ContinuousAt (fun p : ℝ ↦ theta * M ^ p) 0 :=
    continuousAt_const.mul (Real.continuousAt_const_rpow hM0.ne')
  have he : ∀ᶠ p : ℝ in 𝓝 0, theta * M ^ p < 1 :=
    hc.eventually (gt_mem_nhds (by simpa only [Real.rpow_zero, mul_one] using htheta))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨r / 2, by positivity, hball ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r / 2)]
  linarith
theorem rpow_le_geometric_indicators {M p : ℝ} (hM : 1 < M) (hp : 0 ≤ p) (t : ℝ) :
    ENNReal.ofReal t ^ p ≤ 1 + ∑' k : ℕ,
      if M ^ k < t then (ENNReal.ofReal M ^ p) ^ (k + 1) else 0 := by
  by_cases ht : t ≤ 1
  · have h := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_one.mpr ht) hp
    have h' : ENNReal.ofReal t ^ p ≤ 1 := by simpa only [ENNReal.one_rpow] using h
    exact h'.trans le_self_add
  · obtain ⟨k, hk, hk'⟩ := exists_power_strict_lower hM (lt_of_not_ge ht)
    have hM0 : 0 ≤ M := (zero_lt_one.trans hM).le
    have h := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hk') hp
    have hb : ENNReal.ofReal t ^ p ≤ (ENNReal.ofReal M ^ p) ^ (k + 1) := by
      simpa only [ENNReal.ofReal_pow hM0, ← ENNReal.rpow_natCast_mul,
        mul_comm (↑(k + 1) : ℝ) p, ENNReal.rpow_mul_natCast] using h
    calc
      ENNReal.ofReal t ^ p ≤ (ENNReal.ofReal M ^ p) ^ (k + 1) := hb
      _ = (if M ^ k < t then (ENNReal.ofReal M ^ p) ^ (k + 1) else 0) := by rw [if_pos hk]
      _ ≤ ∑' j : ℕ, if M ^ j < t then (ENNReal.ofReal M ^ p) ^ (j + 1) else 0 :=
        ENNReal.le_tsum (f := fun j : ℕ ↦
          if M ^ j < t then (ENNReal.ofReal M ^ p) ^ (j + 1) else 0) k
      _ ≤ 1 + ∑' j : ℕ, if M ^ j < t then (ENNReal.ofReal M ^ p) ^ (j + 1) else 0 := le_add_self
end Rp.Ell
end
end
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace Rp.Ell
variable {X : Type*} [MeasurableSpace X]
theorem lintegral_rpow_le_geometric_tail (mu : Measure X) {u : X → ℝ}
    (hu : Measurable u) {M theta p : ℝ} (hM : 1 < M) (hp : 0 ≤ p)
    (htail : ∀ k : ℕ, mu {x | M ^ k < u x} ≤ ENNReal.ofReal theta ^ k * mu univ) :
    ∫⁻ x, ENNReal.ofReal (u x) ^ p ∂mu ≤
      (1 + (ENNReal.ofReal M ^ p) *
        ∑' k : ℕ, ((ENNReal.ofReal M ^ p) * ENNReal.ofReal theta) ^ k) * mu univ := by
  let a := ENNReal.ofReal M ^ p
  let f : ℕ → X → ℝ≥0∞ := fun k x ↦ if M ^ k < u x then a ^ (k + 1) else 0
  have hf (k : ℕ) : Measurable (f k) := by
    change Measurable ({x | M ^ k < u x}.indicator (fun _ ↦ a ^ (k + 1)))
    exact measurable_const.indicator (measurableSet_lt measurable_const hu)
  have hi (k : ℕ) : ∫⁻ x, f k x ∂mu = a ^ (k + 1) * mu {x | M ^ k < u x} := by
    change (∫⁻ x, {x | M ^ k < u x}.indicator (fun _ ↦ a ^ (k + 1)) x ∂mu) = _
    rw [lintegral_indicator (measurableSet_lt measurable_const hu), lintegral_const]
    simp only [Measure.restrict_apply_univ]
  calc
    ∫⁻ x, ENNReal.ofReal (u x) ^ p ∂mu ≤ ∫⁻ x, 1 + ∑' k : ℕ, f k x ∂mu :=
      lintegral_mono (fun x ↦ rpow_le_geometric_indicators hM hp (u x))
    _ = mu univ + ∑' k : ℕ, a ^ (k + 1) * mu {x | M ^ k < u x} := by
      rw [lintegral_add_left measurable_const, lintegral_const, one_mul,
        lintegral_tsum (fun k ↦ (hf k).aemeasurable)]
      congr 1
      exact tsum_congr hi
    _ ≤ mu univ + ∑' k : ℕ, a ^ (k + 1) * (ENNReal.ofReal theta ^ k * mu univ) := by
      exact add_le_add le_rfl
        (ENNReal.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left (htail k) zero_le))
    _ = (1 + a * ∑' k : ℕ, (a * ENNReal.ofReal theta) ^ k) * mu univ := by
      have he (k : ℕ) : a ^ (k + 1) * (ENNReal.ofReal theta ^ k * mu univ) =
          (a * (a * ENNReal.ofReal theta) ^ k) * mu univ := by
        rw [pow_succ, mul_pow]
        ac_rfl
      simp_rw [he]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, add_mul, one_mul]
end Rp.Ell
end
end
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace Rp.Ell
variable {X : Type*} [MeasurableSpace X]
theorem geometric_tail_moment {M theta : ℝ} (hM : 1 < M)
    (htheta : 0 < theta) (htheta1 : theta < 1) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧ ∀ (mu : Measure X) (u : X → ℝ), Measurable u →
      (∀ k : ℕ, mu {x | M ^ k < u x} ≤ ENNReal.ofReal theta ^ k * mu univ) →
      ∫⁻ x, ENNReal.ofReal (u x) ^ p ∂mu ≤ ENNReal.ofReal C * mu univ := by
  obtain ⟨p, hp, hqreal⟩ := exists_moment_exponent hM htheta1
  have hM0 : 0 < M := zero_lt_one.trans hM
  let a : ℝ≥0∞ := ENNReal.ofReal M ^ p
  let q : ℝ≥0∞ := a * ENNReal.ofReal theta
  have hqeq : q = ENNReal.ofReal (theta * M ^ p) := by
    dsimp [q, a]
    rw [ENNReal.ofReal_mul htheta.le, ENNReal.ofReal_rpow_of_pos hM0]
    exact mul_comm _ _
  have hq : q < 1 := by
    rw [hqeq]
    exact ENNReal.ofReal_lt_one.mpr hqreal
  have ha : a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  have hs : (∑' k : ℕ, q ^ k) ≠ ⊤ := (tsum_geometric_lt_top.mpr hq).ne
  let K : ℝ≥0∞ := 1 + a * ∑' k : ℕ, q ^ k
  have hK : K ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.mul_ne_top ha hs⟩
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one le_self_add
  refine ⟨p, K.toReal, hp, ENNReal.toReal_pos hKpos.ne' hK, ?_⟩
  intro mu u hu htail
  rw [ENNReal.ofReal_toReal hK]
  exact lintegral_rpow_le_geometric_tail mu hu hM hp.le htail
end Rp.Ell
end
end
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace Rp.Ell
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem uniform_normalized_weak_harnack {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
      ∀ (B : Box ι) (R : ℝ), 0 < R →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
        ellipticTrace A u x ≤ 0) →
      (∃ x ∈ euclideanBox B, u x ≤ 1) →
      ∫⁻ x in euclideanBox B, ENNReal.ofReal (u x) ^ p ≤
        ENNReal.ofReal C * volume (euclideanBox B) := by
  obtain ⟨M, theta, hM, htheta, htheta1, htail⟩ :=
    uniform_superlevel_geometric_tail (ι := ι) hlam hL
  obtain ⟨p, C, hp, hC, hm⟩ := geometric_tail_moment
    (X := EuclideanSpace ℝ ι) hM htheta htheta1
  refine ⟨p, C, hp, hC, ?_⟩
  intro B R hR hB A u hu hnonneg hlo hhi hLu hpoint
  have h := hm (volume.restrict (euclideanBox B)) u hu.continuous.measurable (fun k ↦ by
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hu.continuous.measurable),
      Measure.restrict_apply_univ]
    exact htail B R hR hB A u hu hnonneg hlo hhi hLu hpoint k)
  simpa only [Measure.restrict_apply_univ] using h
end Rp.Ell
end
end
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace Rp.Ell
theorem lintegral_rpow_amplitude {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (u : X → ℝ) {t p : ℝ} (ht : 0 < t) (hp : 0 ≤ p) :
    (∫⁻ x, ENNReal.ofReal (u x) ^ p ∂mu) =
      ENNReal.ofReal t ^ p * ∫⁻ x, ENNReal.ofReal (t⁻¹ * u x) ^ p ∂mu := by
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro x
  have he : ENNReal.ofReal (u x) = ENNReal.ofReal t * ENNReal.ofReal (t⁻¹ * u x) := by
    rw [← ENNReal.ofReal_mul ht.le, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  rw [he, ENNReal.mul_rpow_of_nonneg _ _ hp]
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem uniform_weak_harnack_at_level {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
      ∀ (B : Box ι) (R t : ℝ), 0 < R → 0 < t →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
        ellipticTrace A u x ≤ 0) →
      (∃ x ∈ euclideanBox B, u x ≤ t) →
      ∫⁻ x in euclideanBox B, ENNReal.ofReal (u x) ^ p ≤
        ENNReal.ofReal (C * t ^ p) * volume (euclideanBox B) := by
  obtain ⟨p, C, hp, hC, hmain⟩ := uniform_normalized_weak_harnack (ι := ι) hlam hL
  refine ⟨p, C, hp, hC, ?_⟩
  intro B R t hR ht hB A u hu hnonneg hlo hhi hLu hpoint
  have hnonneg' : ∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
      0 ≤ t⁻¹ • u x := fun x hx ↦ mul_nonneg (inv_nonneg.mpr ht.le) (hnonneg x hx)
  have hLu' : ∀ x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
      ellipticTrace A (fun y ↦ t⁻¹ • u y) x ≤ 0 := by
    intro x hx
    rw [ellipticTrace_smul A hu]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) (hLu x hx)
  have hpoint' : ∃ x ∈ euclideanBox B, t⁻¹ • u x ≤ 1 := by
    obtain ⟨x, hx, hux⟩ := hpoint
    refine ⟨x, hx, ?_⟩
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using (div_le_one ht).mpr hux
  have hn := hmain B R hR hB A (fun y ↦ t⁻¹ • u y) (hu.const_smul t⁻¹)
    hnonneg' hlo hhi hLu' hpoint'
  calc
    (∫⁻ x in euclideanBox B, ENNReal.ofReal (u x) ^ p) = ENNReal.ofReal t ^ p *
        ∫⁻ x in euclideanBox B, ENNReal.ofReal (t⁻¹ * u x) ^ p :=
      lintegral_rpow_amplitude _ u ht hp.le
    _ ≤ ENNReal.ofReal t ^ p * (ENNReal.ofReal C * volume (euclideanBox B)) :=
      mul_le_mul_of_nonneg_left hn zero_le
    _ = ENNReal.ofReal (C * t ^ p) * volume (euclideanBox B) := by
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_rpow_of_pos ht]
      ac_rfl
end Rp.Ell
end
end
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace Rp.Ell
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem uniform_weak_harnack_bounded_source {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
      ∀ (B : Box ι) (R t K : ℝ), 0 < R → 0 < t → 0 ≤ K →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
        ellipticTrace A u x ≤ 2 * K * lam * Fintype.card ι) →
      (∃ x ∈ euclideanBox B, u x ≤ t) →
      ∫⁻ x in euclideanBox B, ENNReal.ofReal (u x) ^ p ≤
        ENNReal.ofReal (C * (t + K * (8 * (Fintype.card ι : ℝ) * R) ^ 2) ^ p) *
          volume (euclideanBox B) := by
  obtain ⟨p, C, hp, hC, hh⟩ := uniform_weak_harnack_at_level (ι := ι) hlam hL
  refine ⟨p, C, hp, hC, ?_⟩
  intro B R t K hR ht hK hB A u hu hnonneg hlo hhi hLu hpoint
  let D : ℝ := 8 * (Fintype.card ι : ℝ) * R
  let w := fun x ↦ u x + K • quadraticBarrier (cubeCenter B) D x
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hT : 0 < t + K * D ^ 2 := by nlinarith [mul_nonneg hK (sq_nonneg D)]
  have hQ : euclideanBox B ⊆ Metric.closedBall (cubeCenter B) D := by
    apply (euclideanBox_subset_closedBall B hR.le hB).trans
    apply Metric.closedBall_subset_closedBall
    dsimp [D]
    nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) hR.le]
  have hw : ContDiff ℝ 2 w :=
    hu.add (((quadraticBarrier_contDiff (cubeCenter B) D).of_le (by simp)).const_smul K)
  have hwn : ∀ x ∈ Metric.closedBall (cubeCenter B) D, 0 ≤ w x := by
    intro x hx
    exact add_nonneg (hnonneg x hx) (mul_nonneg hK (quadraticBarrier_nonneg hD hx))
  have hwL : ∀ x ∈ Metric.ball (cubeCenter B) D, ellipticTrace A w x ≤ 0 := by
    intro x hx
    apply ellipticTrace_quadratic_correction A hu (cubeCenter B) x D hK
      (hlo x (Metric.ball_subset_closedBall hx))
    simpa only [finrank_euclideanSpace] using hLu x hx
  have hwp : ∃ x ∈ euclideanBox B, w x ≤ t + K * D ^ 2 := by
    obtain ⟨x, hx, hux⟩ := hpoint
    refine ⟨x, hx, ?_⟩
    have hqb := mul_le_mul_of_nonneg_left (quadraticBarrier_le (cubeCenter B) x D) hK
    change u x + K * quadraticBarrier (cubeCenter B) D x ≤ _
    linarith
  have hbound := hh B R (t + K * D ^ 2) hR hT hB A w hw hwn hlo hhi hwL hwp
  apply le_trans (lintegral_mono_ae ?_) hbound
  filter_upwards [ae_restrict_mem (measurableSet_euclideanBox B)] with x hx
  apply ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp.le
  have hq := mul_nonneg hK (quadraticBarrier_nonneg hD (hQ hx))
  change u x ≤ u x + K * quadraticBarrier (cubeCenter B) D x
  linarith
end Rp.Ell
end
end
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace Rp.Ell
theorem exists_lt_of_setLIntegral_lt_const {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {S : Set X} (hS : MeasurableSet S) (f : X → ℝ≥0∞)
    {a : ℝ≥0∞} (h : (∫⁻ x in S, f x ∂μ) < a * μ S) :
    ∃ x ∈ S, f x < a := by
  by_contra! hn
  have hlo : a * μ S ≤ ∫⁻ x in S, f x ∂μ := by
    calc
      _ = ∫⁻ _x in S, a ∂μ := by simp
      _ ≤ _ := lintegral_mono_ae (by
        filter_upwards [ae_restrict_mem hS] with x hx
        exact hn x hx)
  exact (not_lt_of_ge hlo) h
theorem finite_moments_common_point {X I : Type*} [MeasurableSpace X]
    [Fintype I] [Nonempty I] (μ : Measure X) {S : Set X}
    (hS : MeasurableSet S) (hμ0 : μ S ≠ 0) (hμfin : μ S ≠ ∞)
    (f : I → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    {A : ℝ} (hA : 0 < A)
    (hbound : ∀ i, (∫⁻ x in S, f i x ∂μ) ≤ ENNReal.ofReal A * μ S) :
    ∃ x ∈ S, ∀ i, f i x < ENNReal.ofReal (2 * (Fintype.card I : ℝ) * A) := by
  classical
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  have hsum : (∫⁻ x in S, ∑ i, f i x ∂μ) ≤ ENNReal.ofReal (N * A) * μ S := by
    calc
      _ = ∑ i, ∫⁻ x in S, f i x ∂μ := by
        exact lintegral_finsetSum _ (fun i _ ↦ hf i)
      _ ≤ ∑ _i : I, ENNReal.ofReal A * μ S := Finset.sum_le_sum (fun i _ ↦ hbound i)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        rw [ENNReal.ofReal_mul hN.le]
        congr 2
        simp [N]
  have hstrict : ENNReal.ofReal (N * A) * μ S <
      ENNReal.ofReal (2 * N * A) * μ S := by
    apply (ENNReal.toReal_lt_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin)).mp
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ N * A),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * N * A)]
    exact mul_lt_mul_of_pos_right (by nlinarith) (ENNReal.toReal_pos hμ0 hμfin)
  obtain ⟨x, hx, hxsum⟩ := exists_lt_of_setLIntegral_lt_const μ hS
    (fun x ↦ ∑ i, f i x) (hsum.trans_lt hstrict)
  refine ⟨x, hx, fun i ↦ ?_⟩
  exact (Finset.single_le_sum (fun j _ ↦ bot_le) (Finset.mem_univ i)).trans_lt hxsum
end Rp.Ell
end
end
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace Rp.Ell
theorem finite_rpow_moments_common_point {X I : Type*} [MeasurableSpace X]
    [Fintype I] [Nonempty I] {p C : ℝ} (hp : 0 < p) (hC : 0 < C) :
    ∃ K > 0, ∀ (μ : Measure X) (S : Set X), MeasurableSet S → μ S ≠ 0 → μ S ≠ ∞ →
      ∀ D : ℝ, 0 < D → ∀ v : I → X → ℝ,
      (∀ i, Measurable (v i)) → (∀ i x, x ∈ S → 0 ≤ v i x) →
      (∀ i, (∫⁻ x in S, ENNReal.ofReal (v i x) ^ p ∂μ) ≤
        ENNReal.ofReal (C * D ^ p) * μ S) →
      ∃ x ∈ S, ∀ i, v i x ≤ K * D := by
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  let K := (2 * N * C) ^ p⁻¹
  have hK : 0 < K := Real.rpow_pos_of_pos (by positivity) _
  have hKpow : K ^ p = 2 * N * C := Real.rpow_inv_rpow (by positivity) hp.ne'
  refine ⟨K, hK, ?_⟩
  intro μ S hS hμ0 hμfin D hD v hv hnonneg hbound
  have hf (i : I) : Measurable (fun x ↦ ENNReal.ofReal (v i x) ^ p) := by
    fun_prop
  obtain ⟨x, hx, hpoint⟩ := finite_moments_common_point μ hS hμ0 hμfin
    (fun i x ↦ ENNReal.ofReal (v i x) ^ p) hf (by positivity : 0 < C * D ^ p) hbound
  refine ⟨x, hx, fun i ↦ ?_⟩
  have hi := hpoint i
  rw [ENNReal.ofReal_rpow_of_nonneg (hnonneg i x hx) hp.le] at hi
  have hreal : (v i x) ^ p < 2 * N * (C * D ^ p) := by
    by_contra! hn
    exact (not_le_of_gt hi) (ENNReal.ofReal_le_ofReal hn)
  apply (Real.rpow_le_rpow_iff (hnonneg i x hx) (mul_nonneg hK.le hD.le) hp).mp
  rw [Real.mul_rpow hK.le hD.le, hKpow]
  nlinarith
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
theorem weak_harnack_pair_lower
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : Box ι) (R K s : ℝ), 0 < R → 0 ≤ K →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : Fin 2 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (v : Fin 2 → EuclideanSpace ℝ ι → ℝ),
      (∀ j, ContDiff ℝ 2 (v j)) →
      (∀ j, ∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ v j x) →
      (∀ j, ∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ w,
        lam * ‖w‖ ^ 2 ≤ inner ℝ w (A j x w)) →
      (∀ j, ∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ w,
        inner ℝ w (A j x w) ≤ L * ‖w‖ ^ 2) →
      (∀ j, ∀ x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
        ellipticTrace (A j) (v j) x ≤ 2 * K * lam * Fintype.card ι) →
      (∀ x ∈ euclideanBox B, s ≤ v 0 x + v 1 x) →
      ∃ j : Fin 2, ∀ x ∈ euclideanBox B,
        c * s - K * (8 * (Fintype.card ι : ℝ) * R) ^ 2 ≤ v j x := by
  classical
  obtain ⟨p, H, hp, hH, hh⟩ := uniform_weak_harnack_bounded_source (ι := ι) hlam hL
  obtain ⟨J, hJ, hj⟩ := finite_rpow_moments_common_point
    (X := EuclideanSpace ℝ ι) (I := Fin 2) hp hH
  let c := 1 / (4 * J)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  intro B R K s hR hK hB A v hv hnonneg hlo hhi hLu hsum
  let D := 8 * (Fintype.card ι : ℝ) * R
  let t := c * s - K * D ^ 2
  have hQ : euclideanBox B ⊆ Metric.closedBall (cubeCenter B) D := by
    apply (euclideanBox_subset_closedBall B hR.le hB).trans
    apply Metric.closedBall_subset_closedBall
    dsimp [D]
    nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) hR.le]
  by_cases ht : t ≤ 0
  · exact ⟨0, fun x hx => ht.trans (hnonneg 0 x (hQ hx))⟩
  have htpos : 0 < t := lt_of_not_ge ht
  have hcs : 0 < c * s := by
    have he : 0 ≤ K * D ^ 2 := mul_nonneg hK (sq_nonneg _)
    dsimp only [t] at htpos
    linarith
  have hs : 0 < s := (mul_pos_iff_of_pos_left hc).mp hcs
  by_contra! hn
  have hQ0 : volume (euclideanBox B) ≠ 0 := ne_of_gt
    ((Metric.measure_ball_pos volume (cubeCenter B) hR).trans_le
      (measure_mono (ball_subset_euclideanBox B hB)))
  have hQfin : volume (euclideanBox B) ≠ ∞ := ne_of_lt
    ((measure_mono hQ).trans_lt measure_closedBall_lt_top)
  have hmoment (j : Fin 2) : (∫⁻ x in euclideanBox B, ENNReal.ofReal (v j x) ^ p) ≤
      ENNReal.ofReal (H * (c * s) ^ p) * volume (euclideanBox B) := by
    obtain ⟨x, hx, hvx⟩ := hn j
    have h := hh B R t K hR htpos hK hB (A j) (v j) (hv j)
      (hnonneg j) (hlo j) (hhi j) (hLu j) ⟨x, hx, hvx.le⟩
    have he : t + K * (8 * (Fintype.card ι : ℝ) * R) ^ 2 = c * s := by dsimp [t, D]; ring
    simpa only [he] using h
  obtain ⟨x, hx, hpoint⟩ := hj volume (euclideanBox B) (measurableSet_euclideanBox B)
    hQ0 hQfin (c * s) hcs v (fun j => (hv j).continuous.measurable)
    (fun j x hx => hnonneg j x (hQ hx)) hmoment
  have hzero := hpoint 0
  have hone := hpoint 1
  have he : J * (c * s) = s / 4 := by dsimp [c]; field_simp
  rw [he] at hzero hone
  linarith [hsum x hx]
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
theorem rankOne_signed_pair (u v : E) (a b : ℝ) :
    ((a + b) / 2) • rankOne ℝ (u + v) (u + v) +
      ((a - b) / 2) • rankOne ℝ (u - v) (u - v) =
    a • rankOne ℝ u u + a • rankOne ℝ v v +
      b • rankOne ℝ u v + b • rankOne ℝ v u := by
  ext x
  simp only [add_apply, smul_apply,
    rankOne_apply, inner_add_left, inner_sub_left]
  module
omit [FiniteDimensional ℝ E] in
theorem rankOne_signed_pair_sum (u v : E) :
    rankOne ℝ (u + v) (u + v) + rankOne ℝ (u - v) (u - v) =
      (2 : ℝ) • rankOne ℝ u u + (2 : ℝ) • rankOne ℝ v v := by
  simpa only [add_zero, sub_zero, div_self (by norm_num : (2 : ℝ) ≠ 0),
    one_smul, zero_smul, add_zero] using rankOne_signed_pair u v 2 0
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
omit [FiniteDimensional ℝ E] in
theorem signed_basis_frame_sum {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) :
    (∑ i, rankOne ℝ (b i) (b i)) +
      ∑ i, ∑ j, (rankOne ℝ (b i + b j) (b i + b j) +
        rankOne ℝ (b i - b j) (b i - b j)) =
      (1 + 4 * (Fintype.card I : ℝ)) • ContinuousLinearMap.id ℝ E := by
  simp_rw [rankOne_signed_pair_sum, Finset.sum_add_distrib]
  have hleft : (∑ i : I, ∑ _j : I, (2 : ℝ) • rankOne ℝ (b i) (b i)) =
      (Fintype.card I : ℝ) • ((2 : ℝ) • ∑ i, rankOne ℝ (b i) (b i)) := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Finset.smul_sum]
  have hright : (∑ _i : I, ∑ j : I, (2 : ℝ) • rankOne ℝ (b j) (b j)) =
      (Fintype.card I : ℝ) • ((2 : ℝ) • ∑ j, rankOne ℝ (b j) (b j)) := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Finset.smul_sum]
  rw [hleft, hright, b.sum_rankOne_eq_id]
  module
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
theorem finite_frame_positive_completion
    {B J V : Type*} [Fintype B] [Nonempty B] [Fintype J]
    [AddCommGroup V] [Module ℝ V]
    (v : B → J → V) (P : V) (hframe : ∀ b, ∑ j, v b j = P)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) :
    ∃ δ > 0, ∀ b₀ : B, ∀ a : J → ℝ,
      (∀ j, m ≤ a j ∧ a j ≤ M) →
      ∃ c : B → J → ℝ,
        (∀ b j, δ ≤ c b j ∧ c b j ≤ M) ∧
        (∑ b, ∑ j, c b j • v b j) = ∑ j, a j • v b₀ j := by
  classical
  let N : ℝ := Fintype.card B
  have hN : 1 ≤ N := by
    have hn : 1 ≤ Fintype.card B := Fintype.card_pos
    dsimp [N]
    exact_mod_cast hn
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  let δ := m / (2 * N)
  have hδ : 0 < δ := div_pos hm (by positivity)
  have hδeq : δ * (2 * N) = m := div_mul_cancel₀ _ (by positivity)
  have hδN : δ ≤ δ * N := by nlinarith
  refine ⟨δ, hδ, ?_⟩
  intro b₀ a ha
  let c : B → J → ℝ := fun b j ↦ δ + if b = b₀ then a j - δ * N else 0
  refine ⟨c, ?_, ?_⟩
  · intro b j
    by_cases hb : b = b₀
    · simp only [c, hb, ite_true]
      constructor <;> nlinarith [(ha j).1, (ha j).2]
    · simp only [c, hb, ite_false, add_zero]
      exact ⟨le_rfl, by nlinarith⟩
  · have hs (b : B) : (∑ j, c b j • v b j) =
        δ • P + if b = b₀ then (∑ j, a j • v b₀ j) - (δ * N) • P else 0 := by
      by_cases hb : b = b₀
      · subst b
        simp only [c, ite_true, add_smul, sub_smul, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.smul_sum, hframe]
      · simp only [c, hb, ite_false, add_zero, ← Finset.smul_sum, hframe]
    simp_rw [hs]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Nat.cast_smul_eq_nsmul ℝ]
    change N • (δ • P) + ((∑ j, a j • v b₀ j) - (δ * N) • P) = _
    rw [smul_smul, mul_comm N δ]; abel
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
theorem weighted_deficit_comparison {I : Type*} [Fintype I]
    (a M x y : I → ℝ) {δ C e : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i, δ ≤ a i ∧ a i ≤ C)
    (hx : ∀ i, x i ≤ M i) (hy : ∀ i, y i ≤ M i)
    (hrel : -e ≤ ∑ i, a i * (x i - y i)) (k : I) :
    δ * (M k - x k) ≤ C * (∑ i, (M i - y i)) + e := by
  classical
  have ha0 (i) : 0 ≤ a i := hδ.trans (ha i).1
  have hfirst : δ * (M k - x k) ≤ ∑ i, a i * (M i - x i) := by
    calc
      _ ≤ a k * (M k - x k) :=
        mul_le_mul_of_nonneg_right (ha k).1 (sub_nonneg.mpr (hx k))
      _ ≤ ∑ i, a i * (M i - x i) :=
        Finset.single_le_sum (fun i _ ↦ mul_nonneg (ha0 i) (sub_nonneg.mpr (hx i)))
          (Finset.mem_univ k)
  have hsecond : (∑ i, a i * (M i - y i)) ≤ C * (∑ i, (M i - y i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (ha i).2 (sub_nonneg.mpr (hy i))
  have hid : (∑ i, a i * (M i - x i)) + (∑ i, a i * (x i - y i)) =
      ∑ i, a i * (M i - y i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith
end Rp.Ell
end
end
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace Rp.Ell
theorem oscillation_contraction_of_moments {X I : Type*} [MeasurableSpace X]
    [Fintype I] [Nonempty I] {p H δ C E : ℝ}
    (hp : 0 < p) (hH : 0 < H) (hδ : 0 < δ) (hC : 0 < C) (hE : 0 ≤ E) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ (μ : Measure X) (S : Set X), MeasurableSet S → μ S ≠ 0 → μ S ≠ ∞ →
      ∀ (v : I → X → ℝ) (d : I → ℝ) (r small large : ℝ),
      0 < r → (∀ i, 0 ≤ d i) → (∀ i, Measurable (v i)) →
      (∀ i x, x ∈ S → 0 ≤ v i x) →
      (∀ i, (∫⁻ x in S, ENNReal.ofReal (v i x) ^ p ∂μ) ≤
        ENNReal.ofReal (H * (d i + r) ^ p) * μ S) →
      (∀ y ∈ S, δ * small ≤ C * (∑ i, v i y) + E * r) →
      (∑ i, d i) ≤ large - small → small ≤ θ * large + r := by
  classical
  obtain ⟨K, hK, hpoint⟩ := finite_rpow_moments_common_point (X := X) (I := I) hp hH
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  let A := (C * N * K + E) / δ
  have hA : 0 < A := div_pos (by positivity) hδ
  let θ := A / (1 + A)
  have hθ : 0 < θ := div_pos hA (by positivity)
  have hθ1 : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨θ, hθ, hθ1, ?_⟩
  intro μ S hS hμ0 hμfin v d r small large hr hd hv hnonneg hmom hcomp hdiff
  let D := (∑ i, d i) + r
  have hsumd : 0 ≤ ∑ i, d i := Finset.sum_nonneg (fun i _ ↦ hd i)
  have hD : 0 < D := by dsimp [D]; linarith
  have hrD : r ≤ D := by dsimp [D]; linarith
  have hdi (i : I) : d i + r ≤ D := by
    have h := Finset.single_le_sum (fun j _ ↦ hd j) (Finset.mem_univ i)
    dsimp [D]
    linarith
  have hmomD (i : I) : (∫⁻ x in S, ENNReal.ofReal (v i x) ^ p ∂μ) ≤
      ENNReal.ofReal (H * D ^ p) * μ S := by
    apply (hmom i).trans
    apply mul_le_mul_of_nonneg_right _ zero_le
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith [hd i]) (hdi i) hp.le) hH.le
  obtain ⟨y, hy, hyv⟩ := hpoint μ S hS hμ0 hμfin D hD v hv hnonneg hmomD
  have hvsum : (∑ i, v i y) ≤ N * (K * D) := by
    calc
      _ ≤ ∑ _i : I, K * D := Finset.sum_le_sum (fun i _ ↦ hyv i)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
  have hraw : δ * small ≤ (C * N * K + E) * D := by
    have hc := hcomp y hy
    have hcv := mul_le_mul_of_nonneg_left hvsum hC.le
    have he := mul_le_mul_of_nonneg_left hrD hE
    nlinarith
  have hcontrol : small ≤ A * D := by
    calc
      small ≤ ((C * N * K + E) * D) / δ :=
        (le_div_iff₀ hδ).mpr (by nlinarith [hraw])
      _ = A * D := by dsimp [A]; ring
  have hcontrol' : small ≤ A * (large - small + r) := by
    apply hcontrol.trans
    apply mul_le_mul_of_nonneg_left _ hA.le
    dsimp [D]
    linarith
  have hlast : small ≤ θ * (large + r) := by
    dsimp [θ]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < 1 + A)).mpr
    nlinarith
  apply hlast.trans
  nlinarith [mul_le_mul_of_nonneg_right hθ1.le hr.le]
end Rp.Ell
end
end
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace Rp.Ell
variable {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J] [Nonempty J]
theorem cube_oscillation_contraction {lam L δ C F : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hδ : 0 < δ) (hC : 0 < C) (hF : 0 ≤ F) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ (B : Box ι) (R K : ℝ), 0 < R → 0 ≤ K →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (w : J → EuclideanSpace ℝ ι → ℝ) (M m Msmall msmall : J → ℝ),
      (∀ j, ContDiff ℝ 2 (w j)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ z,
        lam * ‖z‖ ^ 2 ≤ inner ℝ z (A x z)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ z,
        inner ℝ z (A x z) ≤ L * ‖z‖ ^ 2) →
      (∀ j x, x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R) →
        m j ≤ w j x ∧ w j x ≤ M j) →
      (∀ j x, x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R) →
        -(2 * K * lam * Fintype.card ι) ≤ ellipticTrace A (w j) x) →
      (∀ j, m j ≤ msmall j ∧ msmall j ≤ Msmall j ∧ Msmall j ≤ M j) →
      (∀ j, ∃ x ∈ euclideanBox B, w j x = Msmall j) →
      (∀ j, ∃ x ∈ euclideanBox B, w j x = msmall j) →
      (∀ x ∈ euclideanBox B, ∀ y ∈ euclideanBox B,
        ∃ a : J → ℝ, (∀ j, δ ≤ a j ∧ a j ≤ C) ∧
          -(F * R) ≤ ∑ j, a j * (w j x - w j y)) →
      (∑ j, (Msmall j - msmall j)) ≤ θ * (∑ j, (M j - m j)) +
        (R + K * (8 * (Fintype.card ι : ℝ) * R) ^ 2) := by
  classical
  obtain ⟨p, H, hp, hH, hh⟩ := uniform_weak_harnack_bounded_source (ι := ι) hlam hL
  let N : ℝ := Fintype.card J
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  obtain ⟨θ, hθ, hθ1, hosc⟩ := oscillation_contraction_of_moments
    (X := EuclideanSpace ℝ ι) (I := J) hp hH hδ (mul_pos hN hC) (mul_nonneg hN.le hF)
  refine ⟨θ, hθ, hθ1, ?_⟩
  intro B R K hR hK hB A w M m Msmall msmall hw hlo hhi houter hsource hlevels hmax hmin hrel
  let r := R + K * (8 * (Fintype.card ι : ℝ) * R) ^ 2
  let d : J → ℝ := fun j ↦ M j - Msmall j
  let v : J → EuclideanSpace ℝ ι → ℝ := fun j x ↦ M j - w j x
  have hr : 0 < r := by dsimp [r]; positivity
  have hRr : R ≤ r := by dsimp [r]; nlinarith [mul_nonneg hK (sq_nonneg (8 * (Fintype.card ι : ℝ) * R))]
  have hd (j : J) : 0 ≤ d j := sub_nonneg.mpr (hlevels j).2.2
  have hQ : euclideanBox B ⊆ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R) := by
    apply (euclideanBox_subset_closedBall B hR.le hB).trans
    apply Metric.closedBall_subset_closedBall
    nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) hR.le]
  have hQ0 : volume (euclideanBox B) ≠ 0 := ne_of_gt
    ((Metric.measure_ball_pos volume (cubeCenter B) hR).trans_le
      (measure_mono (ball_subset_euclideanBox B hB)))
  have hQfin : volume (euclideanBox B) ≠ ∞ := ne_of_lt
    ((measure_mono hQ).trans_lt measure_closedBall_lt_top)
  have hv (j : J) : ContDiff ℝ 2 (v j) := contDiff_const.sub (hw j)
  have hvnonneg (j : J) (x) (hx : x ∈ euclideanBox B) : 0 ≤ v j x :=
    sub_nonneg.mpr (houter j x (hQ hx)).2
  have hmom (j : J) : (∫⁻ x in euclideanBox B, ENNReal.ofReal (v j x) ^ p) ≤
      ENNReal.ofReal (H * (d j + r) ^ p) * volume (euclideanBox B) := by
    have ht : 0 < d j + R := add_pos_of_nonneg_of_pos (hd j) hR
    have hpoint : ∃ x ∈ euclideanBox B, v j x ≤ d j + R := by
      obtain ⟨x, hx, hxw⟩ := hmax j
      refine ⟨x, hx, ?_⟩
      dsimp [v, d]
      rw [hxw]
      linarith
    have hs := hh B R (d j + R) K hR ht hK hB A (v j) (hv j)
      (fun x hx ↦ sub_nonneg.mpr (houter j x hx).2) hlo hhi (by
        intro x hx
        change ellipticTrace A (fun y ↦ M j - w j y) x ≤ _
        rw [ellipticTrace_const_sub A (hw j)]
        linarith [hsource j x hx]) hpoint
    simpa only [r, add_assoc] using hs
  have hcomp (y) (hy : y ∈ euclideanBox B) :
      δ * (∑ j, (Msmall j - msmall j)) ≤ (N * C) * (∑ j, v j y) + (N * F) * r := by
    have hk (j : J) : δ * (Msmall j - msmall j) ≤ C * (∑ i, v i y) + F * R := by
      obtain ⟨x, hx, hxw⟩ := hmin j
      obtain ⟨a, ha, har⟩ := hrel x hx y hy
      have hc := weighted_deficit_comparison a M (fun i ↦ w i x) (fun i ↦ w i y)
        hδ.le ha (fun i ↦ (houter i x (hQ hx)).2) (fun i ↦ (houter i y (hQ hy)).2) har j
      rw [hxw] at hc
      apply le_trans _ hc
      exact mul_le_mul_of_nonneg_left (by linarith [(hlevels j).2.2]) hδ.le
    calc
      _ = ∑ j, δ * (Msmall j - msmall j) := Finset.mul_sum _ _ _
      _ ≤ ∑ _j : J, (C * (∑ i, v i y) + F * R) := Finset.sum_le_sum (fun j _ ↦ hk j)
      _ = (N * C) * (∑ i, v i y) + (N * F) * R := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp [N]
        ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hRr (mul_nonneg hN.le hF))
  have hdiff : (∑ j, d j) ≤ (∑ j, (M j - m j)) - ∑ j, (Msmall j - msmall j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    dsimp [d]
    linarith [(hlevels j).1]
  exact hosc volume (euclideanBox B) (measurableSet_euclideanBox B) hQ0 hQfin v d r
    (∑ j, (Msmall j - msmall j)) (∑ j, (M j - m j)) hr hd
    (fun j ↦ (hv j).continuous.measurable) hvnonneg hmom hcomp hdiff
end Rp.Ell
end
end
section
open Set Metric
noncomputable section
namespace Rp.Ell
variable {E : Type*} [MetricSpace E] [ProperSpace E]
public def ballUpper (w : E → ℝ) (z : E) (r : ℝ) : ℝ := sSup (w '' closedBall z r)
public def ballLower (w : E → ℝ) (z : E) (r : ℝ) : ℝ := sInf (w '' closedBall z r)
theorem ballLower_le_le_ballUpper {w : E → ℝ} (hw : Continuous w)
    {z x : E} {r : ℝ} (hx : x ∈ closedBall z r) :
    ballLower w z r ≤ w x ∧ w x ≤ ballUpper w z r := by
  exact ⟨csInf_le ((isCompact_closedBall z r).bddBelow_image hw.continuousOn)
      (mem_image_of_mem w hx),
    le_csSup ((isCompact_closedBall z r).bddAbove_image hw.continuousOn)
      (mem_image_of_mem w hx)⟩
theorem exists_ballUpper {w : E → ℝ} (hw : Continuous w) (z : E) {r : ℝ}
    (hr : 0 ≤ r) : ∃ x ∈ closedBall z r, w x = ballUpper w z r := by
  have hne : (closedBall z r).Nonempty := ⟨z, by simp [hr]⟩
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall z r).exists_isMaxOn hne hw.continuousOn
  refine ⟨x, hx, le_antisymm (ballLower_le_le_ballUpper hw hx).2 ?_⟩
  apply csSup_le (hne.image w)
  rintro a ⟨y, hy, rfl⟩
  exact hmax hy
theorem exists_ballLower {w : E → ℝ} (hw : Continuous w) (z : E) {r : ℝ}
    (hr : 0 ≤ r) : ∃ x ∈ closedBall z r, w x = ballLower w z r := by
  have hne : (closedBall z r).Nonempty := ⟨z, by simp [hr]⟩
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall z r).exists_isMinOn hne hw.continuousOn
  refine ⟨x, hx, le_antisymm ?_ (ballLower_le_le_ballUpper hw hx).1⟩
  apply le_csInf (hne.image w)
  rintro a ⟨y, hy, rfl⟩
  exact hmin hy
theorem ball_extrema_mono {w : E → ℝ} (hw : Continuous w) (z : E) {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) :
    ballLower w z s ≤ ballLower w z r ∧ ballUpper w z r ≤ ballUpper w z s := by
  obtain ⟨x, hx, hxw⟩ := exists_ballLower hw z hr
  obtain ⟨y, hy, hyw⟩ := exists_ballUpper hw z hr
  constructor
  · rw [← hxw]
    exact (ballLower_le_le_ballUpper hw (closedBall_subset_closedBall hrs hx)).1
  · rw [← hyw]
    exact (ballLower_le_le_ballUpper hw (closedBall_subset_closedBall hrs hy)).2
public def familyOscillation {J : Type*} [Fintype J] (w : J → E → ℝ) (z : E) (r : ℝ) : ℝ :=
  ∑ j, (ballUpper (w j) z r - ballLower (w j) z r)
theorem familyOscillation_mono {J : Type*} [Fintype J]
    {w : J → E → ℝ} (hw : ∀ j, Continuous (w j)) (z : E) {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) :
    familyOscillation w z r ≤ familyOscillation w z s := by
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨hlo, hhi⟩ := ball_extrema_mono (hw j) z hr hrs
  linarith
theorem abs_sub_le_ball_oscillation {w : E → ℝ} (hw : Continuous w)
    {z x y : E} {r : ℝ} (hx : x ∈ closedBall z r) (hy : y ∈ closedBall z r) :
    |w x - w y| ≤ ballUpper w z r - ballLower w z r := by
  obtain ⟨hxl, hxu⟩ := ballLower_le_le_ballUpper hw hx
  obtain ⟨hyl, hyu⟩ := ballLower_le_le_ballUpper hw hy
  rw [abs_le]
  constructor <;> linarith
theorem familyOscillation_le_of_abs_le {J : Type*} [Fintype J]
    {w : J → E → ℝ} (hw : ∀ j, Continuous (w j)) (z : E) {r W : ℝ}
    (hr : 0 ≤ r) (hbound : ∀ j x, x ∈ closedBall z r → |w j x| ≤ W) :
    familyOscillation w z r ≤ 2 * W * Fintype.card J := by
  calc
    _ ≤ ∑ _j : J, 2 * W := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨x, hx, hxw⟩ := exists_ballUpper (hw j) z hr
      obtain ⟨y, hy, hyw⟩ := exists_ballLower (hw j) z hr
      have hxu := (abs_le.mp (hbound j x hx)).2
      have hyl := (abs_le.mp (hbound j y hy)).1
      rw [← hxw, ← hyw]
      linarith
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
end Rp.Ell
end
end
section
open Set Metric BoxIntegral
noncomputable section
namespace Rp.Ell
variable {ι : Type*} [Fintype ι] [Nonempty ι]
public def centeredCube (z : EuclideanSpace ℝ ι) (r : ℝ) (hr : 0 < r) : Box ι where
  lower i := z i - r
  upper i := z i + r
  lower_lt_upper i := by linarith
omit [Fintype ι] [Nonempty ι] in
theorem centeredCube_width (z : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) (i : ι) :
    (centeredCube z r hr).upper i - (centeredCube z r hr).lower i = 2 * r := by
  dsimp [centeredCube]
  ring
omit [Fintype ι] [Nonempty ι] in
theorem centeredCube_center (z : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) :
    cubeCenter (centeredCube z r hr) = z := by
  ext i
  change (z i - r + (z i + r)) / 2 = z i
  ring
omit [Nonempty ι] in
theorem closedBall_subset_centeredCube (z : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) :
    closedBall z r ⊆ euclideanBox (centeredCube z (2 * r) (by positivity)) := by
  have h := ball_subset_euclideanBox (centeredCube z (2 * r) (by positivity))
    (centeredCube_width z (by positivity))
  rw [centeredCube_center] at h
  exact (closedBall_subset_ball (by linarith : r < 2 * r)).trans h
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace BoxIntegral
theorem half_ball_pair_lower
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ r q C : ℝ, 0 < r ∧ r < 1 ∧ 0 < q ∧ 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (K s : ℝ), 0 ≤ K → 0 ≤ s →
      ∀ (A : Fin 2 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : Fin 2 → EuclideanSpace ℝ ι → ℝ),
      (∀ j, ContDiff ℝ 2 (u j)) →
      (∀ j, ∀ x ∈ closedHalfBall v, 0 ≤ u j x) →
      (∀ j, ∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A j x w)) →
      (∀ j, ∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A j x w) ≤ L * ‖w‖ ^ 2) →
      (∀ j, ∀ x ∈ openHalfBall v,
        ellipticTrace (A j) (u j) x ≤ 2 * K * lam * Fintype.card ι) →
      (∀ x ∈ closedHalfBall v, s * inner ℝ v x ≤ u 0 x + u 1 x) →
      ∃ j : Fin 2, ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
        (q * s - C * K) * inner ℝ v x ≤ u j x := by
  classical
  obtain ⟨c, hc, hpair⟩ := weak_harnack_pair_lower (ι := ι) hlam hL
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  let r : ℝ := 1 / (1024 * (d + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hre : 1024 * (d + 1) * r = 1 := by dsimp [r]; field_simp
  have hrsmall : r ≤ 1 / 1024 := by nlinarith [mul_pos hd hr]
  let H := 32 * d * r
  have hH : 0 < H := by dsimp [H]; positivity
  have hHsmall : H ≤ 1 / 8 := by dsimp [H]; nlinarith
  let a := L * d / (lam * r ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hae : a * (lam * r ^ 2) = L * d := div_mul_cancel₀ _ (by positivity)
  let P := a * (1 / 4) * Real.exp (-a * (1 / 4) ^ 2)
  have hP : 0 < P := by dsimp [P]; positivity
  let q := c / 8 * P
  let C := H ^ 2 * P + 1 / 2
  refine ⟨r, q, C, hr, by linarith, by dsimp [q]; positivity,
    by dsimp [C]; positivity, ?_⟩
  intro v hv K s hK hs A u hu hpos hlo hhi hLu hsum
  let z := (1 / 4 : ℝ) • v
  let B := centeredCube z (4 * r) (by positivity)
  have hz : ‖z‖ = 1 / 4 := by simp [z, norm_smul, hv]
  have hzv : inner ℝ v z = 1 / 4 := by simp [z, real_inner_smul_right, hv]
  have hcenter : cubeCenter B = z := centeredCube_center z (by positivity)
  have hheight (x : EuclideanSpace ℝ ι) (hx : x ∈ Metric.closedBall z H) :
      1 / 8 ≤ inner ℝ v x := by
    have hdist : ‖x - z‖ ≤ H := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hinner := abs_real_inner_le_norm v (x - z)
    rw [hv, one_mul, inner_sub_right, hzv, abs_le] at hinner
    linarith [hinner.1]
  have hnorm (x : EuclideanSpace ℝ ι) (hx : x ∈ Metric.closedBall z H) : ‖x‖ < 1 := by
    have hdist : ‖x - z‖ ≤ H := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hh := norm_add_le (x - z) z
    rw [sub_add_cancel] at hh
    linarith
  have hclosed (x : EuclideanSpace ℝ ι) (hx : x ∈ Metric.closedBall z H) :
      x ∈ closedHalfBall v := ⟨(hnorm x hx).le, (by linarith [hheight x hx])⟩
  have hopen (x : EuclideanSpace ℝ ι) (hx : x ∈ Metric.ball z H) :
      x ∈ openHalfBall v :=
    ⟨hnorm x (Metric.ball_subset_closedBall hx), by linarith [hheight x (Metric.ball_subset_closedBall hx)]⟩
  have hrad : 8 * (Fintype.card ι : ℝ) * (4 * r) = H := by dsimp [H, d]; ring
  have hQ : euclideanBox B ⊆ Metric.closedBall z H := by
    have hh := euclideanBox_subset_closedBall B (by positivity : (0 : ℝ) ≤ 4 * r)
      (centeredCube_width z (by positivity))
    rw [hcenter] at hh
    apply hh.trans
    apply Metric.closedBall_subset_closedBall
    dsimp [H, d]
    nlinarith [mul_pos hd hr]
  obtain ⟨j, hj⟩ := hpair B (4 * r) K (s / 8) (by positivity) hK
    (centeredCube_width z (by positivity)) A u hu
    (fun j x hx => hpos j x (hclosed x (by simpa only [hcenter, hrad] using hx)))
    (fun j x hx => hlo j x (hclosed x (by simpa only [hcenter, hrad] using hx)))
    (fun j x hx => hhi j x (hclosed x (by simpa only [hcenter, hrad] using hx)))
    (fun j x hx => hLu j x (hopen x (by simpa only [hcenter, hrad] using hx)))
    (fun x hx => (by
      have hh := mul_le_mul_of_nonneg_left (hheight x (hQ hx)) hs
      exact (by nlinarith : s / 8 ≤ s * inner ℝ v x).trans (hsum x (hclosed x (hQ hx)))))
  let l := max (c * (s / 8) - K * H ^ 2) 0
  have hl : 0 ≤ l := le_max_right _ _
  have hinner : ∀ x ∈ Metric.closedBall z (2 * r), l ≤ u j x := by
    intro x hx
    have hxQ : x ∈ euclideanBox B := by
      have hh := closedBall_subset_centeredCube z (by positivity : (0 : ℝ) < 2 * r) hx
      convert hh using 1 ; simp only [B]; congr 2 ; ring
    apply max_le
    · simpa only [hrad] using hj x hxQ
    · exact hpos j x (hclosed x (hQ hxQ))
  have hhopf := half_ball_hopf_lower v hv (A j) (hu j) ha.le
    (by norm_num : (0 : ℝ) < 1 / 4) (le_refl _) hr (by linarith)
    hl hK hlam (by simpa only [finrank_euclideanSpace] using (by nlinarith [hae] : L * d ≤ 2 * a * lam * r ^ 2))
    (hpos j) (hlo j) (hhi j)
    (by simpa only [finrank_euclideanSpace] using hLu j) hinner
  refine ⟨j, ?_⟩
  intro x hx ht
  have hcoeff : q * s - C * K ≤ l * a * (1 / 4) * Real.exp (-a * (1 / 4) ^ 2) - 2 * K * (1 / 4) := by
    have hh := mul_le_mul_of_nonneg_right (le_max_left (c * (s / 8) - K * H ^ 2) 0) hP.le
    dsimp only [q, C, l, P] at *
    nlinarith
  exact (mul_le_mul_of_nonneg_right hcoeff ht).trans (hhopf x hx ht)
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
section LinearHeight
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem gradient_linear_height (v : E) : gradient (fun x => inner ℝ v x) = fun _ => v := by
  funext x
  change (toDual ℝ E).symm (fderiv ℝ (toDual ℝ E v) x) = v
  rw [(toDual ℝ E v).fderiv]
  exact (toDual ℝ E).symm_apply_apply v
theorem ellipticTrace_linear_height (A : E → E →L[ℝ] E) (v x : E) :
    ellipticTrace A (fun y => inner ℝ v y) x = 0 := by
  unfold ellipticTrace
  rw [gradient_linear_height]
  simp
theorem ellipticTrace_sub_linear_height (A : E → E →L[ℝ] E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (v : E) (m : ℝ) (x : E) :
    ellipticTrace A (fun y => u y - m * inner ℝ v y) x = ellipticTrace A u x := by
  have hh : ContDiff ℝ 2 (fun y => inner ℝ v y) := (toDual ℝ E v).contDiff
  have he : (fun y => u y - m * inner ℝ v y) = fun y => u y + (-m) • inner ℝ v y := by
    funext y; simp [sub_eq_add_neg]
  rw [he, ellipticTrace_add_smul A hu hh, ellipticTrace_linear_height]
  ring
theorem ellipticTrace_linear_height_sub (A : E → E →L[ℝ] E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (v : E) (m : ℝ) (x : E) :
    ellipticTrace A (fun y => m * inner ℝ v y - u y) x = -ellipticTrace A u x := by
  have hh : ContDiff ℝ 2 (fun y => inner ℝ v y) := (toDual ℝ E v).contDiff
  have hn : ContDiff ℝ 2 (fun y => (0 : ℝ) - u y) := contDiff_const.sub hu
  have he : (fun y => m * inner ℝ v y - u y) = fun y => (0 - u y) + m • inner ℝ v y := by
    funext y; simp only [smul_eq_mul]; ring
  rw [he, ellipticTrace_add_smul A hn hh, ellipticTrace_linear_height,
    ellipticTrace_const_sub A hu]
  ring
end LinearHeight
theorem boundary_slope_contraction
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ r θ C : ℝ, 0 < r ∧ r < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (K m M : ℝ), 0 ≤ K → m ≤ M →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ closedHalfBall v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall v, |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∃ m' M' : ℝ, m ≤ m' ∧ m' ≤ M' ∧ M' ≤ M ∧
        M' - m' ≤ (1 - θ) * (M - m) + C * K ∧
        ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
          m' * inner ℝ v x ≤ u x ∧ u x ≤ M' * inner ℝ v x := by
  classical
  obtain ⟨r, q, C, hr, hr1, hq, hC, hpair⟩ := half_ball_pair_lower (ι := ι) hlam hL
  let θ := min q (1 / 2)
  have ht : 0 < θ := lt_min hq (by norm_num)
  have htq : θ ≤ q := min_le_left _ _
  have ht1 : θ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨r, θ, C, hr, hr1, ht, ht1, hC, ?_⟩
  intro v hv K m M hK hmM A u hu hbound hlo hhi hLu
  let w : Fin 2 → EuclideanSpace ℝ ι → ℝ :=
    ![fun x => u x - m * inner ℝ v x, fun x => M * inner ℝ v x - u x]
  have hh : ContDiff ℝ 2 (fun y => inner ℝ v y) := (toDual ℝ (EuclideanSpace ℝ ι) v).contDiff
  have hw (j : Fin 2) : ContDiff ℝ 2 (w j) := by
    fin_cases j
    · exact hu.sub (contDiff_const.mul hh)
    · exact (contDiff_const.mul hh).sub hu
  have hwpos (j : Fin 2) (x : EuclideanSpace ℝ ι) (hx : x ∈ closedHalfBall v) : 0 ≤ w j x := by
    have hh := hbound x hx
    fin_cases j <;> dsimp [w] <;> linarith
  have hweq (j : Fin 2) (x : EuclideanSpace ℝ ι) (hx : x ∈ openHalfBall v) :
      ellipticTrace A (w j) x ≤ 2 * K * lam * Fintype.card ι := by
    have hh := abs_le.mp (hLu x hx)
    fin_cases j
    · change ellipticTrace A (fun y => u y - m * inner ℝ v y) x ≤ _
      rw [ellipticTrace_sub_linear_height A hu]
      exact hh.2
    · change ellipticTrace A (fun y => M * inner ℝ v y - u y) x ≤ _
      rw [ellipticTrace_linear_height_sub A hu]
      linarith
  obtain ⟨j, hj⟩ := hpair v hv K (M - m) hK (sub_nonneg.mpr hmM)
    (fun _ => A) w hw hwpos (fun _ => hlo) (fun _ => hhi) hweq
    (fun x _ => by dsimp [w]; ring_nf; rfl)
  let δ := max (θ * (M - m) - C * K) 0
  have hd0 : 0 ≤ δ := le_max_right _ _
  have hdW : δ ≤ M - m := by
    apply max_le
    · have hh := mul_le_mul_of_nonneg_right ht1.le (sub_nonneg.mpr hmM)
      nlinarith [mul_nonneg hC.le hK]
    · linarith
  have hdcore : θ * (M - m) - C * K ≤ δ := le_max_left _ _
  have hsmall (x : EuclideanSpace ℝ ι) (hx : ‖x‖ ≤ r) (htx : 0 ≤ inner ℝ v x) :
      x ∈ closedHalfBall v := ⟨hx.trans hr1.le, htx⟩
  have hraise (x : EuclideanSpace ℝ ι) (hx : ‖x‖ ≤ r) (htx : 0 ≤ inner ℝ v x) :
      δ * inner ℝ v x ≤ w j x := by
    by_cases hcore : 0 ≤ θ * (M - m) - C * K
    · have hd : δ = θ * (M - m) - C * K := max_eq_left hcore
      rw [hd]
      apply le_trans _ (hj x hx htx)
      apply mul_le_mul_of_nonneg_right _ htx
      exact sub_le_sub_right (mul_le_mul_of_nonneg_right htq (sub_nonneg.mpr hmM)) _
    · have hd : δ = 0 := max_eq_right (le_of_not_ge hcore)
      rw [hd, zero_mul]
      exact hwpos j x (hsmall x hx htx)
  fin_cases j
  · refine ⟨m + δ, M, by linarith, by linarith, le_refl _, by nlinarith, ?_⟩
    intro x hx htx
    have hb := hbound x (hsmall x hx htx)
    have hh := hraise x hx htx
    dsimp [w] at hh
    constructor <;> nlinarith
  · refine ⟨m, M - δ, le_refl _, by linarith, by linarith, by nlinarith, ?_⟩
    intro x hx htx
    have hb := hbound x (hsmall x hx htx)
    have hh := hraise x hx htx
    dsimp [w] at hh
    constructor <;> nlinarith
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def boundaryQuotientSet (v : E) (u : E → ℝ) (r : ℝ) : Set ℝ :=
  (fun x => u x / inner ℝ v x) '' {x | ‖x‖ ≤ r ∧ 0 < inner ℝ v x}
public def boundarySlopeInf (v : E) (u : E → ℝ) (r : ℝ) : ℝ := sInf (boundaryQuotientSet v u r)
public def boundarySlopeSup (v : E) (u : E → ℝ) (r : ℝ) : ℝ := sSup (boundaryQuotientSet v u r)
public def boundarySlopeOsc (v : E) (u : E → ℝ) (r : ℝ) : ℝ :=
  boundarySlopeSup v u r - boundarySlopeInf v u r
theorem boundaryQuotientSet_nonempty (v : E) (hv : ‖v‖ = 1) (u : E → ℝ)
    {r : ℝ} (hr : 0 < r) : (boundaryQuotientSet v u r).Nonempty := by
  refine ⟨u (r • v) / inner ℝ v (r • v), r • v, ?_, rfl⟩
  constructor
  · simp [norm_smul, hv, abs_of_pos hr]
  · simpa [real_inner_smul_right, hv] using hr
theorem boundaryQuotientSet_mono (v : E) (u : E → ℝ) {r R : ℝ} (hrR : r ≤ R) :
    boundaryQuotientSet v u r ⊆ boundaryQuotientSet v u R := by
  rintro t ⟨x, hx, rfl⟩
  exact ⟨x, ⟨hx.1.trans hrR, hx.2⟩, rfl⟩
theorem boundaryQuotientSet_bounds (v : E) (u : E → ℝ) {r m M : ℝ}
    (hb : ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) :
    ∀ t ∈ boundaryQuotientSet v u r, m ≤ t ∧ t ≤ M := by
  rintro t ⟨x, hx, rfl⟩
  have h := hb x hx.1 hx.2.le
  exact ⟨(le_div_iff₀ hx.2).mpr h.1, (div_le_iff₀ hx.2).mpr h.2⟩
theorem boundarySlope_extrema_bounds (v : E) (hv : ‖v‖ = 1) (u : E → ℝ)
    {r m M : ℝ} (hr : 0 < r)
    (hb : ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) :
    m ≤ boundarySlopeInf v u r ∧ boundarySlopeInf v u r ≤ boundarySlopeSup v u r ∧
      boundarySlopeSup v u r ≤ M := by
  have hne := boundaryQuotientSet_nonempty v hv u hr
  have hs := boundaryQuotientSet_bounds v u hb
  have hbelow : BddBelow (boundaryQuotientSet v u r) := ⟨m, fun t ht => (hs t ht).1⟩
  have habove : BddAbove (boundaryQuotientSet v u r) := ⟨M, fun t ht => (hs t ht).2⟩
  refine ⟨le_csInf hne (fun t ht => (hs t ht).1), ?_, csSup_le hne (fun t ht => (hs t ht).2)⟩
  obtain ⟨t, ht⟩ := hne
  exact (csInf_le hbelow ht).trans (le_csSup habove ht)
theorem boundarySlope_pointwise_bounds (v : E) (u : E → ℝ)
    {r m M : ℝ}
    (hb : ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) :
    ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      boundarySlopeInf v u r * inner ℝ v x ≤ u x ∧
        u x ≤ boundarySlopeSup v u r * inner ℝ v x := by
  have hs := boundaryQuotientSet_bounds v u hb
  have hbelow : BddBelow (boundaryQuotientSet v u r) := ⟨m, fun t ht => (hs t ht).1⟩
  have habove : BddAbove (boundaryQuotientSet v u r) := ⟨M, fun t ht => (hs t ht).2⟩
  intro x hx ht
  obtain he | he := ht.eq_or_lt
  · have hh := hb x hx ht
    simp only [← he, mul_zero] at hh ⊢
    exact hh
  · have hm : u x / inner ℝ v x ∈ boundaryQuotientSet v u r := ⟨x, ⟨hx, he⟩, rfl⟩
    exact ⟨(le_div_iff₀ he).mp (csInf_le hbelow hm), (div_le_iff₀ he).mp (le_csSup habove hm)⟩
theorem boundarySlopeOsc_mono (v : E) (hv : ‖v‖ = 1) (u : E → ℝ)
    {r R m M : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hb : ∀ x, ‖x‖ ≤ R → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) :
    boundarySlopeOsc v u r ≤ boundarySlopeOsc v u R := by
  have hne := boundaryQuotientSet_nonempty v hv u hr
  have hs := boundaryQuotientSet_bounds v u hb
  have hbelow : BddBelow (boundaryQuotientSet v u R) := ⟨m, fun t ht => (hs t ht).1⟩
  have habove : BddAbove (boundaryQuotientSet v u R) := ⟨M, fun t ht => (hs t ht).2⟩
  have hsub := boundaryQuotientSet_mono v u hrR
  have hsup : boundarySlopeSup v u r ≤ boundarySlopeSup v u R :=
    csSup_le hne (fun t ht => le_csSup habove (hsub ht))
  have hinf : boundarySlopeInf v u R ≤ boundarySlopeInf v u r :=
    le_csInf hne (fun t ht => csInf_le hbelow (hsub ht))
  exact sub_le_sub hsup hinf
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
theorem ellipticTrace_slope_rescale
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E → E →L[ℝ] E) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    {R : ℝ} (hR : R ≠ 0) (x : E) :
    ellipticTrace (fun y => A (R • y)) (fun y => R⁻¹ * u (R • y)) x =
      R * ellipticTrace A u (R • x) := by
  have hh : ContDiff ℝ 2 (fun y : E => u (R • y)) := hu.comp (contDiff_id.const_smul R)
  have hs := ellipticTrace_smul (fun y => A (R • y)) hh R⁻¹ x
  simp only [smul_eq_mul] at hs
  rw [hs]
  have he := ellipticTrace_rescalePoint A hu (0 : E) R x
  simp only [rescalePoint, zero_add] at he
  rw [he]
  field_simp
theorem boundary_slope_contraction_scaled
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ ρ θ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (R K m M : ℝ), 0 < R → 0 ≤ K → m ≤ M →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x, ‖x‖ ≤ R → 0 ≤ inner ℝ v x → m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x, ‖x‖ ≤ R → 0 ≤ inner ℝ v x → ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x, ‖x‖ ≤ R → 0 ≤ inner ℝ v x → ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x, ‖x‖ < R → 0 < inner ℝ v x → |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∃ m' M' : ℝ, m ≤ m' ∧ m' ≤ M' ∧ M' ≤ M ∧
        M' - m' ≤ (1 - θ) * (M - m) + C * K * R ∧
        ∀ x, ‖x‖ ≤ ρ * R → 0 ≤ inner ℝ v x →
          m' * inner ℝ v x ≤ u x ∧ u x ≤ M' * inner ℝ v x := by
  obtain ⟨ρ, θ, C, hρ, hρ1, ht, ht1, hC, hstep⟩ := boundary_slope_contraction (ι := ι) hlam hL
  refine ⟨ρ, θ, C, hρ, hρ1, ht, ht1, hC, ?_⟩
  intro v hv R K m M hR hK hmM A u hu hbound hlo hhi hLu
  let ur := fun x : EuclideanSpace ℝ ι => R⁻¹ * u (R • x)
  have hur : ContDiff ℝ 2 ur := contDiff_const.mul (hu.comp (contDiff_id.const_smul R))
  have hnorm (x : EuclideanSpace ℝ ι) : ‖R • x‖ = R * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hheight (x : EuclideanSpace ℝ ι) : inner ℝ v (R • x) = R * inner ℝ v x :=
    real_inner_smul_right _ _ _
  have hclosed (x : EuclideanSpace ℝ ι) (hx : x ∈ closedHalfBall v) :
      ‖R • x‖ ≤ R ∧ 0 ≤ inner ℝ v (R • x) := by
    rw [hnorm, hheight]
    exact ⟨by nlinarith [hx.1], mul_nonneg hR.le hx.2⟩
  obtain ⟨m', M', hml, hmM', hMu, hwidth, hnew⟩ := hstep v hv (K * R) m M
    (mul_nonneg hK hR.le) hmM (fun x => A (R • x)) ur hur
    (fun x hx => by
      have hh := hbound (R • x) (hclosed x hx).1 (hclosed x hx).2
      rw [hheight] at hh
      dsimp [ur]
      constructor
      · have h := mul_le_mul_of_nonneg_left hh.1 (inv_nonneg.mpr hR.le)
        simpa [← mul_assoc, mul_right_comm R⁻¹ m R, hR.ne'] using h
      · have h := mul_le_mul_of_nonneg_left hh.2 (inv_nonneg.mpr hR.le)
        simpa [← mul_assoc, mul_right_comm R⁻¹ M R, hR.ne'] using h)
    (fun x hx => hlo (R • x) (hclosed x hx).1 (hclosed x hx).2)
    (fun x hx => hhi (R • x) (hclosed x hx).1 (hclosed x hx).2)
    (fun x hx => by
      have hh := hLu (R • x) (by rw [hnorm]; nlinarith [hx.1])
        (by rw [hheight]; exact mul_pos hR hx.2)
      rw [ellipticTrace_slope_rescale _ hu hR.ne', abs_mul, abs_of_pos hR]
      nlinarith)
  refine ⟨m', M', hml, hmM', hMu, by nlinarith [hwidth], ?_⟩
  intro x hx htx
  have hy : ‖R⁻¹ • x‖ ≤ ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact (inv_mul_le_iff₀ hR).mpr (by nlinarith)
  have hty : 0 ≤ inner ℝ v (R⁻¹ • x) := by
    rw [real_inner_smul_right]; exact mul_nonneg (inv_nonneg.mpr hR.le) htx
  have hh := hnew (R⁻¹ • x) hy hty
  dsimp [ur] at hh
  simp only [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, real_inner_smul_right] at hh
  constructor
  · have h := mul_le_mul_of_nonneg_left hh.1 hR.le
    simpa [← mul_assoc, hR.ne', mul_comm R m'] using h
  · have h := mul_le_mul_of_nonneg_left hh.2 hR.le
    simpa [← mul_assoc, hR.ne', mul_comm R M'] using h
end Rp.Ell
end
end
section
open Filter
open scoped Topology
noncomputable section
namespace Rp.Ell
theorem exists_oscillation_exponent {ρ θ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hθ1 : θ < 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ max ρ θ < ρ ^ α := by
  have hc : ContinuousAt (fun α : ℝ ↦ ρ ^ α) 0 :=
    Real.continuousAt_const_rpow hρ.ne'
  have he : ∀ᶠ α : ℝ in 𝓝 0, max ρ θ < ρ ^ α :=
    hc.eventually (lt_mem_nhds (by simpa only [Real.rpow_zero] using max_lt hρ1 hθ1))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp he
  let α := min (r / 2) (1 / 2)
  have hα : 0 < α := lt_min (by positivity) (by norm_num)
  refine ⟨α, hα, lt_of_le_of_lt (min_le_right _ _) (by norm_num), hball ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hα]
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
theorem geometric_inhomogeneous_bound {ρ θ q B C : ℝ}
    (hρ : 0 ≤ ρ) (hρq : ρ ≤ q) (hθ : 0 ≤ θ) (hB : 0 ≤ B)
    (hsize : θ * C + B ≤ C * q) (ω : ℕ → ℝ) (hstart : ω 0 ≤ C)
    (hstep : ∀ k, ω (k + 1) ≤ θ * ω k + B * ρ ^ k) :
    ∀ k, ω k ≤ C * q ^ k := by
  intro k
  induction k with
  | zero => simpa using hstart
  | succ k ih =>
      calc
        ω (k + 1) ≤ θ * ω k + B * ρ ^ k := hstep k
        _ ≤ θ * (C * q ^ k) + B * q ^ k := add_le_add
          (mul_le_mul_of_nonneg_left ih hθ)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hρq k) hB)
        _ = (θ * C + B) * q ^ k := by ring
        _ ≤ (C * q) * q ^ k := mul_le_mul_of_nonneg_right hsize (pow_nonneg (hρ.trans hρq) k)
        _ = C * q ^ (k + 1) := by rw [pow_succ]; ring
theorem exists_geometric_radius {ρ r : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ k : ℕ, ρ ^ (k + 1) < r ∧ r ≤ ρ ^ k := by
  have ht : Tendsto (fun k : ℕ ↦ ρ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1
  have hex : ∃ k : ℕ, ρ ^ k < r := (ht.eventually (gt_mem_nhds hr)).exists
  have hn : Nat.find hex ≠ 0 := by
    intro hn
    have hs := Nat.find_spec hex
    rw [hn, pow_zero] at hs
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨k, ?_, ?_⟩
  · simpa only [hk, Nat.succ_eq_add_one] using Nat.find_spec hex
  · exact le_of_not_gt (Nat.find_min hex (by omega))
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
theorem holder_decay_of_oscillation_contraction {ρ θ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hθ : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∃ C > 0, ∀ ω : ℝ → ℝ, ω 1 ≤ A →
        (∀ r s, 0 < r → r ≤ s → s ≤ 1 → ω r ≤ ω s) →
        (∀ r, 0 < r → r ≤ 1 → ω (ρ * r) ≤ θ * ω r + B * r) →
        ∀ r, 0 < r → r ≤ 1 → ω r ≤ C * r ^ α := by
  obtain ⟨α, hα, hα1, hgap⟩ := exists_oscillation_exponent hρ hρ1 hθ1
  let q := ρ ^ α
  have hq : 0 < q := Real.rpow_pos_of_pos hρ _
  have hρq : ρ ≤ q := (le_max_left _ _).trans hgap.le
  have hθq : θ < q := (le_max_right _ _).trans_lt hgap
  refine ⟨α, hα, hα1, ?_⟩
  intro A B hA hB
  let D := A + B / (q - θ) + 1
  have hdiv : 0 ≤ B / (q - θ) := div_nonneg hB (sub_nonneg.mpr hθq.le)
  have hD : 0 < D := by dsimp [D]; linarith
  have hAD : A ≤ D := by dsimp [D]; linarith
  have hBD : B ≤ D * (q - θ) := (div_le_iff₀ (sub_pos.mpr hθq)).mp (by
    dsimp [D]
    linarith)
  have hsize : θ * D + B ≤ D * q := by nlinarith
  refine ⟨D / q, div_pos hD hq, ?_⟩
  intro ω hstart hmono hstep
  have hseq : ∀ k : ℕ, ω (ρ ^ k) ≤ D * q ^ k := by
    apply geometric_inhomogeneous_bound hρ.le hρq hθ hB hsize
      (fun k ↦ ω (ρ ^ k))
    · simpa using hstart.trans hAD
    · intro k
      have hs := hstep (ρ ^ k) (pow_pos hρ k) (pow_le_one₀ hρ.le hρ1.le)
      simpa only [pow_succ, mul_comm (ρ ^ k) ρ] using hs
  have hpowers (k : ℕ) : (ρ ^ k) ^ α = q ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Real.mul_rpow (pow_nonneg hρ.le k) hρ.le, ih, pow_succ]
  intro r hr hr1
  obtain ⟨k, hklo, hkhi⟩ := exists_geometric_radius hρ hρ1 hr hr1
  have hpow : q ^ k * q ≤ r ^ α := by
    have h := Real.rpow_le_rpow (pow_nonneg hρ.le (k + 1)) hklo.le hα.le
    rwa [hpowers, pow_succ] at h
  calc
    ω r ≤ ω (ρ ^ k) := hmono r (ρ ^ k) hr hkhi (pow_le_one₀ hρ.le hρ1.le)
    _ ≤ D * q ^ k := hseq k
    _ ≤ D * (r ^ α / q) := mul_le_mul_of_nonneg_left ((le_div_iff₀ hq).mpr hpow) hD.le
    _ = (D / q) * r ^ α := by ring
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
theorem boundary_quotient_holder_oscillation
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ closedHalfBall v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall v, |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ r : ℝ, 0 < r → r ≤ 1 → boundarySlopeOsc v u r ≤ C * r ^ α := by
  obtain ⟨ρ, θ, D, hρ, hρ1, ht, ht1, hD, hstep⟩ := boundary_slope_contraction_scaled (ι := ι) hlam hL
  obtain ⟨α, hα, hα1, hholder⟩ := holder_decay_of_oscillation_contraction hρ hρ1
    (by linarith : 0 ≤ 1 - θ) (by linarith : 1 - θ < 1)
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hmM hK
  obtain ⟨C, hC, hCbound⟩ := hholder (M - m) (D * K) (sub_nonneg.mpr hmM) (mul_nonneg hD.le hK)
  refine ⟨C, hC, ?_⟩
  intro v hv A u hu hbound hlo hhi hLu
  have hb (r : ℝ) (hr1 : r ≤ 1) : ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x :=
    fun x hx htx => hbound x ⟨hx.trans hr1, htx⟩
  apply hCbound (boundarySlopeOsc v u)
  · have hh := boundarySlope_extrema_bounds v hv u (by norm_num : (0 : ℝ) < 1) (hb 1 le_rfl)
    dsimp [boundarySlopeOsc]
    linarith [hh.1, hh.2.2]
  · intro r s hr hrs hs1
    exact boundarySlopeOsc_mono v hv u hr hrs (hb s hs1)
  · intro r hr hr1
    have hext := boundarySlope_extrema_bounds v hv u hr (hb r hr1)
    obtain ⟨m', M', _, _, _, hwidth, hnew⟩ := hstep v hv r K
      (boundarySlopeInf v u r) (boundarySlopeSup v u r) hr hK hext.2.1 A u hu
      (boundarySlope_pointwise_bounds v u (hb r hr1))
      (fun x hx ht => hlo x ⟨hx.trans hr1, ht⟩)
      (fun x hx ht => hhi x ⟨hx.trans hr1, ht⟩)
      (fun x hx ht => hLu x ⟨hx.trans_le hr1, ht⟩)
    have hext' := boundarySlope_extrema_bounds v hv u (mul_pos hρ hr) hnew
    dsimp [boundarySlopeOsc] at *
    nlinarith [hext'.1, hext'.2.2]
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter InnerProductSpace
open scoped Topology
theorem boundary_normal_derivative_between
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (hv : ‖v‖ = 1) (u : E → ℝ) (hu : DifferentiableAt ℝ u 0)
    {r m M : ℝ} (hr : 0 < r)
    (hb : ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) :
    boundarySlopeInf v u r ≤ fderiv ℝ u 0 v ∧ fderiv ℝ u 0 v ≤ boundarySlopeSup v u r := by
  have hb0 := hb 0 (by simpa using hr.le) (by simp)
  simp only [inner_zero_right, mul_zero] at hb0
  have hu0 : u 0 = 0 := le_antisymm hb0.2 hb0.1
  have hd : HasDerivAt (fun t : ℝ => u (t • v)) (fderiv ℝ u 0 v) 0 := by
    have hf : HasFDerivAt u (fderiv ℝ u 0) (id (0 : ℝ) • v) := by simpa using hu.hasFDerivAt
    simpa using! hf.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hlim : Tendsto (fun t : ℝ => u (t • v) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ u 0 v)) := by
    simpa [hu0, smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      u (t • v) / t ∈ Icc (boundarySlopeInf v u r) (boundarySlopeSup v u r) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with t ht htr
    have ht0 : 0 < t := ht
    have hn : ‖t • v‖ ≤ r := by simp [norm_smul, hv, abs_of_pos ht0]; exact htr.le
    have hh : inner ℝ v (t • v) = t := by simp [real_inner_smul_right, hv]
    have hpoint := boundarySlope_pointwise_bounds v u hb (t • v) hn (by rw [hh]; exact ht0.le)
    rw [hh] at hpoint
    exact ⟨(le_div_iff₀ ht0).mpr hpoint.1, (div_le_iff₀ ht0).mpr hpoint.2⟩
  exact isClosed_Icc.mem_of_tendsto hlim hev
theorem boundary_first_order_holder
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ closedHalfBall v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall v, |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
        |u x - (fderiv ℝ u 0 v) * inner ℝ v x| ≤ C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_quotient_holder_oscillation (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hmM hK
  obtain ⟨C, hC, hCbound⟩ := hholder m M K hmM hK
  refine ⟨C, hC, ?_⟩
  intro v hv A u hu hbound hlo hhi hLu r hr hr1 x hx ht
  have hb : ∀ y, ‖y‖ ≤ r → 0 ≤ inner ℝ v y →
      m * inner ℝ v y ≤ u y ∧ u y ≤ M * inner ℝ v y :=
    fun y hy hty => hbound y ⟨hy.trans hr1, hty⟩
  have hpoint := boundarySlope_pointwise_bounds v u hb x hx ht
  have hderiv := boundary_normal_derivative_between v hv u
    (hu.differentiable (by norm_num) 0) hr hb
  have hlow := mul_le_mul_of_nonneg_right hderiv.1 ht
  have hhigh := mul_le_mul_of_nonneg_right hderiv.2 ht
  have herror : |u x - (fderiv ℝ u 0 v) * inner ℝ v x| ≤
      boundarySlopeOsc v u r * inner ℝ v x := by
    rw [abs_le]
    dsimp [boundarySlopeOsc]
    constructor <;> nlinarith [hpoint.1, hpoint.2]
  exact herror.trans (mul_le_mul_of_nonneg_right (hCbound v hv A u hu hbound hlo hhi hLu r hr hr1) ht)
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem ellipticTrace_slope_rescale_center (A : E → E →L[ℝ] E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (z : E) {R : ℝ} (hR : R ≠ 0) (x : E) :
    ellipticTrace (fun y => A (z + R • y)) (fun y => R⁻¹ * u (z + R • y)) x =
      R * ellipticTrace A u (z + R • x) := by
  have hh : ContDiff ℝ 2 (fun y : E => u (z + R • y)) :=
    hu.comp (contDiff_const.add (contDiff_id.const_smul R))
  have hs := ellipticTrace_smul (fun y => A (z + R • y)) hh R⁻¹ x
  simp only [smul_eq_mul] at hs
  rw [hs]
  have he := ellipticTrace_rescalePoint A hu z R x
  change ellipticTrace (fun y => A (z + R • y)) (fun y => u (z + R • y)) x = _ at he
  rw [he]
  change R⁻¹ * (R ^ 2 * ellipticTrace A u (z + R • x)) = _
  field_simp
omit [FiniteDimensional ℝ E] in
theorem fderiv_slope_rescale_center {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (z : E) {R : ℝ} (hR : R ≠ 0) (x w : E) :
    fderiv ℝ (fun y => R⁻¹ * u (z + R • y)) x w = fderiv ℝ u (z + R • x) w := by
  have hd := (((hu.differentiable (by norm_num) (z + R • x)).hasFDerivAt.comp x
    (hasFDerivAt_rescalePoint z R x)).const_smul R⁻¹).fderiv
  change fderiv ℝ (fun y => R⁻¹ * u (z + R • y)) x = _ at hd
  rw [hd]
  simp [smul_smul, hR]
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
theorem boundary_centered_first_order_holder
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ closedHalfBall v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall v, |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ z, ‖z‖ ≤ 1 / 4 → inner ℝ v z = 0 →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x - z‖ ≤ r / 2 → 0 ≤ inner ℝ v x →
        |u x - (fderiv ℝ u z v) * inner ℝ v x| ≤ C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_first_order_holder (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hmM hK
  obtain ⟨C, hC, hCbound⟩ := hholder m M K hmM hK
  refine ⟨C, hC, ?_⟩
  intro v hv A u hu hbound hlo hhi hLu z hz hzv
  let w := fun y => (1 / 2 : ℝ)⁻¹ * u (z + (1 / 2 : ℝ) • y)
  let Az := fun y => A (z + (1 / 2 : ℝ) • y)
  have hw : ContDiff ℝ 2 w :=
    contDiff_const.mul (hu.comp (contDiff_const.add (contDiff_id.const_smul _)))
  have hh (y : EuclideanSpace ℝ ι) : inner ℝ v (z + (1 / 2 : ℝ) • y) = inner ℝ v y / 2 := by
    rw [inner_add_right, hzv, real_inner_smul_right]; ring
  have hn (y : EuclideanSpace ℝ ι) (hy : ‖y‖ ≤ 1) : ‖z + (1 / 2 : ℝ) • y‖ < 1 := by
    have hb := norm_add_le z ((1 / 2 : ℝ) • y)
    rw [norm_smul] at hb
    norm_num at hb
    linarith
  have hclosed (y : EuclideanSpace ℝ ι) (hy : y ∈ closedHalfBall v) :
      z + (1 / 2 : ℝ) • y ∈ closedHalfBall v :=
    ⟨(hn y hy.1).le, by rw [hh]; exact div_nonneg hy.2 (by norm_num)⟩
  have hopen (y : EuclideanSpace ℝ ι) (hy : y ∈ openHalfBall v) :
      z + (1 / 2 : ℝ) • y ∈ openHalfBall v :=
    ⟨hn y hy.1.le, by rw [hh]; exact div_pos hy.2 (by norm_num)⟩
  have hwb (y : EuclideanSpace ℝ ι) (hy : y ∈ closedHalfBall v) :
      m * inner ℝ v y ≤ w y ∧ w y ≤ M * inner ℝ v y := by
    have hb := hbound _ (hclosed y hy)
    rw [hh] at hb
    dsimp [w]
    norm_num
    constructor <;> nlinarith [hb.1, hb.2]
  have hwL (y : EuclideanSpace ℝ ι) (hy : y ∈ openHalfBall v) :
      |ellipticTrace Az w y| ≤ 2 * K * lam * Fintype.card ι := by
    have ht := ellipticTrace_slope_rescale_center A hu z (by norm_num : (1 / 2 : ℝ) ≠ 0) y
    change ellipticTrace Az w y = _ at ht
    rw [ht, abs_mul]
    norm_num
    have hb := hLu _ (hopen y hy)
    nlinarith [abs_nonneg (ellipticTrace A u (z + (1 / 2 : ℝ) • y))]
  have hD : fderiv ℝ w 0 v = fderiv ℝ u z v := by
    simpa only [smul_zero, add_zero] using
      fderiv_slope_rescale_center hu z (by norm_num : (1 / 2 : ℝ) ≠ 0) 0 v
  have hresult := hCbound v hv Az w hw hwb
    (fun y hy => hlo _ (hclosed y hy)) (fun y hy => hhi _ (hclosed y hy)) hwL
  intro r hr hr1 x hx htx
  let y := (2 : ℝ) • (x - z)
  have hyn : ‖y‖ ≤ r := by dsimp [y]; rw [norm_smul]; norm_num; linarith
  have hyh : inner ℝ v y = 2 * inner ℝ v x := by
    dsimp [y]; rw [real_inner_smul_right, inner_sub_right, hzv]; ring
  have hypos : 0 ≤ inner ℝ v y := by rw [hyh]; positivity
  have hypoint : z + (1 / 2 : ℝ) • y = x := by dsimp [y]; module
  have hb := hresult r hr hr1 y hyn hypos
  rw [hD, hyh] at hb
  dsimp [w] at hb
  rw [hypoint] at hb
  norm_num at hb
  have he : 2 * u x - (fderiv ℝ u z) v * (2 * inner ℝ v x) =
      2 * (u x - (fderiv ℝ u z) v * inner ℝ v x) := by ring
  rw [he, abs_mul] at hb
  norm_num at hb
  nlinarith
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
theorem boundary_normal_holder
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ closedHalfBall v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall v, |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |fderiv ℝ u z v - fderiv ℝ u z' v| ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_centered_first_order_holder (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hmM hK
  obtain ⟨C, hC, hCbound⟩ := hholder m M K hmM hK
  refine ⟨2 * C * (4 : ℝ) ^ α, by positivity, ?_⟩
  intro v hv A u hu hbound hlo hhi hLu z z' hz hz' hvz hvz'
  by_cases he : z = z'
  · subst z'
    simp [Real.zero_rpow hα.ne']
  let d := ‖z - z'‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hdsmall : d ≤ 1 / 4 := (norm_sub_le z z').trans (by linarith)
  let x := z + d • v
  have hheight : inner ℝ v x = d := by simp [x, inner_add_right, hvz, real_inner_smul_right, hv]
  have hnorm : ‖x - z‖ ≤ (4 * d) / 2 := by
    have heq : x - z = d • v := by dsimp [x]; abel
    rw [heq, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hd]
    linarith
  have hnorm' : ‖x - z'‖ ≤ (4 * d) / 2 := by
    have heq : x - z' = (z - z') + d • v := by dsimp [x]; abel
    rw [heq]
    have hn := norm_add_le (z - z') (d • v)
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hd] at hn
    dsimp [d] at *
    linarith
  have hfirst := hCbound v hv A u hu hbound hlo hhi hLu z (by linarith) hvz
    (4 * d) (by positivity) (by linarith) x hnorm (by rw [hheight]; exact hd.le)
  have hsecond := hCbound v hv A u hu hbound hlo hhi hLu z' (by linarith) hvz'
    (4 * d) (by positivity) (by linarith) x hnorm' (by rw [hheight]; exact hd.le)
  rw [hheight] at hfirst hsecond
  have htriangle := abs_sub_le (u x - fderiv ℝ u z' v * d) 0 (u x - fderiv ℝ u z v * d)
  have hid : (u x - fderiv ℝ u z' v * d) - (u x - fderiv ℝ u z v * d) =
      (fderiv ℝ u z v - fderiv ℝ u z' v) * d := by ring
  rw [hid, abs_mul, abs_of_pos hd] at htriangle
  simp only [sub_zero, zero_sub, abs_neg] at htriangle
  have hdiv : |fderiv ℝ u z v - fderiv ℝ u z' v| ≤ 2 * C * (4 * d) ^ α := by
    apply (mul_le_mul_iff_left₀ hd).mp
    nlinarith
  calc
    |fderiv ℝ u z v - fderiv ℝ u z' v| ≤ 2 * C * (4 * d) ^ α := hdiv
    _ = (2 * C * (4 : ℝ) ^ α) * ‖z - z'‖ ^ α := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hd.le]
      dsimp [d]
      ring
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
theorem boundary_normal_holder_local
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ),
      (∀ x ∈ closedHalfBall v, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ closedHalfBall v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall v, |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |fderiv ℝ u z v - fderiv ℝ u z' v| ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hbound⟩ := boundary_normal_holder (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hm hK
  obtain ⟨C, hC, hbound⟩ := hbound m M K hm hK
  refine ⟨C, hC, ?_⟩
  intro v hv A u hu hb hlo hhi hLu z z' hz hz' hvz hvz'
  have hc : IsCompact (closedHalfBall v) := by
    have he : closedHalfBall v = Metric.closedBall 0 1 ∩ {x | 0 ≤ inner ℝ v x} := by
      ext x
      simp [closedHalfBall, Metric.mem_closedBall, dist_zero_right]
    rw [he]
    exact (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const (continuous_const.inner continuous_id))
  obtain ⟨g, hg, hgu⟩ := exists_contDiff_extension_near_compact hc hu
  have hzmem : z ∈ closedHalfBall v := ⟨by linarith, by simp [hvz]⟩
  have hzmem' : z' ∈ closedHalfBall v := ⟨by linarith, by simp [hvz']⟩
  rw [← (hgu z hzmem).fderiv_eq (𝕜 := ℝ), ← (hgu z' hzmem').fderiv_eq (𝕜 := ℝ)]
  apply hbound v hv A g hg _ hlo hhi _ z z' hz hz' hvz hvz'
  · intro x hx
    rw [(hgu x hx).eq_of_nhds]
    exact hb x hx
  · intro x hx
    rw [ellipticTrace_congr_germ A (hgu x ⟨hx.1.le, hx.2.le⟩)]
    exact hLu x hx
end Rp.Ell
end
end
section
open Set Filter
open scoped Matrix ComplexOrder Topology
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem mooreDet_sq_eq_complexify_det_of_posSemidef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Rp.Quat.Q) (hA : (Rp.Moore.complexify A).PosSemidef) :
    Rp.Moore.mooreDet n A ^ 2 = (Rp.Moore.complexify A).det.re := by
  have hline : Continuous (fun t : ℝ ↦ A + t • (1 : Matrix (Fin n) (Fin n) Rp.Quat.Q)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hleft : Continuous (fun t : ℝ ↦ Rp.Moore.mooreDet n (A + t • 1) ^ 2) :=
    ((Rp.Moore.continuous_mooreDet n).comp hline).pow 2
  have hright : Continuous (fun t : ℝ ↦ (Rp.Moore.complexify (A + t • 1)).det.re) := by
    apply Complex.continuous_re.comp
    apply Continuous.matrix_det
    simp only [Rp.Moore.complexify_add, Rp.Moore.complexify_real_smul, Rp.Moore.complexify_one]
    fun_prop
  have hclosed := isClosed_eq hleft hright
  have hsub : Ioi (0 : ℝ) ⊆ {t | Rp.Moore.mooreDet n (A + t • 1) ^ 2 = (Rp.Moore.complexify (A + t • 1)).det.re} := by
    intro t ht
    exact Rp.Moore.mooreDet_sq_eq_complexify_det_of_posDef _ (Rp.Moore.complexify_add_pos_identity A hA ht)
  have hzero : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp
  have heq : Rp.Moore.mooreDet n (A + (0 : ℝ) • 1) ^ 2 = (Rp.Moore.complexify (A + (0 : ℝ) • 1)).det.re :=
    closure_minimal hsub hclosed hzero
  simpa only [zero_smul, add_zero] using heq
theorem complex_posDef_of_posSemidef_det_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (hdet : 0 < A.det.re) : A.PosDef := by
  have hd : A.det.re = ∏ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    rfl
  rw [hd] at hdet
  apply hA.isHermitian.posDef_iff_eigenvalues_pos.mpr
  intro i
  have hi : hA.isHermitian.eigenvalues i ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hdet.ne') i (Finset.mem_univ i)
  exact lt_of_le_of_ne (hA.eigenvalues_nonneg i) hi.symm
theorem complexify_posDef_of_posSemidef_mooreDet_pos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Rp.Quat.Q) (hA : (Rp.Moore.complexify A).PosSemidef)
    (hdet : 0 < Rp.Moore.mooreDet n A) : (Rp.Moore.complexify A).PosDef := by
  apply complex_posDef_of_posSemidef_det_pos _ hA
  rw [← mooreDet_sq_eq_complexify_det_of_posSemidef A hA]
  positivity
end Rp.Dir
end
end
section
open Set Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem exists_compact_norm_bound {X V : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup V] {f : X → V} (hf : Continuous f)
    {K : Set X} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf.norm.continuousOn
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro x hx
  exact (hC (mem_image_of_mem _ hx)).trans (by linarith [le_max_left C 0])
end Rp.Dir
end
end
section
open scoped Matrix
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
public def normalShearRow {n : ℕ} (ν : Fin n → Q) (k : Fin n) : Fin n → Q :=
  fun j ↦ if j = k then 0 else star (ν j)
public def normalShearNilpotent {n : ℕ} (ν : Fin n → Q) (k : Fin n) : Matrix (Fin n) (Fin n) Q :=
  Matrix.vecMulVec (Pi.single k 1) (normalShearRow ν k)
theorem normalShearNilpotent_sq {n : ℕ} (ν : Fin n → Q) (k : Fin n) :
    normalShearNilpotent ν k * normalShearNilpotent ν k = 0 := by
  apply Matrix.ext
  intro i j
  by_cases hi : i = k
  · subst i
    simp [normalShearNilpotent, normalShearRow, Matrix.mul_apply, Matrix.vecMulVec,
      Pi.single_apply, mul_ite, ite_mul]
  · simp [normalShearNilpotent, Matrix.mul_apply, Matrix.vecMulVec, Pi.single_apply, hi]
public def adaptedNormalBasis {n : ℕ} (ν : Fin n → Q) (k : Fin n) : Matrix (Fin n) (Fin n) Q :=
  Rp.Moore.columnExtension ν k * (1 - normalShearNilpotent ν k)
theorem adaptedNormalBasis_eq {n : ℕ} (ν : Fin n → Q) (k : Fin n) :
    adaptedNormalBasis ν k = Rp.Moore.columnExtension ν k - Matrix.vecMulVec ν (normalShearRow ν k) := by
  unfold adaptedNormalBasis normalShearNilpotent
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, Rp.Moore.columnExtension_column]
theorem adaptedNormalBasis_apply {n : ℕ} (ν : Fin n → Q) (k i j : Fin n) :
    adaptedNormalBasis ν k i j =
      if j = k then ν i else (if i = j then 1 else 0) - ν i * star (ν j) := by
  rw [adaptedNormalBasis_eq]
  by_cases hj : j = k
  · subst j
    by_cases hi : i = k <;> simp [Rp.Moore.columnExtension, normalShearRow, Matrix.vecMulVec,
      Pi.single_apply, hi]
  · simp [Rp.Moore.columnExtension, normalShearRow, Matrix.vecMulVec, Pi.single_apply,
      Matrix.one_apply, hj]
theorem adaptedNormalBasis_column {n : ℕ} (ν : Fin n → Q) (k : Fin n) :
    (fun i ↦ adaptedNormalBasis ν k i k) = ν := by
  funext i
  simp [adaptedNormalBasis_apply]
theorem adaptedNormalBasis_tangent {n : ℕ} (ν : Fin n → Q) (k j : Fin n)
    (hν : quaternionPairing ν ν = 1) (hj : j ≠ k) :
    quaternionPairing ν (fun i ↦ adaptedNormalBasis ν k i j) = 0 := by
  simp only [quaternionPairing, adaptedNormalBasis_apply, if_neg hj, mul_sub,
    mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, ← mul_assoc, ← Finset.sum_mul]
  change star (ν j) - quaternionPairing ν ν * star (ν j) = 0
  rw [hν, one_mul, sub_self]
theorem adaptedNormalBasis_right_inverse {n : ℕ} (ν : Fin n → Q) (k : Fin n)
    (hk : ν k ≠ 0) : ∃ C : Matrix (Fin n) (Fin n) Q, adaptedNormalBasis ν k * C = 1 := by
  obtain ⟨C, hC⟩ := Rp.Moore.exists_right_inverse_of_mulVec_injective (Rp.Moore.columnExtension ν k)
    (Rp.Moore.columnExtension_mulVec_injective ν k hk)
  let N := normalShearNilpotent ν k
  have hN : N * N = 0 := normalShearNilpotent_sq ν k
  have hS : (1 - N) * (1 + N) = 1 := by
    calc
      _ = 1 - N * N := by noncomm_ring
      _ = 1 := by rw [hN, sub_zero]
  refine ⟨(1 + N) * C, ?_⟩
  change (Rp.Moore.columnExtension ν k * (1 - N)) * ((1 + N) * C) = 1
  calc
    _ = Rp.Moore.columnExtension ν k * ((1 - N) * (1 + N)) * C := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hS, Matrix.mul_one, hC]
theorem quaternionForm_congruence {n : ℕ} (A B : Matrix (Fin n) (Fin n) Q)
    (z : Fin n → Q) : quaternionForm (Bᴴ * A * B) z = quaternionForm A (B *ᵥ z) := by
  simp only [Rp.Moore.quaternionForm_eq_dotProduct, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, Matrix.mul_assoc]
theorem quaternionPairing_mulVec {n : ℕ} (ν : Fin n → Q)
    (B : Matrix (Fin n) (Fin n) Q) (z : Fin n → Q) :
    quaternionPairing ν (B *ᵥ z) = ∑ j, quaternionPairing ν (fun i ↦ B i j) * z j := by
  simp only [quaternionPairing, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem exists_normal_tangent_basis {n : ℕ} (ν : Fin (n + 1) → Q)
    (hν : quaternionPairing ν ν = 1) :
    ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) Q,
      (fun i ↦ B i 0) = ν ∧ Function.Injective B.mulVec ∧
      (∀ j : Fin n, quaternionPairing ν (fun i ↦ B i j.succ) = 0) := by
  have hk : ∃ k, ν k ≠ 0 := by
    by_contra he
    push Not at he
    have hz : ν = 0 := funext he
    simp [hz, quaternionPairing] at hν
  obtain ⟨k, hk⟩ := hk
  obtain ⟨C, hC⟩ := adaptedNormalBasis_right_inverse ν k hk
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k
  let B := (adaptedNormalBasis ν k).submatrix id σ
  let D := C.submatrix σ id
  have hBD : B * D = 1 := by
    dsimp only [B, D]
    rw [Matrix.submatrix_mul_equiv, hC]
    rfl
  refine ⟨B, ?_, ?_, ?_⟩
  · simpa only [B, Matrix.submatrix_apply, id_eq, σ, Equiv.swap_apply_left] using
      adaptedNormalBasis_column ν k
  · apply (LinearMap.injective_iff_surjective (f := Rp.Moore.quaternionMulVecLinear B)).mpr
    intro y
    refine ⟨D *ᵥ y, ?_⟩
    change B *ᵥ (D *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, hBD, Matrix.one_mulVec]
  · intro j
    apply adaptedNormalBasis_tangent ν k (σ j.succ) hν
    have hs : σ 0 = k := Equiv.swap_apply_left _ _
    intro he
    have : j.succ = 0 := σ.injective (he.trans hs.symm)
    exact Fin.succ_ne_zero j this
end Rp.Dir
end
end
section
open scoped Matrix ComplexOrder MatrixOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem trailingBlock_posDef {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) (hA : A.IsHermitian)
    (hT : ∀ z : Fin (n + 1) → Q, z ≠ 0 → z 0 = 0 → 0 < (quaternionForm A z).re) :
    (Rp.Moore.complexify (A.submatrix Fin.succ Fin.succ)).PosDef := by
  apply (Rp.Moore.complexify_posDef_iff (hA.submatrix Fin.succ)).mpr
  intro z hz
  let w : Fin (n + 1) → Q := Fin.cases 0 z
  have hw : w ≠ 0 := by
    intro he
    apply hz
    funext i
    exact congrFun he i.succ
  have hp := hT w hw rfl
  simpa only [quaternionForm, Fin.sum_univ_succ, w, Fin.cases_zero, Fin.cases_succ,
    star_zero, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, Matrix.submatrix_apply] using hp
theorem normal_cofactor_pos_of_tangent {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) (hA : A.IsHermitian)
    (hT : ∀ z : Fin (n + 1) → Q, z ≠ 0 → z 0 = 0 → 0 < (quaternionForm A z).re) :
    0 < (Rp.Moore.mooreCofactor (n + 1) A 0 0).re := by
  have hD := trailingBlock_posDef A hA hT
  conv_rhs => rw [Rp.Moore.hermitianBlock_reconstruct A hA]
  rw [Rp.Moore.mooreCofactor_hermitianBlock_normal _ _ _ hD]
  exact Rp.Moore.mooreDet_pos_of_complexify_posDef _ hD
end Rp.Dir
end
end
section
open scoped Matrix ComplexOrder MatrixOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem normal_basis_pairing {n : ℕ} (ν : Fin (n + 1) → Q)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) Q)
    (hν : quaternionPairing ν ν = 1) (hcol : (fun i ↦ B i 0) = ν)
    (ht : ∀ j : Fin n, quaternionPairing ν (fun i ↦ B i j.succ) = 0)
    (z : Fin (n + 1) → Q) : quaternionPairing ν (B *ᵥ z) = z 0 := by
  rw [quaternionPairing_mulVec, Fin.sum_univ_succ, hcol, hν]
  simp only [ht, zero_mul, Finset.sum_const_zero, add_zero, one_mul]
theorem normal_basis_dual {n : ℕ} (ν : Fin (n + 1) → Q)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) Q)
    (hν : quaternionPairing ν ν = 1) (hcol : (fun i ↦ B i 0) = ν)
    (ht : ∀ j : Fin n, quaternionPairing ν (fun i ↦ B i j.succ) = 0) :
    Bᴴ *ᵥ ν = Pi.single 0 1 := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change quaternionPairing (fun i ↦ B i 0) ν = _
    rw [hcol, hν]
    simp
  · change quaternionPairing (fun i ↦ B i j.succ) ν = _
    rw [← star_quaternionPairing, ht, star_zero]
    simp [Fin.succ_ne_zero]
theorem complexify_det_adjoint_nonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) Q) :
    0 ≤ (Rp.Moore.complexify Bᴴ).det.re := by
  rw [← Rp.Moore.mooreDet_gram]
  apply Rp.Moore.mooreDet_nonneg_of_complexify_posSemidef
  simp only [Matrix.conjTranspose_conjTranspose, Rp.Moore.complexify_mul, Rp.Moore.complexify_star]
  exact Matrix.posSemidef_conjTranspose_mul_self _
theorem moore_normal_coefficient_pos {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) (hA : A.IsHermitian)
    (ν : Fin (n + 1) → Q) (hν : quaternionPairing ν ν = 1)
    (hT : ∀ z : Fin (n + 1) → Q, z ≠ 0 → quaternionPairing ν z = 0 →
      0 < (quaternionForm A z).re) :
    0 < Rp.Moore.mooreDifferential (n + 1) A (Rp.Quat.outer ν) := by
  obtain ⟨B, hcol, hBi, ht⟩ := exists_normal_tangent_basis ν hν
  have hH : (Bᴴ * A * B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul B hA
  have hTB : ∀ z : Fin (n + 1) → Q, z ≠ 0 → z 0 = 0 →
      0 < (quaternionForm (Bᴴ * A * B) z).re := by
    intro z hz hz0
    rw [quaternionForm_congruence]
    apply hT _ ?_ ((normal_basis_pairing ν B hν hcol ht z).trans hz0)
    intro he
    apply hz
    apply hBi
    simpa using he
  have hpos := normal_cofactor_pos_of_tangent (Bᴴ * A * B) hH hTB
  have hout : Bᴴ * Rp.Quat.outer ν * B = Rp.Moore.coordinateProjector (n + 1) 0 := by
    have ho := Rp.Moore.outer_congruence Bᴴ ν
    simpa only [Matrix.conjTranspose_conjTranspose,
      normal_basis_dual ν B hν hcol ht, Rp.Moore.coordinateProjector_eq_outer] using ho
  have hsum : Bᴴ * (A + Rp.Quat.outer ν) * B = Bᴴ * A * B + Rp.Moore.coordinateProjector (n + 1) 0 := by
    rw [Matrix.mul_add, Matrix.add_mul, hout]
  have hdet (D : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) :
      Rp.Moore.mooreDet (n + 1) (Bᴴ * D * B) = (Rp.Moore.complexify Bᴴ).det.re * Rp.Moore.mooreDet (n + 1) D := by
    simpa only [Matrix.conjTranspose_conjTranspose] using Rp.Moore.mooreDet_congruence (n + 1) D Bᴴ
  rw [Rp.Moore.mooreCofactor_diag, ← hsum, hdet, hdet] at hpos
  rw [Rp.Moore.mooreDifferential_outer]
  have hnonneg := complexify_det_adjoint_nonneg B
  by_contra h
  have hdiff : Rp.Moore.mooreDet (n + 1) (A + Rp.Quat.outer ν) - Rp.Moore.mooreDet (n + 1) A ≤ 0 := le_of_not_gt h
  have hm := mul_nonpos_of_nonneg_of_nonpos hnonneg hdiff
  nlinarith
end Rp.Dir
end
end
section
open Set
open scoped Matrix ComplexOrder MatrixOrder Topology
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem continuous_outer_map {X : Type*} [TopologicalSpace X] {n : ℕ}
    {ν : X → Fin n → Q} (hν : Continuous ν) : Continuous (fun x ↦ Rp.Quat.outer (ν x)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact ((continuous_apply i).comp hν).mul (((continuous_apply j).comp hν).star)
theorem normal_parameter_bound_on_compact {X : Type*} [TopologicalSpace X] {n : ℕ}
    {S : Set X} (hS : IsCompact S)
    {A : X → Matrix (Fin (n + 1)) (Fin (n + 1)) Q} {ν : X → Fin (n + 1) → Q}
    (hA : Continuous A) (hν : Continuous ν)
    (hAH : ∀ x ∈ S, (A x).IsHermitian)
    (hunit : ∀ x ∈ S, quaternionPairing (ν x) (ν x) = 1)
    (ht : ∀ x ∈ S, ∀ z : Fin (n + 1) → Q, z ≠ 0 → quaternionPairing (ν x) z = 0 →
      0 < (quaternionForm (A x) z).re) (F : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ∀ a : ℝ,
      |Rp.Moore.mooreDet (n + 1) (A x + a • Rp.Quat.outer (ν x))| ≤ F → |a| ≤ C := by
  by_cases hne : S.Nonempty
  · let c : X → ℝ := fun x ↦ Rp.Moore.mooreDifferential (n + 1) (A x) (Rp.Quat.outer (ν x))
    have hp : Continuous (fun x ↦ (A x, Rp.Quat.outer (ν x))) :=
      hA.prodMk (continuous_outer_map hν)
    have hc : Continuous c := (Rp.Moore.continuous_mooreDifferential (n + 1)).comp
      (f := fun x ↦ (A x, Rp.Quat.outer (ν x))) hp
    have hcpos : ∀ x ∈ S, 0 < c x := fun x hx ↦
      moore_normal_coefficient_pos (A x) (hAH x hx) (ν x) (hunit x hx) (ht x hx)
    obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hne hc.continuousOn
    have hc₀ : 0 < c x₀ := hcpos x₀ hx₀
    obtain ⟨K, hK⟩ := hS.bddAbove_image (((Rp.Moore.continuous_mooreDet (n + 1)).comp hA).abs.continuousOn)
    let C := (|F| + max K 0 + 1) / c x₀
    have hC : 0 < C := div_pos (by positivity) hc₀
    refine ⟨C, hC, ?_⟩
    intro x hx a hdet
    have hkx : |Rp.Moore.mooreDet (n + 1) (A x)| ≤ max K 0 :=
      (hK (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    have hcx : c x₀ ≤ c x := hmin hx
    have heq : a * c x = Rp.Moore.mooreDet (n + 1) (A x + a • Rp.Quat.outer (ν x)) - Rp.Moore.mooreDet (n + 1) (A x) := by
      rw [Rp.Moore.mooreDet_add_outer_differential]
      dsimp only [c]
      ring
    have hprod : |a| * c x ≤ |F| + max K 0 := by
      calc
        _ = |a * c x| := by rw [abs_mul, abs_of_pos (hcpos x hx)]
        _ = |Rp.Moore.mooreDet (n + 1) (A x + a • Rp.Quat.outer (ν x)) - Rp.Moore.mooreDet (n + 1) (A x)| := congrArg abs heq
        _ ≤ |Rp.Moore.mooreDet (n + 1) (A x + a • Rp.Quat.outer (ν x))| + |Rp.Moore.mooreDet (n + 1) (A x)| := abs_sub _ _
        _ ≤ |F| + max K 0 := add_le_add (hdet.trans (le_abs_self F)) hkx
    apply (le_div_iff₀ hc₀).mpr
    exact (mul_le_mul_of_nonneg_left hcx (abs_nonneg a)).trans (hprod.trans (by linarith))
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx
    exact (hne ⟨x, hx⟩).elim
end Rp.Dir
end
end
section
open Set Metric
open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
public def quaternionTangentProjection {n : ℕ} (ν z : Fin n → Q) : Fin n → Q :=
  fun i ↦ z i - ν i * quaternionPairing ν z
theorem quaternionTangentProjection_tangent {n : ℕ} (ν z : Fin n → Q)
    (hν : quaternionPairing ν ν = 1) :
    quaternionPairing ν (quaternionTangentProjection ν z) = 0 := by
  simp only [quaternionTangentProjection, quaternionPairing, mul_sub,
    Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  change quaternionPairing ν z - quaternionPairing ν ν * quaternionPairing ν z = 0
  rw [hν, one_mul, sub_self]
theorem quaternionTangentProjection_of_tangent {n : ℕ} (ν z : Fin n → Q)
    (h : quaternionPairing ν z = 0) : quaternionTangentProjection ν z = z := by
  funext i
  simp [quaternionTangentProjection, h]
theorem continuous_quaternionPairing {X : Type*} [TopologicalSpace X] {n : ℕ}
    {u v : X → Fin n → Q} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ quaternionPairing (u x) (v x)) := by
  unfold quaternionPairing
  fun_prop
theorem continuous_quaternionForm_re {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → Matrix (Fin n) (Fin n) Q} {z : X → Fin n → Q}
    (hA : Continuous A) (hz : Continuous z) :
    Continuous (fun x ↦ (quaternionForm (A x) (z x)).re) := by
  apply Quaternion.continuous_re.comp
  unfold quaternionForm
  fun_prop
theorem continuous_quaternionTangentProjection {X : Type*} [TopologicalSpace X] {n : ℕ}
    {ν z : X → Fin n → Q} (hν : Continuous ν) (hz : Continuous z) :
    Continuous (fun x ↦ quaternionTangentProjection (ν x) (z x)) := by
  have hp := continuous_quaternionPairing hν hz
  unfold quaternionTangentProjection
  fun_prop
public def boundedNormalData (n : ℕ) (K L c : ℝ) :
    Set (Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q)) :=
  {p | ‖p.1‖ ≤ K ∧ ‖p.2‖ ≤ L ∧ p.1.IsHermitian ∧ quaternionPairing p.2 p.2 = 1 ∧
    ∀ z, c * (quaternionForm 1 (quaternionTangentProjection p.2 z)).re ≤
      (quaternionForm p.1 (quaternionTangentProjection p.2 z)).re}
theorem isCompact_boundedNormalData (n : ℕ) (K L c : ℝ) :
    IsCompact (boundedNormalData n K L c) := by
  apply ((isCompact_closedBall (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) K).prod
    (isCompact_closedBall (0 : Fin (n + 1) → Q) L)).of_isClosed_subset
  · refine (isClosed_le continuous_fst.norm continuous_const).inter
      ((isClosed_le continuous_snd.norm continuous_const).inter (?_ : IsClosed {p :
        Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q) |
        p.1.IsHermitian ∧ quaternionPairing p.2 p.2 = 1 ∧
          ∀ z, c * (quaternionForm 1 (quaternionTangentProjection p.2 z)).re ≤
            (quaternionForm p.1 (quaternionTangentProjection p.2 z)).re}))
    refine (isClosed_eq (by fun_prop) continuous_fst).inter
      ((isClosed_eq (continuous_quaternionPairing continuous_snd continuous_snd) continuous_const).inter ?_)
    have hf : ∀ z : Fin (n + 1) → Q, IsClosed {p :
        Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q) |
        c * (quaternionForm 1 (quaternionTangentProjection p.2 z)).re ≤
          (quaternionForm p.1 (quaternionTangentProjection p.2 z)).re} := by
      intro z
      have hp : Continuous (fun p : Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q) ↦
          quaternionTangentProjection p.2 z) :=
        continuous_quaternionTangentProjection continuous_snd continuous_const
      exact isClosed_le (continuous_const.mul (continuous_quaternionForm_re continuous_const hp))
        (continuous_quaternionForm_re continuous_fst hp)
    have heq : (⋂ z : Fin (n + 1) → Q, {p :
        Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q) |
        c * (quaternionForm 1 (quaternionTangentProjection p.2 z)).re ≤
          (quaternionForm p.1 (quaternionTangentProjection p.2 z)).re}) =
        (fun p ↦ ∀ z, c * (quaternionForm 1 (quaternionTangentProjection p.2 z)).re ≤
          (quaternionForm p.1 (quaternionTangentProjection p.2 z)).re) := by
      ext p
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      rfl
    exact heq ▸ isClosed_iInter hf
  · intro p hp
    exact ⟨by simpa using hp.1, by simpa using hp.2.1⟩
theorem normal_parameter_bound_of_bounded_data (n : ℕ) (K L c F : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Q)
      (ν : Fin (n + 1) → Q) (a : ℝ),
      ‖A‖ ≤ K → ‖ν‖ ≤ L → A.IsHermitian → quaternionPairing ν ν = 1 →
      (∀ z, quaternionPairing ν z = 0 → c * (quaternionForm 1 z).re ≤ (quaternionForm A z).re) →
      |Rp.Moore.mooreDet (n + 1) (A + a • Rp.Quat.outer ν)| ≤ F → |a| ≤ C := by
  have hpos : ∀ p ∈ boundedNormalData n K L c, ∀ z : Fin (n + 1) → Q,
      z ≠ 0 → quaternionPairing p.2 z = 0 → 0 < (quaternionForm p.1 z).re := by
    intro p hp z hz ht
    have h := hp.2.2.2.2 z
    rw [quaternionTangentProjection_of_tangent _ _ ht] at h
    have hi : (Rp.Moore.complexify (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q)).PosDef := by
      rw [Rp.Moore.complexify_one]
      exact Matrix.PosDef.one
    have hzpos := (Rp.Moore.complexify_posDef_iff Matrix.isHermitian_one).mp hi z hz
    exact (mul_pos hc hzpos).trans_le h
  obtain ⟨C, hC, hbound⟩ := normal_parameter_bound_on_compact
    (isCompact_boundedNormalData n K L c) continuous_fst continuous_snd
    (fun p hp ↦ hp.2.2.1) (fun p hp ↦ hp.2.2.2.1) hpos F
  refine ⟨C, hC, ?_⟩
  intro A ν a hA hν hAH hunit ht hdet
  apply hbound (A, ν) ?_ a hdet
  refine ⟨hA, hν, hAH, hunit, ?_⟩
  intro z
  exact ht _ (quaternionTangentProjection_tangent ν z hunit)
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
theorem quaternionHessian_posSemidef_on_regular_sublevel {n : ℕ}
    {r ψ : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 1 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) (hψ : ContDiff ℝ 2 ψ)
    (hpos : ∀ x ∈ interior {x | r x ≤ 0}, (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef) :
    ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosSemidef := by
  intro x hx
  apply (Rp.Moore.complexify_posSemidef_iff (quaternionHessian_isHermitian Rp.Quat.fourSlots hψ.contDiffAt)).mpr
  intro z
  have hc : Continuous (fun y ↦ (quaternionForm (quaternionHessian Rp.Quat.fourSlots ψ y) z).re) :=
    continuous_quaternionForm_re (continuous_quaternionHessian Rp.Quat.fourSlots hψ) continuous_const
  have hsub : interior {y | r y ≤ 0} ⊆
      {y | 0 ≤ (quaternionForm (quaternionHessian Rp.Quat.fourSlots ψ y) z).re} := by
    intro y hy
    exact (Rp.Moore.complexify_posSemidef_iff (quaternionHessian_isHermitian Rp.Quat.fourSlots hψ.contDiffAt)).mp
      (hpos y hy).posSemidef z
  exact closure_minimal hsub (isClosed_le continuous_const hc)
    (sublevel_subset_closure_interior hr hreg hx)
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
open Set Metric
open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
public def boundedPositiveData (n : ℕ) (R m : ℝ) : Set (Matrix (Fin n) (Fin n) Q) :=
  {A | ‖A‖ ≤ R ∧ A.IsHermitian ∧ (∀ z, 0 ≤ (quaternionForm A z).re) ∧ m ≤ Rp.Moore.mooreDet n A}
theorem isCompact_boundedPositiveData (n : ℕ) (R m : ℝ) :
    IsCompact (boundedPositiveData n R m) := by
  apply (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) Q) R).of_isClosed_subset
  · have hHerm : IsClosed {A : Matrix (Fin n) (Fin n) Q | A.IsHermitian} :=
      isClosed_eq (by fun_prop) continuous_id
    have hq : IsClosed {A : Matrix (Fin n) (Fin n) Q | ∀ z, 0 ≤ (quaternionForm A z).re} := by
      have heq : {A : Matrix (Fin n) (Fin n) Q | ∀ z, 0 ≤ (quaternionForm A z).re} =
          ⋂ z : Fin n → Q, {A | 0 ≤ (quaternionForm A z).re} := by
        ext A
        simp
      rw [heq]
      exact isClosed_iInter (fun z ↦ isClosed_le continuous_const
        (continuous_quaternionForm_re continuous_id continuous_const))
    exact (isClosed_le continuous_norm continuous_const).inter
      (hHerm.inter (hq.inter (isClosed_le continuous_const (Rp.Moore.continuous_mooreDet n))))
  · intro A hA
    simpa only [mem_closedBall, dist_zero_right] using hA.1
theorem boundedPositiveData_posDef {n : ℕ} {R m : ℝ} (hm : 0 < m)
    {A : Matrix (Fin n) (Fin n) Q} (hA : A ∈ boundedPositiveData n R m) :
    (Rp.Moore.complexify A).PosDef := by
  exact complexify_posDef_of_posSemidef_mooreDet_pos A
    ((Rp.Moore.complexify_posSemidef_iff hA.2.1).mpr hA.2.2.1) (hm.trans_le hA.2.2.2)
theorem outer_real_smul {n : ℕ} (a : ℝ) (g : Fin n → Q) :
    Rp.Quat.outer (a • g) = a ^ 2 • Rp.Quat.outer g := by
  apply Matrix.ext
  intro i j
  simp [Rp.Quat.outer, Pi.smul_apply, smul_smul, pow_two]
public def logPrincipalSymbol {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) : ℝ :=
  Rp.Moore.mooreDifferential n A (Rp.Quat.outer (Rp.Quat.gradientMap Rp.Quat.fourSlots v)) / Rp.Moore.mooreDet n A
theorem logPrincipalSymbol_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (a : ℝ) (v : CoordinateSpace n 4) :
    logPrincipalSymbol A (a • v) = a ^ 2 * logPrincipalSymbol A v := by
  unfold logPrincipalSymbol
  rw [gradientMap_real_smul, outer_real_smul, Rp.Moore.mooreDifferential_smul]
  ring
theorem logPrincipalSymbol_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (hA : (Rp.Moore.complexify A).PosDef) (v : CoordinateSpace n 4) (hv : v ≠ 0) :
    0 < logPrincipalSymbol A v := by
  have hd := Rp.Moore.mooreDet_pos_of_complexify_posDef A hA
  obtain ⟨C, hAC, hCA⟩ := Rp.Moore.exists_quaternion_inverse_of_complexify_posDef A hA
  apply div_pos _ hd
  apply mooreDifferential_outer_pos A C _ hA hAC hCA hd
  intro hz
  have hzero : Rp.Quat.gradientMap Rp.Quat.fourSlots (0 : Fin n × Fin 4 → ℝ) = 0 := by
    funext i
    simp [Rp.Quat.gradientMap]
  have heq := Rp.Quat.gradientMap_fourSlots_injective (hz.trans hzero.symm)
  apply hv
  ext i
  exact congrFun heq i
theorem continuousOn_logPrincipalSymbol {n : ℕ} {R m : ℝ} (hm : 0 < m) :
    ContinuousOn (fun p : Matrix (Fin n) (Fin n) Q × CoordinateSpace n 4 ↦
      logPrincipalSymbol p.1 p.2) (boundedPositiveData n R m ×ˢ sphere 0 1) := by
  have hg : Continuous (fun p : Matrix (Fin n) (Fin n) Q × CoordinateSpace n 4 ↦
      Rp.Quat.gradientMap Rp.Quat.fourSlots p.2) := by
    unfold Rp.Quat.gradientMap
    fun_prop
  have ho : Continuous (fun p : Matrix (Fin n) (Fin n) Q × CoordinateSpace n 4 ↦
      Rp.Quat.outer (Rp.Quat.gradientMap Rp.Quat.fourSlots p.2)) :=
    continuous_outer_map (n := n) (ν := fun p : Matrix (Fin n) (Fin n) Q × CoordinateSpace n 4 ↦
      Rp.Quat.gradientMap Rp.Quat.fourSlots p.2) hg
  have hp : Continuous (fun p : Matrix (Fin n) (Fin n) Q × CoordinateSpace n 4 ↦
      (p.1, Rp.Quat.outer (Rp.Quat.gradientMap Rp.Quat.fourSlots p.2))) := continuous_fst.prodMk ho
  have hn : Continuous (fun p : Matrix (Fin n) (Fin n) Q × CoordinateSpace n 4 ↦
      Rp.Moore.mooreDifferential n p.1 (Rp.Quat.outer (Rp.Quat.gradientMap Rp.Quat.fourSlots p.2))) :=
    (Rp.Moore.continuous_mooreDifferential n).comp
      (f := fun p : Matrix (Fin n) (Fin n) Q × CoordinateSpace n 4 ↦
        (p.1, Rp.Quat.outer (Rp.Quat.gradientMap Rp.Quat.fourSlots p.2))) hp
  exact hn.continuousOn.div ((Rp.Moore.continuous_mooreDet n).comp continuous_fst).continuousOn
    (fun p hp ↦ (hm.trans_le hp.1.2.2.2).ne')
theorem logPrincipalSymbol_uniform_of_bounded_data {n : ℕ} (hn : 1 ≤ n)
    (R m : ℝ) (hm : 0 < m) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ A ∈ boundedPositiveData n R m,
      ∀ v : CoordinateSpace n 4, c * ‖v‖ ^ 2 ≤ logPrincipalSymbol A v ∧
        logPrincipalSymbol A v ≤ C * ‖v‖ ^ 2 := by
  by_cases hne : (boundedPositiveData n R m).Nonempty
  · have hK := isCompact_boundedPositiveData n R m
    have hq := continuousOn_logPrincipalSymbol (n := n) (R := R) hm
    have hs : ∀ A ∈ boundedPositiveData n R m, ∀ (a : ℝ) v,
        logPrincipalSymbol A (a • v) = a ^ 2 * logPrincipalSymbol A v :=
      fun A _ a v ↦ logPrincipalSymbol_smul A a v
    obtain ⟨c, hc, hlo⟩ := uniform_positive_quadratic_lower hK hne
      (fourSlot_unitSphere_nonempty hn) logPrincipalSymbol hq
      (fun A hA v hv ↦ logPrincipalSymbol_pos A (boundedPositiveData_posDef hm hA) v hv) hs
    obtain ⟨C, hC, hhi⟩ := uniform_quadratic_upper hK hne
      (fourSlot_unitSphere_nonempty hn) logPrincipalSymbol hq hs
    exact ⟨c, C, hc, hC, fun A hA v ↦ ⟨hlo A hA v, hhi A hA v⟩⟩
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun A hA ↦ (hne ⟨A, hA⟩).elim⟩
end Rp.Dir
end
end
section
noncomputable section
namespace Rp.Moore
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator Topology
theorem hasDerivAt_complexMatrix_of_entries {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s ↦ M s i j) (N i j) t) : HasDerivAt M N t := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦
      (h i j).smul_const (Matrix.single i j (1 : ℂ))))
  convert! hd using 1
  · funext s
    ext i j
    simp [Matrix.sum_apply, Matrix.single, ite_and]
  · ext i j
    simp [Matrix.sum_apply, Matrix.single, ite_and]
theorem hasDerivAt_complexMatrix_inverse {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ)
    (hdet : (M t).det ≠ 0) (hM : HasDerivAt M N t) :
    HasDerivAt (fun s ↦ (M s)⁻¹) (-((M t)⁻¹ * N * (M t)⁻¹)) t := by
  have hu : IsUnit (M t) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨u, hu⟩ := hu
  have hui : (↑(u⁻¹) : Matrix I I ℂ) = (M t)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  have hd := (hasFDerivAt_ringInverse (𝕜 := ℝ) u)
  rw [hu] at hd
  have hh := hd.comp_hasDerivAt t hM
  change HasDerivAt (fun s ↦ Ring.inverse (M s))
    (-((↑(u⁻¹) : Matrix I I ℂ) * N * (↑(u⁻¹) : Matrix I I ℂ))) t at hh
  rw [hui] at hh
  simpa only [← Matrix.nonsing_inv_eq_ringInverse] using hh
public def complexMatrixTraceRealLinear (I : Type*) [Fintype I] : Matrix I I ℂ →ₗ[ℝ] ℝ where
  toFun A := A.trace.re
  map_add' A B := by simp
  map_smul' r A := by simp
public def complexMatrixTraceRealCLM (I : Type*) [Fintype I] [DecidableEq I] :
    Matrix I I ℂ →L[ℝ] ℝ := (complexMatrixTraceRealLinear I).toContinuousLinearMap
theorem hasDerivAt_complexInverseTrace {I : Type*} [Fintype I] [DecidableEq I]
    (M D : ℝ → Matrix I I ℂ) (N E : Matrix I I ℂ) (t : ℝ)
    (hdet : (M t).det ≠ 0) (hM : HasDerivAt M N t) (hD : HasDerivAt D E t) :
    HasDerivAt (fun s ↦ ((M s)⁻¹ * D s).trace.re / 2)
      (((M t)⁻¹ * E).trace.re / 2 -
        ((M t)⁻¹ * N * (M t)⁻¹ * D t).trace.re / 2) t := by
  have hd := (hasDerivAt_complexMatrix_inverse M N t hdet hM).mul hD
  have ht := (complexMatrixTraceRealCLM I).hasFDerivAt.comp_hasDerivAt t hd
  have hh := ht.div_const 2
  convert! hh using 1
  change ((M t)⁻¹ * E).trace.re / 2 -
    ((M t)⁻¹ * N * (M t)⁻¹ * D t).trace.re / 2 =
    (-((M t)⁻¹ * N * (M t)⁻¹) * D t + (M t)⁻¹ * E).trace.re / 2
  simp only [Matrix.neg_mul, Matrix.trace_add, Matrix.trace_neg, Complex.add_re, Complex.neg_re]
  ring
theorem complex_inverse_trace_square_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (A D : Matrix I I ℂ) (hA : A.PosDef) (hD : D.IsHermitian) :
    0 ≤ (A⁻¹ * D * A⁻¹ * D).trace.re := by
  have hp : (D * A⁻¹ * D).PosSemidef := by
    have hDe : Dᴴ = D := hD
    simpa only [hDe] using hA.inv.posSemidef.mul_mul_conjTranspose_same D
  simpa only [Matrix.mul_assoc] using complex_trace_mul_nonneg hA.inv.posSemidef hp
public def quaternionMatrixEntryLinear (a b : Fin 2) : Quaternion ℝ →ₗ[ℝ] ℂ where
  toFun q := quaternionMatrix q a b
  map_add' p q := by rw [quaternionMatrix_add]; rfl
  map_smul' s q := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M a b) (quaternionMatrix_real_smul s q)
    simpa only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply] using h
public def quaternionMatrixEntryCLM (a b : Fin 2) : Quaternion ℝ →L[ℝ] ℂ :=
  (quaternionMatrixEntryLinear a b).toContinuousLinearMap
theorem hasDerivAt_complexify_of_entries {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D i j) t) :
    HasDerivAt (fun s ↦ complexify (A s)) (complexify D) t := by
  apply hasDerivAt_complexMatrix_of_entries
  rintro ⟨i, a⟩ ⟨j, b⟩
  exact (quaternionMatrixEntryCLM a b).hasFDerivAt.comp_hasDerivAt t (h i j)
theorem hasDerivAt_log_mooreDet_complexTrace {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hA : (complexify (A t)).PosDef) (hD : D.IsHermitian)
    (h : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D i j) t) :
    HasDerivAt (fun s ↦ Real.log (mooreDet n (A s)))
      (((complexify (A t))⁻¹ * complexify D).trace.re / 2) t := by
  have hm := mooreDet_pos_of_complexify_posDef (A t) hA
  convert! (hasDerivAt_mooreDet_path n A D t h).log hm.ne' using 1
  rw [mooreDifferential_eq_complex_inverse (A t) D hA hD]
  field_simp
theorem hasDerivAt_mooreLogSlope {n : ℕ}
    (A D : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hpos : (complexify (A t)).PosDef)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D t i j) t)
    (hD : ∀ i j, HasDerivAt (fun s ↦ D s i j) (E i j) t) :
    HasDerivAt (fun s ↦ ((complexify (A s))⁻¹ * complexify (D s)).trace.re / 2)
      (((complexify (A t))⁻¹ * complexify E).trace.re / 2 -
        ((complexify (A t))⁻¹ * complexify (D t) *
          (complexify (A t))⁻¹ * complexify (D t)).trace.re / 2) t := by
  exact hasDerivAt_complexInverseTrace (fun s ↦ complexify (A s))
    (fun s ↦ complexify (D s)) (complexify (D t)) (complexify E) t hpos.det_pos.ne'
    (hasDerivAt_complexify_of_entries A (D t) t hA)
    (hasDerivAt_complexify_of_entries D E t hD)
theorem hasDerivAt_deriv_log_mooreDet_path {n : ℕ}
    (A D : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hpos : (complexify (A t)).PosDef)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D t i j) t)
    (hD : ∀ i j, HasDerivAt (fun s ↦ D s i j) (E i j) t)
    (hlocal : ∀ᶠ s in 𝓝 t, (complexify (A s)).PosDef ∧ (D s).IsHermitian ∧
      ∀ i j, HasDerivAt (fun u ↦ A u i j) (D s i j) s) :
    HasDerivAt (deriv (fun s ↦ Real.log (mooreDet n (A s))))
      (((complexify (A t))⁻¹ * complexify E).trace.re / 2 -
        ((complexify (A t))⁻¹ * complexify (D t) *
          (complexify (A t))⁻¹ * complexify (D t)).trace.re / 2) t := by
  apply (hasDerivAt_mooreLogSlope A D E t hpos hA hD).congr_of_eventuallyEq
  filter_upwards [hlocal] with s hs
  exact (hasDerivAt_log_mooreDet_complexTrace A (D s) s hs.1 hs.2.1 hs.2.2).deriv
theorem deriv_deriv_log_mooreDet_le {n : ℕ}
    (A D : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hpos : (complexify (A t)).PosDef) (hHerm : (D t).IsHermitian)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D t i j) t)
    (hD : ∀ i j, HasDerivAt (fun s ↦ D s i j) (E i j) t)
    (hlocal : ∀ᶠ s in 𝓝 t, (complexify (A s)).PosDef ∧ (D s).IsHermitian ∧
      ∀ i j, HasDerivAt (fun u ↦ A u i j) (D s i j) s) :
    deriv (deriv (fun s ↦ Real.log (mooreDet n (A s)))) t ≤
      ((complexify (A t))⁻¹ * complexify E).trace.re / 2 := by
  rw [(hasDerivAt_deriv_log_mooreDet_path A D E t hpos hA hD hlocal).deriv]
  exact sub_le_self _ (div_nonneg
    (complex_inverse_trace_square_nonneg _ _ hpos (complexify_isHermitian hHerm))
    (by norm_num))
theorem mooreDifferential_second_derivative_bound {n : ℕ}
    (A D : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hpos : (complexify (A t)).PosDef) (hHerm : (D t).IsHermitian) (hE : E.IsHermitian)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D t i j) t)
    (hD : ∀ i j, HasDerivAt (fun s ↦ D s i j) (E i j) t)
    (hlocal : ∀ᶠ s in 𝓝 t, (complexify (A s)).PosDef ∧ (D s).IsHermitian ∧
      ∀ i j, HasDerivAt (fun u ↦ A u i j) (D s i j) s) :
    mooreDet n (A t) * deriv (deriv (fun s ↦ Real.log (mooreDet n (A s)))) t ≤
      mooreDifferential n (A t) E := by
  rw [mooreDifferential_eq_complex_inverse (A t) E hpos hE]
  exact mul_le_mul_of_nonneg_left
    (deriv_deriv_log_mooreDet_le A D E t hpos hHerm hA hD hlocal)
    (mooreDet_pos_of_complexify_posDef (A t) hpos).le
theorem hasDerivAt_deriv_log_mooreDet_affine {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ) (hD : D.IsHermitian)
    (hpos : (complexify (A + t • D)).PosDef)
    (hlocal : ∀ᶠ s in 𝓝 t, (complexify (A + s • D)).PosDef) :
    HasDerivAt (deriv (fun s ↦ Real.log (mooreDet n (A + s • D))))
      (-((complexify (A + t • D))⁻¹ * complexify D *
          (complexify (A + t • D))⁻¹ * complexify D).trace.re / 2) t := by
  have hentry (s : ℝ) (i j : Fin n) :
      HasDerivAt (fun u ↦ (A + u • D) i j) (D i j) s := by
    convert! (hasDerivAt_const s (A i j)).add ((hasDerivAt_id s).smul_const (D i j)) using 1
    simp
  have hevent : ∀ᶠ s in 𝓝 t, (complexify (A + s • D)).PosDef ∧ D.IsHermitian ∧
      ∀ i j, HasDerivAt (fun u ↦ (A + u • D) i j) (D i j) s := by
    filter_upwards [hlocal] with s hs
    exact ⟨hs, hD, hentry s⟩
  simpa only [complexify_zero, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re,
    zero_div, zero_sub, neg_div] using
    hasDerivAt_deriv_log_mooreDet_path (fun s ↦ A + s • D) (fun _ ↦ D) 0 t
      hpos (hentry t) (fun i j ↦ hasDerivAt_const t (D i j)) hevent
theorem concaveOn_log_mooreDet_affine {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (a b : ℝ)
    (hD : D.IsHermitian)
    (hpos : ∀ t ∈ Set.Icc a b, (complexify (A + t • D)).PosDef) :
    ConcaveOn ℝ (Set.Icc a b) (fun t ↦ Real.log (mooreDet n (A + t • D))) := by
  have hfirst (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun s ↦ Real.log (mooreDet n (A + s • D)))
        (((complexify (A + t • D))⁻¹ * complexify D).trace.re / 2) t := by
    apply hasDerivAt_log_mooreDet_complexTrace (fun s ↦ A + s • D) D t (hpos t ht) hD
    intro i j
    convert! (hasDerivAt_const t (A i j)).add ((hasDerivAt_id t).smul_const (D i j)) using 1
    simp
  have hsecond (t : ℝ) (ht : t ∈ interior (Set.Icc a b)) :
      HasDerivAt (deriv (fun s ↦ Real.log (mooreDet n (A + s • D))))
        (-((complexify (A + t • D))⁻¹ * complexify D *
          (complexify (A + t • D))⁻¹ * complexify D).trace.re / 2) t := by
    apply hasDerivAt_deriv_log_mooreDet_affine A D t hD (hpos t (interior_subset ht))
    filter_upwards [isOpen_interior.mem_nhds ht] with s hs
    exact hpos s (interior_subset hs)
  apply concaveOn_of_deriv2_nonpos (convex_Icc a b)
    (fun t ht ↦ (hfirst t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hfirst t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hsecond t ht).differentiableAt.differentiableWithinAt)
  intro t ht
  change deriv (deriv (fun s ↦ Real.log (mooreDet n (A + s • D)))) t ≤ 0
  rw [(hsecond t ht).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (complex_inverse_trace_square_nonneg _ _
      (hpos t (interior_subset ht)) (complexify_isHermitian hD))) (by norm_num)
theorem convex_complexify_posDef (n : ℕ) :
    Convex ℝ {A : Matrix (Fin n) (Fin n) (Quaternion ℝ) | (complexify A).PosDef} := by
  intro A hA B hB a b ha hb hab
  change (complexify A).PosDef at hA
  change (complexify B).PosDef at hB
  change (complexify (a • A + b • B)).PosDef
  rw [complexify_add, complexify_real_smul, complexify_real_smul]
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    simpa only [ha0, hb1, zero_smul, one_smul, zero_add] using hB
  · exact (hA.smul (lt_of_le_of_ne ha (Ne.symm ha0))).add_posSemidef (hB.posSemidef.smul hb)
end Rp.Moore
end
end
section
open Filter Set
open scoped Topology ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem mooreLinearization_second_directional_ge {n : ℕ}
    {ψ F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 4 ψ)
    {Ω : Set (CoordinateSpace n 4)} (hΩ : IsOpen Ω)
    (hA : ∀ x ∈ Ω, (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef)
    (heq : ∀ x ∈ Ω, Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ x) = F x)
    (v : CoordinateSpace n 4) {x : CoordinateSpace n 4} (hx : x ∈ Ω) :
    F x * deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0 ≤
      mooreLinearization (quaternionHessian Rp.Quat.fourSlots ψ)
        (directionalDerivative (directionalDerivative ψ v) v) x := by
  have hψ3 : ContDiff ℝ 3 ψ := hψ.of_le (by norm_num)
  have hv3 : ContDiff ℝ 3 (directionalDerivative ψ v) :=
    contDiff_directionalDerivative hψ (by norm_num) v
  have hv2 : ContDiff ℝ 2 (directionalDerivative ψ v) := hv3.of_le (by norm_num)
  have hvv2 : ContDiff ℝ 2 (directionalDerivative (directionalDerivative ψ v) v) :=
    contDiff_directionalDerivative hv3 (by norm_num) v
  have hc : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
  have ht : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using hc.tendsto 0
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ Ω := ht.eventually (hΩ.mem_nhds hx)
  have hpos : (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ (x + (0 : ℝ) • v))).PosDef := by
    simpa only [zero_smul, add_zero] using hA x hx
  have hD (i j : Fin n) :
      HasDerivAt (fun t : ℝ ↦ quaternionHessian Rp.Quat.fourSlots (directionalDerivative ψ v)
        (x + t • v) i j)
        (quaternionHessian Rp.Quat.fourSlots (directionalDerivative (directionalDerivative ψ v) v) x i j) 0 := by
    simpa only [zero_smul, add_zero] using hasDerivAt_quaternionHessian_path Rp.Quat.fourSlots hv3 x v 0 i j
  have hlocal : ∀ᶠ t : ℝ in 𝓝 0,
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ (x + t • v))).PosDef ∧
      (quaternionHessian Rp.Quat.fourSlots (directionalDerivative ψ v) (x + t • v)).IsHermitian ∧
      ∀ i j, HasDerivAt (fun s : ℝ ↦ quaternionHessian Rp.Quat.fourSlots ψ (x + s • v) i j)
        (quaternionHessian Rp.Quat.fourSlots (directionalDerivative ψ v) (x + t • v) i j) t := by
    filter_upwards [hnear] with t ht
    exact ⟨hA _ ht, quaternionHessian_isHermitian Rp.Quat.fourSlots hv2.contDiffAt,
      hasDerivAt_quaternionHessian_path Rp.Quat.fourSlots hψ3 x v t⟩
  have hb := Rp.Moore.mooreDifferential_second_derivative_bound
    (fun t : ℝ ↦ quaternionHessian Rp.Quat.fourSlots ψ (x + t • v))
    (fun t : ℝ ↦ quaternionHessian Rp.Quat.fourSlots (directionalDerivative ψ v) (x + t • v))
    (quaternionHessian Rp.Quat.fourSlots (directionalDerivative (directionalDerivative ψ v) v) x) 0
    hpos (quaternionHessian_isHermitian Rp.Quat.fourSlots hv2.contDiffAt)
    (quaternionHessian_isHermitian Rp.Quat.fourSlots hvv2.contDiffAt)
    (hasDerivAt_quaternionHessian_path Rp.Quat.fourSlots hψ3 x v 0) hD hlocal
  have hlog : (fun t : ℝ ↦ Real.log (Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ (x + t • v))))
      =ᶠ[𝓝 0] (fun t : ℝ ↦ Real.log (F (x + t • v))) := by
    filter_upwards [hnear] with t ht
    rw [heq _ ht]
  rw [hlog.deriv.deriv_eq] at hb
  simpa only [zero_smul, add_zero, heq x hx, mooreLinearization] using hb
end Rp.Dir
end
end
section
open Set
open scoped ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem realHessian_trace_nonneg_of_quaternion {n : ℕ}
    {ψ : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hψ : ContDiffAt ℝ 2 ψ x)
    (hA : (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosSemidef) :
    0 ≤ (realHessian ψ x).trace := by
  have hc := (Complex.nonneg_iff.mp hA.trace_nonneg).1
  rw [Rp.Moore.complexify_trace_real] at hc
  have ht := congrArg (fun q : Quaternion ℝ ↦ q.re)
    (quaternionHessian_trace Rp.Quat.fourSlots Rp.Quat.fourSlots_orthonormal hψ)
  simp [Matrix.trace] at ht
  have hre (t : Finset (Fin n)) :
      (∑ i ∈ t, quaternionHessian Rp.Quat.fourSlots ψ x i i).re =
        ∑ i ∈ t, (quaternionHessian Rp.Quat.fourSlots ψ x i i).re := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih => simp [hi, ih]
  rw [hre] at ht
  rw [realHessian_trace]
  linarith
theorem norm_coordinateVector {m s : ℕ} (i : Fin m × Fin s) :
    ‖coordinateVector i‖ = 1 := by
  simp [coordinateVector]
theorem realHessian_entry_abs_le {m s : ℕ} {ψ : CoordinateSpace m s → ℝ}
    {x : CoordinateSpace m s} (hψ : ContDiffAt ℝ 2 ψ x) {C : ℝ} (hC : 0 ≤ C)
    (htrace : 0 ≤ (realHessian ψ x).trace)
    (hupper : ∀ v : CoordinateSpace m s,
      (fderiv ℝ (fderiv ℝ ψ) x v) v ≤ C * ‖v‖ ^ 2)
    (i j : Fin m × Fin s) :
    |realHessian ψ x i j| ≤ ((Fintype.card (Fin m × Fin s) : ℝ) + 2) * C := by
  classical
  let H := realHessian ψ x
  let d : ℝ := Fintype.card (Fin m × Fin s)
  have hdiag (k : Fin m × Fin s) : H k k ≤ C := by
    simpa only [H, realHessian, norm_coordinateVector, one_pow, mul_one] using hupper (coordinateVector k)
  have hlower (k : Fin m × Fin s) : -d * C ≤ H k k := by
    have hs : ∑ a ∈ Finset.univ.erase k, H a a ≤ d * C := by
      calc
        ∑ a ∈ Finset.univ.erase k, H a a ≤ ∑ _a ∈ Finset.univ.erase k, C :=
          Finset.sum_le_sum fun a _ ↦ hdiag a
        _ ≤ ∑ _a : Fin m × Fin s, C :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k Finset.univ) (fun _ _ _ ↦ hC)
        _ = d * C := by simp [d]
    have he : (∑ a ∈ Finset.univ.erase k, H a a) + H k k = H.trace := by
      exact Finset.sum_erase_add _ _ (Finset.mem_univ k)
    change 0 ≤ H.trace at htrace
    linarith
  have hnormp : ‖coordinateVector i + coordinateVector j‖ ≤ 2 := by
    simpa only [norm_coordinateVector, one_add_one_eq_two] using norm_add_le (coordinateVector i) (coordinateVector j)
  have hnormm : ‖coordinateVector i - coordinateVector j‖ ≤ 2 := by
    simpa only [norm_coordinateVector, one_add_one_eq_two] using norm_sub_le (coordinateVector i) (coordinateVector j)
  have hp := hupper (coordinateVector i + coordinateVector j)
  have hm := hupper (coordinateVector i - coordinateVector j)
  have hp' : C * ‖coordinateVector i + coordinateVector j‖ ^ 2 ≤ 4 * C := by
    have hs : ‖coordinateVector i + coordinateVector j‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (coordinateVector i + coordinateVector j)]
    nlinarith
  have hm' : C * ‖coordinateVector i - coordinateVector j‖ ^ 2 ≤ 4 * C := by
    have hs : ‖coordinateVector i - coordinateVector j‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (coordinateVector i - coordinateVector j)]
    nlinarith
  have hsym : H j i = H i j := by
    exact (hψ.isSymmSndFDerivAt (by norm_num)).eq (coordinateVector j) (coordinateVector i)
  simp only [map_add, map_sub, add_apply, sub_apply] at hp hm
  change H i i + H j i + (H i j + H j j) ≤ _ at hp
  change H i i - H j i - (H i j - H j j) ≤ _ at hm
  rw [hsym] at hp hm
  have hi := hlower i
  have hj := hlower j
  change |H i j| ≤ (d + 2) * C
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
theorem hessian_norm_le_of_entry_bound {m s : ℕ} (ψ : CoordinateSpace m s → ℝ)
    (x : CoordinateSpace m s) {C : ℝ} (hC : 0 ≤ C)
    (hentry : ∀ i j, |realHessian ψ x i j| ≤ C) :
    ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ (Fintype.card (Fin m × Fin s) : ℝ) ^ 2 * C := by
  classical
  let d : ℝ := Fintype.card (Fin m × Fin s)
  have hcoord (v : CoordinateSpace m s) (i : Fin m × Fin s) : |v i| ≤ ‖v‖ := by
    simpa [coordinateVector, EuclideanSpace.inner_single_left] using
      abs_real_inner_le_norm (coordinateVector i) v
  have hbound (v w : CoordinateSpace m s) :
      |(fderiv ℝ (fderiv ℝ ψ) x v) w| ≤ (d ^ 2 * C * ‖v‖) * ‖w‖ := by
    rw [← realHessian_bilinear ψ x v w]
    calc
      |∑ i, ∑ j, v i * realHessian ψ x i j * w j| ≤
          ∑ i, ∑ j, |v i * realHessian ψ x i j * w j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin m × Fin s, ∑ _j : Fin m × Fin s, ‖v‖ * C * ‖w‖ := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        simp only [abs_mul]
        exact mul_le_mul (mul_le_mul (hcoord v i) (hentry i j) (abs_nonneg _) (norm_nonneg _))
          (hcoord w j) (abs_nonneg _) (mul_nonneg (norm_nonneg _) hC)
      _ = (d ^ 2 * C * ‖v‖) * ‖w‖ := by simp [d]; ring
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sq_nonneg _) hC)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  exact hbound v w
theorem hessian_norm_le_of_quaternion_and_upper {n : ℕ}
    {ψ : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hψ : ContDiffAt ℝ 2 ψ x)
    (hA : (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosSemidef)
    {C : ℝ} (hC : 0 ≤ C)
    (hupper : ∀ v : CoordinateSpace n 4,
      (fderiv ℝ (fderiv ℝ ψ) x v) v ≤ C * ‖v‖ ^ 2) :
    ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ (Fintype.card (Fin n × Fin 4) : ℝ) ^ 2 *
      (((Fintype.card (Fin n × Fin 4) : ℝ) + 2) * C) := by
  apply hessian_norm_le_of_entry_bound ψ x (by positivity)
  exact realHessian_entry_abs_le hψ hC (realHessian_trace_nonneg_of_quaternion hψ hA) hupper
end Rp.Dir
end
end
section
open scoped Matrix RealInnerProductSpace
noncomputable section
namespace Rp.Dir
open Rp.Quat
theorem realRepresentation_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    realRepresentation Aᴴ = (realRepresentation A)ᵀ := by
  ext i j
  change (star (Rp.Quat.fourSlots i.2) * star (A j.1 i.1) * Rp.Quat.fourSlots j.2).re =
    (star (Rp.Quat.fourSlots j.2) * A j.1 i.1 * Rp.Quat.fourSlots i.2).re
  rw [← Quaternion.re_star (star (Rp.Quat.fourSlots j.2) * A j.1 i.1 * Rp.Quat.fourSlots i.2)]
  simp only [star_mul, star_star, mul_assoc]
theorem realRepresentation_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    realRepresentation (-A) = -realRepresentation A := by
  ext i j
  simp [realRepresentation]
theorem realRepresentation_skew {n : ℕ} {A : Matrix (Fin n) (Fin n) Q}
    (hA : Aᴴ = -A) : (realRepresentation A)ᵀ = -realRepresentation A := by
  rw [← realRepresentation_conjTranspose, hA, realRepresentation_neg]
theorem slotMatrix_mul_realRepresentation {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    slotMatrix n 4 Rp.Quat.fourSlots * realLift (realRepresentation A) =
      A * slotMatrix n 4 Rp.Quat.fourSlots := by
  have h := congrArg Matrix.conjTranspose (realRepresentation_mul_starSlot Aᴴ)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, ← realLift_transpose,
    realRepresentation_conjTranspose, Matrix.transpose_transpose] at h
  exact h
public def realVectorLift {ι : Type*} (x : ι → ℝ) : ι → Q := fun i ↦ algebraMap ℝ Q (x i)
theorem gradientMap_eq_slot_action {n : ℕ} (x : Fin n × Fin 4 → ℝ) :
    Rp.Quat.gradientMap Rp.Quat.fourSlots x = slotMatrix n 4 Rp.Quat.fourSlots *ᵥ realVectorLift x := by
  funext i
  simp [Rp.Quat.gradientMap, slotMatrix, realVectorLift, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro α _
  change x (i, α) • Rp.Quat.fourSlots α = Rp.Quat.fourSlots α * algebraMap ℝ Q (x (i, α))
  rw [Algebra.smul_def]
  exact Algebra.commutes (x (i, α)) (Rp.Quat.fourSlots α)
theorem realVectorLift_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    realVectorLift (realMatrixAction B x) = realLift B *ᵥ realVectorLift x := by
  funext i
  have hi := congrFun (Matrix.ofLp_toEuclideanCLM B x) i
  change algebraMap ℝ Q ((realMatrixAction B x) i) = _
  rw [show (realMatrixAction B x) i = (B *ᵥ x) i from hi]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, realLift, Matrix.map_apply,
    realVectorLift]
theorem gradientMap_realMatrixAction {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (x : CoordinateSpace n 4) :
    Rp.Quat.gradientMap Rp.Quat.fourSlots (realMatrixAction (realRepresentation A) x) =
      A *ᵥ Rp.Quat.gradientMap Rp.Quat.fourSlots x := by
  rw [gradientMap_eq_slot_action, realVectorLift_action,
    Matrix.mulVec_mulVec, slotMatrix_mul_realRepresentation,
    ← Matrix.mulVec_mulVec, ← gradientMap_eq_slot_action]
theorem quaternionPairing_gradient_re {n : ℕ} (x y : CoordinateSpace n 4) :
    (quaternionPairing (Rp.Quat.gradientMap Rp.Quat.fourSlots x) (Rp.Quat.gradientMap Rp.Quat.fourSlots y)).re =
      ⟪x, y⟫ := by
  rw [quaternionPairing, quaternion_re_sum]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    Fin.sum_univ_four]
  apply Finset.sum_congr rfl
  intro i _
  have hre (a b : Quaternion ℝ) :
      (star a * b).re = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
    rw [_root_.Quaternion.re_mul]
    simp only [_root_.Quaternion.re_star, _root_.Quaternion.imI_star,
      _root_.Quaternion.imJ_star, _root_.Quaternion.imK_star]; ring
  rw [hre]
  simp only [Rp.Quat.gradientMap_fourSlots]
  ring
theorem quaternionPairing_gradient_self {n : ℕ} (x : CoordinateSpace n 4) :
    quaternionPairing (Rp.Quat.gradientMap Rp.Quat.fourSlots x) (Rp.Quat.gradientMap Rp.Quat.fourSlots x) =
      ‖x‖ ^ 2 • (1 : Q) := by
  let q := quaternionPairing (Rp.Quat.gradientMap Rp.Quat.fourSlots x) (Rp.Quat.gradientMap Rp.Quat.fourSlots x)
  have hs : star q = q := star_quaternionPairing _ _
  have hI : q.imI = 0 := by
    have h := congrArg (fun a : Q ↦ a.imI) hs
    change -q.imI = q.imI at h
    linarith
  have hJ : q.imJ = 0 := by
    have h := congrArg (fun a : Q ↦ a.imJ) hs
    change -q.imJ = q.imJ at h
    linarith
  have hK : q.imK = 0 := by
    have h := congrArg (fun a : Q ↦ a.imK) hs
    change -q.imK = q.imK at h
    linarith
  have hR : q.re = ‖x‖ ^ 2 := by
    dsimp only [q]
    rw [quaternionPairing_gradient_re, real_inner_self_eq_norm_sq]
  change q = _
  ext <;> simp [hR, hI, hJ, hK]
theorem realMatrixAction_skew {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : Bᵀ = -B) (x y : EuclideanSpace ℝ ι) :
    ⟪x, realMatrixAction B y⟫ = -⟪realMatrixAction B x, y⟫ := by
  have hswap : ⟪realMatrixAction B x, y⟫ = ⟪y, realMatrixAction B x⟫ := real_inner_comm _ _
  rw [hswap]
  simp only [realMatrixAction, Matrix.inner_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hij := congrFun (congrFun hB i) j
  change B j i = -B i j at hij
  rw [hij]
  ring
end Rp.Dir
end
end
section
open scoped InnerProductSpace
noncomputable section
namespace Rp.Dir
open Rp.Quat
section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def realTangentProjection (ν v : E) : E := v - ⟪ν, v⟫_ℝ • ν
theorem realTangentProjection_tangent {ν : E} (hν : ‖ν‖ = 1) (v : E) :
    ⟪ν, realTangentProjection ν v⟫_ℝ = 0 := by
  simp [realTangentProjection, inner_sub_right, real_inner_smul_right,
    hν]
theorem realTangentProjection_norm {ν v : E} (hν : ‖ν‖ = 1) (hv : ‖v‖ ≤ 1) :
    ‖realTangentProjection ν v‖ ≤ 2 := by
  have hi : |⟪ν, v⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm ν v).trans (by simpa [hν] using hv)
  calc
    _ ≤ ‖v‖ + ‖⟪ν, v⟫_ℝ • ν‖ := norm_sub_le _ _
    _ = ‖v‖ + |⟪ν, v⟫_ℝ| := by rw [norm_smul, Real.norm_eq_abs, hν, mul_one]
    _ ≤ 2 := by linarith
theorem normal_remainder_abs_bound (H : E →L[ℝ] E →L[ℝ] ℝ) {ν v w : E}
    (hν : ‖ν‖ = 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hH : ∀ x y, H x y = H y x) {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht : ∀ x y, ⟪ν, x⟫_ℝ = 0 → ⟪ν, y⟫_ℝ = 0 → |H x y| ≤ T * ‖x‖ * ‖y‖)
    (hm : ∀ x, ⟪ν, x⟫_ℝ = 0 → |H ν x| ≤ M * ‖x‖) :
    |H v w - H ν ν * ⟪ν, v⟫_ℝ * ⟪ν, w⟫_ℝ| ≤ 4 * T + 4 * M := by
  let x := realTangentProjection ν v
  let y := realTangentProjection ν w
  have hx : ‖x‖ ≤ 2 := realTangentProjection_norm hν hv
  have hy : ‖y‖ ≤ 2 := realTangentProjection_norm hν hw
  have hx0 : ⟪ν, x⟫_ℝ = 0 := realTangentProjection_tangent hν v
  have hy0 : ⟪ν, y⟫_ℝ = 0 := realTangentProjection_tangent hν w
  have hav : |⟪ν, v⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm ν v).trans (by simpa [hν] using hv)
  have haw : |⟪ν, w⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm ν w).trans (by simpa [hν] using hw)
  have hxy : |H x y| ≤ 4 * T := by
    have hprod : ‖x‖ * ‖y‖ ≤ 4 := by
      calc
        _ ≤ 2 * 2 := mul_le_mul hx hy (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    calc
      _ ≤ T * ‖x‖ * ‖y‖ := ht x y hx0 hy0
      _ = T * (‖x‖ * ‖y‖) := mul_assoc _ _ _
      _ ≤ T * 4 := mul_le_mul_of_nonneg_left hprod hT
      _ = 4 * T := mul_comm _ _
  have hmx : |H ν x| ≤ 2 * M := (hm x hx0).trans (by nlinarith)
  have hmy : |H ν y| ≤ 2 * M := (hm y hy0).trans (by nlinarith)
  have hxterm : |⟪ν, w⟫_ℝ * H ν x| ≤ 2 * M := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right haw (abs_nonneg _)).trans (by simpa using hmx)
  have hyterm : |⟪ν, v⟫_ℝ * H ν y| ≤ 2 * M := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hav (abs_nonneg _)).trans (by simpa using hmy)
  have heq : H v w - H ν ν * ⟪ν, v⟫_ℝ * ⟪ν, w⟫_ℝ =
      H x y + ⟪ν, v⟫_ℝ * H ν y + ⟪ν, w⟫_ℝ * H ν x := by
    simp only [x, y, realTangentProjection, map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul]
    rw [hH v ν]
    ring
  rw [heq]
  calc
    _ ≤ |H x y + ⟪ν, v⟫_ℝ * H ν y| + |⟪ν, w⟫_ℝ * H ν x| := abs_add_le _ _
    _ ≤ (|H x y| + |⟪ν, v⟫_ℝ * H ν y|) + |⟪ν, w⟫_ℝ * H ν x| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 4 * T + 4 * M := by linarith
end Inner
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
public def hessianMapBound {n s : ℕ} (e : Fin s → Q) : ℝ := ‖hessianMatrixCLM (n := n) e‖
theorem hessianMapBound_nonneg {n s : ℕ} (e : Fin s → Q) : 0 ≤ hessianMapBound (n := n) e :=
  ContinuousLinearMap.opNorm_nonneg _
theorem hessianMap_norm_le {n s : ℕ} (e : Fin s → Q)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    ‖Rp.Quat.hessianMap e H‖ ≤ hessianMapBound (n := n) e * ‖H‖ :=
  (hessianMatrixCLM e).le_opNorm H
public def gradientCoordinateLinear {n s : ℕ} (e : Fin s → Q) :
    CoordinateSpace n s →ₗ[ℝ] (Fin n → Q) where
  toFun := fun x ↦ Rp.Quat.gradientMap e x
  map_add' := by
    intro x y
    funext i
    simp [Rp.Quat.gradientMap, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    funext i
    simp [Rp.Quat.gradientMap, PiLp.smul_apply, Finset.smul_sum, smul_smul]
public def gradientCoordinateCLM {n s : ℕ} (e : Fin s → Q) :
    CoordinateSpace n s →L[ℝ] (Fin n → Q) where
  toLinearMap := gradientCoordinateLinear e
  cont := (gradientCoordinateLinear e).continuous_of_finiteDimensional
theorem gradientMap_norm_le {n s : ℕ} (e : Fin s → Q) (v : CoordinateSpace n s) :
    ‖Rp.Quat.gradientMap e v‖ ≤ ‖gradientCoordinateCLM (n := n) e‖ * ‖v‖ :=
  (gradientCoordinateCLM e).le_opNorm v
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
theorem logRealOperator_symbol {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) :
    inner ℝ v (logRealOperator A v) = logPrincipalSymbol A v := by
  rw [logRealOperator, Rp.Ell.symmetricTraceDual_symbol, logOperatorFunctional_apply,
    operatorCoordinateMatrix_rankOne, Rp.Quat.hessianMap_rankOne]
  rfl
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
open InnerProductSpace
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem rankOne_quarter_pair (u v : E) (eps a : ℝ) :
    ((eps + a) / 4) • rankOne ℝ (u + v) (u + v) +
      ((eps - a) / 4) • rankOne ℝ (u - v) (u - v) =
    (eps / 2) • rankOne ℝ u u + (eps / 2) • rankOne ℝ v v +
      (1 / 2 : ℝ) • (a • rankOne ℝ u v) + (1 / 2 : ℝ) • (a • rankOne ℝ v u) := by
  ext x
  simp only [add_apply, smul_apply,
    rankOne_apply, inner_add_left, inner_sub_left]
  module
omit [FiniteDimensional ℝ E] in
theorem symmetric_rankOne_sum_transpose {I : Type*} [Fintype I]
    (b : I → E) (a : I → I → ℝ) (ha : ∀ i j, a i j = a j i) :
    (∑ j, ∑ i, a i j • rankOne ℝ (b j) (b i)) =
      ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [ha j i]
omit [FiniteDimensional ℝ E] in
theorem signed_pair_sum_eq {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (a : I → I → ℝ) (ha : ∀ i j, a i j = a j i)
    (eps : ℝ) :
    (∑ j, ∑ i, (((eps + a i j) / 4) • rankOne ℝ (b i + b j) (b i + b j) +
      ((eps - a i j) / 4) • rankOne ℝ (b i - b j) (b i - b j))) =
      (eps * Fintype.card I) • ContinuousLinearMap.id ℝ E +
        ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  have hdiag1 : (∑ _j : I, ∑ i : I, rankOne ℝ (b i) (b i)) =
      (Fintype.card I : ℝ) • ContinuousLinearMap.id ℝ E := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      b.sum_rankOne_eq_id]
  have hdiag2 : (∑ j : I, ∑ _i : I, rankOne ℝ (b j) (b j)) =
      (Fintype.card I : ℝ) • ContinuousLinearMap.id ℝ E := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Finset.smul_sum, b.sum_rankOne_eq_id]
  simp_rw [rankOne_quarter_pair, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [hdiag1, hdiag2, symmetric_rankOne_sum_transpose b a ha]
  module
end Rp.Ell
end
end
section
open InnerProductSpace
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {I : Type*} [Fintype I] [DecidableEq I]
public def offDiagonal (a : I → I → ℝ) (i j : I) : ℝ := if i = j then 0 else a i j
omit [Fintype I] in
theorem offDiagonal_symmetric {a : I → I → ℝ} (ha : ∀ i j, a i j = a j i) :
    ∀ i j, offDiagonal a i j = offDiagonal a j i := by
  intro i j
  by_cases h : i = j
  · subst j; rfl
  · simp only [offDiagonal, h, Ne.symm h, ite_false, ha i j]
omit [FiniteDimensional ℝ E] in
theorem diagonal_offDiagonal_sum (b : I → E) (a : I → I → ℝ) :
    (∑ j, a j j • rankOne ℝ (b j) (b j)) +
      ∑ j, ∑ i, offDiagonal a i j • rankOne ℝ (b i) (b j) =
      ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  have hsplit (i j : I) : a i j • rankOne ℝ (b i) (b j) =
      (if i = j then a j j • rankOne ℝ (b j) (b j) else 0) +
        offDiagonal a i j • rankOne ℝ (b i) (b j) := by
    by_cases h : i = j
    · subst j; simp [offDiagonal]
    · simp [offDiagonal, h]
  symm
  calc
    (∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j)) =
        ∑ j, ∑ i, ((if i = j then a j j • rankOne ℝ (b j) (b j) else 0) +
          offDiagonal a i j • rankOne ℝ (b i) (b j)) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact hsplit i j
    _ = _ := by simp [Finset.sum_add_distrib]
omit [FiniteDimensional ℝ E] in
theorem signed_frame_decomposition (b : OrthonormalBasis I ℝ E)
    (a : I → I → ℝ) (ha : ∀ i j, a i j = a j i) (eps : ℝ) :
    (∑ j, (a j j - eps * Fintype.card I) • rankOne ℝ (b j) (b j)) +
      (∑ j, ∑ i,
        (((eps + offDiagonal a i j) / 4) • rankOne ℝ (b i + b j) (b i + b j) +
        ((eps - offDiagonal a i j) / 4) • rankOne ℝ (b i - b j) (b i - b j))) =
      ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  rw [signed_pair_sum_eq b (offDiagonal a) (offDiagonal_symmetric ha) eps]
  simp_rw [sub_smul]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, b.sum_rankOne_eq_id,
    ← diagonal_offDiagonal_sum b a]
  abel
theorem frame_coefficients_lower {a : I → I → ℝ} {lam eps : ℝ}
    (hdiag : ∀ i, lam ≤ a i i) (hsmall : ∀ i j, |offDiagonal a i j| ≤ eps / 2)
    (hsize : eps * Fintype.card I ≤ lam / 2) :
    (∀ i, lam / 2 ≤ a i i - eps * Fintype.card I) ∧
      (∀ i j, eps / 8 ≤ (eps + offDiagonal a i j) / 4 ∧
        eps / 8 ≤ (eps - offDiagonal a i j) / 4) := by
  constructor
  · intro i; linarith [hdiag i]
  · intro i j
    have h := abs_le.mp (hsmall i j)
    constructor <;> linarith [h.1, h.2]
end Rp.Ell
end
end
section
open Set InnerProductSpace
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def frameNeighborhood (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (eps : ℝ) : Set (E →L[ℝ] E) :=
  {A | ∀ i j, i ≠ j → |inner ℝ (b i) (A (b j))| < eps}
omit [FiniteDimensional ℝ E] in
theorem isOpen_frameNeighborhood (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (eps : ℝ) : IsOpen (frameNeighborhood b eps) := by
  have heq : frameNeighborhood b eps =
      ⋂ i, ⋂ j, {A : E →L[ℝ] E | i ≠ j → |inner ℝ (b i) (A (b j))| < eps} := by
    ext A
    simp [frameNeighborhood]
  rw [heq]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases hij : i = j
  · simp [hij]
  · have hc : Continuous (fun A : E →L[ℝ] E ↦ inner ℝ (b i) (A (b j))) :=
      continuous_const.inner (continuous_id.clm_apply continuous_const)
    simpa only [ne_eq, hij, not_false_eq_true, true_implies] using
      isOpen_lt hc.abs (continuous_const : Continuous (fun _ : E →L[ℝ] E ↦ eps))
theorem exists_frameNeighborhood (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E, A ∈ frameNeighborhood b eps := by
  let b := hA.eigenvectorBasis rfl
  refine ⟨b, ?_⟩
  intro i j hij
  change |inner ℝ (b i) (A.toLinearMap (b j))| < eps
  have he : A.toLinearMap (b j) = (hA.eigenvalues rfl j : ℝ) • b j :=
    hA.apply_eigenvectorBasis rfl j
  rw [he, inner_smul_right, b.orthonormal.inner_eq_zero hij, mul_zero, abs_zero]
  exact heps
theorem finite_basis_cover {K : Set (E →L[ℝ] E)} (hK : IsCompact K)
    (hself : ∀ A ∈ K, A.toLinearMap.IsSymmetric) {eps : ℝ} (heps : 0 < eps) :
    ∃ bs : Finset (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E),
      ∀ A ∈ K, ∃ b ∈ bs, A ∈ frameNeighborhood b eps := by
  classical
  obtain ⟨bs, hbs⟩ := hK.elim_finite_subcover (fun b ↦ frameNeighborhood b eps)
    (fun b ↦ isOpen_frameNeighborhood b eps) (by
      intro A hAK
      obtain ⟨b, hb⟩ := exists_frameNeighborhood A (hself A hAK) heps
      exact mem_iUnion.mpr ⟨b, hb⟩)
  refine ⟨bs, ?_⟩
  intro A hAK
  obtain ⟨b, hb⟩ := mem_iUnion.mp (hbs hAK)
  obtain ⟨hb, hAb⟩ := mem_iUnion.mp hb
  exact ⟨b, hb, hAb⟩
end Rp.Ell
end
end
section
open Set InnerProductSpace Metric
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem norm_le_of_nonneg_quadratic (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) {L : ℝ} (hL : 0 ≤ L)
    (hlo : ∀ x, 0 ≤ inner ℝ x (A x))
    (hhi : ∀ x, inner ℝ x (A x) ≤ L * ‖x‖ ^ 2) : ‖A‖ ≤ L := by
  rw [A.norm_eq_iSup_rayleighQuotient hA]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simpa [hx] using hL
  have hx0 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  change |inner ℝ (A x) x / ‖x‖ ^ 2| ≤ L
  rw [← real_inner_comm (A x) x, abs_of_nonneg (div_nonneg (hlo x) (sq_nonneg _))]
  exact (div_le_iff₀ hx0).mpr (hhi x)
omit [FiniteDimensional ℝ E] in
theorem isClosed_symmetric_operators :
    IsClosed {A : E →L[ℝ] E | A.toLinearMap.IsSymmetric} := by
  change IsClosed {A : E →L[ℝ] E | ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro y
  exact isClosed_eq ((continuous_id.clm_apply continuous_const).inner continuous_const)
    (continuous_const.inner (continuous_id.clm_apply continuous_const))
theorem isCompact_symmetric_norm_ball (L : ℝ) :
    IsCompact (closedBall (0 : E →L[ℝ] E) L ∩
      {A : E →L[ℝ] E | A.toLinearMap.IsSymmetric}) :=
  (isCompact_closedBall _ _).inter_right isClosed_symmetric_operators
theorem finite_basis_uniform_quadratic {L eps : ℝ} (hL : 0 ≤ L) (heps : 0 < eps) :
    ∃ bs : Finset (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E),
      ∀ A : E →L[ℝ] E, A.toLinearMap.IsSymmetric →
        (∀ x, 0 ≤ inner ℝ x (A x)) →
        (∀ x, inner ℝ x (A x) ≤ L * ‖x‖ ^ 2) →
        ∃ b ∈ bs, A ∈ frameNeighborhood b eps := by
  obtain ⟨bs, hbs⟩ := finite_basis_cover (isCompact_symmetric_norm_ball (E := E) L)
    (fun _ h ↦ h.2) heps
  refine ⟨bs, ?_⟩
  intro A hA hlo hhi
  apply hbs A
  exact ⟨by simpa using norm_le_of_nonneg_quadratic A hA hL hlo hhi, hA⟩
end Rp.Ell
end
end
section
open Set
open scoped ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem quaternionHessian_posDef_on_regular_sublevel {n : ℕ}
    {r ψ F : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hF : Continuous F)
    (hFpos : ∀ x, r x ≤ 0 → 0 < F x)
    (hpos : ∀ x, r x < 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef)
    (heq : ∀ x, r x < 0 → Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ x) = F x) :
    ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef := by
  have hpsd := quaternionHessian_posSemidef_on_regular_sublevel hr hreg hψ
    (fun x hx ↦ hpos x (neg_of_mem_interior_regular_sublevel hreg hx))
  have hclosed := equality_on_regular_sublevel_of_interior hr hreg
    (continuous_mooreHessian Rp.Quat.fourSlots hψ) hF
    (fun x hx ↦ heq x (neg_of_mem_interior_regular_sublevel hreg hx))
  intro x hx
  apply complexify_posDef_of_posSemidef_mooreDet_pos _ (hpsd x hx)
  rw [hclosed x hx]
  exact hFpos x hx
theorem logRealOperator_norm_le_of_symbol {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Q) {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (h : ∀ v : CoordinateSpace n 4,
      c * ‖v‖ ^ 2 ≤ logPrincipalSymbol A v ∧ logPrincipalSymbol A v ≤ C * ‖v‖ ^ 2) :
    ‖logRealOperator A‖ ≤ C := by
  apply Rp.Ell.norm_le_of_nonneg_quadratic _ (logRealOperator_isSymmetric A) hC
  · intro v
    rw [logRealOperator_symbol]
    exact (mul_nonneg hc (sq_nonneg _)).trans (h v).1
  · intro v
    rw [logRealOperator_symbol]
    exact (h v).2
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
open Filter Set
open scoped Matrix Topology
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem complexify_trace_eq_zero_of_skew {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (hA : Aᴴ = -A) : (Rp.Moore.complexify A).trace.re = 0 := by
  have hdiag (i : Fin n) : (A i i).re = 0 := by
    have h := congrArg (fun B : Matrix (Fin n) (Fin n) Q ↦ (B i i).re) hA
    simp at h
    linarith
  rw [Rp.Moore.complexify_trace_real]
  simp only [hdiag, Finset.sum_const_zero, mul_zero]
theorem mooreDifferential_skew_congruence {n : ℕ} (H A : Matrix (Fin n) (Fin n) Q)
    (hA : Aᴴ = -A) : Rp.Moore.mooreDifferential n H (Aᴴ * H + H * A) = 0 := by
  have hAt : (Aᴴ)ᴴ = -(Aᴴ) := by
    rw [Matrix.conjTranspose_conjTranspose, hA, neg_neg]
  have h := Rp.Moore.mooreDifferential_congruence n H Aᴴ
  rw [complexify_trace_eq_zero_of_skew Aᴴ hAt] at h
  simpa only [Matrix.conjTranspose_conjTranspose, zero_mul] using h
theorem mooreLinearization_rigid_eq {n : ℕ} {ψ F : CoordinateSpace n 4 → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (e : CoordinateSpace n 4) (A : Matrix (Fin n) (Fin n) Q)
    (hA : Aᴴ = -A) {x : CoordinateSpace n 4} (hF : DifferentiableAt ℝ F x)
    (heq : (fun y ↦ Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ y)) =ᶠ[𝓝 x] F) :
    mooreLinearization (quaternionHessian Rp.Quat.fourSlots ψ)
        (affineDerivative ψ e (realMatrixAction (realRepresentation A))) x =
      affineDerivative F e (realMatrixAction (realRepresentation A)) x := by
  have hc : Rp.Moore.mooreDifferential n (quaternionHessian Rp.Quat.fourSlots ψ x)
      (quaternionHessian Rp.Quat.fourSlots ψ x * A + Aᴴ * quaternionHessian Rp.Quat.fourSlots ψ x) = 0 := by
    simpa only [add_comm] using mooreDifferential_skew_congruence (quaternionHessian Rp.Quat.fourSlots ψ x) A hA
  unfold mooreLinearization
  rw [quaternionHessian_affineDerivative hψ, add_assoc, Rp.Moore.mooreDifferential_add, hc, add_zero]
  exact mooreLinearization_directional_eq hψ
    (e + realMatrixAction (realRepresentation A) x) hF heq
end Rp.Dir
end
end
section
open Filter Set
open scoped Topology ComplexOrder Matrix
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem affineDerivative_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (e : E) (A : E →L[ℝ] E) :
    affineDerivative (fun y ↦ f y + g y) e A =
      fun y ↦ affineDerivative f e A y + affineDerivative g e A y := by
  funext x
  have hd : fderiv ℝ (fun y ↦ f y + g y) x = fderiv ℝ f x + fderiv ℝ g x :=
    ((hf x).hasFDerivAt.add (hg x).hasFDerivAt).fderiv
  unfold affineDerivative
  rw [hd]
  rfl
theorem mooreDifferential_abs_le_identity {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) Q) (hA : (Rp.Moore.complexify A).PosDef) (C : ℝ)
    (hplus : (Rp.Moore.complexify (D + C • 1)).PosSemidef)
    (hminus : (Rp.Moore.complexify ((-1 : ℝ) • D + C • 1)).PosSemidef) :
    |Rp.Moore.mooreDifferential n A D| ≤ C * Rp.Moore.mooreDifferential n A 1 := by
  have hp := Rp.Moore.mooreDifferential_nonneg_of_posDef A (D + C • 1) hA hplus
  have hm := Rp.Moore.mooreDifferential_nonneg_of_posDef A ((-1 : ℝ) • D + C • 1) hA hminus
  simp only [Rp.Moore.mooreDifferential_add, Rp.Moore.mooreDifferential_smul] at hp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem mooreLinearization_rigid_remainder {n : ℕ}
    {B₀ u F : CoordinateSpace n 4 → ℝ}
    (hB₀ : ContDiff ℝ 3 B₀) (hu : ContDiff ℝ 3 u)
    (e : CoordinateSpace n 4) (R : Matrix (Fin n) (Fin n) Q) (hR : Rᴴ = -R)
    {x : CoordinateSpace n 4} (hF : DifferentiableAt ℝ F x)
    (heq : (fun y ↦ Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots (fun z ↦ B₀ z + u z) y))
      =ᶠ[𝓝 x] F) :
    mooreLinearization (quaternionHessian Rp.Quat.fourSlots (fun z ↦ B₀ z + u z))
      (affineDerivative u e (realMatrixAction (realRepresentation R))) x =
      affineDerivative F e (realMatrixAction (realRepresentation R)) x -
      mooreLinearization (quaternionHessian Rp.Quat.fourSlots (fun z ↦ B₀ z + u z))
        (affineDerivative B₀ e (realMatrixAction (realRepresentation R))) x := by
  have hid := mooreLinearization_rigid_eq (hB₀.add hu) e R hR hF heq
  rw [affineDerivative_add (hB₀.differentiable (by norm_num))
    (hu.differentiable (by norm_num))] at hid
  have hb : ContDiff ℝ 2 (affineDerivative B₀ e (realMatrixAction (realRepresentation R))) :=
    contDiff_affineDerivative hB₀ (by norm_num) _ _
  have hh : ContDiff ℝ 2 (affineDerivative u e (realMatrixAction (realRepresentation R))) :=
    contDiff_affineDerivative hu (by norm_num) _ _
  have hadd := mooreLinearization_add_smul
    (quaternionHessian Rp.Quat.fourSlots (fun z ↦ B₀ z + u z)) hb hh 1 x
  simp only [one_smul, one_mul] at hadd
  rw [hadd] at hid
  linarith
theorem mooreLinearization_rigid_forcing {n : ℕ}
    {B₀ u F : CoordinateSpace n 4 → ℝ}
    (hB₀ : ContDiff ℝ 3 B₀) (hu : ContDiff ℝ 3 u)
    (e : CoordinateSpace n 4) (R : Matrix (Fin n) (Fin n) Q) (hR : Rᴴ = -R)
    {x : CoordinateSpace n 4} (hF : DifferentiableAt ℝ F x)
    (heq : (fun y ↦ Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots (fun z ↦ B₀ z + u z) y))
      =ᶠ[𝓝 x] F) {κ L K : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hA : (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots (fun z ↦ B₀ z + u z) x)).PosDef)
    (htrace : κ ≤ Rp.Moore.mooreDifferential n
      (quaternionHessian Rp.Quat.fourSlots (fun z ↦ B₀ z + u z) x) 1)
    (hFbound : |affineDerivative F e (realMatrixAction (realRepresentation R)) x| ≤ L)
    (hplus : (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots
      (affineDerivative B₀ e (realMatrixAction (realRepresentation R))) x + K • 1)).PosSemidef)
    (hminus : (Rp.Moore.complexify ((-1 : ℝ) • quaternionHessian Rp.Quat.fourSlots
      (affineDerivative B₀ e (realMatrixAction (realRepresentation R))) x + K • 1)).PosSemidef) :
    |mooreLinearization (quaternionHessian Rp.Quat.fourSlots (fun z ↦ B₀ z + u z))
      (affineDerivative u e (realMatrixAction (realRepresentation R))) x| ≤
      (L / κ + K) * Rp.Moore.mooreDifferential n
        (quaternionHessian Rp.Quat.fourSlots (fun z ↦ B₀ z + u z) x) 1 := by
  let A := quaternionHessian Rp.Quat.fourSlots (fun z ↦ B₀ z + u z) x
  let D := quaternionHessian Rp.Quat.fourSlots
    (affineDerivative B₀ e (realMatrixAction (realRepresentation R))) x
  have hDb : |Rp.Moore.mooreDifferential n A D| ≤ K * Rp.Moore.mooreDifferential n A 1 :=
    mooreDifferential_abs_le_identity A D hA K hplus hminus
  have hLb : L ≤ (L / κ) * Rp.Moore.mooreDifferential n A 1 := by
    have h := mul_le_mul_of_nonneg_left htrace (div_nonneg hL hκ.le)
    rwa [div_mul_cancel₀ _ hκ.ne'] at h
  rw [mooreLinearization_rigid_remainder hB₀ hu e R hR hF heq]
  calc
    _ ≤ |affineDerivative F e (realMatrixAction (realRepresentation R)) x| +
        |Rp.Moore.mooreDifferential n A D| := by
      simpa only [A, D, mooreLinearization, sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (affineDerivative F e (realMatrixAction (realRepresentation R)) x)
          0 (Rp.Moore.mooreDifferential n A D))
    _ ≤ L + K * Rp.Moore.mooreDifferential n A 1 := add_le_add hFbound hDb
    _ ≤ (L / κ) * Rp.Moore.mooreDifferential n A 1 + K * Rp.Moore.mooreDifferential n A 1 :=
      add_le_add hLb le_rfl
    _ = _ := by ring
end Rp.Dir
end
end
section
open Set Filter
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
private theorem continuous_complex_pair {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (⟨f x, g x⟩ : ℂ)) := by
  have heq : (fun x ↦ (⟨f x, g x⟩ : ℂ)) =
      (fun x ↦ (f x : ℂ) + (g x : ℂ) * Complex.I) := by
    funext x
    apply Complex.ext <;> simp
  rw [heq]
  exact (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp hg).mul continuous_const)
theorem continuous_complexify_map {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : Continuous A) :
    Continuous (fun x ↦ Rp.Moore.complexify (A x)) := by
  apply continuous_pi
  rintro ⟨i, α⟩
  apply continuous_pi
  rintro ⟨j, β⟩
  have ha : Continuous (fun x ↦ A x i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hA)
  fin_cases α <;> fin_cases β
  · exact continuous_complex_pair (Quaternion.continuous_re.comp ha) (Quaternion.continuous_imI.comp ha)
  · exact continuous_complex_pair (Quaternion.continuous_imJ.comp ha) (Quaternion.continuous_imK.comp ha)
  · exact continuous_complex_pair (Quaternion.continuous_imJ.comp ha).neg (Quaternion.continuous_imK.comp ha)
  · exact continuous_complex_pair (Quaternion.continuous_re.comp ha) (Quaternion.continuous_imI.comp ha).neg
theorem complexify_shift_posSemidef {n : ℕ} (D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : D.IsHermitian) {K : ℝ} (hK : ‖Rp.Moore.complexify D‖ ≤ K) :
    (Rp.Moore.complexify (D + K • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef ∧
    (Rp.Moore.complexify (-D + K • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef := by
  have hself : IsSelfAdjoint (Rp.Moore.complexify D) := Rp.Moore.complexify_isHermitian hD
  have hupper : Rp.Moore.complexify D ≤ ‖Rp.Moore.complexify D‖ • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hself.le_algebraMap_norm_self
  have hlower : -(‖Rp.Moore.complexify D‖ • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)) ≤ Rp.Moore.complexify D := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hself.neg_algebraMap_norm_le_self
  have hm : ‖Rp.Moore.complexify D‖ • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) ≤ K • 1 :=
    smul_le_smul_of_nonneg_right hK (Matrix.PosSemidef.one.nonneg)
  have hneg : Rp.Moore.complexify (-D) = -Rp.Moore.complexify D := by
    simpa only [neg_one_smul] using Rp.Moore.complexify_real_smul (-1 : ℝ) D
  constructor
  · apply Matrix.nonneg_iff_posSemidef.mp
    rw [Rp.Moore.complexify_add, Rp.Moore.complexify_real_smul, Rp.Moore.complexify_one]
    have h := sub_nonneg.mpr ((neg_le_neg hm).trans hlower)
    simpa only [sub_neg_eq_add] using h
  · apply Matrix.nonneg_iff_posSemidef.mp
    rw [Rp.Moore.complexify_add, hneg, Rp.Moore.complexify_real_smul, Rp.Moore.complexify_one]
    have h := sub_nonneg.mpr (hupper.trans hm)
    simpa only [sub_eq_add_neg, add_comm] using h
end Rp.Dir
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
namespace C2Holder
variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
public def value (f : C2Holder (F := F) hΩK α) : K →ᵇ F := f.val.1
public def firstDerivative (f : C2Holder (F := F) hΩK α) : K →ᵇ (E →L[ℝ] F) := f.val.2.1
public def secondDerivative (f : C2Holder (F := F) hΩK α) : K →ᵇ (E →L[ℝ] E →L[ℝ] F) :=
  Rp.Hld.HolderMap.value f.val.2.2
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
open Set Module
open scoped BoundedContinuousFunction
noncomputable section
namespace Rp.Hld
open Rp.Dir
theorem exists_uniform_C2Holder {E F J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) {α N : ℝ}
    (hα : 0 ≤ α) (hN : 0 ≤ N) (f : J → E → F)
    (hf : ∀ i, ContDiff ℝ 2 (f i))
    (h₀ : ∀ i x, x ∈ K → ‖f i x‖ ≤ N)
    (h₁ : ∀ i x, x ∈ K → ‖fderiv ℝ (f i) x‖ ≤ N)
    (h₂ : ∀ i x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (f i)) x‖ ≤ N)
    (hh : ∀ i x, x ∈ K → ∀ y, y ∈ K →
      ‖fderiv ℝ (fderiv ℝ (f i)) x - fderiv ℝ (fderiv ℝ (f i)) y‖ ≤ N * (dist x y) ^ α) :
    ∃ Φ : J → C2Holder (F := F) hΩK α, ∀ i, ‖Φ i‖ ≤ N ∧
      (∀ x : K, Rp.Hld.C2Holder.value (Φ i) x = f i x) ∧
      (∀ x : K, Rp.Hld.C2Holder.firstDerivative (Φ i) x = fderiv ℝ (f i) x) ∧
      (∀ x : K, Rp.Hld.C2Holder.secondDerivative (Φ i) x = fderiv ℝ (fderiv ℝ (f i)) x) := by
  let Φ := fun i ↦ Rp.Hld.C2Holder.ofContDiff hΩ hΩK hα (f i) (hf i) (h₀ i) (h₁ i) (h₂ i) (hh i)
  refine ⟨Φ, fun i ↦ ⟨?_, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  apply Rp.Hld.C2Holder.norm_le_of_bounds hα hN
  · intro x; exact h₀ i x x.property
  · intro x; exact h₁ i x x.property
  · intro x; exact h₂ i x x.property
  · intro x y; exact hh i x x.property y y.property
theorem latticePeriodic_of_value_eq {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (hK : Rp.Dir.LatticePeriodic e b (fun x ↦ x ∈ K))
    (u : C2Holder (F := F) hΩK α) (f : E → F)
    (hf : Rp.Dir.LatticePeriodic e b f) (hu : ∀ x : K, Rp.Hld.C2Holder.value u x = f x) :
    Rp.Dir.LatticePeriodic e b (boundedZeroExtension (Rp.Hld.C2Holder.value u)) := by
  intro x l
  let y := e.symm ((e x).1 + (l : P), (e x).2)
  have hy : y ∈ K ↔ x ∈ K := Iff.of_eq (hK x l)
  by_cases hx : x ∈ K
  · change boundedZeroExtension _ y = boundedZeroExtension _ x
    rw [boundedZeroExtension_apply _ (hy.mpr hx), boundedZeroExtension_apply _ hx, hu, hu]
    exact hf x l
  · have hy' : y ∉ K := fun h ↦ hx (hy.mp h)
    change boundedZeroExtension _ y = boundedZeroExtension _ x
    simp only [boundedZeroExtension, Rp.Dir.zeroExtend, dif_neg hx, dif_neg hy']
end Rp.Hld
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
theorem exists_lattice_second_derivative_bound
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r f : E → ℝ} (hr : Continuous r)
    (hrper : LatticePeriodic e lat r) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hf : ContDiff ℝ 2 f) (hfper : LatticePeriodic e lat f) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M := by
  apply exists_lattice_norm_bound e lat hC hr hrper hbounded
    _ hfper.fderiv.fderiv
  exact ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right
    (m := 0) (by norm_num)).continuous.continuousOn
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
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem uniform_solution_barriers_bounded_density_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {B₀ r : CoordinateSpace n 4 → ℝ}
    (hne : {x | r x ≤ 0}.Nonempty)
    (hB₀ : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hBper : LatticePeriodic e lat B₀) (hrper : LatticePeriodic e lat r)
    (hA : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots B₀ x)).PosSemidef)
    (hR : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef)
    (hzero : ∀ x, r x ≤ 0 → Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots B₀ x) = 0)
    {m U : ℝ} (hm : 0 < m) :
    ∃ b B : ℝ, 0 < b ∧ b ≤ B ∧ ∀ F : CoordinateSpace n 4 → ℝ,
      (∀ x, r x ≤ 0 → m ≤ F x) → (∀ x, r x ≤ 0 → F x ≤ U) →
      ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 2 u →
      LatticePeriodic e lat u →
      (∀ x, r x < 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 → Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      (∀ x, r x = 0 → u x = 0) →
      ∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x := by
  let K := latticeSublevelCell e lat C r
  have hK : IsCompact K := isCompact_latticeSublevelCell e lat hC hr.continuous
  have hKD : K ⊆ {x | r x ≤ 0} := inter_subset_right
  have hrep (x) (hx : r x ≤ 0) : latticeRepresentative e lat x ∈ K :=
    latticeRepresentative_mem_sublevelCell e lat hrper hbounded hx
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, hrep x hx⟩
  let A := quaternionHessian Rp.Quat.fourSlots B₀
  let R := quaternionHessian Rp.Quat.fourSlots r
  have hAc : Continuous A := continuous_quaternionHessian Rp.Quat.fourSlots hB₀
  have hRc : Continuous R := continuous_quaternionHessian Rp.Quat.fourSlots hr
  obtain ⟨B, hB1, hlarge⟩ := exists_uniform_large_moore_barrier hn hK hKne
    A R (fun _ ↦ U) (fun x hx ↦ hA x (hKD hx)) (fun x hx ↦ hR x (hKD hx))
    ((Rp.Moore.continuous_mooreDet n).comp hRc).continuousOn continuousOn_const
  obtain ⟨b, hb, hb1, hsmall⟩ := exists_uniform_small_moore_barrier hK hKne
    A R (fun _ ↦ m) (fun x hx ↦ hzero x (hKD hx)) continuousOn_const (fun _ _ ↦ hm)
    (continuous_mooreAffineDifferential A R hAc hRc).continuousOn
  have hbB : b ≤ B := hb1.trans hB1
  have hboundsD (x) (hx : r x ≤ 0) :
      Rp.Moore.mooreDet n (A x + b • R x) < m ∧ U < Rp.Moore.mooreDet n (A x + B • R x) := by
    have hsmall' := hsmall _ (hrep x hx)
    have hlarge' := hlarge _ (hrep x hx)
    dsimp only [A, R] at hsmall' hlarge' ⊢
    simpa only [(hBper.quaternionHessian Rp.Quat.fourSlots).representative,
      (hrper.quaternionHessian Rp.Quat.fourSlots).representative] using And.intro hsmall' hlarge'
  refine ⟨b, B, hb, hbB, ?_⟩
  intro F hmin hmax u hu huper husol heq hubd
  have hB : 0 < B := hb.trans_le hbB
  have hlower : ∀ x, r x ≤ 0 → B₀ x + B • r x ≤ B₀ x + u x := by
    apply quaternionic_dirichlet_comparison_lattice hn e lat hC
      (hB₀.add (hr.const_smul B)) (hB₀.add hu) hr hbounded hrper
      (hBper.add (hrper.smul B)) (hBper.add huper) (fun x hx ↦ hR x hx.le)
    · intro x hx
      rw [quaternionHessian_add_smul Rp.Quat.fourSlots hB₀ hr]
      exact moore_barrier_matrix_posDef _ _ (hA x hx.le) (hR x hx.le) hB
    · intro x hx
      rw [heq x hx, quaternionHessian_add_smul Rp.Quat.fourSlots hB₀ hr]
      exact (hmax x hx.le).trans (hboundsD x hx.le).2.le
    · intro x hx
      simp [hx, hubd x hx]
  have hupper : ∀ x, r x ≤ 0 → B₀ x + u x ≤ B₀ x + b • r x := by
    apply quaternionic_dirichlet_comparison_lattice hn e lat hC
      (hB₀.add hu) (hB₀.add (hr.const_smul b)) hr hbounded hrper
      (hBper.add huper) (hBper.add (hrper.smul b)) (fun x hx ↦ hR x hx.le) husol
    · intro x hx
      rw [heq x hx, quaternionHessian_add_smul Rp.Quat.fourSlots hB₀ hr]
      exact (hboundsD x hx.le).1.le.trans (hmin x hx.le)
    · intro x hx
      simp [hx, hubd x hx]
  intro x hx
  constructor
  · simpa only [smul_eq_mul, add_le_add_iff_left] using hlower x hx
  · simpa only [smul_eq_mul, add_le_add_iff_left] using hupper x hx
end Rp.Dir
end
end
section
open Set Filter Metric
open scoped Topology ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem translated_patch_interior {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (a : CoordinateSpace n 4) {R : ℝ} {y : CoordinateSpace n 4}
    (hy : y ∈ interior (sublevelPatch (fun z ↦ r (a + z)) R)) :
    a + y ∈ interior {z | r z ≤ 0} := by
  have hsub : sublevelPatch (fun z ↦ r (a + z)) R ⊆
      (fun z ↦ a + z) ⁻¹' {z | r z ≤ 0} := fun _ h ↦ h.1
  exact (Homeomorph.addLeft a).isOpenMap.interior_preimage_subset_preimage_interior
    (interior_mono hsub hy)
theorem boundary_mixed_hessian_centered {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {u r : CoordinateSpace n 4 → ℝ} {x e v : CoordinateSpace n 4}
    {B : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4} {a C D F r₀ : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F) (hr₀ : 0 < r₀)
    (hu : ContDiff ℝ 3 u) (hr : ContDiff ℝ 2 r) (hrx : r x = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (he : fderiv ℝ r x e = 0) (hBv : fderiv ℝ r x (B v) = 0)
    (hinward : fderiv ℝ r x v < 0)
    (hA : ∀ y ∈ interior {z | r z ≤ 0}, (Rp.Moore.complexify (A y)).PosDef)
    (hconvex : ∀ y ∈ interior {z | r z ≤ 0},
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r y - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hL : ∀ y ∈ interior {z | r z ≤ 0}, ‖y - x‖ ≤ 1 →
      |mooreLinearization A (affineDerivative u (e - B x) B) y| ≤ F * Rp.Moore.mooreDifferential n (A y) 1)
    (hlevel : ∀ y, r y ≤ 0 → ‖y - x‖ ≤ 1 → r y = 0 →
      |affineDerivative u (e - B x) B y| ≤ C * ‖y - x‖ ^ 2)
    (hsize : ∀ y, r y ≤ 0 → ‖y - x‖ ≤ 1 → |affineDerivative u (e - B x) B y| ≤ D) :
    |fderiv ℝ (fderiv ℝ u) x v e| ≤ -((F + 8 * (C + D)) / r₀) * fderiv ℝ r x v := by
  let ut := fun y ↦ u (x + y)
  let rt := fun y ↦ r (x + y)
  let At := fun y ↦ A (x + y)
  have hut : ContDiff ℝ 3 ut := hu.comp (contDiff_const.add contDiff_id)
  have hrt : ContDiff ℝ 2 rt := hr.comp (contDiff_const.add contDiff_id)
  have hrt0 : rt 0 = 0 := by simpa [rt] using hrx
  have hfac : fderiv ℝ ut 0 = a • fderiv ℝ rt 0 := by
    simpa only [ut, rt, fderiv_comp_add_left, add_zero] using hfactor
  have het : fderiv ℝ rt 0 e = 0 := by simpa only [rt, fderiv_comp_add_left, add_zero] using he
  have hBvt : fderiv ℝ rt 0 (B v) = 0 := by simpa only [rt, fderiv_comp_add_left, add_zero] using hBv
  have hint : fderiv ℝ rt 0 v < 0 := by simpa only [rt, fderiv_comp_add_left, add_zero] using hinward
  have hXt : affineDerivative ut e B = fun y ↦ affineDerivative u (e - B x) B (x + y) := by
    funext y
    exact affineDerivative_translation u x e y B
  have h := boundary_mixed_hessian_on_patch hn (A := At) (R := 1) (by norm_num) hC hD hF hr₀
    hut hrt hrt0 hfac het hBvt hint
    (fun y hy ↦ hA (x + y) (translated_patch_interior r x hy))
    (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y hy hry ↦ ?_) (fun y hy ↦ ?_)
  · simpa only [ut, rt, second_fderiv_translation, fderiv_comp_add_left, add_zero, one_pow, div_one] using h
  · simpa only [rt, quaternionHessian_translation] using
      hconvex (x + y) (translated_patch_interior r x hy)
  · rw [hXt, mooreLinearization_translation]
    have hy' : ‖(x + y) - x‖ ≤ 1 := by
      simpa only [add_sub_cancel_left, mem_closedBall, dist_zero_right] using (interior_subset hy).2
    exact hL (x + y) (translated_patch_interior r x hy) hy'
  · rw [hXt]
    have hy' : ‖(x + y) - x‖ ≤ 1 := by simpa [add_sub_cancel_left] using hy.2
    simpa only [add_sub_cancel_left] using hlevel (x + y) hy.1 hy' hry
  · rw [hXt]
    have hy' : ‖(x + y) - x‖ ≤ 1 := by simpa [add_sub_cancel_left] using hy.2
    exact hsize (x + y) hy.1 hy'
end Rp.Dir
end
end
section
open Set Filter
open scoped Topology
namespace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem affineDerivative_abs_le_of_barriers {u r : E → ℝ} {K : Set E}
    {x : E} {b B : ℝ} (e : E) (A : E →L[ℝ] E)
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hb : 0 ≤ b) (hbB : b ≤ B)
    (hbarriers : ∀ y ∈ K, B * r y ≤ u y ∧ u y ≤ b * r y)
    (hnear : ∀ᶠ y in 𝓝 x, r y < 0 → y ∈ K) :
    |affineDerivative u e A x| ≤ B * |affineDerivative r e A x| := by
  obtain ⟨a, hba, haB, ha⟩ := boundary_gradient_factor_of_barriers
    hu hr hux hrx hrne hb hbB hbarriers hnear
  have hapos : 0 ≤ a := hb.trans hba
  simp only [affineDerivative, ha, smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hapos]
  exact mul_le_mul_of_nonneg_right haB (abs_nonneg _)
end Rp.Dir
end
section
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem inner_coordinateVector {n s : ℕ} (ν : CoordinateSpace n s) (i : Fin n × Fin s) :
    ⟪ν, coordinateVector i⟫_ℝ = ν i := by
  simp [coordinateVector, EuclideanSpace.inner_single_right]
public def realNormalRemainder {n s : ℕ} (ψ : CoordinateSpace n s → ℝ)
    (x ν : CoordinateSpace n s) : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ :=
  fun i j ↦ realHessian ψ x i j - fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j
theorem realNormalRemainder_isSymm {n s : ℕ} {ψ : CoordinateSpace n s → ℝ}
    {x : CoordinateSpace n s} (hψ : ContDiffAt ℝ 2 ψ x) (ν : CoordinateSpace n s) :
    (realNormalRemainder ψ x ν).IsSymm := by
  have hH := realHessian_isSymm hψ
  apply Matrix.ext
  intro i j
  have hij := congrFun (congrFun hH i) j
  change realHessian ψ x j i = realHessian ψ x i j at hij
  change realHessian ψ x j i - _ * ν j * ν i = realHessian ψ x i j - _ * ν i * ν j
  rw [hij]
  ring
theorem quaternionHessian_normal_split {n s : ℕ} (e : Fin s → Q)
    (ψ : CoordinateSpace n s → ℝ) (x ν : CoordinateSpace n s) :
    quaternionHessian e ψ x = Rp.Quat.hessianMap e (realNormalRemainder ψ x ν) +
      fderiv ℝ (fderiv ℝ ψ) x ν ν • Rp.Quat.outer (Rp.Quat.gradientMap e ν) := by
  have heq : realHessian ψ x = realNormalRemainder ψ x ν +
      fderiv ℝ (fderiv ℝ ψ) x ν ν • (Matrix.of (fun i j ↦ ν i * ν j)) := by
    apply Matrix.ext
    intro i j
    simp only [realNormalRemainder, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    ring
  rw [quaternionHessian, heq, Rp.Quat.hessianMap_add, Rp.Quat.hessianMap_smul]
  change Rp.Quat.hessianMap e (realNormalRemainder ψ x ν) +
    fderiv ℝ (fderiv ℝ ψ) x ν ν • Rp.Quat.hessianMap e (fun i j ↦ ν i * ν j) = _
  rw [Rp.Quat.hessianMap_rankOne]
theorem realNormalRemainder_norm_le {n s : ℕ} {ψ : CoordinateSpace n s → ℝ}
    {x ν : CoordinateSpace n s} (hψ : ContDiffAt ℝ 2 ψ x) (hν : ‖ν‖ = 1)
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht : ∀ v w, ⟪ν, v⟫_ℝ = 0 → ⟪ν, w⟫_ℝ = 0 →
      |fderiv ℝ (fderiv ℝ ψ) x v w| ≤ T * ‖v‖ * ‖w‖)
    (hm : ∀ v, ⟪ν, v⟫_ℝ = 0 → |fderiv ℝ (fderiv ℝ ψ) x ν v| ≤ M * ‖v‖) :
    ‖realNormalRemainder ψ x ν‖ ≤ 4 * T + 4 * M := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  have h := normal_remainder_abs_bound (fderiv ℝ (fderiv ℝ ψ) x) hν
    (le_of_eq (norm_coordinateVector i)) (le_of_eq (norm_coordinateVector j))
    (hψ.isSymmSndFDerivAt (by norm_num)).eq hT hM ht hm
  simpa only [realNormalRemainder, realHessian, Real.norm_eq_abs, inner_coordinateVector] using h
theorem quaternionForm_outer_tangent {n : ℕ} (ν z : Fin n → Q)
    (h : quaternionPairing ν z = 0) : quaternionForm (Rp.Quat.outer ν) z = 0 := by
  change quaternionForm (Matrix.of (fun i j ↦ ν i * star (ν j))) z = 0
  rw [quaternionForm_tensor]
  change (∑ i, star (z i) * ν i) * quaternionPairing ν z = 0
  rw [h, mul_zero]
theorem pure_normal_hessian_bound (n : ℕ) (T M c F : ℝ)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : CoordinateSpace (n + 1) 4 → ℝ)
      (x ν : CoordinateSpace (n + 1) 4),
      ContDiffAt ℝ 2 ψ x → ‖ν‖ = 1 →
      (∀ v w, ⟪ν, v⟫_ℝ = 0 → ⟪ν, w⟫_ℝ = 0 →
        |fderiv ℝ (fderiv ℝ ψ) x v w| ≤ T * ‖v‖ * ‖w‖) →
      (∀ v, ⟪ν, v⟫_ℝ = 0 → |fderiv ℝ (fderiv ℝ ψ) x ν v| ≤ M * ‖v‖) →
      (∀ z, quaternionPairing (Rp.Quat.gradientMap Rp.Quat.fourSlots ν) z = 0 →
        c * (quaternionForm 1 z).re ≤ (quaternionForm (quaternionHessian Rp.Quat.fourSlots ψ x) z).re) →
      |Rp.Moore.mooreDet (n + 1) (quaternionHessian Rp.Quat.fourSlots ψ x)| ≤ F →
      |fderiv ℝ (fderiv ℝ ψ) x ν ν| ≤ C := by
  let K := hessianMapBound (n := n + 1) Rp.Quat.fourSlots * (4 * T + 4 * M)
  let L := ‖gradientCoordinateCLM (n := n + 1) Rp.Quat.fourSlots‖
  obtain ⟨C, hC, hbound⟩ := normal_parameter_bound_of_bounded_data n K L c F hc
  refine ⟨C, hC, ?_⟩
  intro ψ x ν hψ hν ht hm htq hdet
  let A := Rp.Quat.hessianMap Rp.Quat.fourSlots (realNormalRemainder ψ x ν)
  let g := Rp.Quat.gradientMap Rp.Quat.fourSlots ν
  have hA : ‖A‖ ≤ K := (hessianMap_norm_le Rp.Quat.fourSlots _).trans
    (mul_le_mul_of_nonneg_left (realNormalRemainder_norm_le hψ hν hT hM ht hm)
      (hessianMapBound_nonneg Rp.Quat.fourSlots))
  have hg : ‖g‖ ≤ L := by simpa only [g, L, hν, mul_one] using gradientMap_norm_le Rp.Quat.fourSlots ν
  have hAH : A.IsHermitian := Rp.Quat.hessianMap_isHermitian Rp.Quat.fourSlots _ (realNormalRemainder_isSymm hψ ν)
  have hunit : quaternionPairing g g = 1 := by
    simpa only [g, hν, one_pow, one_smul] using quaternionPairing_gradient_self ν
  have hsplit := quaternionHessian_normal_split Rp.Quat.fourSlots ψ x ν
  have hcoercive : ∀ z, quaternionPairing g z = 0 →
      c * (quaternionForm 1 z).re ≤ (quaternionForm A z).re := by
    intro z hz
    have h := htq z hz
    rw [hsplit, quaternionForm_add, quaternionForm_smul_matrix,
      quaternionForm_outer_tangent _ _ hz, smul_zero, add_zero] at h
    exact h
  apply hbound A g _ hA hg hAH hunit hcoercive
  simpa only [A, g, ← hsplit] using hdet
end Rp.Dir
end
end
section
open Filter
open scoped Topology Matrix ComplexOrder MatrixOrder InnerProductSpace
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem quaternionForm_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) Q) (z : Fin n → Q) :
    quaternionForm (A - B) z = quaternionForm A z - quaternionForm B z := by
  simp only [quaternionForm, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
theorem quaternionForm_lower_of_shift {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (_ : A.IsHermitian) (r : ℝ)
    (hshift : (Rp.Moore.complexify (A - r • (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef)
    (z : Fin n → Q) : r * (quaternionForm 1 z).re ≤ (quaternionForm A z).re := by
  have hH : (A - r • (1 : Matrix (Fin n) (Fin n) Q)).IsHermitian :=
    Rp.Moore.isHermitian_of_complexify hshift.isHermitian
  have h := (Rp.Moore.complexify_posSemidef_iff hH).mp hshift z
  rw [quaternionForm_sub, quaternionForm_smul_matrix] at h
  change 0 ≤ (quaternionForm A z).re - r * (quaternionForm 1 z).re at h
  linarith
theorem quaternionGradient_of_normal {n s : ℕ} (e : Fin s → Q)
    {r : CoordinateSpace n s → ℝ} {x ν : CoordinateSpace n s} {k : ℝ}
    (h : fderiv ℝ r x = k • innerSL ℝ ν) :
    quaternionGradient e r x = k • Rp.Quat.gradientMap e ν := by
  funext a
  simp only [quaternionGradient, Rp.Quat.gradientMap, realGradient, h, smul_apply,
    innerSL_apply_apply, inner_coordinateVector, Pi.smul_apply, Finset.smul_sum,
    smul_smul, smul_eq_mul]
theorem quaternionPairing_smul_left {n : ℕ} (a : ℝ) (u v : Fin n → Q) :
    quaternionPairing (a • u) v = a • quaternionPairing u v := by
  simp [quaternionPairing, Finset.smul_sum]
theorem boundary_quaternionHessian_coercive {n : ℕ}
    {B₀ r u : CoordinateSpace n 4 → ℝ} {x ν : CoordinateSpace n 4}
    {a b r₀ k : ℝ} (hB₀ : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u)
    (hrne : fderiv ℝ r x ≠ 0) (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (hnormal : fderiv ℝ r x = k • innerSL ℝ ν)
    (hb : 0 ≤ b) (hba : b ≤ a) (hr₀ : 0 ≤ r₀)
    (hbase : (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots B₀ x)).PosSemidef)
    (hconvex : (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x - r₀ •
      (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef)
    (z : Fin n → Q) (hz : quaternionPairing (Rp.Quat.gradientMap Rp.Quat.fourSlots ν) z = 0) :
    (b * r₀) * (quaternionForm 1 z).re ≤
      (quaternionForm (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x) z).re := by
  have hz' : quaternionPairing (quaternionGradient Rp.Quat.fourSlots r x) z = 0 := by
    rw [quaternionGradient_of_normal Rp.Quat.fourSlots hnormal, quaternionPairing_smul_left, hz, smul_zero]
  have htan := boundary_quaternionHessian_tangent Rp.Quat.fourSlots hr hu hrne hzero hfactor z hz'
  have hR := quaternionForm_lower_of_shift (quaternionHessian Rp.Quat.fourSlots r x)
    (quaternionHessian_isHermitian Rp.Quat.fourSlots hr.contDiffAt) r₀ hconvex z
  have hB := (Rp.Moore.complexify_posSemidef_iff
    (quaternionHessian_isHermitian Rp.Quat.fourSlots hB₀.contDiffAt)).mp hbase z
  have hI : 0 ≤ (quaternionForm (1 : Matrix (Fin n) (Fin n) Q) z).re := by
    apply (Rp.Moore.complexify_posSemidef_iff Matrix.isHermitian_one).mp
    · rw [Rp.Moore.complexify_one]
      exact Matrix.PosSemidef.one
  have heq : quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x =
      quaternionHessian Rp.Quat.fourSlots B₀ x + quaternionHessian Rp.Quat.fourSlots u x := by
    simpa only [one_smul] using quaternionHessian_add_smul Rp.Quat.fourSlots hB₀ hu 1 x
  rw [heq, quaternionForm_add, htan]
  change b * r₀ * (quaternionForm 1 z).re ≤
    (quaternionForm (quaternionHessian Rp.Quat.fourSlots B₀ x) z).re +
      a * (quaternionForm (quaternionHessian Rp.Quat.fourSlots r x) z).re
  have ha : 0 ≤ a := hb.trans hba
  have h1 := mul_le_mul_of_nonneg_left hR ha
  have h2 := mul_le_mul_of_nonneg_right hba (mul_nonneg hr₀ hI)
  nlinarith
end Rp.Dir
end
end
section
open Filter
open scoped Topology
noncomputable section
namespace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem second_fderiv_add {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : E) : fderiv ℝ (fderiv ℝ (fun y ↦ f y + g y)) x =
      fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := by
  have heq : fderiv ℝ (fun y ↦ f y + g y) = fun y ↦ fderiv ℝ f y + fderiv ℝ g y := by
    funext y
    exact fderiv_add (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y)
  rw [heq]
  exact fderiv_add ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
theorem bilinear_abs_le (H : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    |H v w| ≤ ‖H‖ * ‖v‖ * ‖w‖ := by
  calc
    |H v w| = ‖H v w‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖H v‖ * ‖w‖ := (H v).le_opNorm w
    _ ≤ (‖H‖ * ‖v‖) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (H.le_opNorm v) (norm_nonneg w)
theorem boundary_tangent_hessian_bound [CompleteSpace E]
    {B₀ r u : E → ℝ} {x v w : E} {a A : ℝ}
    (hB₀ : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u)
    (hrne : fderiv ℝ r x ≠ 0) (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (ha : 0 ≤ a) (haA : a ≤ A) (hv : fderiv ℝ r x v = 0) (hw : fderiv ℝ r x w = 0) :
    |fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x v w| ≤
      (‖fderiv ℝ (fderiv ℝ B₀) x‖ + A * ‖fderiv ℝ (fderiv ℝ r) x‖) * ‖v‖ * ‖w‖ := by
  rw [second_fderiv_add hB₀ hu]
  simp only [add_apply]
  rw [level_set_tangent_hessian hr hu hrne hzero hfactor hv hw]
  calc
    |fderiv ℝ (fderiv ℝ B₀) x v w + a * fderiv ℝ (fderiv ℝ r) x v w| ≤
        |fderiv ℝ (fderiv ℝ B₀) x v w| + |a * fderiv ℝ (fderiv ℝ r) x v w| := abs_add_le _ _
    _ = |fderiv ℝ (fderiv ℝ B₀) x v w| + a * |fderiv ℝ (fderiv ℝ r) x v w| := by
      rw [abs_mul, abs_of_nonneg ha]
    _ ≤ ‖fderiv ℝ (fderiv ℝ B₀) x‖ * ‖v‖ * ‖w‖ +
        a * (‖fderiv ℝ (fderiv ℝ r) x‖ * ‖v‖ * ‖w‖) :=
      add_le_add (bilinear_abs_le _ v w) (mul_le_mul_of_nonneg_left (bilinear_abs_le _ v w) ha)
    _ ≤ ‖fderiv ℝ (fderiv ℝ B₀) x‖ * ‖v‖ * ‖w‖ +
        A * (‖fderiv ℝ (fderiv ℝ r) x‖ * ‖v‖ * ‖w‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right haA (by positivity))
    _ = _ := by ring
end Rp.Dir
end
end
section
open scoped Topology InnerProductSpace Matrix
noncomputable section
namespace Rp.Dir
open Rp.Quat
public def covectorNormal {n : ℕ} (g : CoordinateSpace n 4 →L[ℝ] ℝ) : CoordinateSpace n 4 :=
  ‖g‖⁻¹ • (InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm g
theorem covectorNormal_unit {n : ℕ} {g : CoordinateSpace n 4 →L[ℝ] ℝ} (hg : g ≠ 0) :
    ‖covectorNormal g‖ = 1 := by
  simp only [covectorNormal, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    LinearIsometryEquiv.norm_map]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)
theorem covectorNormal_form {n : ℕ} {g : CoordinateSpace n 4 →L[ℝ] ℝ} (hg : g ≠ 0) :
    g = ‖g‖ • innerSL ℝ (covectorNormal g) := by
  ext w
  simp only [covectorNormal, smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg), one_mul]
  exact InnerProductSpace.toDual_symm_apply.symm
public def adaptedTangent {n : ℕ} (g : CoordinateSpace n 4 →L[ℝ] ℝ)
    (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ)
    (e : CoordinateSpace n 4) : CoordinateSpace n 4 :=
  ‖g‖⁻¹ • realTangentProjection (covectorNormal g)
    ((InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm (H.flip e))
public def adaptedRotation {n : ℕ} (g : CoordinateSpace n 4 →L[ℝ] ℝ)
    (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ)
    (e : CoordinateSpace n 4) : Matrix (Fin n) (Fin n) Q :=
  rigidMotionMatrix (Rp.Quat.gradientMap Rp.Quat.fourSlots (covectorNormal g))
    (Rp.Quat.gradientMap Rp.Quat.fourSlots (adaptedTangent g H e))
theorem adaptedTangent_tangent {n : ℕ} {g : CoordinateSpace n 4 →L[ℝ] ℝ}
    (hg : g ≠ 0) (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ)
    (e : CoordinateSpace n 4) : ⟪covectorNormal g, adaptedTangent g H e⟫_ℝ = 0 := by
  simp only [adaptedTangent, real_inner_smul_right,
    realTangentProjection_tangent (covectorNormal_unit hg), mul_zero]
theorem adaptedRotation_spec {n : ℕ} {g : CoordinateSpace n 4 →L[ℝ] ℝ}
    (hg : g ≠ 0) (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ)
    (e : CoordinateSpace n 4) :
    (adaptedRotation g H e)ᴴ = -adaptedRotation g H e ∧
      realMatrixAction (realRepresentation (adaptedRotation g H e)) (covectorNormal g) =
        adaptedTangent g H e := by
  have ht : (quaternionPairing (Rp.Quat.gradientMap Rp.Quat.fourSlots (covectorNormal g))
      (Rp.Quat.gradientMap Rp.Quat.fourSlots (adaptedTangent g H e))).re = 0 := by
    rw [quaternionPairing_gradient_re, adaptedTangent_tangent hg]
  have hu : quaternionPairing (Rp.Quat.gradientMap Rp.Quat.fourSlots (covectorNormal g))
      (Rp.Quat.gradientMap Rp.Quat.fourSlots (covectorNormal g)) = 1 := by
    rw [quaternionPairing_gradient_self, covectorNormal_unit hg]
    simp
  refine ⟨rigidMotionMatrix_skew _ _ ht, ?_⟩
  have hh : Rp.Quat.gradientMap Rp.Quat.fourSlots
      (realMatrixAction (realRepresentation (adaptedRotation g H e)) (covectorNormal g)) =
      Rp.Quat.gradientMap Rp.Quat.fourSlots (adaptedTangent g H e) := by
    rw [gradientMap_realMatrixAction]
    exact rigidMotionMatrix_normal _ _ hu ht
  have heq := Rp.Quat.gradientMap_fourSlots_injective hh
  ext i
  exact congrFun heq i
theorem adaptedRotation_jet {n : ℕ} {g : CoordinateSpace n 4 →L[ℝ] ℝ}
    (hg : g ≠ 0) (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ)
    (e : CoordinateSpace n 4) :
    g (realMatrixAction (realRepresentation (adaptedRotation g H e)) (covectorNormal g)) = 0 ∧
    ∀ w, g w = 0 → g (realMatrixAction (realRepresentation (adaptedRotation g H e)) w) + H w e = 0 := by
  obtain ⟨hskew, hact⟩ := adaptedRotation_spec hg H e
  have hgval (w) : g w = ‖g‖ * ⟪covectorNormal g, w⟫_ℝ := by
    conv_lhs => rw [covectorNormal_form hg]
    rfl
  constructor
  · rw [hact, hgval, adaptedTangent_tangent hg, mul_zero]
  intro w hw
  have hwν : ⟪covectorNormal g, w⟫_ℝ = 0 := by
    exact (mul_eq_zero.mp ((hgval w).symm.trans hw)).resolve_left (norm_ne_zero_iff.mpr hg)
  have hvw : ⟪adaptedTangent g H e, w⟫_ℝ = ‖g‖⁻¹ * H w e := by
    simp only [adaptedTangent, realTangentProjection, real_inner_smul_left,
      inner_sub_left, hwν, mul_zero, sub_zero, InnerProductSpace.toDual_symm_apply,
      ContinuousLinearMap.flip_apply]
  rw [hgval, realMatrixAction_skew (realRepresentation_skew hskew), hact, hvw]
  rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg), one_mul]
  ring
section Continuity
variable {X : Type*} [TopologicalSpace X] {x : X} {n : ℕ}
theorem continuousAt_covectorNormal {g : X → CoordinateSpace n 4 →L[ℝ] ℝ}
    (hg : ContinuousAt g x) (hne : g x ≠ 0) :
    ContinuousAt (fun y ↦ covectorNormal (g y)) x := by
  exact (hg.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul
    ((InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm.continuous.continuousAt.comp hg)
theorem continuousAt_adaptedTangent {g : X → CoordinateSpace n 4 →L[ℝ] ℝ}
    {H : X → CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ}
    {e : X → CoordinateSpace n 4} (hg : ContinuousAt g x) (hH : ContinuousAt H x)
    (he : ContinuousAt e x) (hne : g x ≠ 0) :
    ContinuousAt (fun y ↦ adaptedTangent (g y) (H y) (e y)) x := by
  have hν := continuousAt_covectorNormal hg hne
  have hf : ContinuousAt (fun y ↦ (H y).flip (e y)) x :=
    ((ContinuousLinearMap.flipₗᵢ ℝ (CoordinateSpace n 4) (CoordinateSpace n 4) ℝ).continuous.continuousAt.comp hH).clm_apply he
  have hz := (InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm.continuous.continuousAt.comp hf
  exact (hg.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul
    (hz.sub ((hν.inner (𝕜 := ℝ) hz).smul hν))
theorem continuousAt_rigidMotionMatrix {ν v : X → Fin n → Q}
    (hν : ContinuousAt ν x) (hv : ContinuousAt v x) :
    ContinuousAt (fun y ↦ rigidMotionMatrix (ν y) (v y)) x := by
  have hp : Continuous (fun p : (Fin n → Q) × (Fin n → Q) ↦ quaternionPairing p.1 p.2) :=
    continuous_quaternionPairing continuous_fst continuous_snd
  have hc : Continuous (fun p : (Fin n → Q) × (Fin n → Q) ↦ rigidMotionMatrix p.1 p.2) := by
    have hνi (i : Fin n) : Continuous (fun p : (Fin n → Q) × (Fin n → Q) ↦ p.1 i) :=
      (continuous_apply i).comp continuous_fst
    have hvi (i : Fin n) : Continuous (fun p : (Fin n → Q) × (Fin n → Q) ↦ p.2 i) :=
      (continuous_apply i).comp continuous_snd
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (((hvi i).mul (hνi j).star).sub ((hνi i).mul (hvi j).star)).sub
      (((hνi i).mul hp).mul (hνi j).star)
  exact hc.continuousAt.comp (f := fun y ↦ (ν y, v y)) (hν.prodMk hv)
theorem continuousAt_adaptedRotation {g : X → CoordinateSpace n 4 →L[ℝ] ℝ}
    {H : X → CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ}
    {e : X → CoordinateSpace n 4} (hg : ContinuousAt g x) (hH : ContinuousAt H x)
    (he : ContinuousAt e x) (hne : g x ≠ 0) :
    ContinuousAt (fun y ↦ adaptedRotation (g y) (H y) (e y)) x := by
  apply continuousAt_rigidMotionMatrix
  · exact (gradientCoordinateCLM Rp.Quat.fourSlots).continuous.continuousAt.comp
      (continuousAt_covectorNormal hg hne)
  · exact (gradientCoordinateCLM Rp.Quat.fourSlots).continuous.continuousAt.comp
      (continuousAt_adaptedTangent hg hH he hne)
end Continuity
theorem continuous_boundaryRotation {P : Type*} [TopologicalSpace P] {n : ℕ}
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 2 r)
    {z e : P → CoordinateSpace n 4} (hz : Continuous z) (he : Continuous e)
    (hreg : ∀ p, fderiv ℝ r (z p) ≠ 0) :
    Continuous (fun p ↦ adaptedRotation (fderiv ℝ r (z p))
      (fderiv ℝ (fderiv ℝ r) (z p)) (e p)) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ r) := hr.fderiv_right (by norm_num)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ r)) :=
    (hD.fderiv_right (m := 0) (by norm_num)).continuous
  rw [continuous_iff_continuousAt]
  intro p
  exact continuousAt_adaptedRotation (hD.continuous.comp hz).continuousAt
    (hD2.comp hz).continuousAt he.continuousAt (hreg p)
end Rp.Dir
end
end
section
open Set Filter
open scoped Topology Matrix Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Dir
open Rp.Quat
theorem continuous_realMatrixAction {n : ℕ} :
    Continuous (realMatrixAction (ι := Fin n × Fin 4)) :=
  (Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
theorem continuous_realRepresentation {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → Matrix (Fin n) (Fin n) Q} (hA : Continuous A) :
    Continuous (fun x ↦ realRepresentation (A x)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply Quaternion.continuous_re.comp
  exact (continuous_const.mul ((continuous_apply j.1).comp
    ((continuous_apply i.1).comp hA))).mul continuous_const
section Family
variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem continuous_hessian_affineDerivative_family {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    {e z v w : X → E} {A : X → E →L[ℝ] E}
    (he : Continuous e) (hA : Continuous A) (hz : Continuous z)
    (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun x ↦ fderiv ℝ (fderiv ℝ (affineDerivative f (e x) (A x)))
      (z x) (v x) (w x)) := by
  have hD2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hD3 : Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) :=
    (hD2.fderiv_right (m := 0) (by norm_num)).continuous
  simp_rw [hessian_affineDerivative hf]
  exact (((hD3.comp hz).clm_apply hv).clm_apply hw).clm_apply (he.add (hA.clm_apply hz)) |>.add
    (((hD2.continuous.comp hz).clm_apply hv).clm_apply (hA.clm_apply hw)) |>.add
    (((hD2.continuous.comp hz).clm_apply hw).clm_apply (hA.clm_apply hv))
end Family
theorem continuous_quaternionHessian_affineDerivative_family
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    {f : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 3 f)
    {e z : X → CoordinateSpace n 4}
    {A : X → CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4}
    (he : Continuous e) (hA : Continuous A) (hz : Continuous z) :
    Continuous (fun x ↦ quaternionHessian Rp.Quat.fourSlots (affineDerivative f (e x) (A x)) (z x)) := by
  apply (hessianMatrixCLM Rp.Quat.fourSlots).continuous.comp
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_hessian_affineDerivative_family hf he hA hz continuous_const continuous_const
theorem continuous_realHessian_affineDerivative_family
    {X : Type*} [TopologicalSpace X] {n s : ℕ}
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 3 f)
    {e z : X → CoordinateSpace n s}
    {A : X → CoordinateSpace n s →L[ℝ] CoordinateSpace n s}
    (he : Continuous e) (hA : Continuous A) (hz : Continuous z) :
    Continuous (fun x ↦ realHessian (affineDerivative f (e x) (A x)) (z x)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_hessian_affineDerivative_family hf he hA hz continuous_const continuous_const
theorem exists_compact_family_affine_hessian_bound
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {n s : ℕ}
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 3 f)
    {e : P → CoordinateSpace n s} {A : P → CoordinateSpace n s →L[ℝ] CoordinateSpace n s}
    (he : Continuous e) (hA : Continuous A)
    {S : Set (CoordinateSpace n s)} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ p x, x ∈ S →
      ‖fderiv ℝ (fderiv ℝ (affineDerivative f (e p) (A p))) x‖ ≤ C := by
  have hc : Continuous (fun z : CoordinateSpace n s × P ↦
      ‖realHessian (affineDerivative f (e z.2) (A z.2)) z.1‖) :=
    (continuous_realHessian_affineDerivative_family hf (he.comp continuous_snd)
      (hA.comp continuous_snd) continuous_fst).norm
  obtain ⟨D, hD⟩ := (hS.prod (isCompact_univ : IsCompact (univ : Set P))).bddAbove_image hc.continuousOn
  let B := max D 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨(Fintype.card (Fin n × Fin s) : ℝ) ^ 2 * B + 1, by positivity, ?_⟩
  intro p x hx
  have hbound : ‖realHessian (affineDerivative f (e p) (A p)) x‖ ≤ B := by
    have h := hD (mem_image_of_mem _ (show (x, p) ∈ S ×ˢ (univ : Set P) from ⟨hx, mem_univ _⟩))
    exact h.trans (by dsimp [B]; linarith [le_max_left D 0])
  have helem := (Matrix.norm_le_iff hB.le).mp hbound
  have hnorm := hessian_norm_le_of_entry_bound (affineDerivative f (e p) (A p)) x hB.le
    (by simpa only [Real.norm_eq_abs] using helem)
  linarith
theorem exists_compact_family_affine_size_bound
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : P → E} {A : P → E →L[ℝ] E} (he : Continuous e) (hA : Continuous A)
    {S : Set E} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ∀ G : ℝ, 0 ≤ G →
      (∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ G) → ∀ p x, x ∈ S →
        |affineDerivative u (e p) (A p) x| ≤ G * C := by
  have hc : Continuous (fun z : E × P ↦ ‖e z.2 + A z.2 z.1‖) :=
    ((he.comp continuous_snd).add ((hA.comp continuous_snd).clm_apply continuous_fst)).norm
  obtain ⟨D, hD⟩ := (hS.prod (isCompact_univ : IsCompact (univ : Set P))).bddAbove_image hc.continuousOn
  let C := max D 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro u G hG hgrad p x hx
  have hfield : ‖e p + A p x‖ ≤ C := by
    have h := hD (mem_image_of_mem _ (show (x, p) ∈ S ×ˢ (univ : Set P) from ⟨hx, mem_univ _⟩))
    exact h.trans (by dsimp [C]; linarith [le_max_left D 0])
  calc
    |affineDerivative u (e p) (A p) x| = ‖fderiv ℝ u x (e p + A p x)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ u x‖ * ‖e p + A p x‖ := (fderiv ℝ u x).le_opNorm _
    _ ≤ G * C := mul_le_mul (hgrad x hx) hfield (norm_nonneg _) hG
end Rp.Dir
end
end
section
open Set Filter Metric
open scoped Topology Matrix ComplexOrder MatrixOrder InnerProductSpace
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
public def boundaryRotation {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (x e : CoordinateSpace n 4) : Matrix (Fin n) (Fin n) Q :=
  adaptedRotation (fderiv ℝ r x) (fderiv ℝ (fderiv ℝ r) x) e
public def boundaryFieldLinear {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (x e : CoordinateSpace n 4) : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
  realMatrixAction (realRepresentation (boundaryRotation r x e))
public def boundaryFieldTranslation {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (x e : CoordinateSpace n 4) : CoordinateSpace n 4 :=
  e - boundaryFieldLinear r x e x
public def boundaryFieldFactor {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (x e : CoordinateSpace n 4) : ℝ :=
  fderiv ℝ (fderiv ℝ r) x (covectorNormal (fderiv ℝ r x)) e / ‖fderiv ℝ r x‖
theorem boundaryField_first_jet {n : ℕ} {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) {x : CoordinateSpace n 4} (hg : fderiv ℝ r x ≠ 0)
    (e : CoordinateSpace n 4) :
    fderiv ℝ (affineDerivative r (boundaryFieldTranslation r x e) (boundaryFieldLinear r x e)) x =
      boundaryFieldFactor r x e • fderiv ℝ r x := by
  let g := fderiv ℝ r x
  let H := fderiv ℝ (fderiv ℝ r) x
  let A := boundaryFieldLinear r x e
  let f := affineDerivative r (boundaryFieldTranslation r x e) A
  have hd (w) : fderiv ℝ f x w = g (A w) + H w e := by
    simpa only [f, A, boundaryFieldTranslation, directionalDerivative, sub_add_cancel] using
      directionalDerivative_affineDerivative hr (boundaryFieldTranslation r x e) A w x
  have hj := adaptedRotation_jet hg H e
  have hker : ∀ w, g w = 0 → fderiv ℝ f x w = 0 := by
    intro w hw
    rw [hd]
    exact hj.2 w hw
  obtain ⟨a, ha⟩ := linear_form_factor_of_kernel (fderiv ℝ f x) g hg hker
  have hv : g (covectorNormal g) = ‖g‖ := by
    have hv' := congrArg (fun l : CoordinateSpace n 4 →L[ℝ] ℝ ↦ l (covectorNormal g))
      (covectorNormal_form (g := g) hg)
    simpa [innerSL_apply_apply, covectorNormal_unit (g := g) hg] using hv'
  have heval := congrArg (fun l : CoordinateSpace n 4 →L[ℝ] ℝ ↦ l (covectorNormal g)) ha
  rw [hd] at heval
  change g (A (covectorNormal g)) + H (covectorNormal g) e = a * g (covectorNormal g) at heval
  have hnormal : g (A (covectorNormal g)) = 0 := hj.1
  rw [hnormal, zero_add, hv] at heval
  have haeq : a = boundaryFieldFactor r x e :=
    (eq_div_iff (norm_ne_zero_iff.mpr hg)).mpr heval.symm
  exact ha.trans (by rw [haeq])
end Rp.Dir
end
end
section
open Set Metric
noncomputable section
namespace Rp.Dir
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem norm_le_quadratic_of_zero_jet_at {f : E → F} (hf : ContDiff ℝ 2 f)
    {x : E} (hfx : f x = 0) (hDx : fderiv ℝ f x = 0) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hbound : ∀ y ∈ closedBall x R, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C) :
    ∀ y ∈ closedBall x R, ‖f y‖ ≤ C * ‖y - x‖ ^ 2 := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdDf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hx : x ∈ closedBall x R := mem_closedBall_self hR
  have hgrad : ∀ y ∈ closedBall x R, ‖fderiv ℝ f y‖ ≤ C * ‖y - x‖ := by
    intro y hy
    simpa only [hDx, sub_zero] using
      (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hdDf z) hbound hx hy
  intro y hy
  have hyR : ‖y - x‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hy
  have hgrad' : ∀ z ∈ closedBall x ‖y - x‖, ‖fderiv ℝ f z‖ ≤ C * ‖y - x‖ := by
    intro z hz
    have hzy : ‖z - x‖ ≤ ‖y - x‖ := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hzR : z ∈ closedBall x R := by simpa only [mem_closedBall, dist_eq_norm] using hzy.trans hyR
    exact (hgrad z hzR).trans (mul_le_mul_of_nonneg_left hzy hC)
  have hx' : x ∈ closedBall x ‖y - x‖ := mem_closedBall_self (norm_nonneg _)
  have hy' : y ∈ closedBall x ‖y - x‖ := by simp [mem_closedBall, dist_eq_norm]
  have h := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdf z) hgrad' hx' hy'
  simpa only [hfx, sub_zero, pow_two, mul_assoc] using h
theorem second_fderiv_const_smul {f : E → ℝ} (hf : ContDiff ℝ 2 f) (a : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ a • f y)) x = a • fderiv ℝ (fderiv ℝ f) x := by
  have hD : fderiv ℝ (fun y ↦ a • f y) = fun y ↦ a • fderiv ℝ f y := by
    funext y
    exact ((hf.differentiable (by norm_num) y).hasFDerivAt.const_smul a).fderiv
  rw [hD]
  exact (((hf.fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num) x).hasFDerivAt.const_smul a).fderiv
theorem quadratic_level_set_bound_from_data {f r : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hr : ContDiff ℝ 2 r) {x : E} {a A C D R : ℝ}
    (hfx : f x = 0) (hrx : r x = 0) (hDx : fderiv ℝ f x = a • fderiv ℝ r x)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R) (ha : |a| ≤ A)
    (hfbound : ∀ y ∈ closedBall x R, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C)
    (hrbound : ∀ y ∈ closedBall x R, ‖fderiv ℝ (fderiv ℝ r) y‖ ≤ D) :
    ∀ y ∈ closedBall x R, r y = 0 → |f y| ≤ (C + A * D) * ‖y - x‖ ^ 2 := by
  let g : E → ℝ := fun y ↦ f y + (-a) • r y
  have hg : ContDiff ℝ 2 g := hf.add (hr.const_smul (-a))
  have hgx : g x = 0 := by simp [g, hfx, hrx]
  have hDgx : fderiv ℝ g x = 0 := by
    have hd : fderiv ℝ g x = fderiv ℝ f x + (-a) • fderiv ℝ r x :=
      ((hf.differentiable (by norm_num) x).hasFDerivAt.add
        ((hr.differentiable (by norm_num) x).hasFDerivAt.const_smul (-a))).fderiv
    rw [hd, hDx]
    simp
  have hgbound : ∀ y ∈ closedBall x R, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C + A * D := by
    intro y hy
    change ‖fderiv ℝ (fderiv ℝ (fun y ↦ f y + (-a) • r y)) y‖ ≤ _
    rw [second_fderiv_add hf (hr.const_smul (-a)), second_fderiv_const_smul hr]
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ + ‖(-a) • fderiv ℝ (fderiv ℝ r) y‖ :=
        ContinuousLinearMap.opNorm_add_le _ _
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ + |a| * ‖fderiv ℝ (fderiv ℝ r) y‖ := by
        apply add_le_add le_rfl
        simpa only [Real.norm_eq_abs, abs_neg] using
          ContinuousLinearMap.opNorm_smul_le (-a) (fderiv ℝ (fderiv ℝ r) y)
      _ ≤ C + A * D := add_le_add (hfbound y hy)
        (mul_le_mul ha (hrbound y hy) (ContinuousLinearMap.opNorm_nonneg _) hA)
  intro y hy hry
  have h := norm_le_quadratic_of_zero_jet_at hg hgx hDgx (by positivity) hR hgbound y hy
  simpa only [g, hry, smul_zero, add_zero, Real.norm_eq_abs] using h
end Rp.Dir
end
end
section
open Set Metric
open scoped Topology
noncomputable section
namespace Rp.Dir
open Rp.Quat
theorem continuous_boundaryFieldFactor {P : Type*} [TopologicalSpace P] {n : ℕ}
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 2 r)
    {z e : P → CoordinateSpace n 4} (hz : Continuous z) (he : Continuous e)
    (hreg : ∀ p, fderiv ℝ r (z p) ≠ 0) :
    Continuous (fun p ↦ boundaryFieldFactor r (z p) (e p)) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ r) := hr.fderiv_right (by norm_num)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ r)) :=
    (hD.fderiv_right (m := 0) (by norm_num)).continuous
  have hν : Continuous (fun p ↦ covectorNormal (fderiv ℝ r (z p))) := by
    rw [continuous_iff_continuousAt]
    intro p
    exact continuousAt_covectorNormal (hD.continuous.comp hz).continuousAt (hreg p)
  exact (((hD2.comp hz).clm_apply hν).clm_apply he).div (hD.continuous.comp hz).norm
    (fun p ↦ norm_ne_zero_iff.mpr (hreg p))
theorem exists_compact_boundary_quadratic
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {n : ℕ}
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 3 r)
    {z e : P → CoordinateSpace n 4} (hz : Continuous z) (he : Continuous e)
    (hreg : ∀ p, fderiv ℝ r (z p) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p, r (z p) = 0 → fderiv ℝ r (z p) (e p) = 0 →
      ∀ y, ‖y - z p‖ ≤ 1 → r y = 0 →
        |affineDerivative r (boundaryFieldTranslation r (z p) (e p))
          (boundaryFieldLinear r (z p) (e p)) y| ≤ C * ‖y - z p‖ ^ 2 := by
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hRot := continuous_boundaryRotation hr2 hz he hreg
  have hA : Continuous (fun p ↦ boundaryFieldLinear r (z p) (e p)) :=
    continuous_realMatrixAction.comp (continuous_realRepresentation hRot)
  have htrans : Continuous (fun p ↦ boundaryFieldTranslation r (z p) (e p)) :=
    he.sub (hA.clm_apply hz)
  obtain ⟨R₀, hR₀⟩ := (isCompact_univ : IsCompact (univ : Set P)).bddAbove_image hz.norm.continuousOn
  let R := max R₀ 0 + 2
  let W := closedBall (0 : CoordinateSpace n 4) R
  have hW : IsCompact W := isCompact_closedBall _ _
  have hball : ∀ p, closedBall (z p) 1 ⊆ W := by
    intro p y hy
    have hzR : ‖z p‖ ≤ R₀ := hR₀ (mem_image_of_mem _ (mem_univ p))
    have hyz : ‖y - z p‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hy
    have hn : ‖y‖ ≤ ‖y - z p‖ + ‖z p‖ := by simpa only [sub_add_cancel] using norm_add_le (y - z p) (z p)
    change dist y 0 ≤ R
    rw [dist_zero_right]
    dsimp [R]
    linarith [le_max_left R₀ 0]
  obtain ⟨D, hD, hDf⟩ := exists_compact_family_affine_hessian_bound hr htrans hA hW
  have hD2 : Continuous (fun x ↦ ‖fderiv ℝ (fderiv ℝ r) x‖) :=
    (((hr2.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous).norm
  obtain ⟨B₀, hB₀⟩ := hW.bddAbove_image hD2.continuousOn
  let B := max B₀ 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hDr : ∀ y ∈ W, ‖fderiv ℝ (fderiv ℝ r) y‖ ≤ B := by
    intro y hy
    have h := hB₀ (mem_image_of_mem _ hy)
    exact h.trans (by dsimp [B]; linarith [le_max_left B₀ 0])
  have hfac := continuous_boundaryFieldFactor hr2 hz he hreg
  obtain ⟨L₀, hL₀⟩ := (isCompact_univ : IsCompact (univ : Set P)).bddAbove_image hfac.abs.continuousOn
  let L := max L₀ 0 + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hfactor : ∀ p, |boundaryFieldFactor r (z p) (e p)| ≤ L := by
    intro p
    have h := hL₀ (mem_image_of_mem _ (mem_univ p))
    exact h.trans (by dsimp [L]; linarith [le_max_left L₀ 0])
  refine ⟨D + L * B, by positivity, ?_⟩
  intro p hrp hep y hy hry
  have hfx : affineDerivative r (boundaryFieldTranslation r (z p) (e p))
      (boundaryFieldLinear r (z p) (e p)) (z p) = 0 := by
    simpa only [affineDerivative, boundaryFieldTranslation, sub_add_cancel] using hep
  apply quadratic_level_set_bound_from_data
    (contDiff_affineDerivative hr (by norm_num) _ _) hr2 hfx hrp
    (boundaryField_first_jet hr2 (hreg p) (e p)) hL.le hD.le hB.le (by norm_num)
    (hfactor p) (fun t ht ↦ hDf p t (hball p ht)) (fun t ht ↦ hDr t (hball p ht)) y
    (by simpa only [mem_closedBall, dist_eq_norm] using hy) hry
end Rp.Dir
end
end
section
open Set Metric
open scoped Topology ComplexOrder MatrixOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem linear_bound_on_kernel_of_unit_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l g : E →L[ℝ] ℝ) {C : ℝ}
    (h : ∀ v, g v = 0 → ‖v‖ ≤ 1 → |l v| ≤ C) :
    ∀ v, g v = 0 → |l v| ≤ C * ‖v‖ := by
  intro v hv
  by_cases hz : v = 0
  · simp [hz]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hz
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, hn.ne']
  have hgw : g w = 0 := by simp [w, hv]
  have hb := h w hgw hw.le
  have heq : l v = ‖v‖ * l w := by
    simp only [w, map_smul, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  rw [heq, abs_mul, abs_of_pos hn]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hb hn.le
end Rp.Dir
end
end
section
open scoped InnerProductSpace Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem hessian_norm_of_normal_components {n s : ℕ} {ψ : CoordinateSpace n s → ℝ}
    {x ν : CoordinateSpace n s} (hψ : ContDiffAt ℝ 2 ψ x) (hν : ‖ν‖ = 1)
    {T M C : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (ht : ∀ v w, ⟪ν, v⟫_ℝ = 0 → ⟪ν, w⟫_ℝ = 0 →
      |fderiv ℝ (fderiv ℝ ψ) x v w| ≤ T * ‖v‖ * ‖w‖)
    (hm : ∀ v, ⟪ν, v⟫_ℝ = 0 → |fderiv ℝ (fderiv ℝ ψ) x ν v| ≤ M * ‖v‖)
    (hn : |fderiv ℝ (fderiv ℝ ψ) x ν ν| ≤ C) :
    ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤
      (Fintype.card (Fin n × Fin s) : ℝ) ^ 2 * (4 * T + 4 * M + C) := by
  apply hessian_norm_le_of_entry_bound ψ x (by positivity)
  intro i j
  have hv : |ν i| ≤ 1 := by
    simpa only [inner_coordinateVector, hν, norm_coordinateVector, mul_one] using
      abs_real_inner_le_norm ν (coordinateVector i)
  have hw : |ν j| ≤ 1 := by
    simpa only [inner_coordinateVector, hν, norm_coordinateVector, mul_one] using
      abs_real_inner_le_norm ν (coordinateVector j)
  have hrem := normal_remainder_abs_bound (fderiv ℝ (fderiv ℝ ψ) x) hν
    (le_of_eq (norm_coordinateVector i)) (le_of_eq (norm_coordinateVector j))
    (hψ.isSymmSndFDerivAt (by norm_num)).eq hT hM ht hm
  simp only [inner_coordinateVector] at hrem
  have hprod : |fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j| ≤ C := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (C * 1) * 1 := mul_le_mul (mul_le_mul hn hv (abs_nonneg _) hC) hw
        (abs_nonneg _) (mul_nonneg hC zero_le_one)
      _ = C := by ring
  calc
    |realHessian ψ x i j| = |(fderiv ℝ (fderiv ℝ ψ) x (coordinateVector i) (coordinateVector j) -
        fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j) +
        fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j| := by rw [sub_add_cancel]; rfl
    _ ≤ |fderiv ℝ (fderiv ℝ ψ) x (coordinateVector i) (coordinateVector j) -
        fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j| +
        |fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j| := abs_add_le _ _
    _ ≤ 4 * T + 4 * M + C := add_le_add hrem hprod
theorem full_hessian_bound_of_tangential_data (n : ℕ) (T M c F : ℝ)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : CoordinateSpace (n + 1) 4 → ℝ)
      (x ν : CoordinateSpace (n + 1) 4),
      ContDiffAt ℝ 2 ψ x → ‖ν‖ = 1 →
      (∀ v w, ⟪ν, v⟫_ℝ = 0 → ⟪ν, w⟫_ℝ = 0 →
        |fderiv ℝ (fderiv ℝ ψ) x v w| ≤ T * ‖v‖ * ‖w‖) →
      (∀ v, ⟪ν, v⟫_ℝ = 0 → |fderiv ℝ (fderiv ℝ ψ) x ν v| ≤ M * ‖v‖) →
      (∀ z, quaternionPairing (Rp.Quat.gradientMap Rp.Quat.fourSlots ν) z = 0 →
        c * (quaternionForm 1 z).re ≤ (quaternionForm (quaternionHessian Rp.Quat.fourSlots ψ x) z).re) →
      |Rp.Moore.mooreDet (n + 1) (quaternionHessian Rp.Quat.fourSlots ψ x)| ≤ F →
      ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ C := by
  obtain ⟨N, hN, hn⟩ := pure_normal_hessian_bound n T M c F hT hM hc
  let C := (Fintype.card (Fin (n + 1) × Fin 4) : ℝ) ^ 2 * (4 * T + 4 * M + N)
  refine ⟨C + 1, by dsimp [C]; positivity, ?_⟩
  intro ψ x ν hψ hν ht hm hq hdet
  exact (hessian_norm_of_normal_components hψ hν hT hM hN.le ht hm
    (hn ψ x ν hψ hν ht hm hq hdet)).trans (by dsimp [C]; linarith)
end Rp.Dir
end
end
section
open Set Filter
open scoped Topology InnerProductSpace ComplexOrder MatrixOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem boundary_hessian_bound_from_mixed_of_fixed_bounds {n : ℕ}
    {r B₀ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 2 r)
    (hB₀ : ContDiff ℝ 2 B₀)
    {K₀ Kᵣ : ℝ} (hK₀ : 0 < K₀) (hKᵣ : 0 < Kᵣ)
    (hD₀ : ∀ x, r x = 0 → ‖fderiv ℝ (fderiv ℝ B₀) x‖ ≤ K₀)
    (hDᵣ : ∀ x, r x = 0 → ‖fderiv ℝ (fderiv ℝ r) x‖ ≤ Kᵣ)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B r₀ M F : ℝ} (hb : 0 < b) (hbB : b ≤ B) (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hbase : ∀ x, r x = 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots B₀ x)).PosSemidef)
    (hconvex : ∀ x, r x = 0 →
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 2 u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x = 0 → ∀ v, fderiv ℝ r x v = 0 →
        |fderiv ℝ (fderiv ℝ u) x (covectorNormal (fderiv ℝ r x)) v| ≤ M * ‖v‖) →
      (∀ x, r x = 0 →
        |Rp.Moore.mooreDet (n + 1) (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x)| ≤ F) →
      ∀ x, r x = 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  have hB : 0 ≤ B := hb.le.trans hbB
  obtain ⟨C, hC, hfull⟩ := full_hessian_bound_of_tangential_data n
    (K₀ + B * Kᵣ) (K₀ + M) (b * r₀) F
    (show 0 ≤ K₀ + B * Kᵣ by positivity) (show 0 ≤ K₀ + M by positivity)
    (mul_pos hb hr₀)
  refine ⟨C, hC, ?_⟩
  intro u hu huz hub hum hud x hx
  let ν := covectorNormal (fderiv ℝ r x)
  have hg := hreg x hx
  have hν : ‖ν‖ = 1 := covectorNormal_unit hg
  have hnormal : fderiv ℝ r x = ‖fderiv ℝ r x‖ • innerSL ℝ ν := covectorNormal_form hg
  have hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0 :=
    Eventually.of_forall (fun y hy ↦ huz y (hy.trans hx))
  obtain ⟨a, hba, haB, hfactor⟩ := boundary_gradient_factor_of_barriers
    (hu.differentiable (by norm_num) x) (hr.differentiable (by norm_num) x)
    (huz x hx) hx hg hb.le hbB hub (Eventually.of_forall (fun _ hy ↦ hy.le))
  have htangent : ∀ v, ⟪ν, v⟫_ℝ = 0 → fderiv ℝ r x v = 0 := by
    intro v hv
    have he := congrArg (fun l : CoordinateSpace (n + 1) 4 →L[ℝ] ℝ ↦ l v) hnormal
    simpa only [smul_apply, innerSL_apply_apply, smul_eq_mul, hv, mul_zero] using he
  apply hfull _ x ν (hB₀.add hu).contDiffAt hν
  · intro v w hv hw
    have ht := boundary_tangent_hessian_bound hB₀ hr hu hg hzero hfactor
      (hb.le.trans hba) haB (htangent v hv) (htangent w hw)
    exact ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (add_le_add (hD₀ x hx) (mul_le_mul_of_nonneg_left (hDᵣ x hx) hB))
        (norm_nonneg v)) (norm_nonneg w))
  · intro v hv
    rw [second_fderiv_add hB₀ hu]
    simp only [add_apply]
    calc
      |fderiv ℝ (fderiv ℝ B₀) x ν v + fderiv ℝ (fderiv ℝ u) x ν v| ≤
          |fderiv ℝ (fderiv ℝ B₀) x ν v| + |fderiv ℝ (fderiv ℝ u) x ν v| := abs_add_le _ _
      _ ≤ K₀ * ‖v‖ + M * ‖v‖ := add_le_add
        ((bilinear_abs_le _ ν v).trans (by
          rw [hν, mul_one]
          exact mul_le_mul_of_nonneg_right (hD₀ x hx) (norm_nonneg v)))
        (hum x hx v (htangent v hv))
      _ = (K₀ + M) * ‖v‖ := (add_mul _ _ _).symm
  · intro z hz
    exact boundary_quaternionHessian_coercive hB₀ hr hu hg hzero hfactor hnormal
      hb.le hba hr₀.le (hbase x hx) (hconvex x hx) z hz
  · exact hud x hx
end Rp.Dir
end
end
section
open Filter Set Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem moore_strict_maximum_principle_representatives {n : ℕ}
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)} {M : ℝ}
    (p : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0}) (hr : Continuous r)
    (hf : ContDiff ℝ 2 f) (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (hA : ∀ x, r x < 0 → (Rp.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 < mooreLinearization A f x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ hf.continuous.continuousOn
  by_cases hyz : r y = 0
  · rw [← hfp x hx]
    exact (hmax (hrep x hx)).trans (hbd y hyz)
  · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
    have hlocal := localMax_of_compact_representatives p hr hrep hfp hyneg hmax
    obtain ⟨C, hAC, hCA⟩ := Rp.Moore.exists_quaternion_inverse_of_complexify_posDef (A y) (hA y hyneg)
    have hnonpos := mooreLinearization_nonpos_of_localMax C (hA y hyneg) hAC hCA
      (Rp.Moore.mooreDet_pos_of_complexify_posDef (A y) (hA y hyneg)).le hf hlocal
    exact False.elim (not_lt_of_ge hnonpos (hL y hyneg))
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem moore_maximum_principle_lattice {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {M : ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiff ℝ 2 f)
    (hrper : LatticePeriodic e lat r) (hfper : LatticePeriodic e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (Rp.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 ≤ mooreLinearization A f x)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : f x + ε * r x ≤ M := by
    apply moore_strict_maximum_principle_representatives (A := A)
      (latticeRepresentative e lat)
      (isCompact_latticeSublevelCell e lat hC hr.continuous) inter_subset_right hr.continuous
      (hf.add (hr.const_smul ε))
      (fun z hz ↦ latticeRepresentative_mem_sublevelCell e lat hrper hbounded hz)
      (fun z _ ↦ (hfper.add (hrper.smul ε)).representative z) hA _ _ x hx
    · intro z hz
      rw [mooreLinearization_add_smul A hf hr]
      exact add_pos_of_nonneg_of_pos (hL z hz) (mul_pos hε (hrL z hz))
    · intro z hz
      simpa only [hz, smul_zero, add_zero] using hbd z hz
  have ht : Tendsto (fun ε : ℝ ↦ f x + ε * r x) (𝓝[>] 0) (𝓝 (f x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x + ε * r x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht (Filter.Eventually.mono self_mem_nhdsWithin (fun ε hε ↦ heps ε hε))
theorem moore_linearized_upper_estimate_lattice {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {B c : ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiff ℝ 2 f)
    (hrper : LatticePeriodic e lat r) (hfper : LatticePeriodic e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (Rp.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 ≤ mooreLinearization A f x + c * mooreLinearization A r x)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    (hbd : ∀ x, r x = 0 → f x ≤ B) :
    ∀ x, r x ≤ 0 → f x ≤ B - c * r x := by
  have hbound := moore_maximum_principle_lattice e lat hC hr (hf.add (hr.const_smul c))
    hrper (hfper.add (hrper.smul c)) hbounded hA
    (fun x hx ↦ by rw [mooreLinearization_add_smul A hf hr]; exact hL x hx) hrL
    (fun x hx ↦ by simpa only [hx, smul_zero, add_zero] using hbd x hx)
  intro x hx
  have h := hbound x hx
  change f x + c * r x ≤ B at h
  linarith
theorem moore_linearized_barrier_estimate_lattice {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {B c : ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiff ℝ 2 f)
    (hrper : LatticePeriodic e lat r) (hfper : LatticePeriodic e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (Rp.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → |mooreLinearization A f x| ≤ c * mooreLinearization A r x)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    (hbd : ∀ x, r x = 0 → |f x| ≤ B) :
    ∀ x, r x ≤ 0 → |f x| ≤ B - c * r x := by
  have hp := moore_linearized_upper_estimate_lattice e lat hC hr hf hrper hfper hbounded hA
    (fun x hx ↦ by have := (abs_le.mp (hL x hx)).1; linarith) hrL
    (fun x hx ↦ (le_abs_self _).trans (hbd x hx))
  have hm := moore_linearized_upper_estimate_lattice e lat hC hr (hf.const_smul (-1 : ℝ))
    hrper (hfper.smul (-1)) hbounded hA
    (fun x hx ↦ by
      rw [mooreLinearization_smul A hf]
      have := (abs_le.mp (hL x hx)).2
      linarith) hrL
    (fun x hx ↦ by simpa using (neg_le_abs _).trans (hbd x hx))
  intro x hx
  have hp' := hp x hx
  have hm' := hm x hx
  change -1 * f x ≤ B - c * r x at hm'
  exact abs_le.mpr ⟨by linarith, hp'⟩
end Rp.Dir
end
end
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem quaternionic_gradient_estimate_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {ψ r F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 3 ψ) (hr : ContDiff ℝ 2 r)
    (hF : DifferentiableOn ℝ F {x | r x < 0})
    (hrper : LatticePeriodic e lat r) (hψper : LatticePeriodic e lat ψ)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef)
    (heq : ∀ x, r x < 0 → Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ x) = F x)
    (v : CoordinateSpace n 4) {m M r₀ L B : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hL : 0 ≤ L)
    (hdataBounds : ∀ x, r x < 0 → m ≤ F x ∧ F x ≤ M)
    (hconvex : ∀ x, r x < 0 →
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hdata : ∀ x, r x < 0 → |directionalDerivative F v x| ≤ L)
    (hboundary : ∀ x, r x = 0 → |directionalDerivative ψ v x| ≤ B) :
    ∀ x, r x ≤ 0 → |directionalDerivative ψ v x| ≤
      B - (L / (r₀ * (m / (2 * (M ^ 2 + 1))))) * r x := by
  let κ := r₀ * (m / (2 * (M ^ 2 + 1)))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hcoercive (x) (hx : r x < 0) :
      κ ≤ mooreLinearization (quaternionHessian Rp.Quat.fourSlots ψ) r x := by
    apply mooreDifferential_defining_lower hn _ _ (hA x hx) hr₀
    · rw [heq x hx]; exact (hdataBounds x hx).1
    · rw [heq x hx]; exact (hdataBounds x hx).2
    · exact hconvex x hx
  apply moore_linearized_barrier_estimate_lattice e lat hC hr
    (contDiff_directionalDerivative hψ (by norm_num) v) hrper
    (hψper.fderiv.comp (fun D ↦ D v)) hbounded hA
  · intro x hx
    rw [mooreLinearization_directional_eq_on_open hψ
      (isOpen_lt hr.continuous continuous_const) hF heq v hx]
    calc
      |directionalDerivative F v x| ≤ L := hdata x hx
      _ = (L / κ) * κ := (div_mul_cancel₀ L hκ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcoercive x hx) (div_nonneg hL hκ.le)
  · exact fun x hx ↦ hκ.trans_le (hcoercive x hx)
  · exact hboundary
theorem quaternionic_second_directional_estimate_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {ψ r F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 4 ψ) (hr : ContDiff ℝ 2 r)
    (hrper : LatticePeriodic e lat r) (hψper : LatticePeriodic e lat ψ)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef)
    (heq : ∀ x, r x < 0 → Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ x) = F x)
    (v : CoordinateSpace n 4) {m M r₀ L B : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hr₀ : 0 < r₀) (hL : 0 ≤ L)
    (hdataBounds : ∀ x, r x < 0 → m ≤ F x ∧ F x ≤ M)
    (hconvex : ∀ x, r x < 0 →
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hdata : ∀ x, r x < 0 →
      -L ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0)
    (hboundary : ∀ x, r x = 0 →
      directionalDerivative (directionalDerivative ψ v) v x ≤ B) :
    ∀ x, r x ≤ 0 → directionalDerivative (directionalDerivative ψ v) v x ≤
      B - ((L * M) / (r₀ * (m / (2 * (M ^ 2 + 1))))) * r x := by
  let κ := r₀ * (m / (2 * (M ^ 2 + 1)))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hcoercive (x) (hx : r x < 0) :
      κ ≤ mooreLinearization (quaternionHessian Rp.Quat.fourSlots ψ) r x := by
    apply mooreDifferential_defining_lower hn _ _ (hA x hx) hr₀
    · rw [heq x hx]; exact (hdataBounds x hx).1
    · rw [heq x hx]; exact (hdataBounds x hx).2
    · exact hconvex x hx
  have hv3 : ContDiff ℝ 3 (directionalDerivative ψ v) :=
    contDiff_directionalDerivative hψ (by norm_num) v
  have hvper : LatticePeriodic e lat (directionalDerivative ψ v) :=
    hψper.fderiv.comp (fun D ↦ D v)
  apply moore_linearized_upper_estimate_lattice e lat hC hr
    (contDiff_directionalDerivative hv3 (by norm_num) v) hrper
    (hvper.fderiv.comp (fun D ↦ D v)) hbounded hA
  · intro x hx
    have hFx : 0 ≤ F x := (hm.trans_le (hdataBounds x hx).1).le
    have hprod := mul_le_mul_of_nonneg_left (hdata x hx) hFx
    have hLM := mul_le_mul_of_nonneg_left (hdataBounds x hx).2 hL
    have hsecond := mooreLinearization_second_directional_ge hψ
      (isOpen_lt hr.continuous continuous_const) hA heq v hx
    have hc := mul_le_mul_of_nonneg_left (hcoercive x hx)
      (div_nonneg (mul_nonneg hL hM) hκ.le)
    rw [div_mul_cancel₀ _ hκ.ne'] at hc
    change 0 ≤ _ + ((L * M) / κ) * _
    nlinarith
  · exact fun x hx ↦ hκ.trans_le (hcoercive x hx)
  · exact hboundary
end Rp.Dir
end
end
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem uniform_gradient_bound_from_bounded_densities_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {r B₀ : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 2 r)
    (hB₀ : ContDiff ℝ 3 B₀)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B r₀ : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hr₀ : 0 < r₀)
    (hconvex : ∀ x, r x < 0 →
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef) :
    ∀ {m U L : ℝ}, 0 < m → 0 ≤ U → 0 ≤ L →
    ∃ G : ℝ, 0 < G ∧ ∀ F : CoordinateSpace n 4 → ℝ, ContDiff ℝ 1 F →
      (∀ x, r x ≤ 0 → m ≤ F x) →
      (∀ x, r x ≤ 0 → F x ≤ U) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ F x‖ ≤ L) →
      ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u →
      LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x < 0 →
        (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 →
        Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G := by
  intro m U L hm hU hL
  obtain ⟨D₀, hD₀, hBD⟩ := exists_lattice_norm_bound e lat hC hr.continuous hrper hbounded
    (hB₀.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn hBper.fderiv
  obtain ⟨Dᵣ, hDᵣ, hrD⟩ := exists_lattice_norm_bound e lat hC hr.continuous hrper hbounded
    (hr.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn hrper.fderiv
  obtain ⟨R, hR, hrR⟩ := exists_lattice_norm_bound e lat hC hr.continuous
    hrper hbounded hr.continuous.continuousOn hrper
  let A := D₀ + B * Dᵣ
  let c := L / (r₀ * (m / (2 * (U ^ 2 + 1))))
  have hB : 0 ≤ B := hb.trans hbB
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨A + c * R + D₀ + 1, by positivity, ?_⟩
  intro F hF hmin hFU hFL u hu huper huz hub hup hueq x hx
  have hbd (z) (hz : r z = 0) : ‖fderiv ℝ (fun w ↦ B₀ w + u w) z‖ ≤ A := by
    exact (boundary_gradient_norm_add_of_barriers
      (hB₀.differentiable (by norm_num) z) (hu.differentiable (by norm_num) z)
      (hr.differentiable (by norm_num) z) (huz z hz) hz (hreg z hz)
      hb hbB hub (Eventually.of_forall (fun _ ht ↦ ht.le))).trans
        (add_le_add (hBD z hz.le) (mul_le_mul_of_nonneg_left (hrD z hz.le) hB))
  have hgrad : ‖fderiv ℝ (fun z ↦ B₀ z + u z) x‖ ≤ A - c * r x := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by
      have := mul_nonpos_of_nonneg_of_nonpos hc hx
      linarith)
    intro v
    have hd (z) (hz : r z < 0) : |directionalDerivative F v z| ≤ L * ‖v‖ := by
      exact (ContinuousLinearMap.le_opNorm (fderiv ℝ F z) v).trans
        (mul_le_mul_of_nonneg_right (hFL z hz.le) (norm_nonneg v))
    have hbv (z) (hz : r z = 0) :
        |directionalDerivative (fun w ↦ B₀ w + u w) v z| ≤ A * ‖v‖ := by
      exact (ContinuousLinearMap.le_opNorm (fderiv ℝ (fun w ↦ B₀ w + u w) z) v).trans
        (mul_le_mul_of_nonneg_right (hbd z hz) (norm_nonneg v))
    have hv := quaternionic_gradient_estimate_lattice hn e lat hC (hB₀.add hu) hr
      (hF.differentiable (by norm_num)).differentiableOn hrper (hBper.add huper)
      hbounded hup hueq v hm hr₀ (mul_nonneg hL (norm_nonneg v))
      (fun z hz ↦ ⟨hmin z hz.le, hFU z hz.le⟩)
      hconvex hd hbv x hx
    change |directionalDerivative (fun z ↦ B₀ z + u z) v x| ≤ _
    convert hv using 1 ; dsimp [c] ; ring
  have hrx : -r x ≤ R := (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using hrR x hx)
  have hsplit : fderiv ℝ u x = fderiv ℝ (fun z ↦ B₀ z + u z) x - fderiv ℝ B₀ x := by
    change fderiv ℝ u x = fderiv ℝ (B₀ + u) x - fderiv ℝ B₀ x
    rw [fderiv_add (hB₀.differentiable (by norm_num) x) (hu.differentiable (by norm_num) x)]
    abel
  rw [hsplit]
  have hnorm := (norm_sub_le (fderiv ℝ (fun z ↦ B₀ z + u z) x) (fderiv ℝ B₀ x)).trans
    (add_le_add hgrad (hBD x hx))
  nlinarith [mul_le_mul_of_nonneg_left hrx hc]
end Rp.Dir
end
end
section
open Set Filter
open scoped Topology Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem exists_bounded_density_rigid_forcing {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {n : ℕ} {B₀ : CoordinateSpace n 4 → ℝ}
    (hB₀ : ContDiff ℝ 3 B₀)
    {e : P → CoordinateSpace n 4} {R : P → Matrix (Fin n) (Fin n) Q}
    (he : Continuous e) (hR : Continuous R) (hskew : ∀ p, (R p)ᴴ = -R p)
    {S : Set (CoordinateSpace n 4)} (hS : IsCompact S) {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : CoordinateSpace n 4 → ℝ, ContDiff ℝ 1 F →
      (∀ x ∈ S, ‖fderiv ℝ F x‖ ≤ L) →
      ∀ p u, ContDiff ℝ 3 u → ∀ x ∈ S,
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots (fun z ↦ B₀ z + u z) x)).PosDef →
      κ ≤ Rp.Moore.mooreDifferential n (quaternionHessian Rp.Quat.fourSlots (fun z ↦ B₀ z + u z) x) 1 →
      (fun y ↦ Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots (fun z ↦ B₀ z + u z) y)) =ᶠ[𝓝 x] F →
      |mooreLinearization (quaternionHessian Rp.Quat.fourSlots (fun z ↦ B₀ z + u z))
        (affineDerivative u (e p) (realMatrixAction (realRepresentation (R p)))) x| ≤
        C * Rp.Moore.mooreDifferential n (quaternionHessian Rp.Quat.fourSlots (fun z ↦ B₀ z + u z) x) 1 := by
  let A : P → CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
    fun p ↦ realMatrixAction (realRepresentation (R p))
  have hA : Continuous A := continuous_realMatrixAction.comp (continuous_realRepresentation hR)
  let T : Set (CoordinateSpace n 4 × P) := S ×ˢ univ
  have hT : IsCompact T := hS.prod isCompact_univ
  have hD : Continuous (fun z : CoordinateSpace n 4 × P ↦
      ‖Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots (affineDerivative B₀ (e z.2) (A z.2)) z.1)‖) :=
    (continuous_complexify_map (continuous_quaternionHessian_affineDerivative_family hB₀
      (he.comp continuous_snd) (hA.comp continuous_snd) continuous_fst)).norm
  obtain ⟨K₀, hK₀⟩ := hT.bddAbove_image hD.continuousOn
  let K := max K₀ 0 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hDle : ∀ p x, x ∈ S →
      ‖Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots (affineDerivative B₀ (e p) (A p)) x)‖ ≤ K := by
    intro p x hx
    have h := hK₀ (mem_image_of_mem _ (show (x, p) ∈ T from ⟨hx, mem_univ _⟩))
    exact h.trans (by dsimp [K]; linarith [le_max_left K₀ 0])
  obtain ⟨D, hDpos, hsize⟩ := exists_compact_family_affine_size_bound he hA hS
  refine ⟨L * D / κ + K, by positivity, ?_⟩
  intro F hF hFL p u hu x hx hpos htrace heq
  have hXB : ContDiff ℝ 2 (affineDerivative B₀ (e p) (A p)) :=
    contDiff_affineDerivative hB₀ (by norm_num) _ _
  obtain ⟨hp, hm⟩ := complexify_shift_posSemidef _
    (quaternionHessian_isHermitian Rp.Quat.fourSlots hXB.contDiffAt) (hDle p x hx)
  exact mooreLinearization_rigid_forcing hB₀ hu (e p) (R p) (hskew p)
    (hF.differentiable (by norm_num) x) heq hκ (mul_nonneg hL hDpos.le) hpos htrace (hsize F L hL hFL p x hx) hp
    (by simpa only [neg_one_smul] using hm)
end Rp.Dir
end
end
section
open Set Filter Metric
open scoped Topology ComplexOrder MatrixOrder Matrix InnerProductSpace
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem compact_family_mixed_hessian_bound_bounded_density
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {n : ℕ} (hn : 1 ≤ n)
    {r B₀ : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 3 B₀)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {z e : P → CoordinateSpace n 4} (hz : Continuous z) (he : Continuous e)
    (hcenter : ∀ p, r (z p) = 0) {b B G κ r₀ L₀ : ℝ}
    (hL₀ : 0 ≤ L₀) (hb : 0 ≤ b) (hbB : b ≤ B) (hG : 0 ≤ G) (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hconvex : ∀ x ∈ interior {x | r x ≤ 0},
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef) :
    ∃ M : ℝ, 0 < M ∧ ∀ F : CoordinateSpace n 4 → ℝ, ContDiff ℝ 1 F →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ F x‖ ≤ L₀) →
      ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G) →
      (∀ x ∈ interior {x | r x ≤ 0},
        (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x ∈ interior {x | r x ≤ 0},
        κ ≤ Rp.Moore.mooreDifferential n (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x) 1) →
      (∀ x, r x ≤ 0 → Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ p, fderiv ℝ r (z p) (e p) = 0 →
        |fderiv ℝ (fderiv ℝ u) (z p) (covectorNormal (fderiv ℝ r (z p))) (e p)| ≤ M := by
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  let K : Set (CoordinateSpace n 4) :=
    (fun p : P × CoordinateSpace n 4 ↦ z p.1 + p.2) ''
      (univ ×ˢ closedBall 0 1) ∩ {x | r x ≤ 0}
  have hK : IsCompact K :=
    (((isCompact_univ : IsCompact (univ : Set P)).prod (isCompact_closedBall 0 1)).image
      ((hz.comp continuous_fst).add continuous_snd)).inter_right
        (isClosed_le hr.continuous continuous_const)
  have hKm (p : P) (y : CoordinateSpace n 4) (hy : r y ≤ 0) (hball : ‖y - z p‖ ≤ 1) :
      y ∈ K := by
    refine ⟨⟨(p, y - z p), ⟨mem_univ p, ?_⟩, ?_⟩, hy⟩
    · simpa only [mem_closedBall, dist_zero_right] using hball
    · dsimp
      abel
  have hregp := fun p ↦ hreg (z p) (hcenter p)
  let R : P → Matrix (Fin n) (Fin n) Q := fun p ↦ boundaryRotation r (z p) (e p)
  let A : P → CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
    fun p ↦ boundaryFieldLinear r (z p) (e p)
  let t : P → CoordinateSpace n 4 := fun p ↦ boundaryFieldTranslation r (z p) (e p)
  have hR : Continuous R := continuous_boundaryRotation hr2 hz he hregp
  have hA : Continuous A := continuous_realMatrixAction.comp (continuous_realRepresentation hR)
  have ht : Continuous t := he.sub (hA.clm_apply hz)
  have hskew : ∀ p, (R p)ᴴ = -R p := fun p ↦ (adaptedRotation_spec (hregp p) _ _).1
  obtain ⟨C, hC, hforce⟩ := exists_bounded_density_rigid_forcing hB₀ ht hR hskew hK hκ hL₀
  obtain ⟨D, hD, hquad⟩ := exists_compact_boundary_quadratic hr hz he hregp
  obtain ⟨L, hL, hsize⟩ := exists_compact_family_affine_size_bound ht hA hK
  have hnorm : Continuous (fun p ↦ ‖fderiv ℝ r (z p)‖) :=
    ((hr2.fderiv_right (m := 1) (by norm_num)).continuous.comp hz).norm
  obtain ⟨N₀, hN₀⟩ := (isCompact_univ : IsCompact (univ : Set P)).bddAbove_image hnorm.continuousOn
  let N := max N₀ 0 + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hNbound : ∀ p, ‖fderiv ℝ r (z p)‖ ≤ N := by
    intro p
    have h := hN₀ (mem_image_of_mem _ (mem_univ p))
    exact h.trans (by dsimp [N]; linarith [le_max_left N₀ 0])
  have hB : 0 ≤ B := hb.trans hbB
  let c := (C + 8 * (B * D + G * L)) / r₀
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c * N, mul_pos hc hN, ?_⟩
  intro F hF hFL u hu huz hub hug hup hutr hueq p hep
  let x := z p
  let ν := covectorNormal (fderiv ℝ r x)
  have hnear (y : CoordinateSpace n 4) :
      ∀ᶠ w in 𝓝 y, r w < 0 → w ∈ {x | r x ≤ 0} :=
    Eventually.of_forall fun _ hw ↦ hw.le
  obtain ⟨a, hba, haB, hfac⟩ := boundary_gradient_factor_of_barriers
    (hu.differentiable (by norm_num) x) (hr2.differentiable (by norm_num) x)
    (huz x (hcenter p)) (hcenter p) (hregp p) hb hbB hub (hnear x)
  have hnormal : fderiv ℝ r x ν = ‖fderiv ℝ r x‖ := by
    have h := congrArg (fun l : CoordinateSpace n 4 →L[ℝ] ℝ ↦ l ν)
      (covectorNormal_form (hregp p))
    simpa [ν, x, innerSL_apply_apply, covectorNormal_unit (hregp p)] using h
  have hrot : fderiv ℝ r x (A p ν) = 0 := (adaptedRotation_jet (hregp p) _ _).1
  have hneg : fderiv ℝ r x (-ν) < 0 := by
    rw [map_neg, hnormal]
    exact neg_neg_of_pos (norm_pos_iff.mpr (hregp p))
  have hrotneg : fderiv ℝ r x (A p (-ν)) = 0 := by rw [map_neg, map_neg, hrot, neg_zero]
  have hboundary : ∀ y, r y ≤ 0 → ‖y - x‖ ≤ 1 → r y = 0 →
      |affineDerivative u (e p - A p x) (A p) y| ≤ B * D * ‖y - x‖ ^ 2 := by
    intro y hy hyx hry
    have hbnd := affineDerivative_abs_le_of_barriers (e p - A p x) (A p)
      (hu.differentiable (by norm_num) y) (hr2.differentiable (by norm_num) y)
      (huz y hry) hry (hreg y hry) hb hbB hub (hnear y)
    have hq := hquad p (hcenter p) hep y hyx hry
    exact hbnd.trans (by simpa only [x, A, boundaryFieldTranslation, mul_assoc] using
      mul_le_mul_of_nonneg_left hq hB)
  have hforcing : ∀ y ∈ interior {x | r x ≤ 0}, ‖y - x‖ ≤ 1 →
      |mooreLinearization (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y))
        (affineDerivative u (e p - A p x) (A p)) y| ≤
        C * Rp.Moore.mooreDifferential n (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) y) 1 := by
    intro y hy hyball
    have heq : (fun w ↦ Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots (fun v ↦ B₀ v + u v) w)) =ᶠ[𝓝 y] F := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hy] with w hw
      exact hueq w hw
    exact hforce F hF (fun w hw ↦ hFL w hw.2) p u hu y (hKm p y (interior_subset (s := {x | r x ≤ 0}) hy) hyball)
      (hup y hy) (hutr y hy) heq
  have h := boundary_mixed_hessian_centered hn (mul_nonneg hB hD.le) (mul_nonneg hG hL.le)
    hC.le hr₀ hu hr2 (hcenter p) hfac hep hrotneg hneg hup hconvex hforcing hboundary
    (fun y hy hyball ↦ hsize u G hG (fun w hw ↦ hug w hw.2) p y (hKm p y hy hyball))
  have hbound : |fderiv ℝ (fderiv ℝ u) x ν (e p)| ≤ c * ‖fderiv ℝ r x‖ := by
    have hnormal' : fderiv ℝ r (z p) ν = ‖fderiv ℝ r (z p)‖ := hnormal
    simpa only [x, map_neg, neg_apply, abs_neg, hnormal', neg_mul_neg, c] using h
  exact hbound.trans (mul_le_mul_of_nonneg_left (hNbound p) hc.le)
end Rp.Dir
end
end
section
open Set Metric Module
open scoped Topology ComplexOrder MatrixOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem uniform_mixed_hessian_bound_bounded_density_lattice {n : ℕ} (hn : 1 ≤ n)
    (split : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {r B₀ : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 3 B₀)
    (hrper : LatticePeriodic split lat r)
    (hbounded : ∀ x, r x ≤ 0 → (split x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B G κ r₀ L₀ : ℝ} (hL₀ : 0 ≤ L₀) (hb : 0 ≤ b) (hbB : b ≤ B) (hG : 0 ≤ G) (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hconvex : ∀ x ∈ interior {x | r x ≤ 0},
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef) :
    ∃ M : ℝ, 0 < M ∧ ∀ F : CoordinateSpace n 4 → ℝ, ContDiff ℝ 1 F →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ F x‖ ≤ L₀) →
      ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u →
      LatticePeriodic split lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G) →
      (∀ x ∈ interior {x | r x ≤ 0},
        (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x ∈ interior {x | r x ≤ 0},
        κ ≤ Rp.Moore.mooreDifferential n (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x) 1) →
      (∀ x, r x ≤ 0 → Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x = 0 → ∀ v, fderiv ℝ r x v = 0 →
        |fderiv ℝ (fderiv ℝ u) x (covectorNormal (fderiv ℝ r x)) v| ≤ M * ‖v‖ := by
  let K := latticeSublevelCell split lat C r
  let S := K ∩ {x | r x = 0}
  have hK : IsCompact K := isCompact_latticeSublevelCell split lat hC hr.continuous
  have hS : IsCompact S := hK.inter_right (isClosed_eq hr.continuous continuous_const)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace (closedBall (0 : CoordinateSpace n 4) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let T := S × closedBall (0 : CoordinateSpace n 4) 1
  let z : T → CoordinateSpace n 4 := fun p ↦ p.1.1
  let e : T → CoordinateSpace n 4 := fun p ↦ p.2.1
  have hz : Continuous z := continuous_subtype_val.comp continuous_fst
  have he : Continuous e := continuous_subtype_val.comp continuous_snd
  have hcenter : ∀ p, r (z p) = 0 := fun p ↦ p.1.2.2
  obtain ⟨M, hM, hbound⟩ := compact_family_mixed_hessian_bound_bounded_density hn hr hB₀ hreg
    hz he hcenter hL₀ hb hbB hG hκ hr₀ hconvex
  refine ⟨M, hM, ?_⟩
  intro F hF hFL u hu huper huz hub hug hup hutr hueq x hx
  let y := latticeRepresentative split lat x
  have hy : y ∈ S := ⟨latticeRepresentative_mem_sublevelCell split lat hrper hbounded hx.le,
    by change r (latticeRepresentative split lat x) = 0; rw [hrper.representative, hx]⟩
  have hDr : fderiv ℝ r y = fderiv ℝ r x := hrper.fderiv.representative x
  have hD2u : fderiv ℝ (fderiv ℝ u) y = fderiv ℝ (fderiv ℝ u) x :=
    huper.fderiv.fderiv.representative x
  apply linear_bound_on_kernel_of_unit_ball (fderiv ℝ (fderiv ℝ u) x (covectorNormal (fderiv ℝ r x)))
    (fderiv ℝ r x)
  intro v hv hnv
  have hv' : v ∈ closedBall (0 : CoordinateSpace n 4) 1 := by simpa using hnv
  have h := hbound F hF hFL u hu huz hub hug hup hutr hueq (⟨y, hy⟩, ⟨v, hv'⟩)
  change fderiv ℝ r y v = 0 →
    |fderiv ℝ (fderiv ℝ u) y (covectorNormal (fderiv ℝ r y)) v| ≤ M at h
  rw [hDr, hD2u] at h
  exact h hv
end Rp.Dir
end
end
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem uniform_boundary_hessian_bound_bounded_density_lattice {n : ℕ}
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 3 B₀)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B r₀ m U L : ℝ} (hm : 0 < m) (hU : 0 ≤ U) (hL : 0 ≤ L) (hb : 0 < b) (hbB : b ≤ B) (hr₀ : 0 < r₀)
    (hbase : ∀ x, r x = 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots B₀ x)).PosSemidef)
    (hconvex : ∀ x, r x ≤ 0 →
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 1 F →
      (∀ x, r x ≤ 0 → m ≤ F x) → (∀ x, r x ≤ 0 → F x ≤ U) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ F x‖ ≤ L) →
      ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 3 u →
      LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x < 0 →
        (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x ≤ 0 → Rp.Moore.mooreDet (n + 1) (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x = 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  have hn : 1 ≤ n + 1 := by omega
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hB2 : ContDiff ℝ 2 B₀ := hB₀.of_le (by norm_num)
  obtain ⟨G, hG, hgrad⟩ := uniform_gradient_bound_from_bounded_densities_lattice hn e lat hK hr2 hB₀
    hrper hBper hbounded hreg hb.le hbB hr₀ (fun x hx ↦ hconvex x hx.le) hm hU hL
  let κ := m / (2 * (U ^ 2 + 1))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hci : ∀ x ∈ interior {x | r x ≤ 0},
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef :=
    fun x hx ↦ hconvex x (interior_subset (s := {x | r x ≤ 0}) hx)
  obtain ⟨M, hM, hmixed⟩ := uniform_mixed_hessian_bound_bounded_density_lattice hn e lat hK hr hB₀
    hrper hbounded hreg hL hb.le hbB hG.le hκ hr₀ hci
  obtain ⟨D₀, hD₀, hBD⟩ := exists_lattice_second_derivative_bound e lat hK hr.continuous
    hrper hbounded hB2 hBper
  obtain ⟨Dᵣ, hDᵣ, hrD⟩ := exists_lattice_second_derivative_bound e lat hK hr.continuous
    hrper hbounded hr2 hrper
  obtain ⟨C, hC, hfull⟩ := boundary_hessian_bound_from_mixed_of_fixed_bounds hr2 hB2 hD₀ hDᵣ
    (fun x hx ↦ hBD x hx.le) (fun x hx ↦ hrD x hx.le) hreg hb hbB hr₀ hM.le hbase
    (fun x hx ↦ hconvex x hx.le) (F := U)
  refine ⟨C, hC, ?_⟩
  intro F hF hmin hFU hFL u hu huper huz hub hup hueq
  have hupi : ∀ x ∈ interior {x | r x ≤ 0},
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef :=
    fun x hx ↦ hup x (neg_of_mem_interior_regular_sublevel hreg hx)
  have hug := hgrad F hF hmin hFU hFL u hu huper huz hub hup (fun x hx ↦ hueq x hx.le)
  have hutr : ∀ x ∈ interior {x | r x ≤ 0},
      κ ≤ Rp.Moore.mooreDifferential (n + 1) (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x) 1 := by
    intro x hx
    have hxD : r x ≤ 0 := interior_subset (s := {x | r x ≤ 0}) hx
    have hupper : F x ≤ U := hFU x hxD
    have h := mooreDifferential_one_lower hn
      (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x) (hupi x hx)
      (M := U)
      (by rw [hueq x hxD]; exact hupper)
    rw [hueq x hxD] at h
    exact (div_le_div_of_nonneg_right (hmin x hxD) (by positivity)).trans h
  apply hfull u (hu.of_le (by norm_num)) huz hub
    (hmixed F hF hFL u hu huper huz hub hug hupi hutr hueq)
  intro x hx
  rw [hueq x hx.le]
  rw [abs_of_pos (hm.trans_le (hmin x hx.le))]
  exact hFU x hx.le
end Rp.Dir
end
end
section
open Set Filter
open scoped Topology
noncomputable section
namespace Rp.Dir
theorem second_deriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    deriv (deriv (fun t : ℝ ↦ f (x + t • v))) 0 = fderiv ℝ (fderiv ℝ f) x v v := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    intro t
    simpa using (((hasDerivAt_id t).smul_const v).const_add x)
  have ht : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using (hline 0).continuousAt.tendsto
  have hnear := ht.eventually (hf.eventually (by norm_num))
  have heq : deriv (fun t : ℝ ↦ f (x + t • v)) =ᶠ[𝓝 0]
      fun t ↦ fderiv ℝ f (x + t • v) v := by
    filter_upwards [hnear] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  rw [heq.deriv_eq]
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := hline 0
  have hD' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hD.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x + t • v))
      (fderiv ℝ (fderiv ℝ f) x v) 0 := by
    exact hD'.comp_hasDerivAt 0 hl
  simpa only [zero_smul, add_zero, add_zero, map_zero] using
    (hcomp.clm_apply (hasDerivAt_const (0 : ℝ) v)).deriv
theorem exists_log_second_directional_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    {K : Set E} (hK : IsCompact K) (hpos : ∀ x ∈ K, 0 < F x) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ K, ∀ v : E,
      -L * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0 := by
  have hloc : ∀ x ∈ K, ContDiffAt ℝ 2 (fun z ↦ Real.log (F z)) x := by
    intro x hx
    exact hF.contDiffAt.log (hpos x hx).ne'
  have hc : ContinuousOn (fun x ↦ ‖fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x‖) K := by
    intro x hx
    exact (((hloc x hx).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt.norm.continuousWithinAt
  obtain ⟨D, hD⟩ := hK.bddAbove_image hc
  let L := max D 0 + 1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L, hL, ?_⟩
  intro x hx v
  rw [second_deriv_line (hloc x hx)]
  have hb : ‖fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x‖ ≤ L :=
    (hD (mem_image_of_mem _ hx)).trans (by dsimp [L]; linarith [le_max_left D 0])
  have h := (bilinear_abs_le (fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x) v v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (norm_nonneg v)) (norm_nonneg v))
  have hlow := (neg_abs_le (fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x v v))
  nlinarith
end Rp.Dir
end
end
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem uniform_hessian_bound_bounded_density_lattice {n : ℕ}
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ m M L₁ L : ℝ} (hr₀ : 0 < r₀) (hm : 0 < m) (hM : 0 ≤ M)
    (hL₁ : 0 ≤ L₁) (hL : 0 ≤ L)
    (hbase : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → Rp.Moore.mooreDet (n + 1) (quaternionHessian Rp.Quat.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 2 F →
      (∀ x, r x ≤ 0 → m ≤ F x) → (∀ x, r x ≤ 0 → F x ≤ M) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ F x‖ ≤ L₁) →
      (∀ x, r x ≤ 0 → ∀ v, -L * ‖v‖ ^ 2 ≤
        deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 4 u →
      LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 →
        (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 → Rp.Moore.mooreDet (n + 1) (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  have hn : 1 ≤ n + 1 := by omega
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hB2 : ContDiff ℝ 2 B₀ := hB₀.of_le (by norm_num)
  have hR : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef := by
    intro x hx
    have hu : (Rp.Moore.complexify (r₀ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosDef := by
      rw [Rp.Moore.complexify_real_smul, Rp.Moore.complexify_one]
      exact Matrix.PosDef.one.smul hr₀
    simpa only [← Rp.Moore.complexify_add, sub_add_cancel] using
      Matrix.PosDef.posSemidef_add (hconvex x hx) hu
  obtain ⟨b, B, hb, hbB, hbar⟩ := uniform_solution_barriers_bounded_density_lattice hn e lat hK hne
    hB2 hr2 hbounded hBper hrper hbase hR hdet (U := M) hm
  obtain ⟨D, hD, hbnd⟩ := uniform_boundary_hessian_bound_bounded_density_lattice e lat hK hr
    (hB₀.of_le (by norm_num)) hrper hBper hbounded hreg hm hM hL₁ hb hbB hr₀
    (fun x hx ↦ hbase x hx.le) hconvex
  obtain ⟨R, hRpos, hrR⟩ := exists_lattice_norm_bound e lat hK hr.continuous
    hrper hbounded hr.continuous.continuousOn hrper
  let c := (L * M) / (r₀ * (m / (2 * (M ^ 2 + 1))))
  let d : ℝ := Fintype.card (Fin (n + 1) × Fin 4)
  let H := d ^ 2 * ((d + 2) * (D + c * R))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨D + H + 1, by positivity, ?_⟩
  intro F hF hmin hFM hFL hlog u hu huper huz hup hueq x hx
  have hψ : ContDiff ℝ 4 (fun y ↦ B₀ y + u y) := hB₀.add hu
  have heqD : ∀ z, r z ≤ 0 →
      Rp.Moore.mooreDet (n + 1) (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) z) = F z :=
    equality_on_regular_sublevel_of_interior (hr.of_le (by norm_num)) hreg
      (continuous_mooreHessian Rp.Quat.fourSlots (hψ.of_le (by norm_num)))
      hF.continuous (fun z hz ↦ hueq z (neg_of_mem_interior_regular_sublevel hreg hz))
  have hub := hbar F hmin hFM u (hu.of_le (by norm_num)) huper hup hueq huz
  have hboundary := hbnd F (hF.of_le (by norm_num)) hmin hFM hFL u (hu.of_le (by norm_num)) huper huz hub hup heqD
  by_cases hx0 : r x = 0
  · exact (hboundary x hx0).trans (by linarith)
  have hxneg : r x < 0 := lt_of_le_of_ne hx hx0
  have hrx : -r x ≤ R := (neg_le_abs _).trans
    (by simpa only [Real.norm_eq_abs] using hrR x hx)
  have hinner : D - c * r x ≤ D + c * R := by
    nlinarith [mul_le_mul_of_nonneg_left hrx hc]
  have hnorm : ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ H := by
    apply hessian_norm_le_of_quaternion_and_upper (hψ.of_le (by norm_num)).contDiffAt
      (hup x hxneg).posSemidef (show 0 ≤ D + c * R by positivity)
    intro v
    have hbdir (z) (hz : r z = 0) :
        directionalDerivative (directionalDerivative (fun y ↦ B₀ y + u y) v) v z ≤ D * ‖v‖ ^ 2 := by
      rw [directionalDerivative_twice (hψ.of_le (by norm_num))]
      calc
        _ ≤ |fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) z v v| := le_abs_self _
        _ ≤ ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) z‖ * ‖v‖ * ‖v‖ := bilinear_abs_le _ _ _
        _ ≤ D * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hboundary z hz) (norm_nonneg v)) (norm_nonneg v)
        _ = _ := by ring
    have hv := quaternionic_second_directional_estimate_lattice hn e lat hK hψ hr2 hrper
      (hBper.add huper) hbounded hup hueq v hm hM hr₀ (mul_nonneg hL (sq_nonneg ‖v‖))
      (fun z hz ↦ ⟨hmin z hz.le, hFM z hz.le⟩)
      (fun z hz ↦ hconvex z hz.le)
      (fun z hz ↦ by simpa only [neg_mul] using hlog z hz.le v) hbdir x hx
    rw [directionalDerivative_twice (hψ.of_le (by norm_num))] at hv
    have hv' : fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x v v ≤ (D - c * r x) * ‖v‖ ^ 2 := by
      convert hv using 1 ; dsimp [c] ; ring
    exact hv'.trans (mul_le_mul_of_nonneg_right hinner (sq_nonneg _))
  exact hnorm.trans (by linarith)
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
theorem contDiff_densityPath_joint {F₀ F₁ : E → ℝ}
    (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁) :
    ContDiff ℝ 2 (fun p : ℝ × E ↦ densityPath F₀ F₁ p.1 p.2) :=
  ((contDiff_const.sub contDiff_fst).mul (h₀.comp contDiff_snd)).add
    (contDiff_fst.mul (h₁.comp contDiff_snd))
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem densityPath_pos {F₀ F₁ : E → ℝ} {x : E} {t : ℝ}
    (h₀ : 0 < F₀ x) (h₁ : 0 < F₁ x) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < densityPath F₀ F₁ t x := by
  dsimp [densityPath]
  by_cases h : t = 1
  · simpa [h] using h₁
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr (lt_of_le_of_ne ht.2 h)) h₀) (mul_nonneg ht.1 h₁.le)
omit [Fintype ι] in
theorem densityPath_periodic (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {F₀ F₁ : E → ℝ} (h₀ : LatticePeriodic e lat F₀) (h₁ : LatticePeriodic e lat F₁)
    (t : ℝ) : LatticePeriodic e lat (densityPath F₀ F₁ t) := by
  unfold densityPath
  exact (h₀.smul (1 - t)).add (h₁.smul t)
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
theorem densityPath_uniform_log_second_lattice
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : E → ℝ} (hr : Continuous r)
    (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {F₀ F₁ : E → ℝ} (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, r x ≤ 0 → ∀ v : E,
      -L * ‖v‖ ^ 2 ≤ deriv (deriv (fun s : ℝ ↦
        Real.log (densityPath F₀ F₁ t (x + s • v)))) 0 := by
  let C := latticeSublevelCell e lat K r
  have hC : IsCompact C := isCompact_latticeSublevelCell e lat hK hr
  let G : ℝ × E → ℝ := fun p ↦ densityPath F₀ F₁ p.1 p.2
  have hG : ContDiff ℝ 2 G := contDiff_densityPath_joint h₀ h₁
  obtain ⟨L, hL, hbound⟩ := exists_log_second_directional_bound hG
    (isCompact_Icc.prod hC : IsCompact (Icc (0 : ℝ) 1 ×ˢ C))
    (fun p hp ↦ densityPath_pos (hpos₀ p.2 hp.2.2) (hpos₁ p.2 hp.2.2) hp.1)
  refine ⟨L, hL, ?_⟩
  intro t ht x hx v
  let y := latticeRepresentative e lat x
  have hy : y ∈ C := latticeRepresentative_mem_sublevelCell e lat hrper hbounded hx
  have hraw := hbound (t, y) ⟨ht, hy⟩ (0, v)
  have hres : -L * ‖v‖ ^ 2 ≤ deriv (deriv (fun s : ℝ ↦
      Real.log (densityPath F₀ F₁ t (y + s • v)))) 0 := by
    simpa [G, Prod.norm_def, max_eq_right (norm_nonneg v)] using hraw
  have hp := densityPath_periodic e lat hp₀ hp₁ t
  have hloc (z) (hz : r z ≤ 0) :
      ContDiffAt ℝ 2 (fun w ↦ Real.log (densityPath F₀ F₁ t w)) z :=
    (contDiff_densityPath h₀ h₁ t).contDiffAt.log
      (densityPath_pos (hpos₀ z hz) (hpos₁ z hz) ht).ne'
  rw [second_deriv_line (hloc x hx)]
  rw [second_deriv_line (hloc y hy.2)] at hres
  have heq := ((hp.comp Real.log).fderiv.fderiv).representative x
  change fderiv ℝ (fderiv ℝ (fun w ↦ Real.log (densityPath F₀ F₁ t w))) y = _ at heq
  rwa [heq] at hres
end Rp.Dir
end
end
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem uniform_hessian_bound_densityPath_lattice {n : ℕ}
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → Rp.Moore.mooreDet (n + 1) (quaternionHessian Rp.Quat.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 4 u →
      LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 →
        (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 → Rp.Moore.mooreDet (n + 1) (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x) = densityPath F₀ F₁ t x) →
      ∀ x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  obtain ⟨m, U, L₁, hm, hU, hL₁, hb⟩ := densityPath_uniform_bounds_lattice e lat hK
    hr.continuous hrper hbounded hne hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨L₂, hL₂, hlog⟩ := densityPath_uniform_log_second_lattice e lat hK
    hr.continuous hrper hbounded hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨C, hC, hbound⟩ := uniform_hessian_bound_bounded_density_lattice e lat hK
    hr hB₀ hrper hBper hbounded hne hreg hr₀ hm hU.le hL₁.le hL₂.le hbase hdet hconvex
  refine ⟨C, hC, ?_⟩
  intro t ht
  exact hbound (densityPath F₀ F₁ t) (contDiff_densityPath hF₀ hF₁ t)
    (fun x hx ↦ (hb t ht x hx).1) (fun x hx ↦ (hb t ht x hx).2.1)
    (fun x hx ↦ (hb t ht x hx).2.2) (hlog t ht)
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
open Set Filter
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem eventually_C3_derivative_bounds {f : E → F} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ 3 f y ∧ ‖fderiv ℝ f y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 2 f y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 3 f y‖ ≤ C := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have h2 : ContinuousAt (iteratedFDeriv ℝ 2 f) x := hf.continuousAt_iteratedFDeriv (by norm_num)
  have h3 : ContinuousAt (iteratedFDeriv ℝ 3 f) x := hf.continuousAt_iteratedFDeriv (by norm_num)
  let C := ‖fderiv ℝ f x‖ + ‖iteratedFDeriv ℝ 2 f x‖ + ‖iteratedFDeriv ℝ 3 f x‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have h1C : ‖fderiv ℝ f x‖ < C := by
    dsimp [C]; linarith [norm_nonneg (iteratedFDeriv ℝ 2 f x), norm_nonneg (iteratedFDeriv ℝ 3 f x)]
  have h2C : ‖iteratedFDeriv ℝ 2 f x‖ < C := by
    dsimp [C]; linarith [norm_nonneg (fderiv ℝ f x), norm_nonneg (iteratedFDeriv ℝ 3 f x)]
  have h3C : ‖iteratedFDeriv ℝ 3 f x‖ < C := by
    dsimp [C]; linarith [norm_nonneg (fderiv ℝ f x), norm_nonneg (iteratedFDeriv ℝ 2 f x)]
  refine ⟨C, hC, ?_⟩
  filter_upwards [hf.eventually (by norm_num),
    h1.continuousAt.norm.tendsto.eventually (eventually_lt_nhds h1C),
    h2.norm.tendsto.eventually (eventually_lt_nhds h2C),
    h3.norm.tendsto.eventually (eventually_lt_nhds h3C)] with y hy h1y h2y h3y
  exact ⟨hy, h1y.le, h2y.le, h3y.le⟩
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
theorem abs_trace_le_finrank_norm (T : E →L[ℝ] E) :
    |LinearMap.trace ℝ E T.toLinearMap| ≤ Module.finrank ℝ E * ‖T‖ := by
  classical
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  calc
    |∑ i, inner ℝ (b i) (T (b i))| ≤ ∑ i, |inner ℝ (b i) (T (b i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E), ‖T‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hh := abs_real_inner_le_norm (b i) (T (b i))
      rw [b.orthonormal.norm_eq_one i, one_mul] at hh
      exact hh.trans (by simpa only [b.orthonormal.norm_eq_one i, mul_one] using T.le_opNorm (b i))
    _ = _ := by simp []
theorem ellipticTrace_linear_comp_bound (A : E → E →L[ℝ] E) (L : E →L[ℝ] ℝ)
    {g : E → E} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    |ellipticTrace A (fun y => L (g y)) x| ≤
      Module.finrank ℝ E * ‖A x‖ * ‖L‖ * ‖iteratedFDeriv ℝ 2 g x‖ := by
  unfold ellipticTrace
  have htrace := abs_trace_le_finrank_norm ((A x).comp (fderiv ℝ (gradient (fun y => L (g y))) x))
  have hnorm := ((A x).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left (hessian_linear_comp_norm L hg) (norm_nonneg _))
  have hh := htrace.trans (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _))
  simpa only [mul_assoc] using hh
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
theorem ellipticTrace_inverse_pullback_bound (A : E → E →L[ℝ] E) {P F : E → E} {u : E → ℝ} {y : E}
    (hP : DifferentiableAt ℝ P (F y)) (hF : ContDiffAt ℝ 2 F y) (hu : ContDiffAt ℝ 2 u (F y))
    (hinv : (fun z => P (F z)) =ᶠ[𝓝 y] id) :
    |ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)))
      (fun z => u (F z)) y| ≤
    |ellipticTrace A u (F y)| +
      Module.finrank ℝ E * ‖pullbackEllipticOperator (fderiv ℝ P (F y)) (A (F y))‖ *
        ‖fderiv ℝ u (F y)‖ * ‖iteratedFDeriv ℝ 2 F y‖ := by
  rw [ellipticTrace_inverse_pullback A hP hF hu hinv]
  exact (abs_add_le _ _).trans (add_le_add_right (ellipticTrace_linear_comp_bound _ _ hF) _)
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
omit [FiniteDimensional ℝ E] in
theorem inverse_lower_norm (T D : E →L[ℝ] E) {C : ℝ}
    (hDT : D.comp T = ContinuousLinearMap.id ℝ E) (hD : ‖D‖ ≤ C) (v : E) :
    ‖v‖ ≤ C * ‖T v‖ := by
  have h := D.le_opNorm (T v)
  have he : D (T v) = v := congrArg (fun L : E →L[ℝ] E => L v) hDT
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
theorem pullbackEllipticOperator_bounds_of_inverse (T D A : E →L[ℝ] E)
    {C lam L : ℝ} (hC : 0 < C) (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (hTD : T.comp D = ContinuousLinearMap.id ℝ E) (hT : ‖T‖ ≤ C) (hD : ‖D‖ ≤ C)
    (hlo : ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A v))
    (hhi : ∀ v, inner ℝ v (A v) ≤ L * ‖v‖ ^ 2) :
    ∀ v, (lam / C ^ 2) * ‖v‖ ^ 2 ≤ inner ℝ v (pullbackEllipticOperator T A v) ∧
      inner ℝ v (pullbackEllipticOperator T A v) ≤ (L * C ^ 2) * ‖v‖ ^ 2 := by
  intro v
  rw [pullbackEllipticOperator_form]
  have hda : D.adjoint.comp T.adjoint = ContinuousLinearMap.id ℝ E := by
    have h := congrArg (ContinuousLinearMap.adjoint : (E →L[ℝ] E) → (E →L[ℝ] E)) hTD
    simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] using h
  have hd : ‖v‖ ≤ C * ‖T.adjoint v‖ := inverse_lower_norm T.adjoint D.adjoint hda
    (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hD) v
  have ht : ‖T.adjoint v‖ ≤ C * ‖v‖ :=
    (T.adjoint.le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hT) (norm_nonneg v))
  have hsq : ‖v‖ ^ 2 ≤ C ^ 2 * ‖T.adjoint v‖ ^ 2 := by nlinarith [mul_self_le_mul_self (norm_nonneg v) hd]
  have hsq' : ‖T.adjoint v‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 := by nlinarith [mul_self_le_mul_self (norm_nonneg (T.adjoint v)) ht]
  constructor
  · apply le_trans _ (hlo (T.adjoint v))
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos hC)).mpr
    have hh := mul_le_mul_of_nonneg_left hsq hlam
    nlinarith
  · exact (hhi (T.adjoint v)).trans (by nlinarith [mul_le_mul_of_nonneg_left hsq' hL])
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
theorem exists_chart_coverage {P G : E → E} {x : E}
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = x)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 (0 : E)] id) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      (∀ y ∈ Metric.closedBall x ρ, G (P y) = y ∧ ‖P y‖ ≤ 1 / 8) ∧
      (∀ y ∈ Metric.closedBall x ρ, ∀ y' ∈ Metric.closedBall x ρ,
        ‖P y - P y'‖ ≤ C * ‖y - y'‖) := by
  have hPx : P x = 0 := by simpa [hG0] using hinv.eq_of_nhds
  have hleft : (fun y => G (P y)) =ᶠ[𝓝 x] id := by
    simpa only [hG0] using chart_local_left_inverse (hP.differentiable (by norm_num) (G 0)) hG hinv
  have hsmall : ∀ᶠ y in 𝓝 x, ‖P y‖ < 1 / 8 := by
    have hc : ContinuousAt (fun y => ‖P y‖) x := (hP.contDiffAt (x := x)).continuousAt.norm
    exact hc.tendsto.eventually (eventually_lt_nhds (by rw [hPx, norm_zero]; norm_num))
  obtain ⟨C, hC, hbound⟩ := eventually_C3_derivative_bounds (hP.contDiffAt (x := x))
  have hgood : ∀ᶠ y in 𝓝 x, G (P y) = y ∧ ‖P y‖ < 1 / 8 ∧ ‖fderiv ℝ P y‖ ≤ C := by
    filter_upwards [hleft, hsmall, hbound] with y hy hs hb
    exact ⟨hy, hs, hb.2.1⟩
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨ε / 2, C, by positivity, hC, ?_, ?_⟩
  · intro y hy
    have hh := heps (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε) hy)
    exact ⟨hh.1, hh.2.1.le⟩
  · intro y hy y' hy'
    apply Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z (_ : z ∈ Metric.closedBall x (ε / 2)) => hP.differentiable (by norm_num) z)
      _ (convex_closedBall _ _) hy' hy
    intro z hz
    exact (heps (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε) hz)).2.2
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem convex_closedHalfBall (v : E) : Convex ℝ (closedHalfBall v) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · have hx' : x ∈ Metric.closedBall (0 : E) 1 := by simpa using hx.1
    have hy' : y ∈ Metric.closedBall (0 : E) 1 := by simpa using hy.1
    simpa using (convex_closedBall (0 : E) 1) hx' hy' ha hb hab
  · simpa [inner_add_right, real_inner_smul_right] using
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)
omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem boundary_slope_of_gradient (v : E) (hv : ‖v‖ = 1) {u : E → ℝ} {G : ℝ}
    (hu : ∀ x ∈ closedHalfBall v, DifferentiableAt ℝ u x)
    (hgrad : ∀ x ∈ closedHalfBall v, ‖fderiv ℝ u x‖ ≤ G)
    (hzero : ∀ x, ‖x‖ ≤ 1 → inner ℝ v x = 0 → u x = 0) :
    ∀ x ∈ closedHalfBall v, (-G) * inner ℝ v x ≤ u x ∧ u x ≤ G * inner ℝ v x := by
  intro x hx
  let z := x - (inner ℝ v x) • v
  have hz : ‖z‖ ≤ 1 := (norm_tangential_part_le v x hv).trans hx.1
  have hperp : inner ℝ v z = 0 := by
    simp [z, inner_sub_right, real_inner_smul_right, hv]
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le hu hgrad (convex_closedHalfBall v)
    (show z ∈ closedHalfBall v from ⟨hz, by simp [hperp]⟩) hx
  have he : x - z = (inner ℝ v x) • v := by dsimp only [z]; abel
  rw [hzero z hz hperp, sub_zero, Real.norm_eq_abs, he, norm_smul, hv, mul_one,
    Real.norm_eq_abs, abs_of_nonneg hx.2] at hb
  exact ⟨by linarith [(abs_le.mp hb).1], (abs_le.mp hb).2⟩
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter InnerProductSpace
open scoped Topology
theorem boundary_chart_normal_holder
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ V : ℝ, 0 ≤ V →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (P F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ ι → ℝ),
      (∀ z ∈ closedHalfBall v, ContDiffAt ℝ 2 F z) →
      (∀ z ∈ closedHalfBall v, ContDiffAt ℝ 2 u (F z)) →
      (∀ z ∈ closedHalfBall v, DifferentiableAt ℝ P (F z)) →
      (∀ z ∈ closedHalfBall v, (fun y => P (F y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w,
        lam * ‖w‖ ^ 2 ≤ inner ℝ w (pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w,
        inner ℝ w (pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ openHalfBall v, |ellipticTrace A u (F z)| ≤ V) →
      (∀ z, ‖z‖ ≤ 1 → inner ℝ v z = 0 → u (F z) = 0) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |fderiv ℝ u (F z) (fderiv ℝ F z v) - fderiv ℝ u (F z') (fderiv ℝ F z' v)| ≤
          C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_normal_holder_local (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro V hV
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  let K := (V + d * V ^ 3) / (2 * lam * d)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨C, hC, hholder⟩ := hholder (-(V * V)) (V * V) K (by nlinarith) hK
  refine ⟨C, hC, ?_⟩
  intro v hv A P F u hF hu hP hinv hDu hDF hDDF hB hlo hhi hLu hzero z z' hz hz' hvz hvz'
  let B := fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z))
  let W := fun z => u (F z)
  have hW (z) (hz : z ∈ closedHalfBall v) : ContDiffAt ℝ 2 W z := (hu z hz).comp z (hF z hz)
  have hWD (z) (hz : z ∈ closedHalfBall v) : fderiv ℝ W z =
      (fderiv ℝ u (F z)).comp (fderiv ℝ F z) := by
    exact ((hu z hz).differentiableAt (by norm_num)).hasFDerivAt.comp z
      ((hF z hz).differentiableAt (by norm_num)).hasFDerivAt |>.fderiv
  have hWbound (z) (hz : z ∈ closedHalfBall v) : ‖fderiv ℝ W z‖ ≤ V * V := by
    rw [hWD z hz]
    exact ((fderiv ℝ u (F z)).opNorm_comp_le _).trans
      (mul_le_mul (hDu z hz) (hDF z hz) (norm_nonneg _) hV)
  have hWLu (z) (hz : z ∈ openHalfBall v) : |ellipticTrace B W z| ≤ 2 * K * lam * Fintype.card ι := by
    have hzc : z ∈ closedHalfBall v := ⟨hz.1.le, hz.2.le⟩
    have hh := ellipticTrace_inverse_pullback_bound A (hP z hzc) (hF z hzc) (hu z hzc) (hinv z hzc)
    have hp : Module.finrank ℝ (EuclideanSpace ℝ ι) *
        ‖B z‖ * ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 F z‖ ≤ d * V ^ 3 := by
      have hd' : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) = d := by simp [d]
      rw [hd']
      calc
        d * ‖B z‖ * ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 F z‖ ≤ d * V * V * V := by
          gcongr
          exact hB z hzc
          exact hDu z hzc
          exact hDDF z hzc
        _ = _ := by ring
    have he : 2 * K * lam * (Fintype.card ι : ℝ) = V + d * V ^ 3 := by
      change 2 * ((V + d * V ^ 3) / (2 * lam * d)) * lam * d = _
      field_simp
    rw [he]
    exact hh.trans (add_le_add (hLu z hz) hp)
  have hslope := boundary_slope_of_gradient v hv
    (fun z hz => (hW z hz).differentiableAt (by norm_num)) hWbound hzero
  have hzmem : z ∈ closedHalfBall v := ⟨by linarith, by simp [hvz]⟩
  have hzmem' : z' ∈ closedHalfBall v := ⟨by linarith, by simp [hvz']⟩
  have hh := hholder v hv B W hW hslope hlo hhi hWLu z z' hz hz' hvz hvz'
  rw [hWD z hzmem, hWD z' hzmem'] at hh
  exact hh
end Rp.Ell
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
theorem hessianOperator_fieldDerivative {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (x : E) :
    fderiv ℝ (gradient (fieldDerivative u T)) x =
      fderiv ℝ (gradient (Rp.Dir.directionalDerivative u (T x))) x +
      (fderiv ℝ T x).adjoint.comp (fderiv ℝ (gradient u) x) +
      (fderiv ℝ (gradient u) x).comp (fderiv ℝ T x) +
      fderiv ℝ (gradient (fun y => fderiv ℝ u x (T y))) x := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hf := contDiff_fieldDerivative hu hT (m := 2) (by norm_num)
  have hd := Rp.Dir.contDiff_directionalDerivative hu (m := 2) (by norm_num) (T x)
  have hl : ContDiff ℝ 2 (fun y => fderiv ℝ u x (T y)) := (fderiv ℝ u x).contDiff.comp hT
  ext v
  apply ext_inner_right ℝ
  intro w
  simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_left]
  rw [inner_fderiv_gradient_at hf.contDiffAt, hessian_fieldDerivative hu hT,
    inner_fderiv_gradient_at hd.contDiffAt, Rp.Dir.hessian_directionalDerivative hu,
    ContinuousLinearMap.adjoint_inner_left,
    inner_fderiv_gradient_at hu2.contDiffAt, inner_fderiv_gradient_at hu2.contDiffAt,
    inner_fderiv_gradient_at hl.contDiffAt, second_fderiv_linear_comp _ hT.contDiffAt]
  rw [(hu2.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (fderiv ℝ T x v) w]
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Rp.Dir InnerProductSpace Filter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem hessianOperator_field_error_bound {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (x : E) :
    ‖fderiv ℝ (gradient (fieldDerivative u T)) x -
        fderiv ℝ (gradient (Rp.Dir.directionalDerivative u (T x))) x‖ ≤
      2 * ‖fderiv ℝ (gradient u) x‖ * ‖fderiv ℝ T x‖ +
      ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 T x‖ := by
  rw [hessianOperator_fieldDerivative hu hT]
  have he : fderiv ℝ (gradient (Rp.Dir.directionalDerivative u (T x))) x +
      (fderiv ℝ T x).adjoint.comp (fderiv ℝ (gradient u) x) +
      (fderiv ℝ (gradient u) x).comp (fderiv ℝ T x) +
      fderiv ℝ (gradient (fun y => fderiv ℝ u x (T y))) x -
      fderiv ℝ (gradient (Rp.Dir.directionalDerivative u (T x))) x =
      (fderiv ℝ T x).adjoint.comp (fderiv ℝ (gradient u) x) +
      (fderiv ℝ (gradient u) x).comp (fderiv ℝ T x) +
      fderiv ℝ (gradient (fun y => fderiv ℝ u x (T y))) x := by abel
  rw [he]
  have h1 := (fderiv ℝ T x).adjoint.opNorm_comp_le (fderiv ℝ (gradient u) x)
  rw [ContinuousLinearMap.adjoint.norm_map] at h1
  have h2 := (fderiv ℝ (gradient u) x).opNorm_comp_le (fderiv ℝ T x)
  have h3 := hessian_linear_comp_norm (x := x) (fderiv ℝ u x) hT.contDiffAt
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by nlinarith)
theorem ellipticTrace_field_bound (A : E → E →L[ℝ] E) {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (x : E) :
    |ellipticTrace A (fieldDerivative u T) x| ≤
      |ellipticTrace A (Rp.Dir.directionalDerivative u (T x)) x| +
      Module.finrank ℝ E * ‖A x‖ *
        (2 * ‖fderiv ℝ (gradient u) x‖ * ‖fderiv ℝ T x‖ +
          ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 T x‖) := by
  let D := fderiv ℝ (gradient (fieldDerivative u T)) x -
    fderiv ℝ (gradient (Rp.Dir.directionalDerivative u (T x))) x
  have he : ellipticTrace A (fieldDerivative u T) x -
      ellipticTrace A (Rp.Dir.directionalDerivative u (T x)) x =
      LinearMap.trace ℝ E ((A x).comp D).toLinearMap := by
    simp [ellipticTrace, D, ContinuousLinearMap.comp_sub, ContinuousLinearMap.toLinearMap_sub]
  have ht := (abs_trace_le_finrank_norm ((A x).comp D)).trans
    (mul_le_mul_of_nonneg_left ((A x).opNorm_comp_le D) (Nat.cast_nonneg _))
  have hb := mul_le_mul_of_nonneg_left (hessianOperator_field_error_bound hu hT x)
    (mul_nonneg (Nat.cast_nonneg (Module.finrank ℝ E)) (norm_nonneg (A x)))
  have htriangle := abs_sub_le (ellipticTrace A (fieldDerivative u T) x)
    (ellipticTrace A (Rp.Dir.directionalDerivative u (T x)) x) 0
  rw [sub_zero, sub_zero, he] at htriangle
  dsimp only [D] at ht
  nlinarith
theorem fderiv_fieldDerivative_bound {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 2 u) (hT : Differentiable ℝ T) (x : E) :
    ‖fderiv ℝ (fieldDerivative u T) x‖ ≤
      ‖fderiv ℝ u x‖ * ‖fderiv ℝ T x‖ + ‖fderiv ℝ (gradient u) x‖ * ‖T x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have he := directionalDerivative_fieldDerivative hu hT v x
  change fderiv ℝ (fieldDerivative u T) x v = _ at he
  rw [he, ← inner_fderiv_gradient_at hu.contDiffAt]
  have h1 := (fderiv ℝ u x).le_opNorm (fderiv ℝ T x v)
  have h2 := (fderiv ℝ T x).le_opNorm v
  have h3 := abs_real_inner_le_norm (fderiv ℝ (gradient u) x v) (T x)
  have h4 := (fderiv ℝ (gradient u) x).le_opNorm v
  have hh := norm_add_le (fderiv ℝ u x (fderiv ℝ T x v))
    (inner ℝ (fderiv ℝ (gradient u) x v) (T x))
  calc
    _ ≤ ‖fderiv ℝ u x (fderiv ℝ T x v)‖ + |inner ℝ (fderiv ℝ (gradient u) x v) (T x)| := hh
    _ ≤ ‖fderiv ℝ u x‖ * (‖fderiv ℝ T x‖ * ‖v‖) +
        (‖fderiv ℝ (gradient u) x‖ * ‖v‖) * ‖T x‖ :=
      add_le_add (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
        (h3.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)))
    _ = _ := by ring
theorem log_equation_fieldDerivative_bound {n : ℕ}
    {u f : Rp.Dir.CoordinateSpace n 4 → ℝ} {T : Rp.Dir.CoordinateSpace n 4 → Rp.Dir.CoordinateSpace n 4}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) {x : Rp.Dir.CoordinateSpace n 4}
    (hf : DifferentiableAt ℝ f x)
    (heq : (fun y => Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y))
      =ᶠ[nhds x] f) :
    |ellipticTrace (fun y => Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y))
      (fieldDerivative u T) x| ≤
    ‖fderiv ℝ f x‖ * ‖T x‖ / |f x| +
      Module.finrank ℝ (Rp.Dir.CoordinateSpace n 4) *
        ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u x)‖ *
        (2 * ‖fderiv ℝ (gradient u) x‖ * ‖fderiv ℝ T x‖ +
          ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 T x‖) := by
  have hd := Rp.Dir.contDiff_directionalDerivative hu (m := 2) (by norm_num) (T x)
  have hid : ellipticTrace (fun y => Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y))
      (Rp.Dir.directionalDerivative u (T x)) x = Rp.Dir.directionalDerivative f (T x) x / f x := by
    rw [Rp.Dir.logRealOperator_linearization _ hd, Rp.Dir.mooreLinearization_directional_eq hu (T x) hf heq,
      heq.eq_of_nhds]
  have hb := ellipticTrace_field_bound
    (fun y => Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y)) hu hT x
  rw [hid, abs_div] at hb
  exact hb.trans (add_le_add
    (div_le_div_of_nonneg_right (show |Rp.Dir.directionalDerivative f (T x) x| ≤
      ‖fderiv ℝ f x‖ * ‖T x‖ from (fderiv ℝ f x).le_opNorm (T x)) (abs_nonneg _)) le_rfl)
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Topology
public def chartFieldNormal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (T F : E → E) (v z : E) : ℝ :=
  fderiv ℝ (fieldDerivative u T) (F z) (fderiv ℝ F z v)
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
theorem chartCurvature_lipschitz {u : E → ℝ} {G : E → E} {S : Set E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S) (hV : 0 ≤ V)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ V)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    ‖chartCurvature u G z - chartCurvature u G z'‖ ≤ (V ^ 3 + V ^ 2) * ‖z - z'‖ := by
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hD2G : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ G)) := hDG.fderiv_right (by norm_num)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hda (y) : DifferentiableAt ℝ (fun y => fderiv ℝ u (G y)) y :=
    (hDu.differentiable (by norm_num) (G y)).comp y (hG.differentiable (by norm_num) y)
  have hba (y) (hy : y ∈ S) : ‖fderiv ℝ (fun y => fderiv ℝ u (G y)) y‖ ≤ V ^ 2 := by
    rw [show fderiv ℝ (fun y => fderiv ℝ u (G y)) y =
        (fderiv ℝ (fderiv ℝ u) (G y)).comp (fderiv ℝ G y) from
        ((hDu.differentiable (by norm_num) (G y)).hasFDerivAt.comp y
          (hG.differentiable (by norm_num) y).hasFDerivAt).fderiv]
    have hh := (fderiv ℝ (fderiv ℝ u) (G y)).opNorm_comp_le (fderiv ℝ G y)
    rw [← norm_fderiv_gradient hu] at hh
    exact hh.trans (by nlinarith [mul_le_mul (hu2 y hy) (hG1 y hy) (norm_nonneg _) hV])
  have ha := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y (_ : y ∈ S) => hda y) hba hS hz' hz
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y (_ : y ∈ S) => hD2G.differentiable (by norm_num) y)
    (fun y hy => (third_fderiv_norm_le_iterated y).trans (hG3 y hy)) hS hz' hz
  apply (chartCurvature_difference (hG.of_le (by norm_num)) u z z').trans
  have h1 := mul_le_mul ha ((second_fderiv_norm_le_iterated z).trans (hG2 z hz))
    (norm_nonneg _) (by positivity : 0 ≤ V ^ 2 * ‖z - z'‖)
  have h2 := mul_le_mul (hu1 z' hz') hb (norm_nonneg _) hV
  nlinarith
theorem hessianOperator_lipschitz {f : E → ℝ} {S : Set E} {V : ℝ}
    (hf : ContDiff ℝ 3 f) (hS : Convex ℝ S)
    (h3 : ∀ x ∈ S, ‖iteratedFDeriv ℝ 3 f x‖ ≤ V)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ ≤ V * ‖x - y‖ := by
  have hDf : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD2f : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) := hDf.fderiv_right (by norm_num)
  have hbound (z) (hz : z ∈ S) : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ V := by
    have hh := second_fderiv_norm_le_iterated (g := fderiv ℝ f) z
    have hh' : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ ‖iteratedFDeriv ℝ 3 f z‖ := by
      simpa only [norm_iteratedFDeriv_fderiv] using hh
    exact hh'.trans (h3 z hz)
  have hd := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z ∈ S) => hD2f.differentiable (by norm_num) z) hbound hS hy hx
  apply le_trans _ hd
  apply operator_norm_le_of_inner_unit _ (norm_nonneg _)
  intro v w hv hw
  simp only [sub_apply, inner_sub_left,
    inner_fderiv_gradient_at (hf.of_le (by norm_num)).contDiffAt]
  change ‖(fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y) v w‖ ≤ _
  apply (ContinuousLinearMap.le_opNorm₂ _ v w).trans
  nlinarith [norm_nonneg (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y),
    mul_le_mul hv hw (norm_nonneg _) zero_le_one]
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Filter Set InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem fieldDerivative_sub {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (T : E → E) : fieldDerivative (fun x => f x - g x) T =
      fun x => fieldDerivative f T x - fieldDerivative g T x := by
  funext x
  unfold fieldDerivative
  rw [show fderiv ℝ (fun x => f x - g x) x = fderiv ℝ f x - fderiv ℝ g x from
    ((hf x).hasFDerivAt.sub (hg x).hasFDerivAt).fderiv]
  rfl
theorem ellipticTrace_sub (A : E → E →L[ℝ] E) {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    ellipticTrace A (fun y => f y - g y) x = ellipticTrace A f x - ellipticTrace A g x := by
  simpa only [neg_one_smul, sub_eq_add_neg, neg_one_mul] using ellipticTrace_add_smul A hf hg (-1) x
theorem ellipticTrace_abs_norm_bound (A : E → E →L[ℝ] E) (f : E → ℝ) (x : E) :
    |ellipticTrace A f x| ≤ Module.finrank ℝ E * ‖A x‖ * ‖fderiv ℝ (gradient f) x‖ := by
  have hb := mul_le_mul_of_nonneg_left ((A x).opNorm_comp_le (fderiv ℝ (gradient f) x))
    (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
  exact (abs_trace_le_finrank_norm ((A x).comp (fderiv ℝ (gradient f) x))).trans
    (by simpa only [mul_assoc] using hb)
theorem log_equation_field_remainder_bound {n : ℕ}
    {ψ B f : Rp.Dir.CoordinateSpace n 4 → ℝ} {T : Rp.Dir.CoordinateSpace n 4 → Rp.Dir.CoordinateSpace n 4}
    (hψ : ContDiff ℝ 3 ψ) (hB : ContDiff ℝ 3 B) (hT : ContDiff ℝ 2 T) {x : Rp.Dir.CoordinateSpace n 4}
    (hf : DifferentiableAt ℝ f x)
    (heq : (fun y => Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ y)) =ᶠ[𝓝 x] f) :
    |ellipticTrace (fun y => Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ y))
      (fieldDerivative (fun y => ψ y - B y) T) x| ≤
      ‖fderiv ℝ f x‖ * ‖T x‖ / |f x| +
      Module.finrank ℝ (Rp.Dir.CoordinateSpace n 4) * ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x)‖ *
        (2 * ‖fderiv ℝ (gradient ψ) x‖ * ‖fderiv ℝ T x‖ +
          ‖fderiv ℝ ψ x‖ * ‖iteratedFDeriv ℝ 2 T x‖ +
          ‖fderiv ℝ (gradient (fieldDerivative B T)) x‖) := by
  rw [fieldDerivative_sub (hψ.differentiable (by norm_num)) (hB.differentiable (by norm_num)),
    ellipticTrace_sub _ (contDiff_fieldDerivative hψ hT (by norm_num))
      (contDiff_fieldDerivative hB hT (by norm_num))]
  have hmain := log_equation_fieldDerivative_bound hψ hT hf heq
  have hback := ellipticTrace_abs_norm_bound
    (fun y => Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ y)) (fieldDerivative B T) x
  have ht := abs_sub_le
    (ellipticTrace (fun y => Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ y)) (fieldDerivative ψ T) x)
    0 (ellipticTrace (fun y => Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ y)) (fieldDerivative B T) x)
  simp only [sub_zero, zero_sub, abs_neg] at ht
  nlinarith
theorem field_remainder_fderiv_bound {ψ B : E → ℝ} {T : E → E}
    (hψ : ContDiff ℝ 3 ψ) (hB : ContDiff ℝ 3 B) (hT : ContDiff ℝ 2 T) (x : E) :
    ‖fderiv ℝ (fieldDerivative (fun y => ψ y - B y) T) x‖ ≤
      ‖fderiv ℝ ψ x‖ * ‖fderiv ℝ T x‖ + ‖fderiv ℝ (gradient ψ) x‖ * ‖T x‖ +
        ‖fderiv ℝ (fieldDerivative B T) x‖ := by
  have hp := (contDiff_fieldDerivative hψ hT (by norm_num)).differentiable (by norm_num) x
  have hb := (contDiff_fieldDerivative hB hT (by norm_num)).differentiable (by norm_num) x
  rw [fieldDerivative_sub (hψ.differentiable (by norm_num)) (hB.differentiable (by norm_num))]
  rw [show fderiv ℝ (fun y => fieldDerivative ψ T y - fieldDerivative B T y) x =
    fderiv ℝ (fieldDerivative ψ T) x - fderiv ℝ (fieldDerivative B T) x from
      (hp.hasFDerivAt.sub hb.hasFDerivAt).fderiv]
  exact (norm_sub_le _ _).trans (add_le_add
    (fderiv_fieldDerivative_bound (hψ.of_le (by norm_num)) (hT.differentiable (by norm_num)) x) le_rfl)
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Topology
theorem log_equation_boundary_remainder_holder {n : ℕ} [Nonempty (Fin n)]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ V : ℝ, 0 ≤ V →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : Rp.Dir.CoordinateSpace n 4), ‖v‖ = 1 →
      ∀ (P F T : Rp.Dir.CoordinateSpace n 4 → Rp.Dir.CoordinateSpace n 4)
        (u B f : Rp.Dir.CoordinateSpace n 4 → ℝ),
      ContDiff ℝ 3 u → ContDiff ℝ 3 B → ContDiff ℝ 2 T →
      (∀ z ∈ closedHalfBall v, ContDiffAt ℝ 2 F z) →
      (∀ z ∈ closedHalfBall v, DifferentiableAt ℝ P (F z)) →
      (∀ z ∈ closedHalfBall v, (fun y => P (F y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖T (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ T (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 T (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (fieldDerivative B T) (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient (fieldDerivative B T)) (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (F z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (F z))
        (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (F z)))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (F z))
          (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (F z))) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (F z))
          (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (F z))) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ openHalfBall v, DifferentiableAt ℝ f (F z)) →
      (∀ z ∈ openHalfBall v, ‖fderiv ℝ f (F z)‖ / |f (F z)| ≤ V) →
      (∀ z ∈ openHalfBall v,
        (fun y => Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y)) =ᶠ[𝓝 (F z)] f) →
      (∀ z, ‖z‖ ≤ 1 → inner ℝ v z = 0 → fieldDerivative (fun y => u y - B y) T (F z) = 0) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |chartFieldNormal (fun y => u y - B y) T F v z - chartFieldNormal (fun y => u y - B y) T F v z'| ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_chart_normal_holder (ι := Fin n × Fin 4) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro V hV
  let d : ℝ := Module.finrank ℝ (Rp.Dir.CoordinateSpace n 4)
  let W := max V (max (2 * V ^ 2 + V) (V ^ 2 + d * V * (3 * V ^ 2 + V)))
  have hVW : V ≤ W := le_max_left _ _
  have h2W : 2 * V ^ 2 + V ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have h3W : V ^ 2 + d * V * (3 * V ^ 2 + V) ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C, hC, hholder⟩ := hholder W (hV.trans hVW)
  refine ⟨C, hC, ?_⟩
  intro v hv P F T u B f hu hB hT hF hP hinv hDu hD2u hT0 hT1 hT2 hBack1 hBack2 hF1 hF2 hA hBB hlo hhi hf hf1 heq hzero
  have hfield : ContDiff ℝ 2 (fieldDerivative (fun y => u y - B y) T) :=
    contDiff_fieldDerivative (hu.sub hB) hT (by norm_num)
  apply hholder v hv (fun y => Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y)) P F
    (fieldDerivative (fun y => u y - B y) T) hF (fun _ _ => hfield.contDiffAt) hP hinv _
    (fun z hz => (hF1 z hz).trans hVW) (fun z hz => (hF2 z hz).trans hVW)
    (fun z hz => (hBB z hz).trans hVW) hlo hhi _ hzero
  · intro z hz
    apply (field_remainder_fderiv_bound hu hB hT (F z)).trans
    apply le_trans _ h2W
    have h1 := mul_le_mul (hDu z hz) (hT1 z hz) (norm_nonneg _) hV
    have h2 := mul_le_mul (hD2u z hz) (hT0 z hz) (norm_nonneg _) hV
    have h3 := hBack1 z hz
    nlinarith
  · intro z hz
    have hzc : z ∈ closedHalfBall v := ⟨hz.1.le, hz.2.le⟩
    apply (log_equation_field_remainder_bound hu hB hT (hf z hz) (heq z hz)).trans
    apply le_trans _ h3W
    have h0 : ‖fderiv ℝ f (F z)‖ * ‖T (F z)‖ / |f (F z)| ≤ V ^ 2 := by
      rw [mul_div_right_comm]
      have h := mul_le_mul (hf1 z hz) (hT0 z hzc) (norm_nonneg _) hV
      nlinarith
    have h1 : 2 * ‖fderiv ℝ (gradient u) (F z)‖ * ‖fderiv ℝ T (F z)‖ +
        ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 T (F z)‖ +
        ‖fderiv ℝ (gradient (fieldDerivative B T)) (F z)‖ ≤ 3 * V ^ 2 + V := by
      have h := mul_le_mul (hD2u z hzc) (hT1 z hzc) (norm_nonneg _) hV
      have h' := mul_le_mul (hDu z hzc) (hT2 z hzc) (norm_nonneg _) hV
      have h'' := hBack2 z hzc
      nlinarith
    apply add_le_add h0
    change d * ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (F z))‖ * _ ≤ _
    apply mul_le_mul (mul_le_mul_of_nonneg_left (hA z hzc) (Nat.cast_nonneg _)) h1
      (by positivity) (by positivity)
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
omit [FiniteDimensional ℝ E] in
theorem chart_field_comp {F P : E → E} {u : E → ℝ}
    (hF : Differentiable ℝ F) (hu : Differentiable ℝ u) (e z : E)
    (hinv : P (F z) = z) :
    fieldDerivative u (chartTangentField F P e) (F z) =
      fderiv ℝ (fun y => u (F y)) z e := by
  rw [show fderiv ℝ (fun y => u (F y)) z =
      (fderiv ℝ u (F z)).comp (fderiv ℝ F z) from
      ((hu (F z)).hasFDerivAt.comp z (hF z).hasFDerivAt).fderiv]
  simp only [fieldDerivative, chartTangentField, hinv, ContinuousLinearMap.comp_apply]
omit [FiniteDimensional ℝ E] in
theorem chart_field_normal_eq {F P : E → E} {u : E → ℝ}
    (hF : ContDiff ℝ 3 F) (hP : ContDiff ℝ 3 P) (hu : ContDiff ℝ 3 u)
    (e v z : E) (hinv : (fun y => P (F y)) =ᶠ[𝓝 z] id) :
    chartFieldNormal u (chartTangentField F P e) F v z =
      fderiv ℝ (fderiv ℝ (fun y => u (F y))) z v e := by
  have hT := contDiff_chartTangentField hF hP e
  have hW : ContDiff ℝ 2 (fieldDerivative u (chartTangentField F P e)) :=
    contDiff_fieldDerivative hu hT (by norm_num)
  have hcomp : (fun y => fieldDerivative u (chartTangentField F P e) (F y)) =ᶠ[𝓝 z]
      (fun y => fderiv ℝ (fun q => u (F q)) y e) := by
    filter_upwards [hinv] with y hy
    exact chart_field_comp (hF.differentiable (by norm_num))
      (hu.differentiable (by norm_num)) e y hy
  have hder := hcomp.fderiv_eq (𝕜 := ℝ)
  have hl : fderiv ℝ (fun y => fieldDerivative u (chartTangentField F P e) (F y)) z =
      (fderiv ℝ (fieldDerivative u (chartTangentField F P e)) (F z)).comp (fderiv ℝ F z) :=
    ((hW.differentiable (by norm_num) (F z)).hasFDerivAt.comp z
      (hF.differentiable (by norm_num) z).hasFDerivAt).fderiv
  have hUF : ContDiff ℝ 3 (fun y => u (F y)) := hu.comp hF
  have hDUF : ContDiff ℝ 2 (fderiv ℝ (fun y => u (F y))) := hUF.fderiv_right (by norm_num)
  have hr := ((hDUF.differentiable (by norm_num) z).hasFDerivAt.clm_apply
    (hasFDerivAt_const e z)).fderiv
  rw [hl, hr] at hder
  have hh := congrArg (fun L : E →L[ℝ] ℝ => L v) hder
  simpa [chartFieldNormal] using hh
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
theorem flat_boundary_first_jet {u : E → ℝ} (hu : Differentiable ℝ u)
    {v z e : E} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hvz : inner ℝ v z = 0)
    (he : inner ℝ v e = 0)
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ v y = 0 → u y = 0) :
    fderiv ℝ u z e = 0 := by
  let ell : E →L[ℝ] ℝ := innerSL ℝ v
  have hell : ell ≠ 0 := by
    intro hh
    have hvv := congrArg (fun L : E →L[ℝ] ℝ => L v) hh
    have hn : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    exact one_ne_zero (hn.symm.trans (by simpa [ell] using hvv))
  apply Rp.Dir.level_set_derivative_zero ell.hasStrictFDerivAt hell (hu z).hasFDerivAt _ he
  filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : E) 1 by simpa using hz)] with y hy
  intro hlevel
  apply hzero y (by have := Metric.mem_ball.mp hy; simpa using this.le)
  change inner ℝ v y = inner ℝ v z at hlevel
  exact hlevel.trans hvz
theorem flat_boundary_second_jet {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    {v z e f : E} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hvz : inner ℝ v z = 0)
    (he : inner ℝ v e = 0) (hf : inner ℝ v f = 0)
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ v y = 0 → u y = 0) :
    fderiv ℝ (fderiv ℝ u) z e f = 0 := by
  let ell : E →L[ℝ] ℝ := innerSL ℝ v
  have hell : ell ≠ 0 := by
    intro hh
    have hvv := congrArg (fun L : E →L[ℝ] ℝ => L v) hh
    have hn : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    exact one_ne_zero (hn.symm.trans (by simpa [ell] using hvv))
  have hl : ∀ᶠ y in 𝓝 z, ell y = ell z → u y = 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : E) 1 by simpa using hz)] with y hy
    intro hlevel
    apply hzero y (by have := Metric.mem_ball.mp hy; simpa using this.le)
    exact hlevel.trans hvz
  obtain ⟨a, ha⟩ := Rp.Dir.level_set_gradient_factor
    (by simpa only [ell.hasFDerivAt.fderiv] using ell.hasStrictFDerivAt (x := z))
    (by simpa only [ell.hasFDerivAt.fderiv] using hell) (hu.differentiable (by norm_num) z) hl
  have hder : fderiv ℝ (ell : E → ℝ) = fun _ => ell := funext fun y => ell.hasFDerivAt.fderiv
  have hh := Rp.Dir.level_set_tangent_hessian (x := z) (v := e) (z := f) ell.contDiff hu
    (by simpa only [hder] using hell) hl ha
    (by rw [hder]; exact he) (by rw [hder]; exact hf)
  simpa [hder] using hh
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem traceRight_add_left (D R A : E →L[ℝ] E) :
    traceRight (D + R) A = traceRight D A + traceRight R A := by
  simp [traceRight, ContinuousLinearMap.comp_add, ContinuousLinearMap.toLinearMap_add]
omit [FiniteDimensional ℝ E] in
theorem traceRight_smul_left (t : ℝ) (D A : E →L[ℝ] E) :
    traceRight (t • D) A = t * traceRight D A := by
  simp [traceRight, ContinuousLinearMap.toLinearMap_smul]
omit [FiniteDimensional ℝ E] in
theorem traceRight_neg_left (D A : E →L[ℝ] E) : traceRight (-D) A = -traceRight D A := by
  simp [traceRight, ContinuousLinearMap.comp_neg, ContinuousLinearMap.toLinearMap_neg]
theorem traceRight_rankOne_left (A : E →L[ℝ] E) (v : E) :
    traceRight (rankOne ℝ v v) A = inner ℝ v (A v) := by
  rw [← traceRight_rankOne A v v]
  exact LinearMap.trace_mul_comm ℝ A.toLinearMap (rankOne ℝ v v).toLinearMap
theorem abs_traceRight_bound (D A : E →L[ℝ] E) :
    |traceRight D A| ≤ Module.finrank ℝ E * ‖A‖ * ‖D‖ := by
  have hm := mul_le_mul_of_nonneg_left (A.opNorm_comp_le D) (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
  exact (abs_trace_le_finrank_norm (A.comp D)).trans
    (by simpa only [mul_assoc] using hm)
theorem normal_entry_recovery (A B R : E →L[ℝ] E) (v : E) {t delta lam N : ℝ}
    (_ : 0 ≤ lam) (_ : 0 ≤ N)
    (hA : lam ≤ inner ℝ v (A v)) (hB : lam ≤ inner ℝ v (B v))
    (hAn : ‖A‖ ≤ N) (hBn : ‖B‖ ≤ N)
    (hupper : delta ≤ traceRight (t • rankOne ℝ v v + R) A)
    (hlower : -delta ≤ traceRight (-(t • rankOne ℝ v v + R)) B) :
    lam * |t| ≤ |delta| + Module.finrank ℝ E * N * ‖R‖ := by
  have hRA : |traceRight R A| ≤ Module.finrank ℝ E * N * ‖R‖ :=
    (abs_traceRight_bound R A).trans (by gcongr)
  have hRB : |traceRight R B| ≤ Module.finrank ℝ E * N * ‖R‖ :=
    (abs_traceRight_bound R B).trans (by gcongr)
  rw [traceRight_add_left, traceRight_smul_left, traceRight_rankOne_left] at hupper
  rw [traceRight_neg_left, traceRight_add_left, traceRight_smul_left, traceRight_rankOne_left] at hlower
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have hmul := mul_le_mul_of_nonneg_left hB ht
    linarith [le_abs_self delta, neg_abs_le (traceRight R B)]
  · rw [abs_of_nonpos ht]
    have hmul := mul_le_mul_of_nonpos_left hA ht
    linarith [neg_abs_le delta, le_abs_self (traceRight R A)]
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open InnerProductSpace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem normal_remainder_operator_norm (H : E →L[ℝ] E) {ν : E}
    (hν : ‖ν‖ = 1) (hH : H.toLinearMap.IsSymmetric) {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht : ∀ v w, inner ℝ ν v = 0 → inner ℝ ν w = 0 →
      |inner ℝ (H v) w| ≤ T * ‖v‖ * ‖w‖)
    (hm : ∀ v, inner ℝ ν v = 0 → |inner ℝ (H ν) v| ≤ M * ‖v‖) :
    ‖H - inner ℝ (H ν) ν • rankOne ℝ ν ν‖ ≤ 4 * T + 4 * M := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := (toDual ℝ E).toContinuousLinearMap.comp H
  let R := H - inner ℝ (H ν) ν • rankOne ℝ ν ν
  have hB (v w : E) : B v w = inner ℝ (H v) w := rfl
  have hs (v w : E) : B v w = B w v := by
    rw [hB, hB]
    exact (hH v w).trans (real_inner_comm v (H w)).symm
  have he (v w : E) : inner ℝ (R v) w =
      B v w - B ν ν * inner ℝ ν v * inner ℝ ν w := by
    simp only [R, sub_apply, smul_apply, rankOne_apply, inner_sub_left,
      real_inner_smul_left, hB]
    ring
  have hunit (v w : E) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
      |inner ℝ (R v) w| ≤ 4 * T + 4 * M := by
    rw [he]
    exact Rp.Dir.normal_remainder_abs_bound B hν hv hw hs hT hM ht hm
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  change ‖R v‖ ≤ 4 * T + 4 * M
  by_cases hz : R v = 0
  · rw [hz, norm_zero]; positivity
  have hp : 0 < ‖R v‖ := norm_pos_iff.mpr hz
  let w := (‖R v‖⁻¹ : ℝ) • R v
  have hw : ‖w‖ = 1 := by
    simp [w, norm_smul, hp.ne']
  have hi : inner ℝ (R v) w = ‖R v‖ := by
    rw [show w = (‖R v‖⁻¹ : ℝ) • R v from rfl, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
  have hb := hunit v w hv.le hw.le
  rwa [hi, abs_of_nonneg (norm_nonneg _)] at hb
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem linear_form_tangent_bound (ell : E →L[ℝ] ℝ) (v : E) {M : ℝ}
    (hb : ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 → |ell e| ≤ M) :
    ∀ e, inner ℝ v e = 0 → |ell e| ≤ M * ‖e‖ := by
  intro e he
  by_cases hz : e = 0
  · simp [hz]
  have hp : 0 < ‖e‖ := norm_pos_iff.mpr hz
  let q := ‖e‖⁻¹ • e
  have hq : ‖q‖ ≤ 1 := by simp [q, norm_smul, hp.ne']
  have hvq : inner ℝ v q = 0 := by simp [q, real_inner_smul_right, he]
  have h := hb q hq hvq
  have heq : ell q = ‖e‖⁻¹ * ell e := by simp [q]
  rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hp)] at h
  have hh := mul_le_mul_of_nonneg_left h hp.le
  calc
    |ell e| = ‖e‖ * (‖e‖⁻¹ * |ell e|) := by field_simp
    _ ≤ ‖e‖ * M := hh
    _ = M * ‖e‖ := mul_comm _ _
theorem flat_hessian_remainder_bound {w : E → ℝ} (hw : ContDiff ℝ 2 w)
    {v z z' : E} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1)
    (hvz : inner ℝ v z = 0) (hvz' : inner ℝ v z' = 0)
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ v y = 0 → w y = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 →
      |fderiv ℝ (fderiv ℝ w) z v e - fderiv ℝ (fderiv ℝ w) z' v e| ≤ M) :
    let H := fderiv ℝ (gradient w) z - fderiv ℝ (gradient w) z'
    ‖H - inner ℝ (H v) v • rankOne ℝ v v‖ ≤ 4 * M := by
  dsimp only
  let H := fderiv ℝ (gradient w) z - fderiv ℝ (gradient w) z'
  have hH : H.toLinearMap.IsSymmetric :=
    (fderiv_gradient_isSymmetric hw z).sub (fderiv_gradient_isSymmetric hw z')
  have heval (a b : E) : inner ℝ (H a) b =
      fderiv ℝ (fderiv ℝ w) z a b - fderiv ℝ (fderiv ℝ w) z' a b := by
    simp only [H, sub_apply, inner_sub_left, inner_fderiv_gradient_at hw.contDiffAt]
  have ht (a b : E) (ha : inner ℝ v a = 0) (hb : inner ℝ v b = 0) : inner ℝ (H a) b = 0 := by
    rw [heval, flat_boundary_second_jet hw hv hz hvz ha hb hzero,
      flat_boundary_second_jet hw hv hz' hvz' ha hb hzero, sub_self]
  have hm' : ∀ e, inner ℝ v e = 0 → |inner ℝ (H v) e| ≤ M * ‖e‖ := by
    apply linear_form_tangent_bound ((toDual ℝ E) (H v)) v
    intro e he hve
    change |inner ℝ (H v) e| ≤ M
    rw [heval]
    exact hm e he hve
  simpa [H] using normal_remainder_operator_norm H hv hH (le_refl 0) hM
    (fun a b ha hb => by rw [ht a b ha hb]; simp) hm'
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem hessianOperator_sub {u B : E → ℝ} (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (x : E) :
    fderiv ℝ (gradient (fun y => u y - B y)) x =
      fderiv ℝ (gradient u) x - fderiv ℝ (gradient B) x := by
  have hgrad : gradient (fun y => u y - B y) = fun y => gradient u y - gradient B y := by
    funext y
    simpa only [neg_one_smul, sub_eq_add_neg] using gradient_add_smul
      (hu.differentiable (by norm_num)) (hB.differentiable (by norm_num)) (-1) y
  rw [hgrad]
  exact ((differentiable_gradient hu x).hasFDerivAt.sub (differentiable_gradient hB x).hasFDerivAt).fderiv
theorem exists_compact_hessian_lipschitz {B : E → ℝ} (hB : ContDiff ℝ 3 B)
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (gradient B) x - fderiv ℝ (gradient B) y‖ ≤ C * ‖x - y‖ := by
  have hc : Continuous (fun x => ‖iteratedFDeriv ℝ 3 B x‖) :=
    continuous_iff_continuousAt.mpr fun x => (hB.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx y hy
  apply hessianOperator_lipschitz hB hconv _ hx hy
  intro z hz
  exact (by simpa using hC z hz : ‖iteratedFDeriv ℝ 3 B z‖ ≤ C).trans (le_max_right _ _)
theorem flat_hessian_remainder_with_background {u B : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B)
    {v z z' : E} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1)
    (hvz : inner ℝ v z = 0) (hvz' : inner ℝ v z' = 0)
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ v y = 0 → u y = B y)
    {M Err : ℝ} (hM : 0 ≤ M)
    (hm : ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 →
      |fderiv ℝ (fderiv ℝ (fun y => u y - B y)) z v e -
        fderiv ℝ (fderiv ℝ (fun y => u y - B y)) z' v e| ≤ M)
    (hBdiff : ‖fderiv ℝ (gradient B) z - fderiv ℝ (gradient B) z'‖ ≤ Err) :
    ∃ t : ℝ, ‖(fderiv ℝ (gradient u) z - fderiv ℝ (gradient u) z') -
      t • rankOne ℝ v v‖ ≤ 4 * M + Err := by
  let H := fderiv ℝ (gradient (fun y => u y - B y)) z -
    fderiv ℝ (gradient (fun y => u y - B y)) z'
  let t := inner ℝ (H v) v
  have hrem : ‖H - t • rankOne ℝ v v‖ ≤ 4 * M :=
    flat_hessian_remainder_bound (hu.sub hB) hv hz hz' hvz hvz'
      (fun y hy hyv => sub_eq_zero.mpr (hzero y hy hyv)) hM hm
  have hid : (fderiv ℝ (gradient u) z - fderiv ℝ (gradient u) z') - t • rankOne ℝ v v =
      (H - t • rankOne ℝ v v) + (fderiv ℝ (gradient B) z - fderiv ℝ (gradient B) z') := by
    dsimp only [H]
    rw [hessianOperator_sub hu hB, hessianOperator_sub hu hB]
    abel
  refine ⟨t, ?_⟩
  rw [hid]
  exact (norm_add_le _ _).trans (add_le_add hrem hBdiff)
end Rp.Ell
end
end
section
open Set
open scoped Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem log_mooreDet_support {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (Rp.Moore.complexify A).PosDef) (hB : (Rp.Moore.complexify B).PosDef) :
    Real.log (Rp.Moore.mooreDet n B) - Real.log (Rp.Moore.mooreDet n A) ≤
      Rp.Moore.mooreDifferential n A (B - A) / Rp.Moore.mooreDet n A := by
  have hD : (B - A).IsHermitian :=
    (Rp.Moore.isHermitian_of_complexify hB.isHermitian).sub
      (Rp.Moore.isHermitian_of_complexify hA.isHermitian)
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (Rp.Moore.complexify (A + t • (B - A))).PosDef := by
    have hh := Rp.Moore.convex_complexify_posDef n hA hB (sub_nonneg.mpr ht.2) ht.1
      (show (1 - t) + t = 1 by ring)
    have he : (1 - t) • A + t • B = A + t • (B - A) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rwa [he] at hh
  have hc := Rp.Moore.concaveOn_log_mooreDet_affine A (B - A) 0 1 hD hpos
  have hentry (i j : Fin n) :
      HasDerivAt (fun t : ℝ ↦ (A + t • (B - A)) i j) ((B - A) i j) 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (A i j)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const ((B - A) i j)) using 1
    simp
  have hder : HasDerivAt (fun t : ℝ ↦ Rp.Moore.mooreDet n (A + t • (B - A)))
      (Rp.Moore.mooreDifferential n A (B - A)) 0 := by
    simpa only [zero_smul, add_zero] using
      Rp.Moore.hasDerivAt_mooreDet_path n (fun t : ℝ ↦ A + t • (B - A)) (B - A) 0 hentry
  have hlog := hder.log (by
    simpa only [zero_smul, add_zero] using (Rp.Moore.mooreDet_pos_of_complexify_posDef A hA).ne')
  have hs := hc.slope_le_of_hasDerivAt
    (show (0 : ℝ) ∈ Icc 0 1 by simp)
    (show (1 : ℝ) ∈ Icc 0 1 by simp) zero_lt_one hlog
  have hab : A + (B - A) = B := by abel
  simpa [slope, hab] using hs
end Rp.Dir
end
end
section
noncomputable section
namespace Rp.Ell
open Rp.Dir Rp.Quat Rp.Moore InnerProductSpace
open scoped Matrix ComplexOrder
theorem log_hessian_support {n : ℕ} {f g : Rp.Dir.CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x y : Rp.Dir.CoordinateSpace n 4)
    (hfx : (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x)).PosDef)
    (hgy : (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots g y)).PosDef) :
    Real.log (Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots g y)) -
      Real.log (Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x)) ≤
      traceRight (fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x)
        (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x)) := by
  have hsym : (fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x).toLinearMap.IsSymmetric :=
    (fderiv_gradient_isSymmetric hg y).sub (fderiv_gradient_isSymmetric hf x)
  change _ ≤ traceRight _ (symmetricTraceDual _ _)
  rw [symmetricTraceDual_represents _ _ _ hsym, Rp.Dir.logOperatorFunctional_apply]
  have he : Rp.Quat.hessianMap Rp.Quat.fourSlots
      (Rp.Dir.operatorCoordinateMatrix (fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x)) =
      Rp.Dir.quaternionHessian Rp.Quat.fourSlots g y - Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x := by
    rw [map_sub, Rp.Dir.operatorCoordinateMatrix_fderiv_gradient hg,
      Rp.Dir.operatorCoordinateMatrix_fderiv_gradient hf]
    exact (Rp.Dir.hessianMatrixLinear Rp.Quat.fourSlots).map_sub (Rp.Dir.realHessian g y) (Rp.Dir.realHessian f x)
  rw [he]
  exact Rp.Dir.log_mooreDet_support _ _ hfx hgy
theorem log_hessian_normal_recovery {n : ℕ} {f g : Rp.Dir.CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x y v : Rp.Dir.CoordinateSpace n 4)
    (R : Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4) {t lam N : ℝ}
    (hlam : 0 < lam) (hN : 0 ≤ N)
    (hfx : (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x)).PosDef)
    (hgy : (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots g y)).PosDef)
    (hA : lam ≤ inner ℝ v (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x) v))
    (hB : lam ≤ inner ℝ v (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots g y) v))
    (hAn : ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x)‖ ≤ N)
    (hBn : ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots g y)‖ ≤ N)
    (hdecomp : fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x = t • rankOne ℝ v v + R) :
    |t| ≤ (|Real.log (Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots g y)) -
      Real.log (Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x))| +
      Module.finrank ℝ (Rp.Dir.CoordinateSpace n 4) * N * ‖R‖) / lam := by
  apply (le_div_iff₀ hlam).mpr
  have ha := log_hessian_support hf hg x y hfx hgy
  have hb := log_hessian_support hg hf y x hgy hfx
  rw [hdecomp] at ha
  have hreverse : fderiv ℝ (gradient f) x - fderiv ℝ (gradient g) y =
      -(t • rankOne ℝ v v + R) := by rw [← hdecomp]; abel
  rw [hreverse] at hb
  have hb' : -(Real.log (Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots g y)) -
      Real.log (Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x))) ≤
      traceRight (-(t • rankOne ℝ v v + R))
        (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots g y)) := by linarith
  have hh := normal_entry_recovery _ _ R v hlam.le hN hA hB hAn hBn ha hb'
  nlinarith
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
theorem hessianCongruence_rankOne (Q : E →L[ℝ] E) (v : E) :
    hessianCongruence Q (rankOne ℝ v v) = rankOne ℝ (Q.adjoint v) (Q.adjoint v) := by
  ext x
  simp only [hessianCongruence, ContinuousLinearMap.comp_apply, rankOne_apply, map_smul]
  rw [ContinuousLinearMap.adjoint_inner_left]
theorem hessianCongruence_norm (Q H : E →L[ℝ] E) :
    ‖hessianCongruence Q H‖ ≤ ‖Q‖ ^ 2 * ‖H‖ := by
  apply (Q.adjoint.opNorm_comp_le (H.comp Q)).trans
  rw [ContinuousLinearMap.adjoint.norm_map]
  have hh := mul_le_mul_of_nonneg_left (H.opNorm_comp_le Q) (norm_nonneg Q)
  nlinarith
theorem hessianCongruence_sub (Q H K : E →L[ℝ] E) :
    hessianCongruence Q (H - K) = hessianCongruence Q H - hessianCongruence Q K := by
  ext x; simp [hessianCongruence]
theorem hessianCongruence_smul (Q H : E →L[ℝ] E) (t : ℝ) :
    hessianCongruence Q (t • H) = t • hessianCongruence Q H := by
  ext x; simp [hessianCongruence]
theorem chart_rankOne_remainder_bound (D H Q : E →L[ℝ] E) (v : E) (t : ℝ)
    {C Err Rem : ℝ} (hC : 0 ≤ C) (hQ : ‖Q‖ ≤ C)
    (hErr : ‖D - hessianCongruence Q H‖ ≤ Err)
    (hRem : ‖H - t • rankOne ℝ v v‖ ≤ Rem) :
    ‖D - t • rankOne ℝ (Q.adjoint v) (Q.adjoint v)‖ ≤ Err + C ^ 2 * Rem := by
  have hid : D - t • rankOne ℝ (Q.adjoint v) (Q.adjoint v) =
      (D - hessianCongruence Q H) + hessianCongruence Q (H - t • rankOne ℝ v v) := by
    rw [hessianCongruence_sub, hessianCongruence_smul, hessianCongruence_rankOne]
    abel
  rw [hid]
  apply (norm_add_le _ _).trans
  apply add_le_add hErr
  apply (hessianCongruence_norm Q _).trans
  exact mul_le_mul (by nlinarith [norm_nonneg Q]) hRem (norm_nonneg _) (sq_nonneg C)
theorem log_hessian_chart_recovery {n : ℕ} {f g : Rp.Dir.CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x y v : Rp.Dir.CoordinateSpace n 4)
    (Q J H : Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4) {t lam N C Err Rem F : ℝ}
    (hlam : 0 < lam) (hN : 0 ≤ N) (hC : 0 < C) (hv : ‖v‖ = 1)
    (hQJ : Q.comp J = ContinuousLinearMap.id ℝ (Rp.Dir.CoordinateSpace n 4))
    (hQ : ‖Q‖ ≤ C) (hJ : ‖J‖ ≤ C)
    (hfx : (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x)).PosDef)
    (hgy : (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots g y)).PosDef)
    (hA : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x) w))
    (hB : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots g y) w))
    (hAn : ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x)‖ ≤ N)
    (hBn : ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots g y)‖ ≤ N)
    (hErr : ‖(fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x) - hessianCongruence Q H‖ ≤ Err)
    (hRem : ‖H - t • rankOne ℝ v v‖ ≤ Rem)
    (hlog : |Real.log (Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots g y)) -
      Real.log (Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x))| ≤ F) :
    ‖fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x‖ ≤
      C ^ 2 * ((F + Module.finrank ℝ (Rp.Dir.CoordinateSpace n 4) * N * (Err + C ^ 2 * Rem)) /
        (lam / C ^ 2)) + (Err + C ^ 2 * Rem) := by
  let ξ := Q.adjoint v
  let R := (fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x) - t • rankOne ℝ ξ ξ
  have hR : ‖R‖ ≤ Err + C ^ 2 * Rem := chart_rankOne_remainder_bound _ H Q v t hC.le hQ hErr hRem
  have hadj : J.adjoint.comp Q.adjoint = ContinuousLinearMap.id ℝ (Rp.Dir.CoordinateSpace n 4) := by
    have hh := congrArg (ContinuousLinearMap.adjoint :
      (Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4) → _) hQJ
    simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] using hh
  have hlo : 1 ≤ C * ‖ξ‖ := by
    simpa only [hv] using inverse_lower_norm Q.adjoint J.adjoint hadj
      (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hJ) v
  have hhi : ‖ξ‖ ≤ C := by
    have hh := (Q.adjoint.le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hQ) (norm_nonneg v))
    simpa only [hv, mul_one] using hh
  have hc : lam / C ^ 2 ≤ lam * ‖ξ‖ ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hC)).mpr
    have hh : 1 ≤ C ^ 2 * ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg (C * ‖ξ‖ - 1)]
    nlinarith [mul_le_mul_of_nonneg_left hh hlam.le]
  have ht := log_hessian_normal_recovery hf hg x y ξ R (div_pos hlam (sq_pos_of_pos hC)) hN
    hfx hgy (hc.trans (hA ξ)) (hc.trans (hB ξ)) hAn hBn (by dsimp [R]; abel)
  have ht' : |t| ≤ (F + Module.finrank ℝ (Rp.Dir.CoordinateSpace n 4) * N * (Err + C ^ 2 * Rem)) /
      (lam / C ^ 2) := ht.trans (div_le_div_of_nonneg_right
        (add_le_add hlog (mul_le_mul_of_nonneg_left hR (by positivity))) (by positivity))
  have hdecomp : fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x = t • rankOne ℝ ξ ξ + R := by
    dsimp [R]; abel
  rw [hdecomp]
  apply (norm_add_le _ _).trans
  apply add_le_add _ hR
  rw [norm_smul, norm_rankOne]
  have hs : ‖ξ‖ * ‖ξ‖ ≤ C ^ 2 := by nlinarith [norm_nonneg ξ]
  exact (mul_le_mul_of_nonneg_left hs (abs_nonneg t)).trans
    (by simpa [mul_comm] using mul_le_mul_of_nonneg_left ht' (sq_nonneg C))
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem hessianCongruence_add (Q H K : E →L[ℝ] E) :
    hessianCongruence Q (H + K) = hessianCongruence Q H + hessianCongruence Q K := by
  ext x; simp [hessianCongruence]
theorem hessianCongruence_inverse (Q J A : E →L[ℝ] E)
    (hJQ : J.comp Q = ContinuousLinearMap.id ℝ E) :
    hessianCongruence Q (hessianCongruence J A) = A := by
  have hadj : Q.adjoint.comp J.adjoint = ContinuousLinearMap.id ℝ E := by
    simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] using
      congrArg (ContinuousLinearMap.adjoint : (E →L[ℝ] E) → _) hJQ
  have ha : Q.adjoint * J.adjoint = 1 := hadj
  have hj : J * Q = 1 := hJQ
  change Q.adjoint * ((J.adjoint * (A * J)) * Q) = A
  calc
    _ = (Q.adjoint * J.adjoint) * A * (J * Q) := by noncomm_ring
    _ = A := by rw [ha, hj, one_mul, mul_one]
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
theorem chart_hessian_change_error_bound {u : E → ℝ} {G : E → E} {S : Set E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S) (hV : 0 ≤ V)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ V)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) (Q : E →L[ℝ] E)
    (hQ : ‖Q‖ ≤ V) (hJQ : (fderiv ℝ G z).comp Q = ContinuousLinearMap.id ℝ E) :
    ‖(fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')) -
      hessianCongruence Q (fderiv ℝ (gradient (fun y => u (G y))) z -
        fderiv ℝ (gradient (fun y => u (G y))) z')‖ ≤
      (3 * V ^ 5 + V ^ 4) * ‖z - z'‖ := by
  let J := fderiv ℝ G z
  let K := fderiv ℝ G z'
  let A := fderiv ℝ (gradient u) (G z)
  let B := fderiv ℝ (gradient u) (G z')
  have hid : (A - B) -
      hessianCongruence Q (fderiv ℝ (gradient (fun y => u (G y))) z -
        fderiv ℝ (gradient (fun y => u (G y))) z') =
      hessianCongruence Q ((hessianCongruence K B - hessianCongruence J B) -
        (chartCurvature u G z - chartCurvature u G z')) := by
    rw [hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt,
      hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt]
    change (A - B) - hessianCongruence Q
      ((hessianCongruence J A + chartCurvature u G z) -
        (hessianCongruence K B + chartCurvature u G z')) = _
    simp only [hessianCongruence_sub, hessianCongruence_add,
      hessianCongruence_inverse Q J A hJQ, hessianCongruence_inverse Q J B hJQ]
    abel
  change ‖(A - B) - _‖ ≤ _
  rw [hid]
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hJK : ‖J - K‖ ≤ V * ‖z - z'‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun y (_ : y ∈ S) => hDG.differentiable (by norm_num) y)
      (fun y hy => (second_fderiv_norm_le_iterated y).trans (hG2 y hy)) hS hz' hz
  have hvar : ‖hessianCongruence K B - hessianCongruence J B‖ ≤ 2 * V ^ 3 * ‖z - z'‖ := by
    rw [norm_sub_rev]
    apply (hessianCongruence_variation J K B).trans
    have h1 := mul_le_mul (mul_le_mul hJK (hu2 z' hz') (norm_nonneg _) (by positivity))
      (hG1 z hz) (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (mul_le_mul (hG1 z' hz') (hu2 z' hz') (norm_nonneg _) hV)
      hJK (norm_nonneg _) (by positivity)
    dsimp [J, K, B] at *
    nlinarith
  have hcur := chartCurvature_lipschitz hu hG hS hV hu1 hu2 hG1 hG2 hG3 hz hz'
  have hinner := (norm_sub_le _ _).trans (add_le_add hvar hcur)
  apply (hessianCongruence_norm Q _).trans
  have hq2 : ‖Q‖ ^ 2 ≤ V ^ 2 := by nlinarith [norm_nonneg Q]
  have hh := mul_le_mul hq2 hinner (norm_nonneg _) (sq_nonneg V)
  nlinarith
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem norm_iteratedFDeriv_apply_unit {Q : E → E →L[ℝ] F} (hQ : ContDiff ℝ 2 Q)
    {e : E} (he : ‖e‖ ≤ 1) (x : E) {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun y => Q y e) x‖ ≤ ‖iteratedFDeriv ℝ k Q x‖ := by
  let L : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F e
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    change ‖f e‖ ≤ 1 * ‖f‖
    calc
      ‖f e‖ ≤ ‖f‖ * ‖e‖ := f.le_opNorm e
      _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _ = 1 * ‖f‖ := by ring
  have hk' : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  change ‖iteratedFDeriv ℝ k (L ∘ Q) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_left hQ.contDiffAt hk']
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg _))
theorem exists_C2_unit_apply_bounds {Q : E → E →L[ℝ] F} (hQ : ContDiff ℝ 2 Q)
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : E, ‖e‖ ≤ 1 → ∀ x ∈ K,
      ‖Q x e‖ ≤ C ∧ ‖fderiv ℝ (fun y => Q y e) x‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 2 (fun y => Q y e) x‖ ≤ C := by
  have hc1 : Continuous (fun x => ‖iteratedFDeriv ℝ 1 Q x‖) :=
    continuous_iff_continuousAt.mpr fun x => (hQ.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  have hc2 : Continuous (fun x => ‖iteratedFDeriv ℝ 2 Q x‖) :=
    continuous_iff_continuousAt.mpr fun x => (hQ.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn hQ.continuous.continuousOn
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hc2.continuousOn
  let C := max 1 (max C0 (max C1 C2))
  have h0 : C0 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h1 : C1 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2 : C2 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro e he x hx
  refine ⟨?_, ?_, ?_⟩
  · have hb := norm_iteratedFDeriv_apply_unit hQ he x (k := 0) (by norm_num)
    simp only [norm_iteratedFDeriv_zero] at hb
    exact hb.trans ((hC0 x hx).trans h0)
  · have hb := norm_iteratedFDeriv_apply_unit hQ he x (k := 1) (by norm_num)
    simp only [norm_iteratedFDeriv_one] at hb
    exact hb.trans ((by simpa [norm_iteratedFDeriv_one] using hC1 x hx : ‖fderiv ℝ Q x‖ ≤ C1).trans h1)
  · have hc : ‖iteratedFDeriv ℝ 2 Q x‖ ≤ C2 := by simpa using hC2 x hx
    exact (norm_iteratedFDeriv_apply_unit hQ he x (by norm_num)).trans (hc.trans h2)
end General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem exists_uniform_chart_field_bounds
    {G P : E → E} {B : E → ℝ} (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    (hB : ContDiff ℝ 3 B) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : E, ‖e‖ ≤ 1 → ∀ x ∈ K,
      ‖chartTangentField G P e x‖ ≤ C ∧
      ‖fderiv ℝ (chartTangentField G P e) x‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 2 (chartTangentField G P e) x‖ ≤ C ∧
      ‖fderiv ℝ (fieldDerivative B (chartTangentField G P e)) x‖ ≤ C ∧
      ‖fderiv ℝ (gradient (fieldDerivative B (chartTangentField G P e))) x‖ ≤ C := by
  let Q : E → E →L[ℝ] E := fun y => fderiv ℝ G (P y)
  have hQ : ContDiff ℝ 2 Q := (hG.fderiv_right (by norm_num)).comp (hP.of_le (by norm_num))
  let R : E → E →L[ℝ] ℝ := fun y => (fderiv ℝ B y).comp (Q y)
  have hR : ContDiff ℝ 2 R := (hB.fderiv_right (by norm_num)).clm_comp hQ
  obtain ⟨C1, hC1, hb1⟩ := exists_C2_unit_apply_bounds hQ hK
  obtain ⟨C2, hC2, hb2⟩ := exists_C2_unit_apply_bounds hR hK
  refine ⟨max C1 C2, lt_max_of_lt_left hC1, ?_⟩
  intro e he x hx
  have h1 := hb1 e he x hx
  have h2 := hb2 e he x hx
  refine ⟨h1.1.trans (le_max_left _ _), h1.2.1.trans (le_max_left _ _),
    h1.2.2.trans (le_max_left _ _), h2.2.1.trans (le_max_right _ _), ?_⟩
  have hW : ContDiff ℝ 2 (fieldDerivative B (chartTangentField G P e)) :=
    contDiff_fieldDerivative hB (contDiff_chartTangentField hG hP e) (by norm_num)
  rw [norm_fderiv_gradient hW]
  exact (second_fderiv_norm_le_iterated x).trans (h2.2.2.trans (le_max_right _ _))
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Topology
theorem log_equation_chart_mixed_holder {n : ℕ} [Nonempty (Fin n)]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ (P G : Rp.Dir.CoordinateSpace n 4 → Rp.Dir.CoordinateSpace n 4) (B : Rp.Dir.CoordinateSpace n 4 → ℝ),
      ContDiff ℝ 3 P → ContDiff ℝ 3 G → ContDiff ℝ 3 B →
      ∀ V : ℝ, 0 ≤ V → ∃ C : ℝ, 0 < C ∧
      ∀ (v : Rp.Dir.CoordinateSpace n 4), ‖v‖ = 1 →
      (∀ z ∈ closedHalfBall v, (fun y => P (G y)) =ᶠ[𝓝 z] id) →
      ∀ (u f : Rp.Dir.CoordinateSpace n 4 → ℝ), ContDiff ℝ 3 u →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (G z))
        (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z)))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G z))
          (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z))) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G z))
          (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z))) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ openHalfBall v, DifferentiableAt ℝ f (G z)) →
      (∀ z ∈ openHalfBall v, ‖fderiv ℝ f (G z)‖ / |f (G z)| ≤ V) →
      (∀ z ∈ openHalfBall v,
        (fun y => Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y)) =ᶠ[𝓝 (G z)] f) →
      (∀ z, ‖z‖ ≤ 2 → inner ℝ v z = 0 → u (G z) = B (G z)) →
      ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z v e -
          fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z' v e| ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hholder⟩ := log_equation_boundary_remainder_holder (n := n) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro P G B hP hG hB V hV
  let K := Metric.closedBall (0 : Rp.Dir.CoordinateSpace n 4) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨CT, hCT, hbT⟩ := exists_uniform_chart_field_bounds hG hP hB (hK.image hG.continuous)
  have hc1 : Continuous (fun z => ‖iteratedFDeriv ℝ 1 G z‖) :=
    continuous_iff_continuousAt.mpr fun z => (hG.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  have hc2 : Continuous (fun z => ‖iteratedFDeriv ℝ 2 G z‖) :=
    continuous_iff_continuousAt.mpr fun z => (hG.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hc2.continuousOn
  let W := max V (max CT (max C1 C2))
  have hVW : V ≤ W := le_max_left _ _
  have hTW : CT ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have h1W : C1 ≤ W := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2W : C2 ≤ W := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨C, hC, hholder⟩ := hholder W (hV.trans hVW)
  refine ⟨C, hC, ?_⟩
  intro v hv hinv u f hu hDu hD2u hA hAA hlo hhi hf hf1 heq hzero e he hve
  have hTK (z) (hz : z ∈ closedHalfBall v) := hbT e he (G z) ⟨z, by simpa [K] using hz.1, rfl⟩
  have hG1 (z) (hz : z ∈ closedHalfBall v) : ‖fderiv ℝ G z‖ ≤ W := by
    have hh := hC1 z (by simpa [K] using hz.1)
    exact (by simpa [norm_iteratedFDeriv_one] using hh : ‖fderiv ℝ G z‖ ≤ C1).trans h1W
  have hG2 (z) (hz : z ∈ closedHalfBall v) : ‖iteratedFDeriv ℝ 2 G z‖ ≤ W := by
    exact (by simpa using hC2 z (by simpa [K] using hz.1) : ‖iteratedFDeriv ℝ 2 G z‖ ≤ C2).trans h2W
  have hfieldzero (z) (hz : ‖z‖ ≤ 1) (hvz : inner ℝ v z = 0) :
      fieldDerivative (fun y => u y - B y) (chartTangentField G P e) (G z) = 0 := by
    rw [chart_field_comp (hG.differentiable (by norm_num))
      ((hu.sub hB).differentiable (by norm_num)) e z ((hinv z ⟨hz, hvz.ge⟩).eq_of_nhds)]
    apply flat_boundary_first_jet_of_local_zero
      (((hu.sub hB).comp hG).differentiable (by norm_num) z) hv hvz hve
    have hz2 : z ∈ Metric.ball (0 : Rp.Dir.CoordinateSpace n 4) 2 := by simpa using (show ‖z‖ < 2 by linarith)
    filter_upwards [Metric.isOpen_ball.mem_nhds hz2] with y hy hyv
    exact sub_eq_zero.mpr (hzero y (by have := Metric.mem_ball.mp hy; simpa using this.le) hyv)
  have hn := hholder v hv P G (chartTangentField G P e) u B f hu hB
    (contDiff_chartTangentField hG hP e) (fun _ _ => (hG.of_le (by norm_num)).contDiffAt)
    (fun _ _ => hP.differentiable (by norm_num) _) hinv
    (fun z hz => (hDu z hz).trans hVW) (fun z hz => (hD2u z hz).trans hVW)
    (fun z hz => (hTK z hz).1.trans hTW) (fun z hz => (hTK z hz).2.1.trans hTW)
    (fun z hz => (hTK z hz).2.2.1.trans hTW) (fun z hz => (hTK z hz).2.2.2.1.trans hTW)
    (fun z hz => (hTK z hz).2.2.2.2.trans hTW) hG1 hG2
    (fun z hz => (hA z hz).trans hVW) (fun z hz => (hAA z hz).trans hVW)
    hlo hhi hf (fun z hz => (hf1 z hz).trans hVW) heq hfieldzero
  intro z z' hz hz' hvz hvz'
  have hzc : z ∈ closedHalfBall v := ⟨by linarith, hvz.ge⟩
  have hz'c : z' ∈ closedHalfBall v := ⟨by linarith, hvz'.ge⟩
  simpa only [chart_field_normal_eq hG hP (hu.sub hB) e v z (hinv z hzc),
    chart_field_normal_eq hG hP (hu.sub hB) e v z' (hinv z' hz'c)] using hn z z' hz hz' hvz hvz'
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Matrix ComplexOrder
theorem chart_hessian_holder_from_mixed {n : ℕ} [Nonempty (Fin n)]
    {u B : Rp.Dir.CoordinateSpace n 4 → ℝ} {G : Rp.Dir.CoordinateSpace n 4 → Rp.Dir.CoordinateSpace n 4}
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (hG : ContDiff ℝ 3 G)
    {v z z' : Rp.Dir.CoordinateSpace n 4} {V lam α M K D : ℝ}
    (hv : ‖v‖ = 1) (hV : 0 < V) (hlam : 0 < lam) (hα : α ≤ 1)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hz : ‖z‖ ≤ 1 / 8) (hz' : ‖z'‖ ≤ 1 / 8)
    (hvz : inner ℝ v z = 0) (hvz' : inner ℝ v z' = 0)
    (hu1 : ∀ y ∈ closedHalfBall v, ‖fderiv ℝ u (G y)‖ ≤ V)
    (hu2 : ∀ y ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (G y)‖ ≤ V)
    (hG1 : ∀ y ∈ closedHalfBall v, ‖fderiv ℝ G y‖ ≤ V)
    (hG2 : ∀ y ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 G y‖ ≤ V)
    (hG3 : ∀ y ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 3 G y‖ ≤ V)
    (Q : Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4)
    (hQ : ‖Q‖ ≤ V)
    (hJQ : (fderiv ℝ G z).comp Q = ContinuousLinearMap.id ℝ (Rp.Dir.CoordinateSpace n 4))
    (hQJ : Q.comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ (Rp.Dir.CoordinateSpace n 4))
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ v y = 0 → u (G y) = B (G y))
    (hm : ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 →
      |fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z v e -
        fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z' v e| ≤ M * ‖z - z'‖ ^ α)
    (hBack : ‖fderiv ℝ (gradient (fun y => B (G y))) z -
      fderiv ℝ (gradient (fun y => B (G y))) z'‖ ≤ K * ‖z - z'‖)
    (hpos : (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z))).PosDef)
    (hpos' : (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z'))).PosDef)
    (hlo : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z)) w))
    (hlo' : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z')) w))
    (hA : ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z))‖ ≤ V)
    (hA' : ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z'))‖ ≤ V)
    (hlog : |Real.log (Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z))) -
      Real.log (Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z')))| ≤ D * ‖z - z'‖) :
    let R := 3 * V ^ 5 + V ^ 4 + V ^ 2 * (4 * M + K)
    ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤
      (V ^ 2 * ((D + Module.finrank ℝ (Rp.Dir.CoordinateSpace n 4) * V * R) / (lam / V ^ 2)) + R) *
        ‖z - z'‖ ^ α := by
  have hzc : z ∈ closedHalfBall v := ⟨by linarith, hvz.ge⟩
  have hz'c : z' ∈ closedHalfBall v := ⟨by linarith, hvz'.ge⟩
  have hdist : ‖z - z'‖ ≤ 1 := (norm_sub_le _ _).trans (by linarith)
  have hpow := Real.self_le_rpow_of_le_one (norm_nonneg (z - z')) hdist hα
  let s := ‖z - z'‖ ^ α
  have hs : 0 ≤ s := Real.rpow_nonneg (norm_nonneg _) _
  have hdist_s : ‖z - z'‖ ≤ s := hpow
  have hbackground : ‖fderiv ℝ (gradient (fun y => B (G y))) z -
      fderiv ℝ (gradient (fun y => B (G y))) z'‖ ≤ K * s :=
    hBack.trans (mul_le_mul_of_nonneg_left hdist_s hK)
  obtain ⟨t, ht⟩ := flat_hessian_remainder_with_background
    (u := fun y => u (G y)) (B := fun y => B (G y))
    (hu.comp (hG.of_le (by norm_num))) (hB.comp (hG.of_le (by norm_num))) hv
    (by linarith) (by linarith) hvz hvz' hzero (mul_nonneg hM hs) hm hbackground
  have ht' : ‖(fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z') - t • rankOne ℝ v v‖ ≤ (4 * M + K) * s := by
    convert ht using 1 ; dsimp [s] ; ring
  have herr := chart_hessian_change_error_bound hu hG (convex_closedHalfBall v) hV.le
    hu1 hu2 hG1 hG2 hG3 hzc hz'c Q hQ hJQ
  have herr' := herr.trans (mul_le_mul_of_nonneg_left hdist_s (by positivity : 0 ≤ 3 * V ^ 5 + V ^ 4))
  have hlog' := hlog.trans (mul_le_mul_of_nonneg_left hdist_s hD)
  have hb := log_hessian_chart_recovery hu hu (G z') (G z) v Q (fderiv ℝ G z)
    (fderiv ℝ (gradient (fun y => u (G y))) z - fderiv ℝ (gradient (fun y => u (G y))) z')
    hlam hV.le hV hv hQJ hQ (hG1 z hzc) hpos' hpos hlo' hlo hA' hA herr' ht' hlog'
  dsimp only
  convert hb using 1 ; dsimp [s] ; ring
end Rp.Ell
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
omit [FiniteDimensional ℝ E] in
theorem log_density_chart_lipschitz {f : E → ℝ} {G : E → E} {S : Set E} {V W : ℝ}
    (hS : Convex ℝ S) (hf : ∀ z ∈ S, DifferentiableAt ℝ f (G z))
    (hG : ∀ z ∈ S, DifferentiableAt ℝ G z)
    (hne : ∀ z ∈ S, f (G z) ≠ 0)
    (hV : 0 ≤ V) (_ : 0 ≤ W)
    (hdf : ∀ z ∈ S, ‖fderiv ℝ f (G z)‖ / |f (G z)| ≤ V)
    (hdG : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ W)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    |Real.log (f (G z)) - Real.log (f (G z'))| ≤ V * W * ‖z - z'‖ := by
  have hd (y) (hy : y ∈ S) := ((hf y hy).hasFDerivAt.log (hne y hy)).comp y (hG y hy).hasFDerivAt
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (fun y hy => (hd y hy).differentiableAt) _ hS hz' hz
  intro y hy
  rw [(hd y hy).fderiv]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  have hm := mul_le_mul (hdf y hy) (hdG y hy) (norm_nonneg _) hV
  simpa only [div_eq_mul_inv, mul_comm (|f (G y)|⁻¹)] using hm
theorem moore_equation_chart_boundary {n : ℕ}
    {u f : Rp.Dir.CoordinateSpace n 4 → ℝ} {G : Rp.Dir.CoordinateSpace n 4 → Rp.Dir.CoordinateSpace n 4}
    (hu : ContDiff ℝ 2 u) (hf : Continuous f) (hG : Continuous G)
    {v z : Rp.Dir.CoordinateSpace n 4} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hvz : inner ℝ v z = 0)
    (heq : ∀ y ∈ openHalfBall v, Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G y)) = f (G y)) :
    Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z)) = f (G z) :=
  (Set.EqOn.closure heq ((Rp.Dir.continuous_mooreHessian Rp.Quat.fourSlots hu).comp hG) (hf.comp hG))
    (flat_boundary_mem_closure_halfBall hv hz hvz)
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
theorem detRealOperator_symbol {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) :
    inner ℝ v (detRealOperator A v) =
      Rp.Moore.mooreDifferential n A (Rp.Quat.outer (Rp.Quat.gradientMap Rp.Quat.fourSlots v)) := by
  rw [detRealOperator, Rp.Ell.symmetricTraceDual_symbol]
  change Rp.Moore.mooreDifferential n A (Rp.Quat.hessianMap Rp.Quat.fourSlots
    (operatorCoordinateMatrix (rankOne ℝ v v))) = _
  rw [operatorCoordinateMatrix_rankOne, Rp.Quat.hessianMap_rankOne]
theorem detRealOperator_symbol_eq_log {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (hA : (Rp.Moore.complexify A).PosDef) (v : CoordinateSpace n 4) :
    inner ℝ v (detRealOperator A v) = Rp.Moore.mooreDet n A * logPrincipalSymbol A v := by
  rw [detRealOperator_symbol, logPrincipalSymbol]
  exact (mul_div_cancel₀ _ (Rp.Moore.mooreDet_pos_of_complexify_posDef A hA).ne').symm
theorem detRealOperator_elliptic_bounds {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Q) (hA : (Rp.Moore.complexify A).PosDef)
    {a B lam L : ℝ} (_ : 0 ≤ a) (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (hdet : a ≤ Rp.Moore.mooreDet n A ∧ Rp.Moore.mooreDet n A ≤ B)
    (hell : ∀ v : CoordinateSpace n 4,
      lam * ‖v‖ ^ 2 ≤ logPrincipalSymbol A v ∧ logPrincipalSymbol A v ≤ L * ‖v‖ ^ 2)
    (v : CoordinateSpace n 4) :
    (a * lam) * ‖v‖ ^ 2 ≤ inner ℝ v (detRealOperator A v) ∧
      inner ℝ v (detRealOperator A v) ≤ (B * L) * ‖v‖ ^ 2 := by
  rw [detRealOperator_symbol_eq_log A hA]
  have hp : 0 ≤ Rp.Moore.mooreDet n A := (Rp.Moore.mooreDet_pos_of_complexify_posDef A hA).le
  constructor
  · calc
      (a * lam) * ‖v‖ ^ 2 = a * (lam * ‖v‖ ^ 2) := by ring
      _ ≤ Rp.Moore.mooreDet n A * logPrincipalSymbol A v :=
        mul_le_mul hdet.1 (hell v).1 (mul_nonneg hlam (sq_nonneg _)) hp
  · calc
      Rp.Moore.mooreDet n A * logPrincipalSymbol A v ≤ Rp.Moore.mooreDet n A * (L * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hell v).2 hp
      _ ≤ B * (L * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hdet.2 (mul_nonneg hL (sq_nonneg _))
      _ = (B * L) * ‖v‖ ^ 2 := by ring
end Rp.Dir
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Topology Matrix ComplexOrder
theorem log_equation_boundary_chart_holder {n : ℕ} [Nonempty (Fin n)]
    {lam L mu V : ℝ} (hlam : 0 < lam) (hL : 0 < L) (hmu : 0 < mu) (hV : 0 < V)
    (P G : Rp.Dir.CoordinateSpace n 4 → Rp.Dir.CoordinateSpace n 4) (B : Rp.Dir.CoordinateSpace n 4 → ℝ)
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hB : ContDiff ℝ 3 B) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ (v : Rp.Dir.CoordinateSpace n 4), ‖v‖ = 1 →
      (∀ z ∈ closedHalfBall v, (fun y => P (G y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ P (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ G z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V) →
      ∀ (u f : Rp.Dir.CoordinateSpace n 4 → ℝ), ContDiff ℝ 3 u → Continuous f →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z))).PosDef) →
      (∀ z ∈ closedHalfBall v, ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (G z))
        (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z)))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w, mu * ‖w‖ ^ 2 ≤ inner ℝ w
        (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z)) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G z))
          (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z))) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G z))
          (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z))) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ closedHalfBall v, DifferentiableAt ℝ f (G z)) →
      (∀ z ∈ closedHalfBall v, f (G z) ≠ 0) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ f (G z)‖ / |f (G z)| ≤ V) →
      (∀ z ∈ openHalfBall v,
        (fun y => Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y)) =ᶠ[𝓝 (G z)] f) →
      (∀ z, ‖z‖ ≤ 2 → inner ℝ v z = 0 → u (G z) = B (G z)) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hmixed⟩ := log_equation_chart_mixed_holder (n := n) hlam hL
  obtain ⟨M, hM, hmixed⟩ := hmixed P G B hP hG hB V hV.le
  obtain ⟨K, hK, hback⟩ := exists_compact_hessian_lipschitz
    (B := fun y => B (G y)) (hB.comp hG) (isCompact_closedBall (0 : Rp.Dir.CoordinateSpace n 4) 1)
    (convex_closedBall _ _)
  let R := 3 * V ^ 5 + V ^ 4 + V ^ 2 * (4 * M + K)
  let C := V ^ 2 * ((V ^ 2 + Module.finrank ℝ (Rp.Dir.CoordinateSpace n 4) * V * R) / (mu / V ^ 2)) + R
  have hR : 0 < R := by dsimp [R]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨α, C, hα, hα1, hC, ?_⟩
  intro v hv hinv hP1 hG1 hG2 hG3 u f hu hf hDu hD2u hpos hA hAA hraw hlo hhi hdf hfne hf1 heq hzero
  have hopen (y) (hy : y ∈ openHalfBall v) : y ∈ closedHalfBall v := ⟨hy.1.le, hy.2.le⟩
  have hm := hmixed v hv hinv u f hu hDu hD2u hA hAA hlo hhi
    (fun y hy => hdf y (hopen y hy)) (fun y hy => hf1 y (hopen y hy)) heq hzero
  intro z z' hz hz' hvz hvz'
  have hzc : z ∈ closedHalfBall v := ⟨by linarith, hvz.ge⟩
  have hz'c : z' ∈ closedHalfBall v := ⟨by linarith, hvz'.ge⟩
  have hJ := chart_jacobians_inverse (hP.differentiable (by norm_num) (G z))
    (hG.differentiable (by norm_num) z) (hinv z hzc)
  have hlog := log_density_chart_lipschitz (convex_closedHalfBall v) hdf
    (fun y _ => hG.differentiable (by norm_num) y) hfne hV.le hV.le hf1 hG1 hzc hz'c
  have heqpoint (y) (hy : ‖y‖ < 1) (hvy : inner ℝ v y = 0) :
      Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G y)) = f (G y) :=
    moore_equation_chart_boundary (hu.of_le (by norm_num)) hf hG.continuous hv hy hvy
      (fun a ha => (heq a ha).eq_of_nhds)
  have hlog' : |Real.log (Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z))) -
      Real.log (Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z')))| ≤ V ^ 2 * ‖z - z'‖ := by
    rw [heqpoint z (by linarith) hvz, heqpoint z' (by linarith) hvz']
    simpa only [pow_two] using hlog
  exact chart_hessian_holder_from_mixed (hu.of_le (by norm_num)) (hB.of_le (by norm_num)) hG
    hv hV hmu hα1.le hM.le hK.le (sq_nonneg V) hz hz' hvz hvz' hDu hD2u hG1 hG2 hG3
    (fderiv ℝ P (G z)) (hP1 z hzc) hJ.2 hJ.1
    (fun y hy hyv => hzero y (by linarith) hyv)
    (fun e he hve => hm e he hve z z' hz hz' hvz hvz')
    (hback z (by simpa using hzc.1) z' (by simpa using hz'c.1))
    (hpos z hzc) (hpos z' hz'c) (hraw z hzc) (hraw z' hz'c) (hA z hzc) (hA z' hz'c) hlog'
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
open Set Metric
theorem fderiv_norm_le_of_holder_remainder
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} {x : E} {t A K b : ℝ}
    (ht : 0 < t) (hA : 0 ≤ A) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hf : ∀ y ∈ closedBall x t, DifferentiableAt ℝ f y)
    (hval : ∀ y ∈ closedBall x t, ‖f y‖ ≤ A)
    (hder : ∀ y ∈ closedBall x t,
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ K * ‖y - x‖ ^ b) :
    ‖fderiv ℝ f x‖ ≤ 2 * A / t + K * t ^ b := by
  have hx : x ∈ closedBall x t := mem_closedBall_self ht.le
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let z := x + t • v
  have hzx : z - x = t • v := by dsimp [z]; abel
  have hn : ‖z - x‖ = t := by rw [hzx, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  have hz : z ∈ closedBall x t := by
    simpa only [mem_closedBall, dist_eq_norm, hn] using (le_rfl : t ≤ t)
  have hr := Convex.norm_image_sub_le_of_norm_fderiv_le' hf
    (fun y hy => (hder y hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (by simpa only [mem_closedBall, dist_eq_norm] using hy) hb) hK))
    (convex_closedBall x t) hx hz
  rw [hn] at hr
  have hvv : ‖f z - f x‖ ≤ 2 * A :=
    (norm_sub_le _ _).trans (by linarith [hval z hz, hval x hx])
  have hd : ‖fderiv ℝ f x (z - x)‖ ≤ 2 * A + K * t ^ b * t := by
    have he : fderiv ℝ f x (z - x) = (f z - f x) - (f z - f x - fderiv ℝ f x (z - x)) := by abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add hvv hr)
  rw [hzx, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hd
  calc
    ‖fderiv ℝ f x v‖ ≤ (2 * A + K * t ^ b * t) / t :=
      (le_div_iff₀ ht).2 (by nlinarith)
    _ = 2 * A / t + K * t ^ b := by field_simp
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Metric
theorem fderiv_boundary_decay_of_scaled_holder
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} {x : E} {h A B a b : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ y ∈ closedBall x (h / 2), DifferentiableAt ℝ f y)
    (hval : ∀ y ∈ closedBall x (h / 2), ‖f y‖ ≤ A * h ^ (1 + a))
    (hder : ∀ y ∈ closedBall x (h / 2),
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B * (‖y - x‖ / h) ^ b) :
    ‖fderiv ℝ f x‖ ≤ (4 * A + B) * h ^ (a * b / (1 + b)) := by
  let k := a / (1 + b)
  let γ := a * b / (1 + b)
  have hden : 0 < 1 + b := by linarith
  have hk : 0 < k := div_pos ha hden
  have hkγ : k + γ = a := by dsimp [k, γ]; field_simp
  have hbγ : (1 + k) * b = b + γ := by dsimp [k, γ]; field_simp
  let t := h ^ (1 + k) / 2
  have ht : 0 < t := div_pos (Real.rpow_pos_of_pos hh _) (by norm_num)
  have hth : t ≤ h / 2 := by
    have hp : h ^ (1 + k) ≤ h ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
    simpa only [Real.rpow_one] using div_le_div_of_nonneg_right hp (by norm_num : (0 : ℝ) ≤ 2)
  have hsub : closedBall x t ⊆ closedBall x (h / 2) := closedBall_subset_closedBall hth
  have hp := fderiv_norm_le_of_holder_remainder ht
    (show 0 ≤ A * h ^ (1 + a) by positivity)
    (show 0 ≤ B / h ^ b by positivity) hb.le
    (fun y hy => hf y (hsub hy)) (fun y hy => hval y (hsub hy))
    (fun y hy => by
      have hd := hder y (hsub hy)
      rw [Real.div_rpow (norm_nonneg _) hh.le] at hd
      exact hd.trans_eq (by ring))
  have hpower : h ^ (1 + a) = h ^ (1 + k) * h ^ γ := by
    rw [← Real.rpow_add hh]
    congr 1
    linarith [hkγ]
  have hfirst : 2 * (A * h ^ (1 + a)) / t = 4 * A * h ^ γ := by
    rw [hpower]
    dsimp [t]
    field_simp
    ring
  have hsecond : (B / h ^ b) * t ^ b ≤ B * h ^ γ := by
    have htbase : t ≤ h ^ (1 + k) := by
      dsimp [t]
      linarith [Real.rpow_pos_of_pos hh (1 + k)]
    have hpow := Real.rpow_le_rpow ht.le htbase hb.le
    have he : (h ^ (1 + k)) ^ b = h ^ b * h ^ γ := by
      rw [← Real.rpow_mul hh.le, hbγ, Real.rpow_add hh]
    rw [he] at hpow
    calc
      (B / h ^ b) * t ^ b ≤ (B / h ^ b) * (h ^ b * h ^ γ) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = B * h ^ γ := by field_simp
  rw [hfirst] at hp
  dsimp only [γ] at *
  nlinarith
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Metric
theorem fderiv_boundary_decay_on_smaller_ball
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} {x : E} {h κ A B a b : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ y ∈ closedBall x (κ * h / 2), DifferentiableAt ℝ f y)
    (hval : ∀ y ∈ closedBall x (κ * h / 2), ‖f y‖ ≤ A * h ^ (1 + a))
    (hder : ∀ y ∈ closedBall x (κ * h / 2),
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B * (‖y - x‖ / h) ^ b) :
    ‖fderiv ℝ f x‖ ≤ (4 * A / κ ^ (1 + a) + B) * h ^ (a * b / (1 + b)) := by
  have hscale : 0 < κ * h := mul_pos hκ hh
  have hscaleh : κ * h ≤ h := mul_le_of_le_one_left hh.le hκ1
  have hscale1 : κ * h ≤ 1 := hscaleh.trans hh1
  have hkpow : 0 < κ ^ (1 + a) := Real.rpow_pos_of_pos hκ _
  have hp := fderiv_boundary_decay_of_scaled_holder hscale hscale1
    (show 0 ≤ A / κ ^ (1 + a) by positivity) hB ha hb hf
    (fun y hy => by
      have he : (A / κ ^ (1 + a)) * (κ * h) ^ (1 + a) = A * h ^ (1 + a) := by
        rw [Real.mul_rpow hκ.le hh.le]
        field_simp
      rw [he]
      exact hval y hy)
    (fun y hy => (hder y hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left (norm_nonneg _) hscale hscaleh) hb.le) hB))
  have hγ : 0 ≤ a * b / (1 + b) := by positivity
  have hpow := Real.rpow_le_rpow hscale.le hscaleh hγ
  have hcoef : 0 ≤ 4 * (A / κ ^ (1 + a)) + B := by positivity
  apply hp.trans
  convert mul_le_mul_of_nonneg_left hpow hcoef using 1 ; ring
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Metric InnerProductSpace
theorem fderiv_approaches_boundary_slope_on_smaller_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → ℝ} {v z : E} {h κ A B a b s : ℝ}
    (hv : ‖v‖ = 1) (hz : inner ℝ v z = 0)
    (hh : 0 < h) (hh1 : h ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 < a) (hb : 0 < b)
    (hu : ∀ y ∈ closedBall (z + h • v) (κ * h / 2), DifferentiableAt ℝ u y)
    (hexp : ∀ y, ‖y - z‖ ≤ 2 * h → 0 ≤ inner ℝ v y →
      |u y - s * inner ℝ v y| ≤ A * h ^ a * inner ℝ v y)
    (hder : ∀ y ∈ closedBall (z + h • v) (κ * h / 2),
      ‖fderiv ℝ u y - fderiv ℝ u (z + h • v)‖ ≤ B * (‖y - (z + h • v)‖ / h) ^ b) :
    ‖fderiv ℝ u (z + h • v) - s • innerSL ℝ v‖ ≤
      (8 * A / κ ^ (1 + a) + B) * h ^ (a * b / (1 + b)) := by
  let x := z + h • v
  let L : E →L[ℝ] ℝ := s • innerSL ℝ v
  let f := fun y => u y - L y
  have hx : x ∈ closedBall x (κ * h / 2) := mem_closedBall_self (by positivity)
  have hfx (y) (hy : y ∈ closedBall x (κ * h / 2)) :
      HasFDerivAt f (fderiv ℝ u y - L) y :=
    (hu y hy).hasFDerivAt.sub L.hasFDerivAt
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hheight : inner ℝ v x = h := by
    dsimp [x]
    rw [inner_add_right, hz, real_inner_smul_right, hvv]
    ring
  have hval (y) (hy : y ∈ closedBall x (κ * h / 2)) :
      ‖f y‖ ≤ (2 * A) * h ^ (1 + a) := by
    have hdist : ‖y - x‖ ≤ h / 2 := by
      have hd : ‖y - x‖ ≤ κ * h / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hy
      exact hd.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_left hh.le hκ1) (by norm_num))
    have hheightdiff : |inner ℝ v y - h| ≤ h / 2 := by
      calc
        |inner ℝ v y - h| = |inner ℝ v (y - x)| := by rw [inner_sub_right, hheight]
        _ ≤ h / 2 := (abs_real_inner_le_norm v (y - x)).trans
          (by simpa only [hv, one_mul] using hdist)
    have hypos : 0 ≤ inner ℝ v y := by linarith [(abs_le.mp hheightdiff).1]
    have hyupper : inner ℝ v y ≤ 2 * h := by linarith [(abs_le.mp hheightdiff).2]
    have hxz : ‖x - z‖ = h := by
      dsimp [x]
      rw [add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hh]
    have hynorm : ‖y - z‖ ≤ 2 * h := by
      have hn := norm_add_le (y - x) (x - z)
      rw [sub_add_sub_cancel, hxz] at hn
      linarith
    have he := hexp y hynorm hypos
    change |u y - s * inner ℝ v y| ≤ _
    calc
      _ ≤ A * h ^ a * inner ℝ v y := he
      _ ≤ A * h ^ a * (2 * h) := mul_le_mul_of_nonneg_left hyupper (by positivity)
      _ = (2 * A) * h ^ (1 + a) := by rw [Real.rpow_add hh, Real.rpow_one]; ring
  have hp := fderiv_boundary_decay_on_smaller_ball hh hh1 hκ hκ1 (show 0 ≤ 2 * A by positivity)
    hB ha hb (fun y hy => (hfx y hy).differentiableAt) hval (fun y hy => by
      rw [(hfx y hy).fderiv, (hfx x hx).fderiv]
      simpa only [sub_sub_sub_cancel_right] using hder y hy)
  rw [(hfx x hx).fderiv] at hp
  convert hp using 1 ; ring
end Rp.Ell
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
theorem fderiv_approaches_zero_trace
    {u : E → ℝ} {v z : E} {h κ A B a b : ℝ}
    (hv : ‖v‖ = 1) (hz : inner ℝ v z = 0)
    (hh : 0 < h) (hh1 : h ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 < a) (hb : 0 < b)
    (huz : DifferentiableAt ℝ u z)
    (hzero : ∀ᶠ y in 𝓝 z, inner ℝ v y = 0 → u y = 0)
    (hu : ∀ y ∈ Metric.closedBall (z + h • v) (κ * h / 2), DifferentiableAt ℝ u y)
    (hexp : ∀ y, ‖y - z‖ ≤ 2 * h → 0 ≤ inner ℝ v y →
      |u y - (fderiv ℝ u z v) * inner ℝ v y| ≤ A * h ^ a * inner ℝ v y)
    (hder : ∀ y ∈ Metric.closedBall (z + h • v) (κ * h / 2),
      ‖fderiv ℝ u y - fderiv ℝ u (z + h • v)‖ ≤ B * (‖y - (z + h • v)‖ / h) ^ b) :
    ‖fderiv ℝ u (z + h • v) - fderiv ℝ u z‖ ≤
      (8 * A / κ ^ (1 + a) + B) * h ^ (a * b / (1 + b)) := by
  rw [flat_boundary_fderiv_eq_normal huz hv hz hzero]
  exact fderiv_approaches_boundary_slope_on_smaller_ball hv hz hh hh1 hκ hκ1
    hA hB ha hb hu hexp hder
end Rp.Ell
end
end
section
open Set Filter
noncomputable section
namespace Rp.Dir
theorem densityPath_uniform_log_lipschitz_compact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsCompact S) {F₀ F₁ : E → ℝ}
    (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁)
    (hpos₀ : ∀ x ∈ S, 0 < F₀ x) (hpos₁ : ∀ x ∈ S, 0 < F₁ x) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, ∀ y ∈ S,
      |Real.log (densityPath F₀ F₁ t x) - Real.log (densityPath F₀ F₁ t y)| ≤
        L * dist x y := by
  let G : ℝ × E → ℝ := fun p ↦ Real.log (densityPath F₀ F₁ p.1 p.2)
  have hlocal : LocallyLipschitzOn (Icc (0 : ℝ) 1 ×ˢ S) G := by
    intro p hp
    have hg : ContDiffAt ℝ 1 G p :=
      ((contDiff_densityPath_joint h₀ h₁).contDiffAt.log
        (densityPath_pos (hpos₀ p.2 hp.2) (hpos₁ p.2 hp.2) hp.1).ne').of_le (by norm_num)
    obtain ⟨K, U, hU, hKU⟩ := hg.exists_lipschitzOnWith
    exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hKU⟩
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.prod hS) hlocal
  refine ⟨(L : ℝ) + 1, by positivity, ?_⟩
  intro t ht x hx y hy
  have hb := hL.dist_le_mul (t, x) ⟨ht, hx⟩ (t, y) ⟨ht, hy⟩
  have hb' : |Real.log (densityPath F₀ F₁ t x) - Real.log (densityPath F₀ F₁ t y)| ≤
      (L : ℝ) * dist x y := by simpa [G, Real.dist_eq, Prod.dist_eq, max_eq_right (dist_nonneg)] using hb
  exact hb'.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
end Rp.Dir
end
end
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem uniform_value_gradient_densityPath_lattice {n : ℕ}
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → Rp.Moore.mooreDet (n + 1) (quaternionHessian Rp.Quat.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 4 u →
      LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 →
        (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 → Rp.Moore.mooreDet (n + 1) (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x) = densityPath F₀ F₁ t x) →
      ∀ x, r x ≤ 0 → ‖B₀ x + u x‖ ≤ C₀ ∧
        ‖fderiv ℝ (fun y ↦ B₀ y + u y) x‖ ≤ C₁ := by
  have hn : 1 ≤ n + 1 := by omega
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hB2 : ContDiff ℝ 2 B₀ := hB₀.of_le (by norm_num)
  have hR : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef := by
    intro x hx
    have hu : (Rp.Moore.complexify (r₀ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosDef := by
      rw [Rp.Moore.complexify_real_smul, Rp.Moore.complexify_one]
      exact Matrix.PosDef.one.smul hr₀
    simpa only [← Rp.Moore.complexify_add, sub_add_cancel] using
      Matrix.PosDef.posSemidef_add (hconvex x hx) hu
  obtain ⟨m, U, L, hm, hU, hL, hdata⟩ := densityPath_uniform_bounds_lattice e lat hK
    hr.continuous hrper hbounded hne hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨b, B, hb, hbB, hbar⟩ := uniform_solution_barriers_bounded_density_lattice hn e lat hK hne
    hB2 hr2 hbounded hBper hrper hbase hR hdet (U := U) hm
  have hB : 0 < B := hb.trans_le hbB
  obtain ⟨G, hG, hgrad⟩ := uniform_gradient_bound_from_bounded_densities_lattice hn e lat hK
    hr2 (hB₀.of_le (by norm_num)) hrper hBper hbounded hreg hb.le hbB hr₀
    (fun x hx ↦ hconvex x hx.le) hm hU.le hL.le
  obtain ⟨A₀, hA₀, hval⟩ := exists_lattice_norm_bound e lat hK hr.continuous
    hrper hbounded hB₀.continuous.continuousOn hBper
  obtain ⟨A₁, hA₁, hder⟩ := exists_lattice_norm_bound e lat hK hr.continuous
    hrper hbounded (hB₀.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn hBper.fderiv
  obtain ⟨R, hRpos, hrval⟩ := exists_lattice_norm_bound e lat hK hr.continuous
    hrper hbounded hr.continuous.continuousOn hrper
  refine ⟨A₀ + B * R, A₁ + G, by positivity, by positivity, ?_⟩
  intro t ht u hu huper huz hup hueq x hx
  have hf := contDiff_densityPath hF₀ hF₁ t
  have hmin := fun z hz ↦ (hdata t ht z hz).1
  have hmax := fun z hz ↦ (hdata t ht z hz).2.1
  have hDF := fun z hz ↦ (hdata t ht z hz).2.2
  have hub := hbar (densityPath F₀ F₁ t) hmin hmax u
    (hu.of_le (by norm_num)) huper hup hueq huz
  have hug := hgrad (densityPath F₀ F₁ t) (hf.of_le (by norm_num)) hmin hmax hDF
    u (hu.of_le (by norm_num)) huper huz hub hup hueq
  have huneg : u x ≤ 0 := (hub x hx).2.trans (mul_nonpos_of_nonneg_of_nonpos hb.le hx)
  have hrnorm : -r x ≤ R := (neg_le_abs _).trans (hrval x hx)
  have hunorm : ‖u x‖ ≤ B * R := by
    rw [Real.norm_eq_abs, abs_of_nonpos huneg]
    nlinarith [(hub x hx).1, mul_le_mul_of_nonneg_left hrnorm hB.le]
  refine ⟨(norm_add_le _ _).trans (add_le_add (hval x hx) hunorm), ?_⟩
  change ‖fderiv ℝ (B₀ + u) x‖ ≤ A₁ + G
  rw [fderiv_add (hB₀.differentiable (by norm_num) x) (hu.differentiable (by norm_num) x)]
  exact (norm_add_le _ _).trans (add_le_add (hder x hx) (hug x hx))
end Rp.Dir
end
end
section
open Set
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem realHessian_norm_le_second_derivative {n s : ℕ}
    (ψ : CoordinateSpace n s → ℝ) (x : CoordinateSpace n s) :
    ‖realHessian ψ x‖ ≤ ‖fderiv ℝ (fderiv ℝ ψ) x‖ := by
  apply (Matrix.norm_le_iff (ContinuousLinearMap.opNorm_nonneg _)).mpr
  intro i j
  simpa only [realHessian, Real.norm_eq_abs, norm_coordinateVector, mul_one] using
    bilinear_abs_le (fderiv ℝ (fderiv ℝ ψ) x) (coordinateVector i) (coordinateVector j)
theorem quaternionHessian_norm_le_second_derivative {n s : ℕ} (e : Fin s → Q)
    (ψ : CoordinateSpace n s → ℝ) (x : CoordinateSpace n s) :
    ‖quaternionHessian e ψ x‖ ≤ hessianMapBound (n := n) e * ‖fderiv ℝ (fderiv ℝ ψ) x‖ := by
  exact (hessianMap_norm_le e (realHessian ψ x)).trans
    (mul_le_mul_of_nonneg_left (realHessian_norm_le_second_derivative ψ x) (hessianMapBound_nonneg e))
end Rp.Dir
end
end
section
open Set Module
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem uniform_ellipticity_densityPath_lattice {n : ℕ}
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → Rp.Moore.mooreDet (n + 1) (quaternionHessian Rp.Quat.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 4 u →
      LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 →
        (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 →
        Rp.Moore.mooreDet (n + 1) (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x) = densityPath F₀ F₁ t x) →
      ∀ x, r x ≤ 0 → ∀ v : CoordinateSpace (n + 1) 4,
        c * ‖v‖ ^ 2 ≤ logPrincipalSymbol (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x) v ∧
        logPrincipalSymbol (quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x) v ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨B, hB, hnorm⟩ := uniform_hessian_bound_densityPath_lattice e lat hK hr hB₀ hF₀ hF₁
    hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨m, U, L, hm, _, _, hmin⟩ := densityPath_uniform_bounds_lattice e lat hK
    hr.continuous hrper hbounded hne hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  let R := hessianMapBound (n := n + 1) Rp.Quat.fourSlots * B
  obtain ⟨c, C, hc, hC, hell⟩ := logPrincipalSymbol_uniform_of_bounded_data
    (by omega : 1 ≤ n + 1) R m hm
  refine ⟨c, C, hc, hC, ?_⟩
  intro t ht u hu huper huz hup hueq x hx v
  have hψ : ContDiff ℝ 2 (fun y ↦ B₀ y + u y) := (hB₀.add hu).of_le (by norm_num)
  have hr1 : ContDiff ℝ 1 r := hr.of_le (by norm_num)
  have heq := equality_on_regular_sublevel_of_interior hr1 hreg
    (continuous_mooreHessian Rp.Quat.fourSlots hψ) (contDiff_densityPath hF₀ hF₁ t).continuous
    (fun z hz ↦ hueq z (neg_of_mem_interior_regular_sublevel hreg hz))
  have hpsd := quaternionHessian_posSemidef_on_regular_sublevel hr1 hreg hψ
    (fun z hz ↦ hup z (neg_of_mem_interior_regular_sublevel hreg hz)) x hx
  have hbound : ‖quaternionHessian Rp.Quat.fourSlots (fun y ↦ B₀ y + u y) x‖ ≤ R :=
    (quaternionHessian_norm_le_second_derivative Rp.Quat.fourSlots _ x).trans
      (mul_le_mul_of_nonneg_left (hnorm t ht u hu huper huz hup hueq x hx) (hessianMapBound_nonneg Rp.Quat.fourSlots))
  apply hell _ ⟨hbound, quaternionHessian_isHermitian Rp.Quat.fourSlots hψ.contDiffAt,
    (Rp.Moore.complexify_posSemidef_iff (quaternionHessian_isHermitian Rp.Quat.fourSlots hψ.contDiffAt)).mp hpsd, ?_⟩ v
  rw [heq x hx]
  exact (hmin t ht x hx).1
end Rp.Dir
end
end
section
noncomputable section
namespace Rp.Ell
open Set Metric
theorem exists_uniform_sublevel_balls
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : E → ℝ} (hr : ContDiff ℝ 1 r) {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {c : ℝ} (hc : 0 < c) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧
      ∀ x ∈ K, ∀ h : ℝ, 0 < h → h ≤ 1 → r x = -c * h →
        closedBall x (κ * h) ⊆ U ∩ {y | r y < 0} := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hKδ : IsCompact (cthickening δ K) := hK.cthickening
  have hDr : Continuous (fderiv ℝ r) := (hr.fderiv_right (m := 0) (by norm_num)).continuous
  obtain ⟨D₀, hD₀⟩ := hKδ.exists_bound_of_continuousOn hDr.continuousOn
  let D := max D₀ 0 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hD₀D : D₀ ≤ D := by dsimp [D]; linarith [le_max_left D₀ 0]
  let κ := min 1 (min δ (c / (2 * D)))
  have hκ : 0 < κ := lt_min zero_lt_one (lt_min hδ (div_pos hc (by positivity)))
  have hκδ : κ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hκc : κ ≤ c / (2 * D) := (min_le_right _ _).trans (min_le_right _ _)
  have hDκ : D * κ ≤ c / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * D by positivity)).mp hκc
    nlinarith
  refine ⟨κ, hκ, min_le_left _ _, ?_⟩
  intro x hx h hh hh1 hrx y hy
  have hradius : κ * h ≤ δ := (mul_le_of_le_one_right hκ.le hh1).trans hκδ
  have hyδ : y ∈ closedBall x δ := closedBall_subset_closedBall hradius hy
  have hsubset : closedBall x δ ⊆ cthickening δ K := closedBall_subset_cthickening hx δ
  refine ⟨hδU (hsubset hyδ), ?_⟩
  have hdiff := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z ∈ closedBall x δ) => hr.differentiable (by norm_num) z)
    (fun z hz => (hD₀ z (hsubset hz)).trans hD₀D) (convex_closedBall x δ)
    (mem_closedBall_self hδ.le) hyδ
  have hxy : ‖y - x‖ ≤ κ * h := by simpa only [mem_closedBall, dist_eq_norm] using hy
  have hybound : r y - r x ≤ D * (κ * h) :=
    (le_abs_self _).trans (hdiff.trans (mul_le_mul_of_nonneg_left hxy hD.le))
  have hprod := mul_le_mul_of_nonneg_right hDκ hh.le
  rw [hrx] at hybound
  change r y < 0
  nlinarith [mul_pos hc hh]
end Rp.Ell
end
end
section
open InnerProductSpace
noncomputable section
namespace Rp.Ell
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I]
public abbrev SignedFrameIndex (I : Type*) := I ⊕ ((I × I) ⊕ (I × I))
public def signedFrame (b : OrthonormalBasis I ℝ E) : SignedFrameIndex I → E
  | .inl i => b i
  | .inr (.inl p) => b p.2 + b p.1
  | .inr (.inr p) => b p.2 - b p.1
public def signedCoefficient (a : I → I → ℝ) (eps : ℝ) : SignedFrameIndex I → ℝ
  | .inl i => a i i - eps * Fintype.card I
  | .inr (.inl p) => (eps + offDiagonal a p.2 p.1) / 4
  | .inr (.inr p) => (eps - offDiagonal a p.2 p.1) / 4
omit [DecidableEq I] [FiniteDimensional ℝ E] in
theorem signedFrame_sum (b : OrthonormalBasis I ℝ E) :
    (∑ q, rankOne ℝ (signedFrame b q) (signedFrame b q)) =
      (1 + 4 * (Fintype.card I : ℝ)) • ContinuousLinearMap.id ℝ E := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, signedFrame]
  rw [← signed_basis_frame_sum b]
  simp only [Finset.sum_add_distrib]
  congr 1
  congr 1 <;> exact Finset.sum_comm
omit [FiniteDimensional ℝ E] in
theorem signedFrame_representation (b : OrthonormalBasis I ℝ E)
    (a : I → I → ℝ) (ha : ∀ i j, a i j = a j i) (eps : ℝ) :
    (∑ q, signedCoefficient a eps q • rankOne ℝ (signedFrame b q) (signedFrame b q)) =
      ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  simpa only [Fintype.sum_sum_type, Fintype.sum_prod_type, signedFrame,
    signedCoefficient, Finset.sum_add_distrib] using signed_frame_decomposition b a ha eps
theorem signedCoefficient_bounds {a : I → I → ℝ} {lam L eps : ℝ}
    (hL : 0 ≤ L) (heps : 0 ≤ eps)
    (hdiag : ∀ i, lam ≤ a i i ∧ a i i ≤ L)
    (hsmall : ∀ i j, |offDiagonal a i j| ≤ eps / 2)
    (hsize : eps * Fintype.card I ≤ lam / 2) :
    ∀ q, min (lam / 2) (eps / 8) ≤ signedCoefficient a eps q ∧
      signedCoefficient a eps q ≤ L + eps := by
  obtain ⟨hbase, hpair⟩ := frame_coefficients_lower (fun i ↦ (hdiag i).1) hsmall hsize
  rintro (i | (⟨j, i⟩ | ⟨j, i⟩))
  · change min (lam / 2) (eps / 8) ≤ a i i - eps * Fintype.card I ∧ _
    exact ⟨(min_le_left _ _).trans (hbase i), by
      dsimp only [signedCoefficient]
      have hcard : 0 ≤ (Fintype.card I : ℝ) := Nat.cast_nonneg _
      nlinarith [(hdiag i).2]⟩
  · change min (lam / 2) (eps / 8) ≤ (eps + offDiagonal a i j) / 4 ∧ _
    exact ⟨(min_le_right _ _).trans (hpair i j).1, by
      dsimp only [signedCoefficient]
      have hab := abs_le.mp (hsmall i j)
      linarith [hab.2]⟩
  · change min (lam / 2) (eps / 8) ≤ (eps - offDiagonal a i j) / 4 ∧ _
    exact ⟨(min_le_right _ _).trans (hpair i j).2, by
      dsimp only [signedCoefficient]
      have hab := abs_le.mp (hsmall i j)
      linarith [hab.1]⟩
end Rp.Ell
end
end
section
open InnerProductSpace
noncomputable section
namespace Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
theorem uniform_signed_frame_decomposition {lam L : ℝ}
    (hlam : 0 < lam) (hL : lam ≤ L) :
    ∃ bs : Finset (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E),
      bs.Nonempty ∧ ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ A : E →L[ℝ] E, A.toLinearMap.IsSymmetric →
        (∀ x, lam * ‖x‖ ^ 2 ≤ inner ℝ x (A x)) →
        (∀ x, inner ℝ x (A x) ≤ L * ‖x‖ ^ 2) →
        ∃ c : {b // b ∈ bs} → SignedFrameIndex (Fin (Module.finrank ℝ E)) → ℝ,
          (∀ b q, δ ≤ c b q ∧ c b q ≤ C) ∧
          A = ∑ b, ∑ q, c b q •
            rankOne ℝ (signedFrame b.val q) (signedFrame b.val q) := by
  classical
  let I := Fin (Module.finrank ℝ E)
  let n : ℝ := Fintype.card I
  have hn : 0 < n := by
    simp only [n, I, Fintype.card_fin]
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  let eps := lam / (2 * n)
  have heps : 0 < eps := div_pos hlam (by positivity)
  have hsize : eps * Fintype.card I = lam / 2 := by
    change (lam / (2 * n)) * n = lam / 2
    field_simp [ne_of_gt hn]
  have hL0 : 0 ≤ L := le_trans hlam.le hL
  obtain ⟨bs, hbs⟩ := finite_basis_uniform_quadratic (E := E) hL0 (half_pos heps)
  obtain ⟨bzero, hbzero, _⟩ := hbs 0 (by intro x y; simp)
    (by intro x; simp) (by intro x; simpa using mul_nonneg hL0 (sq_nonneg ‖x‖))
  let B := {b // b ∈ bs}
  let : Nonempty B := ⟨⟨bzero, hbzero⟩⟩
  let v : B → SignedFrameIndex I → (E →L[ℝ] E) :=
    fun b q ↦ rankOne ℝ (signedFrame b.val q) (signedFrame b.val q)
  let P := (1 + 4 * n) • ContinuousLinearMap.id ℝ E
  have hframe : ∀ b, ∑ q, v b q = P := fun b ↦ signedFrame_sum b.val
  let m := min (lam / 2) (eps / 8)
  have hm : 0 < m := lt_min (half_pos hlam) (by positivity)
  have hcap : m ≤ L + eps := by
    have h := min_le_right (lam / 2) (eps / 8)
    dsimp [m]
    linarith
  obtain ⟨δ, hδ, hcomplete⟩ := finite_frame_positive_completion v P hframe hm hcap
  refine ⟨bs, ⟨bzero, hbzero⟩, δ, L + eps, hδ, by positivity, ?_⟩
  intro A hA hlo hhi
  obtain ⟨b, hb, hnear⟩ := hbs A hA
    (fun x ↦ le_trans (mul_nonneg hlam.le (sq_nonneg _)) (hlo x)) hhi
  let a : I → I → ℝ := fun i j ↦ inner ℝ (b i) (A (b j))
  have ha : ∀ i j, a i j = a j i := by
    intro i j
    dsimp [a]
    calc
      _ = inner ℝ (A (b i)) (b j) := (hA (b i) (b j)).symm
      _ = _ := real_inner_comm _ _
  have hdiag : ∀ i, lam ≤ a i i ∧ a i i ≤ L := by
    intro i
    constructor
    · simpa [a, b.norm_eq_one] using hlo (b i)
    · simpa [a, b.norm_eq_one] using hhi (b i)
  have hsmall : ∀ i j, |offDiagonal a i j| ≤ eps / 2 := by
    intro i j
    by_cases hij : i = j
    · simpa [offDiagonal, hij] using (half_pos heps).le
    · simpa [offDiagonal, hij, a] using (hnear i j hij).le
  have hcoeff := signedCoefficient_bounds hL0 heps.le hdiag hsmall hsize.le
  obtain ⟨c, hc, hsum⟩ := hcomplete ⟨b, hb⟩ (signedCoefficient a eps) hcoeff
  refine ⟨c, hc, ?_⟩
  have hrep : (∑ q, signedCoefficient a eps q • rankOne ℝ
      (signedFrame b q) (signedFrame b q)) = A :=
    (signedFrame_representation b a ha eps).trans (operator_rankOne_double_basis b A).symm
  exact (hsum.trans hrep).symm
end Rp.Ell
end
end
section
open Set InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore Rp.Ell
theorem traceRight_directional_sum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {J : Type*} [Fintype J]
    (v : J → E) (a : J → ℝ) (T : E →L[ℝ] E)
    (hT : T = ∑ j, a j • rankOne ℝ (v j) (v j))
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    Rp.Ell.traceRight (fderiv ℝ (gradient f) x) T =
      ∑ j, a j * directionalDerivative (directionalDerivative f (v j)) (v j) x := by
  rw [hT, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, Rp.Ell.traceRight_rankOne, smul_eq_mul, directionalDerivative_twice hf]
  congr 1
  calc
    inner ℝ (v j) (fderiv ℝ (gradient f) x (v j)) =
        inner ℝ (fderiv ℝ (gradient f) x (v j)) (v j) := real_inner_comm _ _
    _ = _ := Rp.Ell.inner_fderiv_gradient hf x (v j) (v j)
theorem log_equation_weighted_difference {n : ℕ} {J : Type*} [Fintype J]
    {ψ F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (x y : CoordinateSpace n 4)
    (hx : (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef)
    (hy : (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ y)).PosDef)
    (heqx : Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ x) = F x)
    (heqy : Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ y) = F y)
    (v : J → CoordinateSpace n 4) (a : J → ℝ)
    (hrep : logRealOperator (quaternionHessian Rp.Quat.fourSlots ψ y) =
      ∑ j, a j • rankOne ℝ (v j) (v j)) :
    Real.log (F x) - Real.log (F y) ≤
      ∑ j, a j *
        (directionalDerivative (directionalDerivative ψ (v j)) (v j) x -
         directionalDerivative (directionalDerivative ψ (v j)) (v j) y) := by
  let A := quaternionHessian Rp.Quat.fourSlots ψ y
  let B := quaternionHessian Rp.Quat.fourSlots ψ x
  have hs := log_mooreDet_support A B hy hx
  have hsub : Rp.Moore.mooreDifferential n A (B - A) =
      Rp.Moore.mooreDifferential n A B - Rp.Moore.mooreDifferential n A A :=
    (Rp.Moore.mooreDifferentialLinear n A).map_sub B A
  have hval (z : CoordinateSpace n 4) :
      Rp.Moore.mooreDifferential n A (quaternionHessian Rp.Quat.fourSlots ψ z) / Rp.Moore.mooreDet n A =
        ∑ j, a j * directionalDerivative (directionalDerivative ψ (v j)) (v j) z := by
    calc
      _ = logOperatorFunctional A (fderiv ℝ (gradient ψ) z) := by
        rw [logOperatorFunctional_apply, operatorCoordinateMatrix_fderiv_gradient hψ]
        rfl
      _ = Rp.Ell.traceRight (fderiv ℝ (gradient ψ) z) (logRealOperator A) :=
        (Rp.Ell.symmetricTraceDual_represents _ _ _ (Rp.Ell.fderiv_gradient_isSymmetric hψ z)).symm
      _ = _ := traceRight_directional_sum v a (logRealOperator A) hrep hψ z
  rw [hsub, sub_div] at hs
  change Real.log (Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ x)) -
    Real.log (Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ y)) ≤ _ at hs
  rw [hval x, hval y, heqx, heqy, ← Finset.sum_sub_distrib] at hs
  simpa only [mul_sub] using hs
theorem log_equation_second_directional_ge {n : ℕ}
    {ψ F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 4 ψ)
    {Ω : Set (CoordinateSpace n 4)} (hΩ : IsOpen Ω)
    (hpos : ∀ x ∈ Ω, (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef)
    (heq : ∀ x ∈ Ω, Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ x) = F x)
    (v : CoordinateSpace n 4) {x : CoordinateSpace n 4} (hx : x ∈ Ω) :
    deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0 ≤
      Rp.Ell.ellipticTrace (fun y ↦ logRealOperator (quaternionHessian Rp.Quat.fourSlots ψ y))
        (directionalDerivative (directionalDerivative ψ v) v) x := by
  have hv3 : ContDiff ℝ 3 (directionalDerivative ψ v) :=
    contDiff_directionalDerivative hψ (by norm_num) v
  have hvv : ContDiff ℝ 2 (directionalDerivative (directionalDerivative ψ v) v) :=
    contDiff_directionalDerivative hv3 (by norm_num) v
  have hF : 0 < F x := by
    rw [← heq x hx]
    exact Rp.Moore.mooreDet_pos_of_complexify_posDef _ (hpos x hx)
  rw [logRealOperator_linearization _ hvv, heq x hx]
  apply (le_div_iff₀ hF).mpr
  have h := mooreLinearization_second_directional_ge hψ hΩ hpos heq v hx
  simpa only [mul_comm] using h
end Rp.Dir
end
end
section
open Set Metric BoxIntegral
noncomputable section
namespace Rp.Ell
variable {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J] [Nonempty J]
theorem ball_oscillation_contraction {lam L δ C F : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hδ : 0 < δ) (hC : 0 < C) (hF : 0 ≤ F) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ (z : EuclideanSpace ℝ ι) (r K : ℝ), 0 < r → 0 ≤ K →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (w : J → EuclideanSpace ℝ ι → ℝ),
      (∀ j, ContDiff ℝ 2 (w j)) →
      (∀ x ∈ closedBall z (16 * (Fintype.card ι : ℝ) * r), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ closedBall z (16 * (Fintype.card ι : ℝ) * r), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ j x, x ∈ ball z (16 * (Fintype.card ι : ℝ) * r) →
        -(2 * K * lam * Fintype.card ι) ≤ ellipticTrace A (w j) x) →
      (∀ x ∈ closedBall z (16 * (Fintype.card ι : ℝ) * r),
        ∀ y ∈ closedBall z (16 * (Fintype.card ι : ℝ) * r),
        ∃ a : J → ℝ, (∀ j, δ ≤ a j ∧ a j ≤ C) ∧
          -(F * r) ≤ ∑ j, a j * (w j x - w j y)) →
      familyOscillation w z r ≤ θ * familyOscillation w z (16 * (Fintype.card ι : ℝ) * r) +
        (2 * r + K * (16 * (Fintype.card ι : ℝ) * r) ^ 2) := by
  classical
  obtain ⟨θ, hθ, hθ1, hc⟩ := cube_oscillation_contraction (ι := ι) (J := J)
    hlam hL hδ hC hF
  refine ⟨θ, hθ, hθ1, ?_⟩
  intro z r K hr hK A w hw hlo hhi hsource hrel
  let d : ℝ := Fintype.card ι
  have hd : 1 ≤ d := by
    dsimp [d]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hrr : r ≤ 16 * d * r := by nlinarith
  let B := centeredCube z (2 * r) (by positivity)
  have hcenter : cubeCenter B = z := centeredCube_center z (by positivity)
  have hrad : 8 * (Fintype.card ι : ℝ) * (2 * r) = 16 * d * r := by dsimp [d]; ring
  have hQ : euclideanBox B ⊆ closedBall z (16 * d * r) := by
    have h := euclideanBox_subset_closedBall B (by positivity : 0 ≤ 2 * r)
      (centeredCube_width z (by positivity))
    rw [hcenter] at h
    apply h.trans (closedBall_subset_closedBall ?_)
    change d * (2 * r) ≤ 16 * d * r
    nlinarith
  have hsmall : closedBall z r ⊆ euclideanBox B := closedBall_subset_centeredCube z hr
  have hlevels (j : J) :
      ballLower (w j) z (16 * d * r) ≤ ballLower (w j) z r ∧
      ballLower (w j) z r ≤ ballUpper (w j) z r ∧
      ballUpper (w j) z r ≤ ballUpper (w j) z (16 * d * r) := by
    obtain ⟨hm, hM⟩ := ball_extrema_mono (hw j).continuous z hr.le hrr
    obtain ⟨hl, hu⟩ := ballLower_le_le_ballUpper (hw j).continuous
      (show z ∈ closedBall z r by simp [hr.le])
    exact ⟨hm, hl.trans hu, hM⟩
  have hout (j : J) (x) (hx : x ∈ closedBall (cubeCenter B)
      (8 * (Fintype.card ι : ℝ) * (2 * r))) :
      ballLower (w j) z (16 * d * r) ≤ w j x ∧
        w j x ≤ ballUpper (w j) z (16 * d * r) := by
    rw [hcenter, hrad] at hx
    exact ballLower_le_le_ballUpper (hw j).continuous hx
  have hmax (j : J) : ∃ x ∈ euclideanBox B, w j x = ballUpper (w j) z r := by
    obtain ⟨x, hx, heq⟩ := exists_ballUpper (hw j).continuous z hr.le
    exact ⟨x, hsmall hx, heq⟩
  have hmin (j : J) : ∃ x ∈ euclideanBox B, w j x = ballLower (w j) z r := by
    obtain ⟨x, hx, heq⟩ := exists_ballLower (hw j).continuous z hr.le
    exact ⟨x, hsmall hx, heq⟩
  have hcoupled (x) (hx : x ∈ euclideanBox B) (y) (hy : y ∈ euclideanBox B) :
      ∃ a : J → ℝ, (∀ j, δ ≤ a j ∧ a j ≤ C) ∧
        -(F * (2 * r)) ≤ ∑ j, a j * (w j x - w j y) := by
    obtain ⟨a, ha, hxy⟩ := hrel x (hQ hx) y (hQ hy)
    refine ⟨a, ha, ?_⟩
    nlinarith [mul_nonneg hF hr.le]
  have h := hc B (2 * r) K (by positivity) hK (centeredCube_width z (by positivity))
    A w (fun j ↦ ballUpper (w j) z (16 * d * r))
      (fun j ↦ ballLower (w j) z (16 * d * r))
      (fun j ↦ ballUpper (w j) z r) (fun j ↦ ballLower (w j) z r) hw
      (by simpa only [hcenter, hrad] using hlo)
      (by simpa only [hcenter, hrad] using hhi) hout
      (by simpa only [hcenter, hrad] using hsource) hlevels hmax hmin hcoupled
  simpa only [familyOscillation, hrad, d] using h
end Rp.Ell
end
end
section
open Set Metric
noncomputable section
namespace Rp.Ell
variable {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J] [Nonempty J]
theorem elliptic_system_holder_oscillation {lam L δ C F K V : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hδ : 0 < δ) (hC : 0 < C)
    (hF : 0 ≤ F) (hK : 0 ≤ K) (hV : 0 ≤ V) :
    ∃ α B : ℝ, 0 < α ∧ α < 1 ∧ 0 < B ∧
      ∀ (z : EuclideanSpace ℝ ι)
        (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (w : J → EuclideanSpace ℝ ι → ℝ),
      (∀ j, ContDiff ℝ 2 (w j)) →
      (∀ x ∈ closedBall z 1, ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ closedBall z 1, ∀ v, inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ j x, x ∈ ball z 1 → -(2 * K * lam * Fintype.card ι) ≤ ellipticTrace A (w j) x) →
      (∀ x ∈ closedBall z 1, ∀ y ∈ closedBall z 1,
        ∃ a : J → ℝ, (∀ j, δ ≤ a j ∧ a j ≤ C) ∧
          -(F * dist x y) ≤ ∑ j, a j * (w j x - w j y)) →
      familyOscillation w z 1 ≤ V →
      ∀ r, 0 < r → r ≤ 1 → familyOscillation w z r ≤ B * r ^ α := by
  let d : ℝ := Fintype.card ι
  have hd : 1 ≤ d := by
    dsimp [d]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hd0 : 0 < d := by linarith
  let ρ := 1 / (16 * d)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by
    dsimp [ρ]
    apply (div_lt_one (by positivity : 0 < 16 * d)).mpr
    linarith
  have hradius (r : ℝ) : 16 * (Fintype.card ι : ℝ) * (ρ * r) = r := by
    dsimp [ρ, d]
    field_simp
  obtain ⟨θ, hθ, hθ1, hstep⟩ := ball_oscillation_contraction (ι := ι) (J := J)
    hlam hL hδ hC (show 0 ≤ 32 * d * F by positivity)
  obtain ⟨α, hα, hα1, hhold⟩ := holder_decay_of_oscillation_contraction hρ hρ1 hθ.le hθ1
  obtain ⟨B, hB, hbound⟩ := hhold V (2 * ρ + K) hV (by positivity)
  refine ⟨α, B, hα, hα1, hB, ?_⟩
  intro z A w hw hlo hhi hsource hrel hstart
  apply hbound (familyOscillation w z) hstart
    (fun r s hr hrs _ ↦ familyOscillation_mono (fun j ↦ (hw j).continuous) z hr.le hrs)
  intro r hr hr1
  have hc : closedBall z r ⊆ closedBall z 1 := closedBall_subset_closedBall hr1
  have hb : ball z r ⊆ ball z 1 := ball_subset_ball hr1
  have hcoupled (x) (hx : x ∈ closedBall z (16 * (Fintype.card ι : ℝ) * (ρ * r)))
      (y) (hy : y ∈ closedBall z (16 * (Fintype.card ι : ℝ) * (ρ * r))) :
      ∃ a : J → ℝ, (∀ j, δ ≤ a j ∧ a j ≤ C) ∧
        -((32 * d * F) * (ρ * r)) ≤ ∑ j, a j * (w j x - w j y) := by
    rw [hradius] at hx hy
    obtain ⟨a, ha, hxy⟩ := hrel x (hc hx) y (hc hy)
    have hdist : dist x y ≤ 2 * r := by
      calc
        dist x y ≤ dist x z + dist z y := dist_triangle x z y
        _ ≤ r + r := add_le_add hx (by simpa only [mem_closedBall, dist_comm] using hy)
        _ = 2 * r := by ring
    have heq : (32 * d * F) * (ρ * r) = F * (2 * r) := by
      have he := hradius r
      change 16 * d * (ρ * r) = r at he
      nlinarith [congrArg (fun t : ℝ ↦ 2 * F * t) he]
    refine ⟨a, ha, ?_⟩
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hdist hF
    linarith
  have hs := hstep z (ρ * r) K (mul_pos hρ hr) hK A w hw
    (by simpa only [hradius] using fun x hx ↦ hlo x (hc hx))
    (by simpa only [hradius] using fun x hx ↦ hhi x (hc hx))
    (by simpa only [hradius] using fun j x hx ↦ hsource j x (hb hx)) hcoupled
  rw [hradius] at hs
  have herr : 2 * (ρ * r) + K * r ^ 2 ≤ (2 * ρ + K) * r := by
    have hpow : r ^ 2 ≤ r := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hpow hK
    nlinarith
  exact hs.trans (add_le_add le_rfl herr)
end Rp.Ell
end
end
section
open InnerProductSpace
noncomputable section
namespace Rp.Ell
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I]
omit [FiniteDimensional ℝ E] in
theorem symmetric_quadratic_polarization (H : E →L[ℝ] E)
    (hH : H.toLinearMap.IsSymmetric) (u v : E) :
    inner ℝ (u + v) (H (u + v)) - inner ℝ (u - v) (H (u - v)) =
      4 * inner ℝ u (H v) := by
  have hs : inner ℝ v (H u) = inner ℝ u (H v) :=
    (hH v u).symm.trans (real_inner_comm _ _)
  simp only [map_add, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, hs]
  ring
omit [DecidableEq I] [FiniteDimensional ℝ E] in
theorem norm_le_sum_abs_matrix (b : OrthonormalBasis I ℝ E) (H : E →L[ℝ] E) :
    ‖H‖ ≤ ∑ j, ∑ i, |inner ℝ (b i) (H (b j))| := by
  calc
    ‖H‖ = ‖∑ j, ∑ i, inner ℝ (b i) (H (b j)) • rankOne ℝ (b i) (b j)‖ := by
      conv_lhs => rw [operator_rankOne_double_basis b H]
    _ ≤ ∑ j, ‖∑ i, inner ℝ (b i) (H (b j)) • rankOne ℝ (b i) (b j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ∑ i, ‖inner ℝ (b i) (H (b j)) • rankOne ℝ (b i) (b j)‖ :=
      Finset.sum_le_sum (fun _ _ ↦ norm_sum_le _ _)
    _ = _ := by simp only [norm_smul, Real.norm_eq_abs, norm_rankOne, b.norm_eq_one, mul_one]
omit [DecidableEq I] [FiniteDimensional ℝ E] in
theorem norm_le_signedFrame_quadratics (b : OrthonormalBasis I ℝ E)
    (H : E →L[ℝ] E) (hH : H.toLinearMap.IsSymmetric) :
    ‖H‖ ≤ ∑ q, |inner ℝ (signedFrame b q) (H (signedFrame b q))| := by
  have hentry (i j : I) : |inner ℝ (b i) (H (b j))| ≤
      |inner ℝ (b i + b j) (H (b i + b j))| +
        |inner ℝ (b i - b j) (H (b i - b j))| := by
    have hp := symmetric_quadratic_polarization H hH (b i) (b j)
    have h₁ := neg_abs_le (inner ℝ (b i + b j) (H (b i + b j)))
    have h₂ := le_abs_self (inner ℝ (b i + b j) (H (b i + b j)))
    have h₃ := neg_abs_le (inner ℝ (b i - b j) (H (b i - b j)))
    have h₄ := le_abs_self (inner ℝ (b i - b j) (H (b i - b j)))
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (inner ℝ (b i + b j) (H (b i + b j))),
      abs_nonneg (inner ℝ (b i - b j) (H (b i - b j)))]
  have hsum := (norm_le_sum_abs_matrix b H).trans
    (Finset.sum_le_sum (fun j _ ↦ Finset.sum_le_sum (fun i _ ↦ hentry i j)))
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, signedFrame]
  simp only [Finset.sum_add_distrib] at hsum
  have hbase : 0 ≤ ∑ i, |inner ℝ (b i) (H (b i))| :=
    Finset.sum_nonneg (fun i _ ↦ abs_nonneg _)
  linarith
omit [DecidableEq I] [FiniteDimensional ℝ E] in
theorem norm_le_familyFrame_quadratics
    (bs : Finset (OrthonormalBasis I ℝ E)) (hbs : bs.Nonempty)
    (H : E →L[ℝ] E) (hH : H.toLinearMap.IsSymmetric) :
    ‖H‖ ≤ ∑ j : {b // b ∈ bs} × SignedFrameIndex I,
      |inner ℝ (signedFrame j.1.val j.2) (H (signedFrame j.1.val j.2))| := by
  classical
  obtain ⟨b, hb⟩ := hbs
  have hs := Finset.single_le_sum
    (s := (Finset.univ : Finset {b // b ∈ bs}))
    (f := fun b ↦ ∑ q, |inner ℝ (signedFrame b.val q) (H (signedFrame b.val q))|)
    (fun b _ ↦ Finset.sum_nonneg (fun q _ ↦ abs_nonneg _))
    (Finset.mem_univ (⟨b, hb⟩ : {b // b ∈ bs}))
  exact (norm_le_signedFrame_quadratics b H hH).trans (by
    simpa only [Fintype.sum_prod_type] using hs)
end Rp.Ell
end
end
section
open Set Metric InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore Rp.Ell
theorem log_equation_interior_holder {n : ℕ} {lam L L₁ L₂ V : ℝ}
    (hlam : 0 < lam) (hL : lam ≤ L) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 ≤ V) :
    ∃ α B : ℝ, 0 < α ∧ α < 1 ∧ 0 < B ∧
      ∀ (ψ F : CoordinateSpace (n + 1) 4 → ℝ) (z : CoordinateSpace (n + 1) 4),
      ContDiff ℝ 4 ψ →
      (∀ x ∈ closedBall z 1, (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef) →
      (∀ x ∈ closedBall z 1, Rp.Moore.mooreDet (n + 1) (quaternionHessian Rp.Quat.fourSlots ψ x) = F x) →
      (∀ x ∈ closedBall z 1, ∀ v,
        lam * ‖v‖ ^ 2 ≤ logPrincipalSymbol (quaternionHessian Rp.Quat.fourSlots ψ x) v ∧
        logPrincipalSymbol (quaternionHessian Rp.Quat.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ closedBall z 1, ‖fderiv ℝ (gradient ψ) x‖ ≤ V) →
      (∀ x ∈ closedBall z 1, ∀ y ∈ closedBall z 1,
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ ball z 1, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      ∀ r, 0 < r → r ≤ 1 → ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r,
        ‖fderiv ℝ (gradient ψ) x - fderiv ℝ (gradient ψ) y‖ ≤ B * r ^ α := by
  classical
  let E := CoordinateSpace (n + 1) 4
  let I := Fin (Module.finrank ℝ E)
  let : Nonempty I := ⟨⟨0, Module.finrank_pos (R := ℝ) (M := E)⟩⟩
  obtain ⟨bs, hbs, δ, C, hδ, hC, hdecomp⟩ :=
    Rp.Ell.uniform_signed_frame_decomposition (E := E) hlam hL
  obtain ⟨b₀, hb₀⟩ := hbs
  let : Nonempty {b // b ∈ bs} := ⟨⟨b₀, hb₀⟩⟩
  let J := {b // b ∈ bs} × Rp.Ell.SignedFrameIndex I
  let v : J → E := fun j ↦ Rp.Ell.signedFrame j.1.val j.2
  let D : ℝ := 1 + ∑ j, ‖v j‖ ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hvD (j : J) : ‖v j‖ ^ 2 ≤ D := by
    have hs := Finset.single_le_sum (s := (Finset.univ : Finset J))
      (f := fun i ↦ ‖v i‖ ^ 2) (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ j)
    dsimp [D]
    linarith
  let d : ℝ := Fintype.card (Fin (n + 1) × Fin 4)
  have hd : 0 < d := by dsimp [d]; positivity
  let K := L₂ * D / (2 * lam * d)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKscale : 2 * K * lam * d = L₂ * D := by
    dsimp [K]
    field_simp
  obtain ⟨α, B, hα, hα1, hB, hholder⟩ := Rp.Ell.elliptic_system_holder_oscillation
    (ι := Fin (n + 1) × Fin 4) (J := J) hlam (hlam.trans_le hL) hδ hC hL₁ hK
    (show 0 ≤ 2 * (V * D) * (Fintype.card J : ℝ) by positivity)
  refine ⟨α, B, hα, hα1, hB, ?_⟩
  intro ψ F z hψ hpos heq hell hnorm hlog hlog₂
  let A : E → E →L[ℝ] E := fun x ↦ logRealOperator (quaternionHessian Rp.Quat.fourSlots ψ x)
  let w : J → E → ℝ := fun j ↦ directionalDerivative (directionalDerivative ψ (v j)) (v j)
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hw (j : J) : ContDiff ℝ 2 (w j) := by
    have hv3 : ContDiff ℝ 3 (directionalDerivative ψ (v j)) :=
      contDiff_directionalDerivative hψ (by norm_num) (v j)
    exact contDiff_directionalDerivative hv3 (by norm_num) (v j)
  have hwval (j : J) (x : E) : w j x = inner ℝ (v j) (fderiv ℝ (gradient ψ) x (v j)) := by
    rw [show w j x = directionalDerivative (directionalDerivative ψ (v j)) (v j) x from rfl,
      directionalDerivative_twice hψ₂]
    exact (Rp.Ell.inner_fderiv_gradient hψ₂ x (v j) (v j)).symm.trans (real_inner_comm _ _)
  have hlow (x : E) (hx : x ∈ closedBall z 1) (u : E) :
      lam * ‖u‖ ^ 2 ≤ inner ℝ u (A x u) := by
    rw [show A x = logRealOperator (quaternionHessian Rp.Quat.fourSlots ψ x) from rfl,
      logRealOperator_symbol]
    exact (hell x hx u).1
  have hupp (x : E) (hx : x ∈ closedBall z 1) (u : E) :
      inner ℝ u (A x u) ≤ L * ‖u‖ ^ 2 := by
    rw [show A x = logRealOperator (quaternionHessian Rp.Quat.fourSlots ψ x) from rfl,
      logRealOperator_symbol]
    exact (hell x hx u).2
  have hsource (j : J) (x : E) (hx : x ∈ ball z 1) :
      -(2 * K * lam * Fintype.card (Fin (n + 1) × Fin 4)) ≤ Rp.Ell.ellipticTrace A (w j) x := by
    have hpde := log_equation_second_directional_ge hψ isOpen_ball
      (fun x hx ↦ hpos x (ball_subset_closedBall hx))
      (fun x hx ↦ heq x (ball_subset_closedBall hx)) (v j) hx
    have hl := hlog₂ x hx (v j)
    have hm := mul_le_mul_of_nonneg_left (hvD j) hL₂
    change -(2 * K * lam * d) ≤ _
    rw [hKscale]
    exact (by linarith : -(L₂ * D) ≤
      deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v j)))) 0).trans hpde
  have hcoupled (x : E) (hx : x ∈ closedBall z 1) (y : E) (hy : y ∈ closedBall z 1) :
      ∃ a : J → ℝ, (∀ j, δ ≤ a j ∧ a j ≤ C) ∧
        -(L₁ * dist x y) ≤ ∑ j, a j * (w j x - w j y) := by
    obtain ⟨c, hc, hrep⟩ := hdecomp (A y)
      (logRealOperator_isSymmetric _) (hlow y hy) (hupp y hy)
    let a : J → ℝ := fun j ↦ c j.1 j.2
    have hr : logRealOperator (quaternionHessian Rp.Quat.fourSlots ψ y) =
        ∑ j, a j • rankOne ℝ (v j) (v j) := by
      change logRealOperator (quaternionHessian Rp.Quat.fourSlots ψ y) =
        ∑ j : {b // b ∈ bs} × Rp.Ell.SignedFrameIndex I,
          c j.1 j.2 • rankOne ℝ (Rp.Ell.signedFrame j.1.val j.2) (Rp.Ell.signedFrame j.1.val j.2)
      simpa only [A, Fintype.sum_prod_type] using hrep
    have hxy := log_equation_weighted_difference hψ₂ x y (hpos x hx) (hpos y hy)
      (heq x hx) (heq y hy) v a hr
    exact ⟨a, fun j ↦ hc j.1 j.2, (abs_le.mp (hlog x hx y hy)).1.trans hxy⟩
  have hwbound (j : J) (x : E) (hx : x ∈ closedBall z 1) : |w j x| ≤ V * D := by
    rw [hwval]
    have hvnorm := (fderiv ℝ (gradient ψ) x).le_opNorm (v j)
    have hvx := hnorm x hx
    calc
      _ ≤ ‖v j‖ * ‖fderiv ℝ (gradient ψ) x (v j)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v j‖ * (V * ‖v j‖) := mul_le_mul_of_nonneg_left
        (hvnorm.trans (mul_le_mul_of_nonneg_right hvx (norm_nonneg _))) (norm_nonneg _)
      _ = V * ‖v j‖ ^ 2 := by ring
      _ ≤ V * D := mul_le_mul_of_nonneg_left (hvD j) hV
  have hstart := Rp.Ell.familyOscillation_le_of_abs_le (fun j ↦ (hw j).continuous) z
    (by norm_num : (0 : ℝ) ≤ 1) hwbound
  have hosc := hholder z A w hw hlow hupp hsource hcoupled hstart
  intro r hr hr1 x hx y hy
  let H := fderiv ℝ (gradient ψ) x - fderiv ℝ (gradient ψ) y
  have hH : H.toLinearMap.IsSymmetric := by
    intro u v
    change inner ℝ ((fderiv ℝ (gradient ψ) x - fderiv ℝ (gradient ψ) y) u) v =
      inner ℝ u ((fderiv ℝ (gradient ψ) x - fderiv ℝ (gradient ψ) y) v)
    simp only [sub_apply, inner_sub_left, inner_sub_right]
    exact congrArg₂ (fun a b : ℝ ↦ a - b)
      (Rp.Ell.fderiv_gradient_isSymmetric hψ₂ x u v) (Rp.Ell.fderiv_gradient_isSymmetric hψ₂ y u v)
  have hrecovery := Rp.Ell.norm_le_familyFrame_quadratics bs ⟨b₀, hb₀⟩ H hH
  have hsum : (∑ j : J, |inner ℝ (v j) (H (v j))|) ≤ Rp.Ell.familyOscillation w z r := by
    apply Finset.sum_le_sum
    intro j _
    have he : inner ℝ (v j) (H (v j)) = w j x - w j y := by
      simp only [H, sub_apply, inner_sub_right, hwval]
    rw [he]
    exact Rp.Ell.abs_sub_le_ball_oscillation (hw j).continuous hx hy
  exact hrecovery.trans (hsum.trans (hosc r hr hr1))
end Rp.Dir
end
end
section
open InnerProductSpace
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def rescalePotential (f : E → ℝ) (z : E) (R : ℝ) (x : E) : ℝ :=
  (R ^ 2)⁻¹ • f (Rp.Ell.rescalePoint z R x)
omit [FiniteDimensional ℝ E] in
theorem contDiff_rescalePotential {f : E → ℝ} {k : WithTop ENat}
    (hf : ContDiff ℝ k f) (z : E) (R : ℝ) :
    ContDiff ℝ k (rescalePotential f z R) :=
  (hf.comp ((Rp.Ell.rescalePoint_contDiff z R).of_le le_top)).const_smul _
theorem fderiv_gradient_smul {f : E → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : E) :
    fderiv ℝ (gradient (fun y ↦ c • f y)) x = c • fderiv ℝ (gradient f) x := by
  have hg : gradient (fun y ↦ c • f y) = fun y ↦ c • gradient f y := by
    funext y
    have hd : fderiv ℝ (fun y ↦ c • f y) y = c • fderiv ℝ f y :=
      (((hf.differentiable (by norm_num)) y).hasFDerivAt.const_smul c).fderiv
    change (toDual ℝ E).symm (fderiv ℝ (fun y ↦ c • f y) y) =
      c • (toDual ℝ E).symm (fderiv ℝ f y)
    rw [hd, map_smul]
  rw [hg]
  exact ((Rp.Ell.differentiable_gradient hf x).hasFDerivAt.const_smul c).fderiv
theorem fderiv_gradient_rescalePotential {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (z : E) {R : ℝ} (hR : R ≠ 0) (x : E) :
    fderiv ℝ (gradient (rescalePotential f z R)) x =
      fderiv ℝ (gradient f) (Rp.Ell.rescalePoint z R x) := by
  unfold rescalePotential
  have hcomp : ContDiff ℝ 2 (fun y ↦ f (Rp.Ell.rescalePoint z R y)) :=
    hf.comp ((Rp.Ell.rescalePoint_contDiff z R).of_le le_top)
  rw [fderiv_gradient_smul hcomp,
    Rp.Ell.fderiv_gradient_rescalePoint hf, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hR), one_smul]
theorem second_fderiv_rescalePotential {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (z : E) {R : ℝ} (hR : R ≠ 0) (x : E) :
    fderiv ℝ (fderiv ℝ (rescalePotential f z R)) x =
      fderiv ℝ (fderiv ℝ f) (Rp.Ell.rescalePoint z R x) := by
  ext u v
  rw [← Rp.Ell.inner_fderiv_gradient (contDiff_rescalePotential hf z R),
    fderiv_gradient_rescalePotential hf z hR, Rp.Ell.inner_fderiv_gradient hf]
theorem quaternionHessian_rescalePotential {n s : ℕ}
    (e : Fin s → Quaternion ℝ) {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f)
    (z : CoordinateSpace n s) {R : ℝ} (hR : R ≠ 0) (x : CoordinateSpace n s) :
    quaternionHessian e (rescalePotential f z R) x =
      quaternionHessian e f (Rp.Ell.rescalePoint z R x) := by
  unfold quaternionHessian realHessian
  rw [second_fderiv_rescalePotential hf z hR]
end Rp.Dir
end
end
section
open Set Metric InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore Rp.Ell
theorem log_equation_uniform_interior_ball {n : ℕ} {lam L L₁ L₂ V R : ℝ}
    (hlam : 0 < lam) (hL : lam ≤ L) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hV : 0 ≤ V) (hR : 0 < R) :
    ∃ α B : ℝ, 0 < α ∧ α < 1 ∧ 0 < B ∧
      ∀ (ψ F : CoordinateSpace (n + 1) 4 → ℝ) (z : CoordinateSpace (n + 1) 4),
      ContDiff ℝ 4 ψ →
      (∀ x ∈ closedBall z R, (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef) →
      (∀ x ∈ closedBall z R, Rp.Moore.mooreDet (n + 1) (quaternionHessian Rp.Quat.fourSlots ψ x) = F x) →
      (∀ x ∈ closedBall z R, ∀ v,
        lam * ‖v‖ ^ 2 ≤ logPrincipalSymbol (quaternionHessian Rp.Quat.fourSlots ψ x) v ∧
        logPrincipalSymbol (quaternionHessian Rp.Quat.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ closedBall z R, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ closedBall z R, ∀ y ∈ closedBall z R,
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ ball z R, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      ∀ r, 0 < r → r ≤ R → ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r,
        ‖fderiv ℝ (fderiv ℝ ψ) x - fderiv ℝ (fderiv ℝ ψ) y‖ ≤ B * r ^ α := by
  let E := CoordinateSpace (n + 1) 4
  obtain ⟨α, C, hα, hα1, hC, hc⟩ := log_equation_interior_holder (n := n)
    hlam hL (mul_nonneg hR.le hL₁) (mul_nonneg (sq_nonneg R) hL₂) hV
  refine ⟨α, C / R ^ α, hα, hα1, div_pos hC (Real.rpow_pos_of_pos hR α), ?_⟩
  intro ψ F z hψ hpos heq hell hnorm hlog hlog₂
  let ψ₀ := rescalePotential ψ z R
  let F₀ : E → ℝ := fun x ↦ F (Rp.Ell.rescalePoint z R x)
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hψ₀ : ContDiff ℝ 4 ψ₀ := contDiff_rescalePotential hψ z R
  have himage (x : E) (hx : x ∈ closedBall (0 : E) 1) :
      Rp.Ell.rescalePoint z R x ∈ closedBall z R := by
    rw [mem_closedBall, Rp.Ell.dist_rescalePoint z x hR.le]
    have hx' : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    nlinarith
  have himage' (x : E) (hx : x ∈ ball (0 : E) 1) :
      Rp.Ell.rescalePoint z R x ∈ ball z R := by
    rw [mem_ball, Rp.Ell.dist_rescalePoint z x hR.le]
    have hx' : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hx
    nlinarith
  have hquat (x : E) : quaternionHessian Rp.Quat.fourSlots ψ₀ x =
      quaternionHessian Rp.Quat.fourSlots ψ (Rp.Ell.rescalePoint z R x) :=
    quaternionHessian_rescalePotential Rp.Quat.fourSlots hψ₂ z hR.ne' x
  have hsecond (x : E) : fderiv ℝ (fderiv ℝ ψ₀) x =
      fderiv ℝ (fderiv ℝ ψ) (Rp.Ell.rescalePoint z R x) :=
    second_fderiv_rescalePotential hψ₂ z hR.ne' x
  have hdist (x y : E) : dist (Rp.Ell.rescalePoint z R x) (Rp.Ell.rescalePoint z R y) =
      R * dist x y := by
    rw [show dist x y = ‖x - y‖ from _root_.dist_eq_norm x y]
    simp only [_root_.dist_eq_norm, Rp.Ell.rescalePoint, add_sub_add_left_eq_sub,
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hline (x v : E) (t : ℝ) : Rp.Ell.rescalePoint z R (x + t • v) =
      Rp.Ell.rescalePoint z R x + t • (R • v) := by
    simp only [Rp.Ell.rescalePoint, smul_add, smul_smul, mul_comm R t, add_assoc]
  have hbase := hc ψ₀ F₀ (0 : E) hψ₀
    (fun x hx ↦ by rw [hquat]; exact hpos _ (himage x hx))
    (fun x hx ↦ by rw [hquat]; exact heq _ (himage x hx))
    (fun x hx v ↦ by rw [hquat]; exact hell _ (himage x hx) v)
    (fun x hx ↦ by
      rw [Rp.Ell.norm_fderiv_gradient (hψ₀.of_le (by norm_num)), hsecond]
      exact hnorm _ (himage x hx))
    (fun x hx y hy ↦ by
      have h := hlog _ (himage x hx) _ (himage y hy)
      rw [hdist] at h
      exact h.trans_eq (by ring))
    (fun x hx v ↦ by
      have h := hlog₂ _ (himage' x hx) (R • v)
      have he : (fun t : ℝ ↦ Real.log (F₀ (x + t • v))) =
          (fun t : ℝ ↦ Real.log (F (Rp.Ell.rescalePoint z R x + t • (R • v)))) := by
        funext t
        change Real.log (F (Rp.Ell.rescalePoint z R (x + t • v))) = _
        rw [hline]
      rw [he]
      convert h using 1 ; simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hR] ; ring)
  intro r hr hrR x hx y hy
  have hinverse (a : E) (ha : a ∈ closedBall z r) :
      R⁻¹ • (a - z) ∈ closedBall (0 : E) (r / R) := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
    have ha' : ‖a - z‖ ≤ r := by
      have hd : dist a z = ‖a - z‖ := _root_.dist_eq_norm a z
      exact hd ▸ mem_closedBall.mp ha
    calc
      R⁻¹ * ‖a - z‖ = ‖a - z‖ / R := by ring
      _ ≤ r / R := div_le_div_of_nonneg_right ha' hR.le
  have h := hbase (r / R) (div_pos hr hR) ((div_le_one hR).mpr hrR)
    _ (hinverse x hx) _ (hinverse y hy)
  rw [Rp.Ell.norm_fderiv_gradient_sub (hψ₀.of_le (by norm_num)), hsecond, hsecond,
    Rp.Ell.rescalePoint_inverse z x hR.ne', Rp.Ell.rescalePoint_inverse z y hR.ne',
    Real.div_rpow hr.le hR.le] at h
  exact h.trans_eq (by ring)
end Rp.Dir
end
end
section
open Set Metric InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace Rp.Ell
open Rp.Dir Rp.Quat Rp.Moore
theorem log_equation_uniform_interior_scale {n : ℕ} {lam L L₁ L₂ V : ℝ}
    (hlam : 0 < lam) (hL : lam ≤ L) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 ≤ V) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ (ψ F : Rp.Dir.CoordinateSpace (n + 1) 4 → ℝ) (z : Rp.Dir.CoordinateSpace (n + 1) 4),
      ContDiff ℝ 4 ψ →
      (∀ x ∈ closedBall z R, (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef) →
      (∀ x ∈ closedBall z R, Rp.Moore.mooreDet (n + 1) (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) = F x) →
      (∀ x ∈ closedBall z R, ∀ v,
        lam * ‖v‖ ^ 2 ≤ Rp.Dir.logPrincipalSymbol (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) v ∧
        Rp.Dir.logPrincipalSymbol (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ closedBall z R, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ closedBall z R, ∀ y ∈ closedBall z R,
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ ball z R, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      ∀ r, 0 < r → r ≤ R → ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r,
        ‖fderiv ℝ (fderiv ℝ ψ) x - fderiv ℝ (fderiv ℝ ψ) y‖ ≤ C * (r / R) ^ α := by
  let E := Rp.Dir.CoordinateSpace (n + 1) 4
  obtain ⟨α, C, hα, hα1, hC, hc⟩ := Rp.Dir.log_equation_interior_holder (n := n)
    hlam hL hL₁ hL₂ hV
  refine ⟨α, C, hα, hα1, hC, ?_⟩
  intro R hR hR1 ψ F z hψ hpos heq hell hnorm hlog hlog₂
  let ψ₀ := Rp.Dir.rescalePotential ψ z R
  let F₀ : E → ℝ := fun x ↦ F (rescalePoint z R x)
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hψ₀ : ContDiff ℝ 4 ψ₀ := Rp.Dir.contDiff_rescalePotential hψ z R
  have himage (x : E) (hx : x ∈ closedBall (0 : E) 1) :
      rescalePoint z R x ∈ closedBall z R := by
    rw [mem_closedBall, dist_rescalePoint z x hR.le]
    have hx' : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    nlinarith
  have himage' (x : E) (hx : x ∈ ball (0 : E) 1) :
      rescalePoint z R x ∈ ball z R := by
    rw [mem_ball, dist_rescalePoint z x hR.le]
    have hx' : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hx
    nlinarith
  have hquat (x : E) : Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ₀ x =
      Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (rescalePoint z R x) :=
    Rp.Dir.quaternionHessian_rescalePotential Rp.Quat.fourSlots hψ₂ z hR.ne' x
  have hsecond (x : E) : fderiv ℝ (fderiv ℝ ψ₀) x =
      fderiv ℝ (fderiv ℝ ψ) (rescalePoint z R x) :=
    Rp.Dir.second_fderiv_rescalePotential hψ₂ z hR.ne' x
  have hdist (x y : E) : dist (rescalePoint z R x) (rescalePoint z R y) =
      R * dist x y := by
    rw [show dist x y = ‖x - y‖ from _root_.dist_eq_norm x y]
    simp only [_root_.dist_eq_norm, rescalePoint, add_sub_add_left_eq_sub,
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hline (x v : E) (t : ℝ) : rescalePoint z R (x + t • v) =
      rescalePoint z R x + t • (R • v) := by
    simp only [rescalePoint, smul_add, smul_smul, mul_comm R t, add_assoc]
  have hbase := hc ψ₀ F₀ (0 : E) hψ₀
    (fun x hx ↦ by rw [hquat]; exact hpos _ (himage x hx))
    (fun x hx ↦ by rw [hquat]; exact heq _ (himage x hx))
    (fun x hx v ↦ by rw [hquat]; exact hell _ (himage x hx) v)
    (fun x hx ↦ by
      rw [norm_fderiv_gradient (hψ₀.of_le (by norm_num)), hsecond]
      exact hnorm _ (himage x hx))
    (fun x hx y hy ↦ by
      have h := hlog _ (himage x hx) _ (himage y hy)
      rw [hdist] at h
      exact h.trans (by nlinarith [mul_nonneg hL₁ (dist_nonneg (x := x) (y := y))]))
    (fun x hx v ↦ by
      have h := hlog₂ _ (himage' x hx) (R • v)
      have he : (fun t : ℝ ↦ Real.log (F₀ (x + t • v))) =
          (fun t : ℝ ↦ Real.log (F (rescalePoint z R x + t • (R • v)))) := by
        funext t
        change Real.log (F (rescalePoint z R (x + t • v))) = _
        rw [hline]
      rw [he]
      apply le_trans _ h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      have hsq : R ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_nonneg hL₂ (sq_nonneg ‖v‖)])
  intro r hr hrR x hx y hy
  have hinverse (a : E) (ha : a ∈ closedBall z r) :
      R⁻¹ • (a - z) ∈ closedBall (0 : E) (r / R) := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
    have ha' : ‖a - z‖ ≤ r := by
      have hd : dist a z = ‖a - z‖ := _root_.dist_eq_norm a z
      exact hd ▸ mem_closedBall.mp ha
    calc
      R⁻¹ * ‖a - z‖ = ‖a - z‖ / R := by ring
      _ ≤ r / R := div_le_div_of_nonneg_right ha' hR.le
  have h := hbase (r / R) (div_pos hr hR) ((div_le_one hR).mpr hrR)
    _ (hinverse x hx) _ (hinverse y hy)
  rw [norm_fderiv_gradient_sub (hψ₀.of_le (by norm_num)), hsecond, hsecond,
    rescalePoint_inverse z x hR.ne', rescalePoint_inverse z y hR.ne'] at h
  exact h
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Metric InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Matrix ComplexOrder
local instance {n : ℕ} : NormedAddCommGroup
    (Rp.Dir.CoordinateSpace (n + 1) 4 →L[ℝ] Rp.Dir.CoordinateSpace (n + 1) 4 →L[ℝ] ℝ) := inferInstance
theorem log_equation_hessian_at_depth {n : ℕ}
    {r : Rp.Dir.CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 1 r)
    {K U : Set (Rp.Dir.CoordinateSpace (n + 1) 4)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {c : ℝ} (hc : 0 < c)
    {lam L L₁ L₂ V : ℝ} (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 ≤ V) :
    ∃ κ β C : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 0 < β ∧ β < 1 ∧ 0 < C ∧
      ∀ (ψ F : Rp.Dir.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ →
      (∀ x ∈ U ∩ {y | r y < 0}, (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, Rp.Moore.mooreDet (n + 1) (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ Rp.Dir.logPrincipalSymbol (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) v ∧
        Rp.Dir.logPrincipalSymbol (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      ∀ x ∈ K, ∀ h : ℝ, 0 < h → h ≤ 1 → r x = -c * h →
      ∀ y ∈ closedBall x (κ * h), y ∈ U ∩ {y | r y < 0} ∧
        ‖fderiv ℝ (fderiv ℝ ψ) y - fderiv ℝ (fderiv ℝ ψ) x‖ ≤
          C * (dist y x / (κ * h)) ^ β := by
  obtain ⟨κ, hκ, hκ1, hball⟩ := exists_uniform_sublevel_balls hr hK hU hKU hc
  obtain ⟨β, C, hβ, hβ1, hC, hholder⟩ :=
    log_equation_uniform_interior_scale hlam hL hL₁ hL₂ hV
  refine ⟨κ, β, C, hκ, hκ1, hβ, hβ1, hC, ?_⟩
  intro ψ F hψ hpos heq hell hnorm hlog hlog₂ x hx h hh hh1 hrx y hy
  have hkh : 0 < κ * h := mul_pos hκ hh
  have hkh1 : κ * h ≤ 1 := (mul_le_of_le_one_left hh.le hκ1).trans hh1
  have hsubset := hball x hx h hh hh1 hrx
  refine ⟨hsubset hy, ?_⟩
  have hb := hholder (κ * h) hkh hkh1 ψ F x hψ
    (fun z hz => hpos z (hsubset hz)) (fun z hz => heq z (hsubset hz))
    (fun z hz => hell z (hsubset hz)) (fun z hz => hnorm z (hsubset hz))
    (fun z hz w hw => hlog z (hsubset hz) w (hsubset hw))
    (fun z hz => hlog₂ z (hsubset (ball_subset_closedBall hz)))
  by_cases hxy : y = x
  · subst y
    simp [hβ.ne']
  · have hd : 0 < dist y x := dist_pos.mpr hxy
    exact hb (dist y x) hd (mem_closedBall.mp hy) y (by simp only [mem_closedBall, le_refl])
      x (mem_closedBall_self hd.le)
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem chart_hessian_oscillation_bound {u : E → ℝ} {G : E → E} {S : Set E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S) (hV : 0 ≤ V)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ V)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    ‖fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z'‖ ≤
      V ^ 2 * ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ +
        (3 * V ^ 3 + V ^ 2) * ‖z - z'‖ := by
  let J := fderiv ℝ G z
  let K := fderiv ℝ G z'
  let A := fderiv ℝ (gradient u) (G z)
  let B := fderiv ℝ (gradient u) (G z')
  have hid : fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z' =
      hessianCongruence J (A - B) +
        (hessianCongruence J B - hessianCongruence K B) +
        (chartCurvature u G z - chartCurvature u G z') := by
    rw [hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt,
      hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt]
    change (hessianCongruence J A + chartCurvature u G z) -
      (hessianCongruence K B + chartCurvature u G z') = _
    rw [hessianCongruence_sub]
    abel
  rw [hid]
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hJK : ‖J - K‖ ≤ V * ‖z - z'‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun y (_ : y ∈ S) => hDG.differentiable (by norm_num) y)
      (fun y hy => (second_fderiv_norm_le_iterated y).trans (hG2 y hy)) hS hz' hz
  have hvar : ‖hessianCongruence J B - hessianCongruence K B‖ ≤ 2 * V ^ 3 * ‖z - z'‖ := by
    apply (hessianCongruence_variation J K B).trans
    have h1 := mul_le_mul (mul_le_mul hJK (hu2 z' hz') (norm_nonneg _) (by positivity))
      (hG1 z hz) (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (mul_le_mul (hG1 z' hz') (hu2 z' hz') (norm_nonneg _) hV)
      hJK (norm_nonneg _) (by positivity)
    dsimp [J, K, B] at *
    nlinarith
  have hcur := chartCurvature_lipschitz hu hG hS hV hu1 hu2 hG1 hG2 hG3 hz hz'
  have hmain : ‖hessianCongruence J (A - B)‖ ≤ V ^ 2 * ‖A - B‖ := by
    apply (hessianCongruence_norm J (A - B)).trans
    exact mul_le_mul_of_nonneg_right (by nlinarith [hG1 z hz, norm_nonneg J]) (norm_nonneg _)
  have hn := (norm_add_le (hessianCongruence J (A - B) +
    (hessianCongruence J B - hessianCongruence K B)) (chartCurvature u G z - chartCurvature u G z')).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  dsimp [A, B] at *
  nlinarith
theorem chart_hessian_scaled_oscillation {u : E → ℝ} {G : E → E} {S : Set E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S) (hV : 0 ≤ V)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ V)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S)
    {h β C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (_ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hd : ‖z - z'‖ ≤ h)
    (hphys : ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤
      C * (‖z - z'‖ / h) ^ β) :
    ‖fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z'‖ ≤
      (V ^ 2 * C + 3 * V ^ 3 + V ^ 2) * (‖z - z'‖ / h) ^ β := by
  have hratio : 0 ≤ ‖z - z'‖ / h := div_nonneg (norm_nonneg _) hh.le
  have hratio1 : ‖z - z'‖ / h ≤ 1 := (div_le_one hh).2 hd
  have hdp : ‖z - z'‖ ≤ (‖z - z'‖ / h) ^ β := by
    calc
      ‖z - z'‖ ≤ ‖z - z'‖ / h := le_div_self (norm_nonneg _) hh hh1
      _ ≤ (‖z - z'‖ / h) ^ β := Real.self_le_rpow_of_le_one hratio hratio1 hβ1
  have hb := chart_hessian_oscillation_bound hu hG hS hV hu1 hu2 hG1 hG2 hG3 hz hz'
  have h1 := mul_le_mul_of_nonneg_left hphys (sq_nonneg V)
  have h2 := mul_le_mul_of_nonneg_left hdp (show 0 ≤ 3 * V ^ 3 + V ^ 2 by positivity)
  nlinarith
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem chart_remainder_scaled_oscillation {u B : E → ℝ} {G : E → E} {S : Set E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (hG : ContDiff ℝ 3 G)
    (hS : Convex ℝ S) (hV : 0 ≤ V)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ V)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S)
    {h β C K : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hK : 0 ≤ K) (hd : ‖z - z'‖ ≤ h)
    (hphys : ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤
      C * (‖z - z'‖ / h) ^ β)
    (hback : ‖fderiv ℝ (gradient (fun y => B (G y))) z -
      fderiv ℝ (gradient (fun y => B (G y))) z'‖ ≤ K * ‖z - z'‖) :
    ‖fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z'‖ ≤
      (V ^ 2 * C + 3 * V ^ 3 + V ^ 2 + K) * (‖z - z'‖ / h) ^ β := by
  have hpu : ContDiff ℝ 2 (fun y => u (G y)) := hu.comp (hG.of_le (by norm_num))
  have hpB : ContDiff ℝ 2 (fun y => B (G y)) := hB.comp (hG.of_le (by norm_num))
  have hbase := chart_hessian_scaled_oscillation hu hG hS hV hu1 hu2 hG1 hG2 hG3
    hz hz' hh hh1 hβ hβ1 hd hphys
  have hdp : ‖z - z'‖ ≤ (‖z - z'‖ / h) ^ β := by
    exact (le_div_self (norm_nonneg _) hh hh1).trans
      (Real.self_le_rpow_of_le_one (by positivity) ((div_le_one hh).2 hd) hβ1)
  have hback' := hback.trans (mul_le_mul_of_nonneg_left hdp hK)
  rw [hessianOperator_sub hpu hpB, hessianOperator_sub hpu hpB]
  have hid :
      (fderiv ℝ (gradient (fun y => u (G y))) z - fderiv ℝ (gradient (fun y => B (G y))) z) -
      (fderiv ℝ (gradient (fun y => u (G y))) z' - fderiv ℝ (gradient (fun y => B (G y))) z') =
      (fderiv ℝ (gradient (fun y => u (G y))) z - fderiv ℝ (gradient (fun y => u (G y))) z') -
      (fderiv ℝ (gradient (fun y => B (G y))) z - fderiv ℝ (gradient (fun y => B (G y))) z') := by abel
  rw [hid]
  exact (norm_sub_le _ _).trans ((add_le_add hbase hback').trans_eq (by ring))
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Metric InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Matrix ComplexOrder
theorem log_equation_chart_physical_interior_oscillation {n : ℕ}
    {r B : Rp.Dir.CoordinateSpace (n + 1) 4 → ℝ}
    {G : Rp.Dir.CoordinateSpace (n + 1) 4 → Rp.Dir.CoordinateSpace (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (_ : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G)
    {ν : Rp.Dir.CoordinateSpace (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (Rp.Dir.CoordinateSpace (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ closedHalfBall ν, G x ∈ U)
    {c lam L L₁ L₂ V : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V)
    (hrG : ∀ x ∈ closedHalfBall ν, r (G x) = -c * inner ℝ ν x)
    (hG1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ G x‖ ≤ V)
    (_ : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ V)
    (_ : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ V) :
    ∃ σ β D : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧
      ∀ (ψ F : Rp.Dir.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ →
      (∀ x ∈ U ∩ {y | r y < 0}, (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, Rp.Moore.mooreDet (n + 1) (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ Rp.Dir.logPrincipalSymbol (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) v ∧
        Rp.Dir.logPrincipalSymbol (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      ∀ x, ‖x‖ ≤ 1 / 4 → 0 < inner ℝ ν x →
      ∀ y ∈ closedBall x (σ * inner ℝ ν x / 2),
        ‖fderiv ℝ (gradient ψ) (G y) -
          fderiv ℝ (gradient ψ) (G x)‖ ≤
            D * (‖y - x‖ / inner ℝ ν x) ^ β := by
  have hS : IsCompact (closedHalfBall ν) := by
    have he : closedHalfBall ν = closedBall 0 1 ∩ {x | 0 ≤ inner ℝ ν x} := by
      ext x; simp [closedHalfBall, mem_closedBall, dist_zero_right]
    rw [he]
    exact (isCompact_closedBall 0 1).inter_right
      (isClosed_le continuous_const (continuous_const.inner continuous_id))
  obtain ⟨κ, β, C, hκ, hκ1, hβ, hβ1, hC, hdepth⟩ :=
    log_equation_hessian_at_depth hr (hS.image hG.continuous) hU
      (by rintro _ ⟨x, hx, rfl⟩; exact hGU x hx) hc hlam hL hL₁ hL₂ hV.le
  let σ := min 1 (κ / (V + 1))
  have hσ : 0 < σ := lt_min zero_lt_one (div_pos hκ (by linarith))
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hVσ : V * σ ≤ κ := by
    have ht := (le_div_iff₀ (show 0 < V + 1 by linarith)).mp (min_le_right 1 (κ / (V + 1)))
    change σ * (V + 1) ≤ κ at ht
    nlinarith
  let C' := C * (V / κ) ^ β
  let D := C'
  have hC' : 0 < C' := mul_pos hC (Real.rpow_pos_of_pos (div_pos hV hκ) _)
  have hD : 0 < D := hC'
  refine ⟨σ, β, D, hσ, hσ1, hβ, hβ1, hD, ?_⟩
  intro ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 x hx hxν y hy
  let h := inner ℝ ν x
  have hh : 0 < h := hxν
  have hhx : h ≤ ‖x‖ := by
    exact (le_abs_self _).trans ((abs_real_inner_le_norm ν x).trans_eq (by rw [hν, one_mul]))
  have hh1 : h ≤ 1 := by linarith
  have hxc : x ∈ closedHalfBall ν := ⟨by linarith, hxν.le⟩
  have hdist : ‖y - x‖ ≤ σ * h / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hy
  have hdist_half : ‖y - x‖ ≤ h / 2 := hdist.trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left hh.le hσ1) (by norm_num))
  have hyc : y ∈ closedHalfBall ν := by
    constructor
    · have hn := norm_add_le (y - x) x
      rw [sub_add_cancel] at hn
      linarith
    · have hi := abs_real_inner_le_norm ν (y - x)
      rw [hν, one_mul, inner_sub_right] at hi
      have hl := (abs_le.mp hi).1
      change -‖y - x‖ ≤ inner ℝ ν y - h at hl
      linarith
  have hGdiff : ‖G y - G x‖ ≤ V * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z (_ : z ∈ closedHalfBall ν) => hG.differentiable (by norm_num) z)
      hG1 (convex_closedHalfBall ν) hxc hyc
  have hGball : G y ∈ closedBall (G x) (κ * h) := by
    rw [mem_closedBall, _root_.dist_eq_norm]
    have ht := mul_le_mul_of_nonneg_left hdist hV.le
    have ht' := mul_le_mul_of_nonneg_right hVσ hh.le
    nlinarith
  have hb := (hdepth ψ F hψ hpos heq hell hnorm hlog hlog₂ (G x)
    ⟨x, hxc, rfl⟩ h hh hh1 (hrG x hxc) (G y) hGball).2
  have hfrac : dist (G y) (G x) / (κ * h) ≤ (V / κ) * (‖y - x‖ / h) := by
    rw [_root_.dist_eq_norm]
    calc
      ‖G y - G x‖ / (κ * h) ≤ (V * ‖y - x‖) / (κ * h) :=
        div_le_div_of_nonneg_right hGdiff (mul_pos hκ hh).le
      _ = (V / κ) * (‖y - x‖ / h) := by field_simp
  have hpow := Real.rpow_le_rpow (show 0 ≤ dist (G y) (G x) / (κ * h) by positivity) hfrac hβ.le
  rw [Real.mul_rpow (div_pos hV hκ).le (div_nonneg (norm_nonneg _) hh.le)] at hpow
  have hphys : ‖fderiv ℝ (gradient ψ) (G y) - fderiv ℝ (gradient ψ) (G x)‖ ≤
      C' * (‖y - x‖ / h) ^ β := by
    rw [norm_fderiv_gradient_sub (hψ.of_le (by norm_num))]
    exact hb.trans ((mul_le_mul_of_nonneg_left hpow hC.le).trans_eq (by dsimp [C']; ring))
  exact hphys
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Metric
theorem holder_of_boundary_and_interior_bound
    {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    {K : Set X} {f : X → Y} {height : X → ℝ}
    {a b κ A B C V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hκ : 0 < κ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hheight_nonneg : ∀ x ∈ K, 0 ≤ height x)
    (hbound : ∀ x ∈ K, ‖f x‖ ≤ V)
    (hboundary : ∀ x ∈ K, ∀ y ∈ K,
      ‖f x - f y‖ ≤ A * (height x + dist x y) ^ a + C * dist x y ^ a)
    (hinterior : ∀ x ∈ K, ∀ y ∈ K, 0 < height x →
      dist x y ≤ κ * height x / 2 →
      ‖f x - f y‖ ≤ B * (dist x y / height x) ^ b) :
    let γ := min a b / 2
    let q := min 1 ((κ / 2) ^ 2)
    let D := A * 2 ^ a + C + B + 2 * V / q ^ γ + 1
    ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ D * dist x y ^ γ := by
  let γ := min a b / 2
  let q := min 1 ((κ / 2) ^ 2)
  have hγ : 0 < γ := half_pos (lt_min ha hb)
  have hq : 0 < q := lt_min zero_lt_one (sq_pos_of_pos (half_pos hκ))
  have hqpow : 0 < q ^ γ := Real.rpow_pos_of_pos hq _
  let D := A * 2 ^ a + C + B + 2 * V / q ^ γ + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hterm : 0 ≤ 2 * V / q ^ γ := by positivity
  have htermA : 0 ≤ A * 2 ^ a := by positivity
  change ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ D * dist x y ^ γ
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero, dist_self]
    positivity
  have hd : 0 < dist x y := dist_pos.mpr hxy
  let d := dist x y
  have hd' : 0 < d := hd
  by_cases hsmall : d < q
  · have hd1 : d ≤ 1 := hsmall.le.trans (min_le_left _ _)
    have hdκ : d ≤ (κ / 2) ^ 2 := hsmall.le.trans (min_le_right _ _)
    have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hd'
    have hs2 : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd'.le
    have hs1 : Real.sqrt d ≤ 1 := by nlinarith
    have hds : d ≤ Real.sqrt d := by nlinarith
    have hsκ : Real.sqrt d ≤ κ / 2 := by nlinarith
    have hpowa : d ^ (a / 2) ≤ d ^ γ :=
      Real.rpow_le_rpow_of_exponent_ge' hd'.le hd1 hγ.le
        (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have hpowb : d ^ (b / 2) ≤ d ^ γ :=
      Real.rpow_le_rpow_of_exponent_ge' hd'.le hd1 hγ.le
        (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    have hsa : (Real.sqrt d) ^ a = d ^ (a / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd'.le]
      congr 1
      ring
    have hsb : (Real.sqrt d) ^ b = d ^ (b / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd'.le]
      congr 1
      ring
    by_cases hheight : height x ≤ Real.sqrt d
    · have hbase : height x + d ≤ 2 * Real.sqrt d := by linarith
      have hpow : (height x + d) ^ a ≤ (2 * Real.sqrt d) ^ a := by
        exact Real.rpow_le_rpow (add_nonneg (hheight_nonneg x hx) hd'.le) hbase ha.le
      have hpa : d ^ a ≤ d ^ (a / 2) :=
        Real.rpow_le_rpow_of_exponent_ge' hd'.le hd1 (half_pos ha).le (by linarith)
      have hrough := hboundary x hx y hy
      have ht : ‖f x - f y‖ ≤ (A * 2 ^ a + C) * d ^ (a / 2) := by
        calc
          ‖f x - f y‖ ≤ A * (height x + d) ^ a + C * d ^ a := hrough
          _ ≤ A * (2 * Real.sqrt d) ^ a + C * d ^ (a / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hpow hA) (mul_le_mul_of_nonneg_left hpa hC)
          _ = (A * 2 ^ a + C) * d ^ (a / 2) := by
            rw [Real.mul_rpow (by norm_num) hs.le, hsa]
            ring
      calc
        ‖f x - f y‖ ≤ (A * 2 ^ a + C) * d ^ (a / 2) := ht
        _ ≤ (A * 2 ^ a + C) * d ^ γ := mul_le_mul_of_nonneg_left hpowa (by positivity)
        _ ≤ D * d ^ γ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd'.le _)
          dsimp [D]
          linarith
    · have hh : Real.sqrt d < height x := lt_of_not_ge hheight
      have hhpos : 0 < height x := hs.trans hh
      have hclose : d ≤ κ * height x / 2 := by nlinarith
      have hratio : d / height x ≤ Real.sqrt d := by
        apply (div_le_iff₀ hhpos).2
        nlinarith
      have hpow := Real.rpow_le_rpow (div_pos hd' hhpos).le hratio hb.le
      rw [hsb] at hpow
      calc
        ‖f x - f y‖ ≤ B * (d / height x) ^ b := hinterior x hx y hy hhpos hclose
        _ ≤ B * d ^ (b / 2) := mul_le_mul_of_nonneg_left hpow hB
        _ ≤ B * d ^ γ := mul_le_mul_of_nonneg_left hpowb hB
        _ ≤ D * d ^ γ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd'.le _)
          dsimp [D]
          linarith
  · have hlarge : q ≤ d := le_of_not_gt hsmall
    have hpow : q ^ γ ≤ d ^ γ := Real.rpow_le_rpow hq.le hlarge hγ.le
    calc
      ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ 2 * V := by linarith [hbound x hx, hbound y hy]
      _ = (2 * V / q ^ γ) * q ^ γ := by field_simp
      _ ≤ (2 * V / q ^ γ) * d ^ γ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ D * d ^ γ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd'.le _)
        dsimp [D]
        linarith
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Metric
theorem exists_holder_constant_of_boundary_projection
    {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    {K : Set X} {height : X → ℝ} {proj : X → X}
    {a b c κ A B C V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c) (hκ : 0 < κ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hheight : ∀ x ∈ K, 0 ≤ height x ∧ height x ≤ 1)
    (hheight_lip : ∀ x ∈ K, ∀ y ∈ K, height y ≤ height x + dist x y)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1) :
    ∃ γ D : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < D ∧ ∀ f : X → Y,
      (∀ x ∈ K, ‖f x‖ ≤ V) →
      (∀ x ∈ K, ‖f x - f (proj x)‖ ≤ A * height x ^ a) →
      (∀ x ∈ K, ∀ y ∈ K, ‖f (proj x) - f (proj y)‖ ≤ C * dist x y ^ c) →
      (∀ x ∈ K, ∀ y ∈ K, 0 < height x → dist x y ≤ κ * height x / 2 →
        ‖f x - f y‖ ≤ B * (dist x y / height x) ^ b) →
      ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ D * dist x y ^ γ := by
  let a₀ := min a c
  let γ := min a₀ b / 2
  let q := min 1 ((κ / 2) ^ 2)
  let D := (2 * A) * 2 ^ a₀ + C + B + 2 * V / q ^ γ + 1
  have ha₀ : 0 < a₀ := lt_min ha hc
  have hγ : 0 < γ := half_pos (lt_min ha₀ hb)
  have hγ1 : γ < 1 := by
    have ht : min a₀ b ≤ b := min_le_right _ _
    dsimp [γ]
    linarith
  have hq : 0 < q := lt_min zero_lt_one (sq_pos_of_pos (half_pos hκ))
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨γ, D, hγ, hγ1, hD, ?_⟩
  intro f hbound happ htrace hint
  apply holder_of_boundary_and_interior_bound ha₀ hb hκ (by positivity) hB hC hV
    (fun x hx => (hheight x hx).1) hbound _ hint
  intro x hx y hy
  have hd : 0 ≤ dist x y := dist_nonneg
  have hd1 := hdiam x hx y hy
  have hp (z : X) (hz : z ∈ K) : height z ^ a ≤ height z ^ a₀ :=
    Real.rpow_le_rpow_of_exponent_ge' (hheight z hz).1 (hheight z hz).2 ha₀.le (min_le_left _ _)
  have hxpow : height x ^ a₀ ≤ (height x + dist x y) ^ a₀ :=
    Real.rpow_le_rpow (hheight x hx).1 (by linarith) ha₀.le
  have hypow : height y ^ a₀ ≤ (height x + dist x y) ^ a₀ :=
    Real.rpow_le_rpow (hheight y hy).1 (hheight_lip x hx y hy) ha₀.le
  have hd_pow : dist x y ^ c ≤ dist x y ^ a₀ :=
    Real.rpow_le_rpow_of_exponent_ge' hd hd1 ha₀.le (min_le_right _ _)
  have hleft := (happ x hx).trans (mul_le_mul_of_nonneg_left ((hp x hx).trans hxpow) hA)
  have hright := (happ y hy).trans (mul_le_mul_of_nonneg_left ((hp y hy).trans hypow) hA)
  have hmiddle := (htrace x hx y hy).trans (mul_le_mul_of_nonneg_left hd_pow hC)
  have htri : ‖f x - f y‖ ≤ ‖f x - f (proj x)‖ +
      ‖f (proj x) - f (proj y)‖ + ‖f (proj y) - f y‖ := by
    have he : f x - f y = (f x - f (proj x)) +
        (f (proj x) - f (proj y)) + (f (proj y) - f y) := by abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_sub_rev (f (proj y)) (f y)] at htri
  linarith
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Metric InnerProductSpace
theorem exists_flat_boundary_holder_constant
    {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup Y] {ν : E} (hν : ‖ν‖ = 1)
    {a b c κ A B C V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c) (hκ : 0 < κ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hV : 0 ≤ V) :
    ∃ γ D : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < D ∧ ∀ f : E → Y,
      (∀ x ∈ closedHalfBall ν, ‖f x‖ ≤ V) →
      (∀ z, ‖z‖ ≤ 1 / 8 → inner ℝ ν z = 0 → ∀ h : ℝ,
        0 < h → h ≤ 1 / 8 → ‖f (z + h • ν) - f z‖ ≤ A * h ^ a) →
      (∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 →
        inner ℝ ν z = 0 → inner ℝ ν z' = 0 →
        ‖f z - f z'‖ ≤ C * ‖z - z'‖ ^ c) →
      (∀ x, ‖x‖ ≤ 1 / 4 → 0 < inner ℝ ν x →
        ∀ y ∈ closedBall x (κ * inner ℝ ν x / 2),
        ‖f y - f x‖ ≤ B * (‖y - x‖ / inner ℝ ν x) ^ b) →
      ∀ x y, ‖x‖ ≤ 1 / 8 → ‖y‖ ≤ 1 / 8 → 0 ≤ inner ℝ ν x →
        0 ≤ inner ℝ ν y → ‖f x - f y‖ ≤ D * ‖x - y‖ ^ γ := by
  let K := {x : E | ‖x‖ ≤ 1 / 8 ∧ 0 ≤ inner ℝ ν x}
  let height := fun x : E => inner ℝ ν x
  let proj := fun x : E => x - height x • ν
  have hheight (x : E) : |height x| ≤ ‖x‖ := by
    simpa [height, hν] using abs_real_inner_le_norm ν x
  have hproj (x : E) : ‖proj x‖ ≤ ‖x‖ := norm_tangential_part_le ν x hν
  have hproj0 (x : E) : inner ℝ ν (proj x) = 0 := by
    simp [proj, height, inner_sub_right, real_inner_smul_right, hν]
  have hhlip (x y : E) : height y ≤ height x + dist x y := by
    have ht := abs_real_inner_le_norm ν (y - x)
    rw [hν, one_mul, inner_sub_right] at ht
    rw [dist_eq_norm, norm_sub_rev x y]
    dsimp [height]
    linarith [(abs_le.mp ht).2]
  have hplip (x y : E) : ‖proj x - proj y‖ ≤ ‖x - y‖ := by
    have he : proj x - proj y = (x - y) - (inner ℝ ν (x - y)) • ν := by
      simp only [proj, height, inner_sub_right, sub_smul]
      abel
    rw [he]
    exact norm_tangential_part_le ν (x - y) hν
  obtain ⟨γ, D, hγ, hγ1, hD, hglue⟩ :=
    exists_holder_constant_of_boundary_projection (Y := Y) (K := K)
      (height := height) (proj := proj) ha hb hb1 hc hκ hA hB hC hV
      (fun x hx => ⟨hx.2, (le_abs_self _).trans ((hheight x).trans (by linarith [hx.1]))⟩)
      (fun x _ y _ => hhlip x y)
      (fun x hx y hy => by
        rw [dist_eq_norm]
        exact (norm_sub_le x y).trans (by linarith [hx.1, hy.1]))
  refine ⟨γ, D, hγ, hγ1, hD, ?_⟩
  intro f hbound happ htrace hint
  have hresult := hglue f
    (fun x hx => hbound x ⟨by linarith [hx.1], hx.2⟩)
    (fun x hx => ?_)
    (fun x hx y hy => ?_)
    (fun x hx y hy hh hxy => ?_)
  · intro x y hx hy hxν hyν
    simpa only [dist_eq_norm] using hresult x ⟨hx, hxν⟩ y ⟨hy, hyν⟩
  · by_cases hh : height x = 0
    · have he : proj x = x := by simp [proj, hh]
      rw [he, sub_self, norm_zero]
      positivity
    · have hhpos : 0 < height x := lt_of_le_of_ne hx.2 (Ne.symm hh)
      have hh8 : height x ≤ 1 / 8 := (le_abs_self _).trans ((hheight x).trans hx.1)
      have he : proj x + height x • ν = x := sub_add_cancel _ _
      have ht := happ (proj x) ((hproj x).trans hx.1) (hproj0 x) (height x) hhpos hh8
      rwa [he] at ht
  · have ht := htrace (proj x) (proj y) ((hproj x).trans hx.1)
      ((hproj y).trans hy.1) (hproj0 x) (hproj0 y)
    exact ht.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) ((hplip x y).trans_eq (dist_eq_norm x y).symm) hc.le) hC)
  · rw [norm_sub_rev (f x) (f y)]
    have hyball : y ∈ closedBall x (κ * inner ℝ ν x / 2) := by
      rw [mem_closedBall, dist_comm y x]
      exact hxy
    have ht := hint x (by linarith [hx.1]) hh y hyball
    simpa only [norm_sub_rev y x, dist_eq_norm] using ht
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open InnerProductSpace
open Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem directional_fderiv_oscillation {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (x z e : E) :
    ‖fderiv ℝ (Rp.Dir.directionalDerivative u e) x - fderiv ℝ (Rp.Dir.directionalDerivative u e) z‖ ≤
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) z‖ * ‖e‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have he : (fderiv ℝ (Rp.Dir.directionalDerivative u e) x -
      fderiv ℝ (Rp.Dir.directionalDerivative u e) z) w =
      (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) z) w e := by
    simp only [sub_apply]
    rw [show fderiv ℝ (Rp.Dir.directionalDerivative u e) x w =
      fderiv ℝ (fderiv ℝ u) x w e from Rp.Dir.directionalDerivative_twice hu w e x,
      show fderiv ℝ (Rp.Dir.directionalDerivative u e) z w =
      fderiv ℝ (fderiv ℝ u) z w e from Rp.Dir.directionalDerivative_twice hu w e z]
  rw [he]
  exact (ContinuousLinearMap.le_opNorm₂ _ w e).trans_eq (by ring)
theorem normal_remainder_of_tangent_rows (H : E →L[ℝ] E) {ν : E}
    (hν : ‖ν‖ = 1) (hH : H.toLinearMap.IsSymmetric) {M : ℝ} (hM : 0 ≤ M)
    (hrow : ∀ e, ‖e‖ ≤ 1 → inner ℝ ν e = 0 → ∀ w,
      |inner ℝ (H w) e| ≤ M * ‖w‖) :
    ‖H - inner ℝ (H ν) ν • rankOne ℝ ν ν‖ ≤ 8 * M := by
  have hall (w e : E) (he : inner ℝ ν e = 0) :
      |inner ℝ (H w) e| ≤ (M * ‖w‖) * ‖e‖ := by
    exact linear_form_tangent_bound (innerSL ℝ (H w)) ν (hrow · · · w) e he
  have hh := normal_remainder_operator_norm H hν hH hM hM
    (fun w e _ he => hall w e he)
    (fun e he => by simpa only [hν, mul_one] using hall ν e he)
  nlinarith
theorem hessian_normal_remainder_of_tangent_differentials
    {u : E → ℝ} (hu : ContDiff ℝ 2 u) {ν x z : E} (hν : ‖ν‖ = 1)
    {M : ℝ} (hM : 0 ≤ M)
    (hrow : ∀ e, ‖e‖ ≤ 1 → inner ℝ ν e = 0 →
      ‖fderiv ℝ (Rp.Dir.directionalDerivative u e) x -
        fderiv ℝ (Rp.Dir.directionalDerivative u e) z‖ ≤ M) :
    let H := fderiv ℝ (gradient u) x - fderiv ℝ (gradient u) z
    ‖H - inner ℝ (H ν) ν • rankOne ℝ ν ν‖ ≤ 8 * M := by
  dsimp only
  let H := fderiv ℝ (gradient u) x - fderiv ℝ (gradient u) z
  have hH : H.toLinearMap.IsSymmetric :=
    (fderiv_gradient_isSymmetric hu x).sub (fderiv_gradient_isSymmetric hu z)
  apply normal_remainder_of_tangent_rows H hν hH hM
  intro e he hνe w
  have hid : inner ℝ (H w) e =
      (fderiv ℝ (Rp.Dir.directionalDerivative u e) x -
        fderiv ℝ (Rp.Dir.directionalDerivative u e) z) w := by
    simp only [H, sub_apply, inner_sub_left, inner_fderiv_gradient_at hu.contDiffAt]
    rw [show fderiv ℝ (Rp.Dir.directionalDerivative u e) x w =
      fderiv ℝ (fderiv ℝ u) x w e from Rp.Dir.directionalDerivative_twice hu w e x,
      show fderiv ℝ (Rp.Dir.directionalDerivative u e) z w =
      fderiv ℝ (fderiv ℝ u) z w e from Rp.Dir.directionalDerivative_twice hu w e z]
  rw [hid]
  exact (ContinuousLinearMap.le_opNorm _ w).trans
    (mul_le_mul_of_nonneg_right (hrow e he hνe) (norm_nonneg _))
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter InnerProductSpace Rp.Dir
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem flat_hessian_approach_remainder {u : E → ℝ} (hu : ContDiff ℝ 3 u)
    {ν z : E} (hν : ‖ν‖ = 1) (hz : ‖z‖ < 1) (hνz : inner ℝ ν z = 0)
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ ν y = 0 → u y = 0)
    {h κ A B a b : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 < a) (hb : 0 < b)
    (hexp : ∀ e, ‖e‖ ≤ 1 → inner ℝ ν e = 0 →
      ∀ y, ‖y - z‖ ≤ 2 * h → 0 ≤ inner ℝ ν y →
        |fderiv ℝ u y e - fderiv ℝ (fderiv ℝ u) z ν e * inner ℝ ν y| ≤
          A * h ^ a * inner ℝ ν y)
    (hint : ∀ y ∈ Metric.closedBall (z + h • ν) (κ * h / 2),
      ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) (z + h • ν)‖ ≤
        B * (‖y - (z + h • ν)‖ / h) ^ b) :
    let H := fderiv ℝ (gradient u) (z + h • ν) - fderiv ℝ (gradient u) z
    ‖H - inner ℝ (H ν) ν • rankOne ℝ ν ν‖ ≤
      8 * ((8 * A / κ ^ (1 + a) + B) * h ^ (a * b / (1 + b))) := by
  apply hessian_normal_remainder_of_tangent_differentials (hu.of_le (by norm_num)) hν
    (by positivity)
  intro e he hνe
  have hφ : ContDiff ℝ 2 (Rp.Dir.directionalDerivative u e) :=
    Rp.Dir.contDiff_directionalDerivative hu (by norm_num) e
  have hφzero : ∀ᶠ y in 𝓝 z, inner ℝ ν y = 0 → Rp.Dir.directionalDerivative u e y = 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : E) 1 by simpa using hz)]
      with y hy hflat
    change fderiv ℝ u y e = 0
    exact flat_boundary_first_jet (hu.differentiable (by norm_num)) hν
      (by simpa using hy) hflat hνe hzero
  apply fderiv_approaches_zero_trace hν hνz hh hh1 hκ hκ1 hA hB ha hb
    (hφ.differentiable (by norm_num) z) hφzero
    (fun y _ => hφ.differentiable (by norm_num) y)
  · intro y hy hyν
    have hd : fderiv ℝ (Rp.Dir.directionalDerivative u e) z ν =
        fderiv ℝ (fderiv ℝ u) z ν e := Rp.Dir.directionalDerivative_twice (hu.of_le (by norm_num)) ν e z
    simpa only [Rp.Dir.directionalDerivative, hd] using hexp e he hνe y hy hyν
  · intro y hy
    apply (directional_fderiv_oscillation (hu.of_le (by norm_num)) y (z + h • ν) e).trans
    exact (mul_le_mul_of_nonneg_right (hint y hy) (norm_nonneg e)).trans
      (mul_le_of_le_one_right (by positivity) he)
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Matrix ComplexOrder
theorem chart_hessian_approach_from_remainder {n : ℕ} [Nonempty (Fin n)]
    {u B : Rp.Dir.CoordinateSpace n 4 → ℝ} {G : Rp.Dir.CoordinateSpace n 4 → Rp.Dir.CoordinateSpace n 4}
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (hG : ContDiff ℝ 3 G)
    {v z z' : Rp.Dir.CoordinateSpace n 4} {V lam α M K D h : ℝ}
    (hv : ‖v‖ = 1) (hV : 0 < V) (hlam : 0 < lam) (hα : α ≤ 1)
    (_ : 0 ≤ M) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hz : z ∈ closedHalfBall v) (hz' : z' ∈ closedHalfBall v)
    (hh : 0 < h) (hh1 : h ≤ 1) (hdist : ‖z - z'‖ ≤ h)
    (hu1 : ∀ y ∈ closedHalfBall v, ‖fderiv ℝ u (G y)‖ ≤ V)
    (hu2 : ∀ y ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (G y)‖ ≤ V)
    (hG1 : ∀ y ∈ closedHalfBall v, ‖fderiv ℝ G y‖ ≤ V)
    (hG2 : ∀ y ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 G y‖ ≤ V)
    (hG3 : ∀ y ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 3 G y‖ ≤ V)
    (Q : Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4) (hQ : ‖Q‖ ≤ V)
    (hJQ : (fderiv ℝ G z).comp Q = ContinuousLinearMap.id ℝ (Rp.Dir.CoordinateSpace n 4))
    (hQJ : Q.comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ (Rp.Dir.CoordinateSpace n 4))
    (hrem : ∃ t : ℝ,
      ‖(fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z -
        fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z') -
          t • rankOne ℝ v v‖ ≤ M * h ^ α)
    (hBack : ‖fderiv ℝ (gradient (fun y => B (G y))) z -
      fderiv ℝ (gradient (fun y => B (G y))) z'‖ ≤ K * ‖z - z'‖)
    (hpos : (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z))).PosDef)
    (hpos' : (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z'))).PosDef)
    (hlo : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z)) w))
    (hlo' : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z')) w))
    (hA : ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z))‖ ≤ V)
    (hA' : ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z'))‖ ≤ V)
    (hlog : |Real.log (Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z))) -
      Real.log (Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z')))| ≤ D * ‖z - z'‖) :
    let R := 3 * V ^ 5 + V ^ 4 + V ^ 2 * (M + K)
    ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤
      (V ^ 2 * ((D + Module.finrank ℝ (Rp.Dir.CoordinateSpace n 4) * V * R) / (lam / V ^ 2)) + R) *
        h ^ α := by
  have hdist_s : ‖z - z'‖ ≤ h ^ α :=
    hdist.trans (Real.self_le_rpow_of_le_one hh.le hh1 hα)
  have hbackground := hBack.trans (mul_le_mul_of_nonneg_left hdist_s hK)
  obtain ⟨t, ht⟩ := hrem
  have hpu : ContDiff ℝ 2 (fun y => u (G y)) := hu.comp (hG.of_le (by norm_num))
  have hpB : ContDiff ℝ 2 (fun y => B (G y)) := hB.comp (hG.of_le (by norm_num))
  have hid : (fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z') - t • rankOne ℝ v v =
      ((fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z -
        fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z') - t • rankOne ℝ v v) +
      (fderiv ℝ (gradient (fun y => B (G y))) z - fderiv ℝ (gradient (fun y => B (G y))) z') := by
    rw [hessianOperator_sub hpu hpB, hessianOperator_sub hpu hpB]
    abel
  have ht' : ‖(fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z') - t • rankOne ℝ v v‖ ≤ (M + K) * h ^ α := by
    rw [hid]
    exact (norm_add_le _ _).trans ((add_le_add ht hbackground).trans_eq (by ring))
  have herr := chart_hessian_change_error_bound hu hG (convex_closedHalfBall v) hV.le
    hu1 hu2 hG1 hG2 hG3 hz hz' Q hQ hJQ
  have herr' := herr.trans (mul_le_mul_of_nonneg_left hdist_s (by positivity : 0 ≤ 3 * V ^ 5 + V ^ 4))
  have hlog' := hlog.trans (mul_le_mul_of_nonneg_left hdist_s hD)
  have hb := log_hessian_chart_recovery hu hu (G z') (G z) v Q (fderiv ℝ G z)
    (fderiv ℝ (gradient (fun y => u (G y))) z - fderiv ℝ (gradient (fun y => u (G y))) z')
    hlam hV.le hV hv hQJ hQ (hG1 z hz) hpos' hpos hlo' hlo hA' hA herr' ht' hlog'
  dsimp only
  convert hb using 1 ; ring
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Metric InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Matrix ComplexOrder
theorem log_equation_chart_interior_oscillation {n : ℕ}
    {r B : Rp.Dir.CoordinateSpace (n + 1) 4 → ℝ}
    {G : Rp.Dir.CoordinateSpace (n + 1) 4 → Rp.Dir.CoordinateSpace (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (hB : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G)
    {ν : Rp.Dir.CoordinateSpace (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (Rp.Dir.CoordinateSpace (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ closedHalfBall ν, G x ∈ U)
    {c lam L L₁ L₂ V : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V)
    (hrG : ∀ x ∈ closedHalfBall ν, r (G x) = -c * inner ℝ ν x)
    (hG1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ G x‖ ≤ V)
    (hG2 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ V)
    (hG3 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ V) :
    ∃ σ β D : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧
      ∀ (ψ F : Rp.Dir.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ →
      (∀ x ∈ U ∩ {y | r y < 0}, (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, Rp.Moore.mooreDet (n + 1) (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ Rp.Dir.logPrincipalSymbol (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) v ∧
        Rp.Dir.logPrincipalSymbol (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      ∀ x, ‖x‖ ≤ 1 / 4 → 0 < inner ℝ ν x →
      ∀ y ∈ closedBall x (σ * inner ℝ ν x / 2),
        ‖fderiv ℝ (fderiv ℝ (fun z => ψ (G z) - B (G z))) y -
          fderiv ℝ (fderiv ℝ (fun z => ψ (G z) - B (G z))) x‖ ≤
            D * (‖y - x‖ / inner ℝ ν x) ^ β := by
  have hS : IsCompact (closedHalfBall ν) := by
    have he : closedHalfBall ν = closedBall 0 1 ∩ {x | 0 ≤ inner ℝ ν x} := by
      ext x; simp [closedHalfBall, mem_closedBall, dist_zero_right]
    rw [he]
    exact (isCompact_closedBall 0 1).inter_right
      (isClosed_le continuous_const (continuous_const.inner continuous_id))
  obtain ⟨κ, β, C, hκ, hκ1, hβ, hβ1, hC, hdepth⟩ :=
    log_equation_hessian_at_depth hr (hS.image hG.continuous) hU
      (by rintro _ ⟨x, hx, rfl⟩; exact hGU x hx) hc hlam hL hL₁ hL₂ hV.le
  obtain ⟨K, hK, hback⟩ := exists_compact_hessian_lipschitz
    (B := fun z => B (G z)) (hB.comp hG) hS (convex_closedHalfBall ν)
  let σ := min 1 (κ / (V + 1))
  have hσ : 0 < σ := lt_min zero_lt_one (div_pos hκ (by linarith))
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hVσ : V * σ ≤ κ := by
    have ht := (le_div_iff₀ (show 0 < V + 1 by linarith)).mp (min_le_right 1 (κ / (V + 1)))
    change σ * (V + 1) ≤ κ at ht
    nlinarith
  let C' := C * (V / κ) ^ β
  let D := V ^ 2 * C' + 3 * V ^ 3 + V ^ 2 + K
  have hC' : 0 < C' := mul_pos hC (Real.rpow_pos_of_pos (div_pos hV hκ) _)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨σ, β, D, hσ, hσ1, hβ, hβ1, hD, ?_⟩
  intro ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 x hx hxν y hy
  let h := inner ℝ ν x
  have hh : 0 < h := hxν
  have hhx : h ≤ ‖x‖ := by
    exact (le_abs_self _).trans ((abs_real_inner_le_norm ν x).trans_eq (by rw [hν, one_mul]))
  have hh1 : h ≤ 1 := by linarith
  have hxc : x ∈ closedHalfBall ν := ⟨by linarith, hxν.le⟩
  have hdist : ‖y - x‖ ≤ σ * h / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hy
  have hdist_half : ‖y - x‖ ≤ h / 2 := hdist.trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left hh.le hσ1) (by norm_num))
  have hyc : y ∈ closedHalfBall ν := by
    constructor
    · have hn := norm_add_le (y - x) x
      rw [sub_add_cancel] at hn
      linarith
    · have hi := abs_real_inner_le_norm ν (y - x)
      rw [hν, one_mul, inner_sub_right] at hi
      have hl := (abs_le.mp hi).1
      change -‖y - x‖ ≤ inner ℝ ν y - h at hl
      linarith
  have hGdiff : ‖G y - G x‖ ≤ V * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z (_ : z ∈ closedHalfBall ν) => hG.differentiable (by norm_num) z)
      hG1 (convex_closedHalfBall ν) hxc hyc
  have hGball : G y ∈ closedBall (G x) (κ * h) := by
    rw [mem_closedBall, _root_.dist_eq_norm]
    have ht := mul_le_mul_of_nonneg_left hdist hV.le
    have ht' := mul_le_mul_of_nonneg_right hVσ hh.le
    nlinarith
  have hb := (hdepth ψ F hψ hpos heq hell hnorm hlog hlog₂ (G x)
    ⟨x, hxc, rfl⟩ h hh hh1 (hrG x hxc) (G y) hGball).2
  have hfrac : dist (G y) (G x) / (κ * h) ≤ (V / κ) * (‖y - x‖ / h) := by
    rw [_root_.dist_eq_norm]
    calc
      ‖G y - G x‖ / (κ * h) ≤ (V * ‖y - x‖) / (κ * h) :=
        div_le_div_of_nonneg_right hGdiff (mul_pos hκ hh).le
      _ = (V / κ) * (‖y - x‖ / h) := by field_simp
  have hpow := Real.rpow_le_rpow (show 0 ≤ dist (G y) (G x) / (κ * h) by positivity) hfrac hβ.le
  rw [Real.mul_rpow (div_pos hV hκ).le (div_nonneg (norm_nonneg _) hh.le)] at hpow
  have hphys : ‖fderiv ℝ (gradient ψ) (G y) - fderiv ℝ (gradient ψ) (G x)‖ ≤
      C' * (‖y - x‖ / h) ^ β := by
    rw [norm_fderiv_gradient_sub (hψ.of_le (by norm_num))]
    exact hb.trans ((mul_le_mul_of_nonneg_left hpow hC.le).trans_eq (by dsimp [C']; ring))
  have hrem : ContDiff ℝ 2 (fun z => ψ (G z) - B (G z)) :=
    ((hψ.of_le (by norm_num)).comp (hG.of_le (by norm_num))).sub
      ((hB.of_le (by norm_num)).comp (hG.of_le (by norm_num)))
  rw [← norm_fderiv_gradient_sub hrem]
  exact chart_remainder_scaled_oscillation (hψ.of_le (by norm_num)) (hB.of_le (by norm_num))
    hG (convex_closedHalfBall ν) hV.le hψ1 hψ2 hG1 hG2 hG3 hyc hxc
    hh hh1 hβ.le hβ1.le hK.le (by linarith) hphys (hback y hyc x hxc)
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter InnerProductSpace
open scoped Topology
theorem boundary_centered_expansion_local
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ),
      (∀ x ∈ closedHalfBall v, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ closedHalfBall v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall v, |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ z, ‖z‖ ≤ 1 / 4 → inner ℝ v z = 0 →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x - z‖ ≤ r / 2 → 0 ≤ inner ℝ v x →
        |u x - (fderiv ℝ u z v) * inner ℝ v x| ≤ C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hbound⟩ := boundary_centered_first_order_holder (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hm hK
  obtain ⟨C, hC, hbound⟩ := hbound m M K hm hK
  refine ⟨C, hC, ?_⟩
  intro v hv A u hu hb hlo hhi hLu z hz hzv r hr hr1 x hx hxv
  have hc : IsCompact (closedHalfBall v) := by
    have he : closedHalfBall v = Metric.closedBall 0 1 ∩ {x | 0 ≤ inner ℝ v x} := by
      ext x
      simp [closedHalfBall, Metric.mem_closedBall, dist_zero_right]
    rw [he]
    exact (isCompact_closedBall 0 1).inter_right
      (isClosed_le continuous_const (continuous_const.inner continuous_id))
  obtain ⟨g, hg, hgu⟩ := exists_contDiff_extension_near_compact hc hu
  have hzmem : z ∈ closedHalfBall v := ⟨by linarith, by simp [hzv]⟩
  have hxmem : x ∈ closedHalfBall v := by
    refine ⟨?_, hxv⟩
    have hh := norm_add_le (x - z) z
    rw [sub_add_cancel] at hh
    linarith
  have hh := hbound v hv A g hg (fun y hy => by
    rw [(hgu y hy).eq_of_nhds]; exact hb y hy) hlo hhi
    (fun y hy => by
      rw [ellipticTrace_congr_germ A (hgu y ⟨hy.1.le, hy.2.le⟩)]
      exact hLu y hy) z hz hzv r hr hr1 x hx hxv
  rwa [(hgu x hxmem).eq_of_nhds, (hgu z hzmem).fderiv_eq (𝕜 := ℝ)] at hh
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter InnerProductSpace
open scoped Topology
theorem boundary_chart_first_order_expansion
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ V : ℝ, 0 ≤ V →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (P F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ ι → ℝ),
      (∀ z ∈ closedHalfBall v, ContDiffAt ℝ 2 F z) →
      (∀ z ∈ closedHalfBall v, ContDiffAt ℝ 2 u (F z)) →
      (∀ z ∈ closedHalfBall v, DifferentiableAt ℝ P (F z)) →
      (∀ z ∈ closedHalfBall v, (fun y => P (F y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w,
        lam * ‖w‖ ^ 2 ≤ inner ℝ w (pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w,
        inner ℝ w (pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ openHalfBall v, |ellipticTrace A u (F z)| ≤ V) →
      (∀ z, ‖z‖ ≤ 1 → inner ℝ v z = 0 → u (F z) = 0) →
      ∀ z, ‖z‖ ≤ 1 / 4 → inner ℝ v z = 0 →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x - z‖ ≤ r / 2 → 0 ≤ inner ℝ v x →
        |u (F x) - (fderiv ℝ u (F z) (fderiv ℝ F z v)) * inner ℝ v x| ≤
          C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_centered_expansion_local (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro V hV
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  let K := (V + d * V ^ 3) / (2 * lam * d)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨C, hC, hholder⟩ := hholder (-(V * V)) (V * V) K (by nlinarith) hK
  refine ⟨C, hC, ?_⟩
  intro v hv A P F u hF hu hP hinv hDu hDF hDDF hB hlo hhi hLu hzero z hz hvz r hr hr1 x hx hxv
  let B := fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z))
  let W := fun z => u (F z)
  have hW (z) (hz : z ∈ closedHalfBall v) : ContDiffAt ℝ 2 W z := (hu z hz).comp z (hF z hz)
  have hWD (z) (hz : z ∈ closedHalfBall v) : fderiv ℝ W z =
      (fderiv ℝ u (F z)).comp (fderiv ℝ F z) := by
    exact ((hu z hz).differentiableAt (by norm_num)).hasFDerivAt.comp z
      ((hF z hz).differentiableAt (by norm_num)).hasFDerivAt |>.fderiv
  have hWbound (z) (hz : z ∈ closedHalfBall v) : ‖fderiv ℝ W z‖ ≤ V * V := by
    rw [hWD z hz]
    exact ((fderiv ℝ u (F z)).opNorm_comp_le _).trans
      (mul_le_mul (hDu z hz) (hDF z hz) (norm_nonneg _) hV)
  have hWLu (z) (hz : z ∈ openHalfBall v) : |ellipticTrace B W z| ≤ 2 * K * lam * Fintype.card ι := by
    have hzc : z ∈ closedHalfBall v := ⟨hz.1.le, hz.2.le⟩
    have hh := ellipticTrace_inverse_pullback_bound A (hP z hzc) (hF z hzc) (hu z hzc) (hinv z hzc)
    have hp : Module.finrank ℝ (EuclideanSpace ℝ ι) *
        ‖B z‖ * ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 F z‖ ≤ d * V ^ 3 := by
      have hd' : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) = d := by simp [d]
      rw [hd']
      calc
        d * ‖B z‖ * ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 F z‖ ≤ d * V * V * V := by
          gcongr
          exact hB z hzc
          exact hDu z hzc
          exact hDDF z hzc
        _ = _ := by ring
    have he : 2 * K * lam * (Fintype.card ι : ℝ) = V + d * V ^ 3 := by
      change 2 * ((V + d * V ^ 3) / (2 * lam * d)) * lam * d = _
      field_simp
    rw [he]
    exact hh.trans (add_le_add (hLu z hz) hp)
  have hslope := boundary_slope_of_gradient v hv
    (fun z hz => (hW z hz).differentiableAt (by norm_num)) hWbound hzero
  have hzmem : z ∈ closedHalfBall v := ⟨by linarith, by simp [hvz]⟩
  have hh := hholder v hv B W hW hslope hlo hhi hWLu z hz hvz r hr hr1 x hx hxv
  rw [hWD z hzmem] at hh
  exact hh
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Topology
theorem log_equation_boundary_remainder_expansion {n : ℕ} [Nonempty (Fin n)]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ V : ℝ, 0 ≤ V →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : Rp.Dir.CoordinateSpace n 4), ‖v‖ = 1 →
      ∀ (P F T : Rp.Dir.CoordinateSpace n 4 → Rp.Dir.CoordinateSpace n 4)
        (u B f : Rp.Dir.CoordinateSpace n 4 → ℝ),
      ContDiff ℝ 3 u → ContDiff ℝ 3 B → ContDiff ℝ 2 T →
      (∀ z ∈ closedHalfBall v, ContDiffAt ℝ 2 F z) →
      (∀ z ∈ closedHalfBall v, DifferentiableAt ℝ P (F z)) →
      (∀ z ∈ closedHalfBall v, (fun y => P (F y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖T (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ T (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 T (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (fieldDerivative B T) (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient (fieldDerivative B T)) (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (F z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (F z))
        (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (F z)))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (F z))
          (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (F z))) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (F z))
          (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (F z))) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ openHalfBall v, DifferentiableAt ℝ f (F z)) →
      (∀ z ∈ openHalfBall v, ‖fderiv ℝ f (F z)‖ / |f (F z)| ≤ V) →
      (∀ z ∈ openHalfBall v,
        (fun y => Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y)) =ᶠ[𝓝 (F z)] f) →
      (∀ z, ‖z‖ ≤ 1 → inner ℝ v z = 0 → fieldDerivative (fun y => u y - B y) T (F z) = 0) →
      ∀ z, ‖z‖ ≤ 1 / 4 → inner ℝ v z = 0 →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x - z‖ ≤ r / 2 → 0 ≤ inner ℝ v x →
        |fieldDerivative (fun y => u y - B y) T (F x) -
          chartFieldNormal (fun y => u y - B y) T F v z * inner ℝ v x| ≤
            C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_chart_first_order_expansion (ι := Fin n × Fin 4) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro V hV
  let d : ℝ := Module.finrank ℝ (Rp.Dir.CoordinateSpace n 4)
  let W := max V (max (2 * V ^ 2 + V) (V ^ 2 + d * V * (3 * V ^ 2 + V)))
  have hVW : V ≤ W := le_max_left _ _
  have h2W : 2 * V ^ 2 + V ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have h3W : V ^ 2 + d * V * (3 * V ^ 2 + V) ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C, hC, hholder⟩ := hholder W (hV.trans hVW)
  refine ⟨C, hC, ?_⟩
  intro v hv P F T u B f hu hB hT hF hP hinv hDu hD2u hT0 hT1 hT2 hBack1 hBack2 hF1 hF2 hA hBB hlo hhi hf hf1 heq hzero
  have hfield : ContDiff ℝ 2 (fieldDerivative (fun y => u y - B y) T) :=
    contDiff_fieldDerivative (hu.sub hB) hT (by norm_num)
  apply hholder v hv (fun y => Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y)) P F
    (fieldDerivative (fun y => u y - B y) T) hF (fun _ _ => hfield.contDiffAt) hP hinv _
    (fun z hz => (hF1 z hz).trans hVW) (fun z hz => (hF2 z hz).trans hVW)
    (fun z hz => (hBB z hz).trans hVW) hlo hhi _ hzero
  · intro z hz
    apply (field_remainder_fderiv_bound hu hB hT (F z)).trans
    apply le_trans _ h2W
    have h1 := mul_le_mul (hDu z hz) (hT1 z hz) (norm_nonneg _) hV
    have h2 := mul_le_mul (hD2u z hz) (hT0 z hz) (norm_nonneg _) hV
    have h3 := hBack1 z hz
    nlinarith
  · intro z hz
    have hzc : z ∈ closedHalfBall v := ⟨hz.1.le, hz.2.le⟩
    apply (log_equation_field_remainder_bound hu hB hT (hf z hz) (heq z hz)).trans
    apply le_trans _ h3W
    have h0 : ‖fderiv ℝ f (F z)‖ * ‖T (F z)‖ / |f (F z)| ≤ V ^ 2 := by
      rw [mul_div_right_comm]
      have h := mul_le_mul (hf1 z hz) (hT0 z hzc) (norm_nonneg _) hV
      nlinarith
    have h1 : 2 * ‖fderiv ℝ (gradient u) (F z)‖ * ‖fderiv ℝ T (F z)‖ +
        ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 T (F z)‖ +
        ‖fderiv ℝ (gradient (fieldDerivative B T)) (F z)‖ ≤ 3 * V ^ 2 + V := by
      have h := mul_le_mul (hD2u z hzc) (hT1 z hzc) (norm_nonneg _) hV
      have h' := mul_le_mul (hDu z hzc) (hT2 z hzc) (norm_nonneg _) hV
      have h'' := hBack2 z hzc
      nlinarith
    apply add_le_add h0
    change d * ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (F z))‖ * _ ≤ _
    apply mul_le_mul (mul_le_mul_of_nonneg_left (hA z hzc) (Nat.cast_nonneg _)) h1
      (by positivity) (by positivity)
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Topology
theorem log_equation_chart_tangent_expansion {n : ℕ} [Nonempty (Fin n)]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ (P G : Rp.Dir.CoordinateSpace n 4 → Rp.Dir.CoordinateSpace n 4) (B : Rp.Dir.CoordinateSpace n 4 → ℝ),
      ContDiff ℝ 3 P → ContDiff ℝ 3 G → ContDiff ℝ 3 B →
      ∀ V : ℝ, 0 ≤ V → ∃ C : ℝ, 0 < C ∧
      ∀ (v : Rp.Dir.CoordinateSpace n 4), ‖v‖ = 1 →
      (∀ z ∈ closedHalfBall v, (fun y => P (G y)) =ᶠ[𝓝 z] id) →
      ∀ (u f : Rp.Dir.CoordinateSpace n 4 → ℝ), ContDiff ℝ 3 u →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (G z))
        (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z)))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G z))
          (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z))) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G z))
          (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u (G z))) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ openHalfBall v, DifferentiableAt ℝ f (G z)) →
      (∀ z ∈ openHalfBall v, ‖fderiv ℝ f (G z)‖ / |f (G z)| ≤ V) →
      (∀ z ∈ openHalfBall v,
        (fun y => Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y)) =ᶠ[𝓝 (G z)] f) →
      (∀ z, ‖z‖ ≤ 2 → inner ℝ v z = 0 → u (G z) = B (G z)) →
      ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 →
      ∀ z, ‖z‖ ≤ 1 / 4 → inner ℝ v z = 0 →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x - z‖ ≤ r / 2 → 0 ≤ inner ℝ v x →
        |fderiv ℝ (fun y => u (G y) - B (G y)) x e -
          fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z v e * inner ℝ v x| ≤
            C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hholder⟩ := log_equation_boundary_remainder_expansion (n := n) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro P G B hP hG hB V hV
  let K := Metric.closedBall (0 : Rp.Dir.CoordinateSpace n 4) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨CT, hCT, hbT⟩ := exists_uniform_chart_field_bounds hG hP hB (hK.image hG.continuous)
  have hc1 : Continuous (fun z => ‖iteratedFDeriv ℝ 1 G z‖) :=
    continuous_iff_continuousAt.mpr fun z => (hG.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  have hc2 : Continuous (fun z => ‖iteratedFDeriv ℝ 2 G z‖) :=
    continuous_iff_continuousAt.mpr fun z => (hG.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hc2.continuousOn
  let W := max V (max CT (max C1 C2))
  have hVW : V ≤ W := le_max_left _ _
  have hTW : CT ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have h1W : C1 ≤ W := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2W : C2 ≤ W := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨C, hC, hholder⟩ := hholder W (hV.trans hVW)
  refine ⟨C, hC, ?_⟩
  intro v hv hinv u f hu hDu hD2u hA hAA hlo hhi hf hf1 heq hzero e he hve
  have hTK (z) (hz : z ∈ closedHalfBall v) := hbT e he (G z) ⟨z, by simpa [K] using hz.1, rfl⟩
  have hG1 (z) (hz : z ∈ closedHalfBall v) : ‖fderiv ℝ G z‖ ≤ W := by
    have hh := hC1 z (by simpa [K] using hz.1)
    exact (by simpa [norm_iteratedFDeriv_one] using hh : ‖fderiv ℝ G z‖ ≤ C1).trans h1W
  have hG2 (z) (hz : z ∈ closedHalfBall v) : ‖iteratedFDeriv ℝ 2 G z‖ ≤ W := by
    exact (by simpa using hC2 z (by simpa [K] using hz.1) : ‖iteratedFDeriv ℝ 2 G z‖ ≤ C2).trans h2W
  have hfieldzero (z) (hz : ‖z‖ ≤ 1) (hvz : inner ℝ v z = 0) :
      fieldDerivative (fun y => u y - B y) (chartTangentField G P e) (G z) = 0 := by
    rw [chart_field_comp (hG.differentiable (by norm_num))
      ((hu.sub hB).differentiable (by norm_num)) e z ((hinv z ⟨hz, hvz.ge⟩).eq_of_nhds)]
    apply flat_boundary_first_jet_of_local_zero
      (((hu.sub hB).comp hG).differentiable (by norm_num) z) hv hvz hve
    have hz2 : z ∈ Metric.ball (0 : Rp.Dir.CoordinateSpace n 4) 2 := by simpa using (show ‖z‖ < 2 by linarith)
    filter_upwards [Metric.isOpen_ball.mem_nhds hz2] with y hy hyv
    exact sub_eq_zero.mpr (hzero y (by have := Metric.mem_ball.mp hy; simpa using this.le) hyv)
  have hn := hholder v hv P G (chartTangentField G P e) u B f hu hB
    (contDiff_chartTangentField hG hP e) (fun _ _ => (hG.of_le (by norm_num)).contDiffAt)
    (fun _ _ => hP.differentiable (by norm_num) _) hinv
    (fun z hz => (hDu z hz).trans hVW) (fun z hz => (hD2u z hz).trans hVW)
    (fun z hz => (hTK z hz).1.trans hTW) (fun z hz => (hTK z hz).2.1.trans hTW)
    (fun z hz => (hTK z hz).2.2.1.trans hTW) (fun z hz => (hTK z hz).2.2.2.1.trans hTW)
    (fun z hz => (hTK z hz).2.2.2.2.trans hTW) hG1 hG2
    (fun z hz => (hA z hz).trans hVW) (fun z hz => (hAA z hz).trans hVW)
    hlo hhi hf (fun z hz => (hf1 z hz).trans hVW) heq hfieldzero
  intro z hz hvz r hr hr1 x hx hxv
  have hzc : z ∈ closedHalfBall v := ⟨by linarith, hvz.ge⟩
  have hxc : x ∈ closedHalfBall v := by
    refine ⟨?_, hxv⟩
    have hh := norm_add_le (x - z) z
    rw [sub_add_cancel] at hh
    linarith
  simpa only [chart_field_normal_eq hG hP (hu.sub hB) e v z (hinv z hzc),
    chart_field_comp (hG.differentiable (by norm_num))
      ((hu.sub hB).differentiable (by norm_num)) e x ((hinv x hxc).eq_of_nhds)]
    using hn z hz hvz r hr hr1 x hx hxv
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter Metric InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Topology Matrix ComplexOrder
theorem log_equation_nonnormal_boundary_approach {n : ℕ}
    {r B : Rp.Dir.CoordinateSpace (n + 1) 4 → ℝ}
    {P G : Rp.Dir.CoordinateSpace (n + 1) 4 → Rp.Dir.CoordinateSpace (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (hB : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {ν : Rp.Dir.CoordinateSpace (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (Rp.Dir.CoordinateSpace (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ closedHalfBall ν, G x ∈ U)
    {c lam L L₁ L₂ V lamp Lp : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V) (hlamp : 0 < lamp) (hLp : 0 < Lp)
    (hrG : ∀ x ∈ closedHalfBall ν, r (G x) = -c * inner ℝ ν x)
    (hinv : ∀ x ∈ closedHalfBall ν, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hG1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ G x‖ ≤ V)
    (hG2 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ V)
    (hG3 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ V) :
    ∃ γ M : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < M ∧
      ∀ (ψ F : Rp.Dir.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ →
      (∀ x ∈ U ∩ {y | r y < 0}, (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, Rp.Moore.mooreDet (n + 1) (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ Rp.Dir.logPrincipalSymbol (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) v ∧
        Rp.Dir.logPrincipalSymbol (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G x))‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖pullbackEllipticOperator (fderiv ℝ P (G x))
        (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G x)))‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ∀ w, lamp * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G x))
          (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G x))) w)) →
      (∀ x ∈ closedHalfBall ν, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G x))
          (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G x))) w) ≤ Lp * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall ν, DifferentiableAt ℝ F (G x)) →
      (∀ x ∈ openHalfBall ν, ‖fderiv ℝ F (G x)‖ / |F (G x)| ≤ V) →
      (∀ x, ‖x‖ ≤ 2 → inner ℝ ν x = 0 → ψ (G x) = B (G x)) →
      ∀ z, ‖z‖ ≤ 1 / 8 → inner ℝ ν z = 0 →
      ∀ h : ℝ, 0 < h → h ≤ 1 / 8 →
      let H := fderiv ℝ (gradient (fun y => ψ (G y) - B (G y))) (z + h • ν) -
        fderiv ℝ (gradient (fun y => ψ (G y) - B (G y))) z
      ‖H - inner ℝ (H ν) ν • rankOne ℝ ν ν‖ ≤ M * h ^ γ := by
  obtain ⟨a, ha, ha1, hexp⟩ := log_equation_chart_tangent_expansion (n := n + 1) hlamp hLp
  obtain ⟨A, hA, hexp⟩ := hexp P G B hP hG hB V hV.le
  obtain ⟨σ, b, D, hσ, hσ1, hb, hb1, hD, hint⟩ :=
    log_equation_chart_interior_oscillation hr hB hG hν hU hGU hc hlam hL hL₁ hL₂ hV hrG hG1 hG2 hG3
  let γ := a * b / (1 + b)
  have hγ : 0 < γ := div_pos (mul_pos ha hb) (by linarith)
  have hγ1 : γ < 1 := by
    apply (div_lt_iff₀ (by linarith : 0 < 1 + b)).2
    have hm := mul_lt_mul_of_pos_right ha1 hb
    nlinarith
  let A' := A * (4 : ℝ) ^ a
  let M := 8 * (8 * A' / σ ^ (1 + a) + D)
  have hA' : 0 < A' := mul_pos hA (Real.rpow_pos_of_pos (by norm_num) _)
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨γ, M, hγ, hγ1, hM, ?_⟩
  intro ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hAop hAA hloP hhiP hF hF1 hzero z hz hzν h hh hh8
  have hψ3 : ContDiff ℝ 3 ψ := hψ.of_le (by norm_num)
  have heqg (x) (hx : x ∈ openHalfBall ν) :
      (fun y => Rp.Moore.mooreDet (n + 1) (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ y)) =ᶠ[𝓝 (G x)] F := by
    have hxc : x ∈ closedHalfBall ν := ⟨hx.1.le, hx.2.le⟩
    have hrx : r (G x) < 0 := by rw [hrG x hxc]; nlinarith [mul_pos hc hx.2]
    have hopen : IsOpen (U ∩ {y | r y < 0}) := hU.inter (isOpen_lt hr.continuous continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hGU x hxc, hrx⟩] with y hy
    exact heq y hy
  have hex := hexp ν hν hinv ψ F hψ3 hψ1 hψ2 hAop hAA hloP hhiP hF hF1 heqg hzero
  have hi := hint ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2
  have hw : ContDiff ℝ 3 (fun y => ψ (G y) - B (G y)) := (hψ3.comp hG).sub (hB.comp hG)
  let x := z + h • ν
  have hheight : inner ℝ ν x = h := by
    have hvv : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
    dsimp [x]
    rw [inner_add_right, hzν, real_inner_smul_right, hvv]
    ring
  have hxnorm : ‖x‖ ≤ 1 / 4 := by
    have ht := norm_add_le z (h • ν)
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_pos hh] at ht
    exact ht.trans (by linarith)
  have hrem := flat_hessian_approach_remainder hw hν (by linarith) hzν
    (fun y hy hyv => sub_eq_zero.mpr (hzero y (by linarith) hyv))
    hh (by linarith) hσ hσ1 hA'.le hD.le ha hb
    (fun e he hνe y hy hyν => by
      have he' := hex e he hνe z (by linarith) hzν (4 * h) (by positivity) (by linarith) y
        (by linarith) hyν
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hh.le] at he'
      exact he'.trans_eq (by dsimp [A']; ring))
    (fun y hy => by
      have hy' : y ∈ closedBall x (σ * inner ℝ ν x / 2) := by simpa only [hheight] using hy
      simpa only [hheight] using hi x hxnorm (by rwa [hheight]) y hy')
  dsimp only
  convert hrem using 1 ; dsimp [γ, M] ; ring
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter Metric InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Topology Matrix ComplexOrder
theorem log_equation_full_boundary_approach {n : ℕ}
    {r B : Rp.Dir.CoordinateSpace (n + 1) 4 → ℝ}
    {P G : Rp.Dir.CoordinateSpace (n + 1) 4 → Rp.Dir.CoordinateSpace (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (hB : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {ν : Rp.Dir.CoordinateSpace (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (Rp.Dir.CoordinateSpace (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ closedHalfBall ν, G x ∈ U)
    {c lam L L₁ L₂ V lamp Lp : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V) (hlamp : 0 < lamp) (hLp : 0 < Lp)
    (hrG : ∀ x ∈ closedHalfBall ν, r (G x) = -c * inner ℝ ν x)
    (hinv : ∀ x ∈ closedHalfBall ν, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hP1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ P (G x)‖ ≤ V)
    (hG1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ G x‖ ≤ V)
    (hG2 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ V)
    (hG3 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ V) :
    ∃ γ M : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < M ∧
      ∀ (ψ F : Rp.Dir.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ → Continuous F →
      (∀ x ∈ U ∩ {y | r y < 0}, (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, Rp.Moore.mooreDet (n + 1) (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ Rp.Dir.logPrincipalSymbol (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) v ∧
        Rp.Dir.logPrincipalSymbol (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G x))).PosDef) →
      (∀ x ∈ closedHalfBall ν, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G x)) w)) →
      (∀ x ∈ closedHalfBall ν, ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G x))‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖pullbackEllipticOperator (fderiv ℝ P (G x))
        (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G x)))‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ∀ w, lamp * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G x))
          (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G x))) w)) →
      (∀ x ∈ closedHalfBall ν, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G x))
          (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G x))) w) ≤ Lp * ‖w‖ ^ 2) →
      (∀ x ∈ closedHalfBall ν, DifferentiableAt ℝ F (G x)) →
      (∀ x ∈ closedHalfBall ν, F (G x) ≠ 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ F (G x)‖ / |F (G x)| ≤ V) →
      (∀ x, ‖x‖ ≤ 2 → inner ℝ ν x = 0 → ψ (G x) = B (G x)) →
      ∀ z, ‖z‖ ≤ 1 / 8 → inner ℝ ν z = 0 →
      ∀ h : ℝ, 0 < h → h ≤ 1 / 8 →
      ‖fderiv ℝ (gradient ψ) (G (z + h • ν)) - fderiv ℝ (gradient ψ) (G z)‖ ≤ M * h ^ γ := by
  obtain ⟨γ, M, hγ, hγ1, hM, hnon⟩ := log_equation_nonnormal_boundary_approach
    hr hB hG hP hν hU hGU hc hlam hL hL₁ hL₂ hV hlamp hLp hrG hinv hG1 hG2 hG3
  have hS : IsCompact (closedHalfBall ν) := by
    have he : closedHalfBall ν = closedBall 0 1 ∩ {x | 0 ≤ inner ℝ ν x} := by
      ext x; simp [closedHalfBall, mem_closedBall, dist_zero_right]
    rw [he]
    exact (isCompact_closedBall 0 1).inter_right
      (isClosed_le continuous_const (continuous_const.inner continuous_id))
  obtain ⟨K, hK, hback⟩ := exists_compact_hessian_lipschitz
    (B := fun y => B (G y)) (hB.comp hG) hS (convex_closedHalfBall ν)
  let R := 3 * V ^ 5 + V ^ 4 + V ^ 2 * (M + K)
  let C := V ^ 2 * ((V ^ 2 + Module.finrank ℝ (Rp.Dir.CoordinateSpace (n + 1) 4) * V * R) /
    (lam / V ^ 2)) + R
  have hR : 0 < R := by dsimp [R]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨γ, C, hγ, hγ1, hC, ?_⟩
  intro ψ F hψ hFc hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hposS hloS hAop hAA hloP hhiP hF hFne hF1 hzero z hz hzν h hh hh8
  have hψ2c : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hrem := hnon ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hAop hAA hloP hhiP
    (fun y hy => hF y ⟨hy.1.le, hy.2.le⟩)
    (fun y hy => hF1 y ⟨hy.1.le, hy.2.le⟩) hzero z hz hzν h hh hh8
  let x := z + h • ν
  have hheight : inner ℝ ν x = h := by
    have hvv : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
    dsimp [x]
    rw [inner_add_right, hzν, real_inner_smul_right, hvv]
    ring
  have hxnorm : ‖x‖ ≤ 1 / 4 := by
    have ht := norm_add_le z (h • ν)
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_pos hh] at ht
    exact ht.trans (by linarith)
  have hxc : x ∈ closedHalfBall ν := ⟨by linarith, by rw [hheight]; exact hh.le⟩
  have hzc : z ∈ closedHalfBall ν := ⟨by linarith, hzν.ge⟩
  have hxopen : x ∈ openHalfBall ν := ⟨by linarith, by rwa [hheight]⟩
  have hdist : ‖x - z‖ = h := by
    dsimp [x]
    rw [add_sub_cancel_left, norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_pos hh]
  have hpde (y) (hy : y ∈ openHalfBall ν) :
      Rp.Moore.mooreDet (n + 1) (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G y)) = F (G y) := by
    have hyc : y ∈ closedHalfBall ν := ⟨hy.1.le, hy.2.le⟩
    apply heq (G y) ⟨hGU y hyc, ?_⟩
    change r (G y) < 0
    rw [hrG y hyc]
    nlinarith [mul_pos hc hy.2]
  have heqz := moore_equation_chart_boundary hψ2c hFc hG.continuous hν (by linarith) hzν hpde
  have hlogxz : |Real.log (Rp.Moore.mooreDet (n + 1) (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G x))) -
      Real.log (Rp.Moore.mooreDet (n + 1) (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G z)))| ≤ V ^ 2 * ‖x - z‖ := by
    rw [hpde x hxopen, heqz]
    have ht := log_density_chart_lipschitz (convex_closedHalfBall ν) hF
      (fun y _ => hG.differentiable (by norm_num) y) hFne hV.le hV.le hF1 hG1 hxc hzc
    convert ht using 1 ; ring
  have hinverses := chart_jacobians_inverse (hP.differentiable (by norm_num) (G x))
    (hG.differentiable (by norm_num) x) (hinv x hxc)
  have hrank : ∃ t : ℝ,
      ‖(fderiv ℝ (gradient (fun y => ψ (G y) - B (G y))) x -
        fderiv ℝ (gradient (fun y => ψ (G y) - B (G y))) z) -
          t • rankOne ℝ ν ν‖ ≤ M * h ^ γ := by
    exact ⟨_, hrem⟩
  exact chart_hessian_approach_from_remainder hψ2c (hB.of_le (by norm_num)) hG
    hν hV hlam hγ1.le hM.le hK.le (sq_nonneg V) hxc hzc hh (by linarith) hdist.le
    hψ1 hψ2 hG1 hG2 hG3 (fderiv ℝ P (G x)) (hP1 x hxc)
    hinverses.2 hinverses.1 hrank (hback x hxc z hzc) (hposS x hxc) (hposS z hzc)
    (hloS x hxc) (hloS z hzc) (hAop x hxc) (hAop z hzc) hlogxz
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter Metric InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Topology Matrix ComplexOrder
theorem log_equation_closed_chart_holder {n : ℕ}
    {r B : Rp.Dir.CoordinateSpace (n + 1) 4 → ℝ}
    {P G : Rp.Dir.CoordinateSpace (n + 1) 4 → Rp.Dir.CoordinateSpace (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (hB : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {ν : Rp.Dir.CoordinateSpace (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (Rp.Dir.CoordinateSpace (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ closedHalfBall ν, G x ∈ U)
    {c lam L L₁ L₂ V lamp Lp : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V) (hlamp : 0 < lamp) (hLp : 0 < Lp)
    (hrG : ∀ x ∈ closedHalfBall ν, r (G x) = -c * inner ℝ ν x)
    (hinv : ∀ x ∈ closedHalfBall ν, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hP1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ P (G x)‖ ≤ V)
    (hG1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ G x‖ ≤ V)
    (hG2 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ V)
    (hG3 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ V) :
    ∃ γ M : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < M ∧
      ∀ (ψ F : Rp.Dir.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ → Continuous F →
      (∀ x ∈ U ∩ {y | r y < 0}, (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, Rp.Moore.mooreDet (n + 1) (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ Rp.Dir.logPrincipalSymbol (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) v ∧
        Rp.Dir.logPrincipalSymbol (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G x))).PosDef) →
      (∀ x ∈ closedHalfBall ν, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G x)) w)) →
      (∀ x ∈ closedHalfBall ν, ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G x))‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖pullbackEllipticOperator (fderiv ℝ P (G x))
        (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G x)))‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ∀ w, lamp * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G x))
          (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G x))) w)) →
      (∀ x ∈ closedHalfBall ν, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G x))
          (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G x))) w) ≤ Lp * ‖w‖ ^ 2) →
      (∀ x ∈ closedHalfBall ν, DifferentiableAt ℝ F (G x)) →
      (∀ x ∈ closedHalfBall ν, F (G x) ≠ 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ F (G x)‖ / |F (G x)| ≤ V) →
      (∀ x, ‖x‖ ≤ 2 → inner ℝ ν x = 0 → ψ (G x) = B (G x)) →
      ∀ x y, ‖x‖ ≤ 1 / 8 → ‖y‖ ≤ 1 / 8 → 0 ≤ inner ℝ ν x →
        0 ≤ inner ℝ ν y →
        ‖fderiv ℝ (gradient ψ) (G x) - fderiv ℝ (gradient ψ) (G y)‖ ≤
          M * ‖x - y‖ ^ γ := by
  obtain ⟨a, A, ha, ha1, hA, happ⟩ := log_equation_full_boundary_approach
    hr hB hG hP hν hU hGU hc hlam hL hL₁ hL₂ hV hlamp hLp hrG hinv hP1 hG1 hG2 hG3
  obtain ⟨κ, b, Cint, hκ, hκ1, hb, hb1, hCint, hint⟩ :=
    log_equation_chart_physical_interior_oscillation
      hr hB hG hν hU hGU hc hlam hL hL₁ hL₂ hV hrG hG1 hG2 hG3
  obtain ⟨d, Ctrace, hd, hd1, hCtrace, htrace⟩ :=
    log_equation_boundary_chart_holder hlamp hLp hlam hV P G B hP hG hB
  obtain ⟨γ, D, hγ, hγ1, hD, hglue⟩ :=
    exists_flat_boundary_holder_constant
      (Y := Rp.Dir.CoordinateSpace (n + 1) 4 →L[ℝ] Rp.Dir.CoordinateSpace (n + 1) 4)
      hν ha hb hb1 hd hκ hA.le hCint.le hCtrace.le hV.le
  refine ⟨γ, D, hγ, hγ1, hD, ?_⟩
  intro ψ F hψ hFc hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hposS hloS hAop hAA hloP hhiP hF hFne hF1 hzero
  have heqg (x) (hx : x ∈ openHalfBall ν) :
      (fun y => Rp.Moore.mooreDet (n + 1) (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ y)) =ᶠ[𝓝 (G x)] F := by
    have hxc : x ∈ closedHalfBall ν := ⟨hx.1.le, hx.2.le⟩
    have hrx : r (G x) < 0 := by rw [hrG x hxc]; nlinarith [mul_pos hc hx.2]
    have hopen : IsOpen (U ∩ {y | r y < 0}) := hU.inter (isOpen_lt hr.continuous continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hGU x hxc, hrx⟩] with y hy
    exact heq y hy
  exact hglue (fun x => fderiv ℝ (gradient ψ) (G x)) hψ2
    (happ ψ F hψ hFc hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hposS hloS
      hAop hAA hloP hhiP hF hFne hF1 hzero)
    (htrace ν hν hinv hP1 hG1 hG2 hG3 ψ F (hψ.of_le (by norm_num)) hFc
      hψ1 hψ2 hposS hAop hAA hloS hloP hhiP hF hFne hF1 heqg hzero)
    (hint ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2)
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter Metric InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Topology Matrix ComplexOrder
theorem log_equation_closed_fixed_chart_holder {n : ℕ}
    {r B : Rp.Dir.CoordinateSpace (n + 1) 4 → ℝ}
    {P G : Rp.Dir.CoordinateSpace (n + 1) 4 → Rp.Dir.CoordinateSpace (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (hB : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {ν : Rp.Dir.CoordinateSpace (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (Rp.Dir.CoordinateSpace (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ closedHalfBall ν, G x ∈ U)
    {c lam L L₁ L₂ V C0 : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V) (hC0 : 0 < C0)
    (hrG : ∀ x ∈ closedHalfBall ν, r (G x) = -c * inner ℝ ν x)
    (hinv : ∀ x ∈ closedHalfBall ν, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hP1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ P (G x)‖ ≤ C0)
    (hG1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ G x‖ ≤ C0)
    (hG2 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ C0)
    (hG3 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ C0) :
    ∃ γ M : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < M ∧
      ∀ (ψ F : Rp.Dir.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ → Continuous F →
      (∀ x ∈ U ∩ {y | r y < 0}, (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, Rp.Moore.mooreDet (n + 1) (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ Rp.Dir.logPrincipalSymbol (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) v ∧
        Rp.Dir.logPrincipalSymbol (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G x))).PosDef) →
      (∀ x ∈ closedHalfBall ν, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G x)) w)) →
      (∀ x ∈ closedHalfBall ν, ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G x))‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, DifferentiableAt ℝ F (G x)) →
      (∀ x ∈ closedHalfBall ν, F (G x) ≠ 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ F (G x)‖ / |F (G x)| ≤ V) →
      (∀ x, ‖x‖ ≤ 2 → inner ℝ ν x = 0 → ψ (G x) = B (G x)) →
      ∀ x y, ‖x‖ ≤ 1 / 8 → ‖y‖ ≤ 1 / 8 → 0 ≤ inner ℝ ν x →
        0 ≤ inner ℝ ν y →
        ‖fderiv ℝ (gradient ψ) (G x) - fderiv ℝ (gradient ψ) (G y)‖ ≤
          M * ‖x - y‖ ^ γ := by
  let W := V + C0 + C0 ^ 2 * V + 1
  have hW : 0 < W := by dsimp [W]; positivity
  have hCV : 0 ≤ C0 ^ 2 * V := mul_nonneg (sq_nonneg C0) hV.le
  have hVW : V ≤ W := by dsimp [W]; linarith
  have hCW : C0 ≤ W := by dsimp [W]; linarith
  have hC2W : C0 ^ 2 * V ≤ W := by dsimp [W]; linarith
  obtain ⟨γ, D, hγ, hγ1, hD, hholder⟩ := log_equation_closed_chart_holder
    hr hB hG hP hν hU hGU hc hlam hL hL₁ hL₂ hW
    (div_pos hlam (sq_pos_of_pos hC0)) (mul_pos hV (sq_pos_of_pos hC0))
    hrG hinv (fun x hx => (hP1 x hx).trans hCW)
    (fun x hx => (hG1 x hx).trans hCW)
    (fun x hx => (hG2 x hx).trans hCW)
    (fun x hx => (hG3 x hx).trans hCW)
  refine ⟨γ, D, hγ, hγ1, hD, ?_⟩
  intro ψ F hψ hFc hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hposS hloS hAop hF hFne hF1 hzero
  have hupper (z) (hz : z ∈ closedHalfBall ν) (w : Rp.Dir.CoordinateSpace (n + 1) 4) :
      inner ℝ w (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G z)) w) ≤ V * ‖w‖ ^ 2 := by
    apply (real_inner_le_norm _ _).trans
    have hh := (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G z))).le_opNorm w
    have hh' := hh.trans (mul_le_mul_of_nonneg_right (hAop z hz) (norm_nonneg w))
    nlinarith [mul_le_mul_of_nonneg_left hh' (norm_nonneg w)]
  have hb (z) (hz : z ∈ closedHalfBall ν) := pullbackEllipticOperator_bounds_of_inverse
    (fderiv ℝ P (G z)) (fderiv ℝ G z) (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G z)))
    hC0 hlam.le hV.le
    (chart_jacobians_inverse (hP.differentiable (by norm_num) (G z))
      (hG.differentiable (by norm_num) z) (hinv z hz)).1
    (hP1 z hz) (hG1 z hz) (hloS z hz) (hupper z hz)
  have hAA (z) (hz : z ∈ closedHalfBall ν) :
      ‖pullbackEllipticOperator (fderiv ℝ P (G z))
        (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ (G z)))‖ ≤ W := by
    apply (pullbackEllipticOperator_norm_bound _ _).trans
    apply le_trans _ hC2W
    exact mul_le_mul (by nlinarith [norm_nonneg (fderiv ℝ P (G z)), hP1 z hz])
      (hAop z hz) (norm_nonneg _) (sq_nonneg C0)
  exact hholder ψ F hψ hFc hpos heq hell
    (fun x hx => (hnorm x hx).trans hVW) hlog hlog₂
    (fun x hx => (hψ1 x hx).trans hVW) (fun x hx => (hψ2 x hx).trans hVW) hposS hloS
    (fun x hx => (hAop x hx).trans hVW) hAA (fun x hx w => (hb x hx w).1)
    (fun x hx w => (hb x hx w).2) hF hFne (fun x hx => (hF1 x hx).trans hVW) hzero
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Filter InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Topology Matrix ComplexOrder
theorem closed_hessian_holder_near_regular_level {n : ℕ}
    {r B : Rp.Dir.CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r) (hB : ContDiff ℝ 3 B)
    (x : Rp.Dir.CoordinateSpace (n + 1) 4) (hrx : r x = 0) (hreg : fderiv ℝ r x ≠ 0)
    {U : Set (Rp.Dir.CoordinateSpace (n + 1) 4)} (hU : IsOpen U) (hxU : x ∈ U)
    {lam V L₁ L₂ : ℝ} (hlam : 0 < lam) (hV : 0 < V) (hLV : lam ≤ V)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    ∃ ρ α C : ℝ, 0 < ρ ∧ 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ (u f : Rp.Dir.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 u → Continuous f →
      (∀ y ∈ U, r y ≤ 0 → ‖fderiv ℝ u y‖ ≤ V) →
      (∀ y ∈ U, r y ≤ 0 → ‖fderiv ℝ (gradient u) y‖ ≤ V) →
      (∀ y ∈ U, r y ≤ 0 → (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y)).PosDef) →
      (∀ y ∈ U, r y ≤ 0 → ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y)‖ ≤ V) →
      (∀ y ∈ U, r y ≤ 0 → ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y) w)) →
      (∀ y ∈ U, r y ≤ 0 → DifferentiableAt ℝ f y) →
      (∀ y ∈ U, r y ≤ 0 → f y ≠ 0) →
      (∀ y ∈ U, r y ≤ 0 → ‖fderiv ℝ f y‖ / |f y| ≤ V) →
      (∀ y ∈ U, r y < 0 → Rp.Moore.mooreDet (n + 1) (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y) = f y) →
      (∀ y ∈ U ∩ {z | r z < 0}, ∀ z ∈ U ∩ {z | r z < 0},
        |Real.log (f y) - Real.log (f z)| ≤ L₁ * dist y z) →
      (∀ y ∈ U ∩ {z | r z < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ => Real.log (f (y + t • v)))) 0) →
      (∀ y ∈ U, r y = 0 → u y = B y) →
      ∀ y ∈ Metric.closedBall x ρ, r y ≤ 0 →
      ∀ y' ∈ Metric.closedBall x ρ, r y' ≤ 0 →
        ‖fderiv ℝ (gradient u) y - fderiv ℝ (gradient u) y'‖ ≤ C * ‖y - y'‖ ^ α := by
  obtain ⟨v, c, C0, G, P, hv, hc, hC0, hG, hP, hG0, hchart⟩ :=
    exists_bounded_normalized_chart hr x hreg hU hxU
  have hC0p : 0 < C0 := lt_of_lt_of_le zero_lt_one hC0
  have hmem (z) (hz : z ∈ closedHalfBall v) : z ∈ Metric.closedBall (0 : Rp.Dir.CoordinateSpace (n + 1) 4) 2 := by
    have hh : ‖z‖ ≤ 2 := by linarith [hz.1]
    simpa using hh
  have hinv (z) (hz : z ∈ closedHalfBall v) := (hchart z (hmem z hz)).2.1
  have hrG (z) (hz : z ∈ closedHalfBall v) : r (G z) = -c * inner ℝ v z := by
    simpa only [hrx, sub_zero] using (hchart z (hmem z hz)).2.2.1
  obtain ⟨α, Cb, hα, hα1, hCb, hholder⟩ := log_equation_closed_fixed_chart_holder
    (hr.of_le (by norm_num)) hB hG hP hv hU
    (fun z hz => (hchart z (hmem z hz)).1)
    hc hlam hLV hL₁ hL₂ hV hC0p hrG hinv
    (fun z hz => (hchart z (hmem z hz)).2.2.2.2.2.2)
    (fun z hz => (hchart z (hmem z hz)).2.2.2.1)
    (fun z hz => (hchart z (hmem z hz)).2.2.2.2.1)
    (fun z hz => (hchart z (hmem z hz)).2.2.2.2.2.1)
  obtain ⟨ρ, Lp, hρ, hLp, hcover, hLip⟩ := exists_chart_coverage hP hG hG0
    ((hchart 0 (by simp)).2.1)
  refine ⟨ρ, α, Cb * Lp ^ α, hρ, hα, hα1, mul_pos hCb (Real.rpow_pos_of_pos hLp _), ?_⟩
  intro u f hu hf hDu hD2u hpos hA hlo hdf hfne hf1 heq hlog hlog₂ hzero
  have hactive (z) (hz : z ∈ closedHalfBall v) : G z ∈ U ∧ r (G z) ≤ 0 := by
    have hh := hchart z (hmem z hz)
    refine ⟨hh.1, ?_⟩
    have hl := hh.2.2.1
    rw [hrx, sub_zero] at hl
    rw [hl]
    nlinarith [hz.2]
  have hgz (z) (hz : ‖z‖ ≤ 2) (hvz : inner ℝ v z = 0) : u (G z) = B (G z) := by
    have hh := hchart z (by simpa using hz)
    apply hzero (G z) hh.1
    have hl := hh.2.2.1
    simpa [hrx, hvz] using hl
  have hupper (y) (hy : y ∈ U) (hry : r y ≤ 0) (w : Rp.Dir.CoordinateSpace (n + 1) 4) :
      inner ℝ w (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y) w) ≤ V * ‖w‖ ^ 2 := by
    apply (real_inner_le_norm _ _).trans
    have hh := (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots u y)).le_opNorm w
    have hh' := hh.trans (mul_le_mul_of_nonneg_right (hA y hy hry) (norm_nonneg w))
    nlinarith [mul_le_mul_of_nonneg_left hh' (norm_nonneg w)]
  have hest := hholder u f hu hf
    (fun y hy => hpos y hy.1 hy.2.le)
    (fun y hy => heq y hy.1 hy.2)
    (fun y hy w => by
      rw [← Rp.Dir.logRealOperator_symbol]
      exact ⟨hlo y hy.1 hy.2.le w, hupper y hy.1 hy.2.le w⟩)
    (fun y hy => by
      simpa only [norm_fderiv_gradient (hu.of_le (by norm_num))] using hD2u y hy.1 hy.2.le)
    hlog hlog₂
    (fun z hz => hDu _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hD2u _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hpos _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hlo _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hA _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hdf _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hfne _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hf1 _ (hactive z hz).1 (hactive z hz).2) hgz
  intro y hy hry y' hy' hry'
  have hcy := hcover y hy
  have hcy' := hcover y' hy'
  have hflat (a) (ha : a ∈ Metric.closedBall x ρ) (hra : r a ≤ 0) : 0 ≤ inner ℝ v (P a) := by
    have hca := hcover a ha
    have hh := (hchart (P a) (by have := hca.2; simpa using (show ‖P a‖ ≤ 2 by linarith))).2.2.1
    rw [hca.1, hrx, sub_zero] at hh
    nlinarith
  have hh := hest (P y) (P y') hcy.2 hcy'.2 (hflat y hy hry) (hflat y' hy' hry')
  rw [hcy.1, hcy'.1] at hh
  calc
    _ ≤ Cb * ‖P y - P y'‖ ^ α := hh
    _ ≤ Cb * (Lp * ‖y - y'‖) ^ α := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hLip y hy y' hy') hα.le) hCb.le
    _ = (Cb * Lp ^ α) * ‖y - y'‖ ^ α := by rw [Real.mul_rpow hLp.le (norm_nonneg _)]; ring
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Metric
theorem compact_family_holder_of_local
    {X V P : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V]
    {K : Set X} (hK : IsCompact K) (F : P → X → V)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ p x, x ∈ K → ‖F p x‖ ≤ M)
    (hlocal : ∀ x ∈ K, ∃ r a C : ℝ,
      0 < r ∧ 0 < a ∧ a < 1 ∧ 0 < C ∧
      ∀ p y, y ∈ K → dist y x ≤ r → ∀ z, z ∈ K → dist z x ≤ r →
        ‖F p y - F p z‖ ≤ C * dist y z ^ a) :
    ∃ a C : ℝ, 0 < a ∧ a < 1 ∧ 0 < C ∧
      ∀ p y, y ∈ K → ∀ z, z ∈ K → ‖F p y - F p z‖ ≤ C * dist y z ^ a := by
  classical
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · subst K
    exact ⟨1 / 2, 1, by norm_num, by norm_num, by norm_num, by simp⟩
  choose r a C hr ha ha1 hC hloc using fun x : K => hlocal x x.property
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball (x : X) (r x / 2))
    (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, by simpa using half_pos (hr ⟨x, hx⟩)⟩)
  have htn : t.Nonempty := by
    obtain ⟨x, hx⟩ := hKn
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨i, hi⟩
  let α := min (1 / 2 : ℝ) (t.inf' htn a)
  let δ := min (1 : ℝ) (t.inf' htn (fun i => r i / 2))
  let C₀ := t.sup' htn C
  have hα : 0 < α := lt_min (by norm_num) ((Finset.lt_inf'_iff htn).2 (fun i _ => ha i))
  have hα1 : α < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ : 0 < δ := lt_min zero_lt_one ((Finset.lt_inf'_iff htn).2 (fun i _ => half_pos (hr i)))
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ _
  have hC₀ : 0 < C₀ := by
    obtain ⟨i, hi⟩ := htn
    exact lt_of_lt_of_le (hC i) (Finset.le_sup' C hi)
  have hterm : 0 ≤ 2 * M / δ ^ α := div_nonneg (by positivity) hδα.le
  refine ⟨α, C₀ + 2 * M / δ ^ α + 1, hα, hα1, by positivity, ?_⟩
  intro p y hy z hz
  have hdist : 0 ≤ dist y z := dist_nonneg
  by_cases hclose : dist y z < δ
  · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (ht hy)
    have hδi : δ ≤ r i / 2 := (min_le_right _ _).trans (Finset.inf'_le _ hi)
    have hyi' : dist y (i : X) < r i / 2 := hyi
    have hzi : dist z (i : X) ≤ r i := by
      have ht' := dist_triangle z y (i : X)
      rw [dist_comm z y] at ht'
      linarith
    have hh := hloc i p y hy (by linarith) z hz hzi
    have hαi : α ≤ a i := (min_le_right _ _).trans (Finset.inf'_le _ hi)
    have hd1 : dist y z ≤ 1 := hclose.le.trans (min_le_left _ _)
    have hp : dist y z ^ a i ≤ dist y z ^ α := by
      exact Real.rpow_le_rpow_of_exponent_ge' hdist hd1 hα.le hαi
    calc
      ‖F p y - F p z‖ ≤ C i * dist y z ^ a i := hh
      _ ≤ C₀ * dist y z ^ α := mul_le_mul (Finset.le_sup' C hi) hp
        (Real.rpow_nonneg hdist _) hC₀.le
      _ ≤ (C₀ + 2 * M / δ ^ α + 1) * dist y z ^ α := by
        gcongr
        linarith
  · have hfar : δ ≤ dist y z := le_of_not_gt hclose
    have hp : δ ^ α ≤ dist y z ^ α := Real.rpow_le_rpow hδ.le hfar hα.le
    calc
      ‖F p y - F p z‖ ≤ ‖F p y‖ + ‖F p z‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hbound p y hy, hbound p z hz]
      _ = (2 * M / δ ^ α) * δ ^ α := by field_simp
      _ ≤ (2 * M / δ ^ α) * dist y z ^ α := mul_le_mul_of_nonneg_left hp hterm
      _ ≤ (C₀ + 2 * M / δ ^ α + 1) * dist y z ^ α := by
        gcongr
        linarith
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set Metric InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Matrix ComplexOrder
theorem interior_hessian_holder_near_point {n : ℕ}
    {Ω : Set (Rp.Dir.CoordinateSpace (n + 1) 4)} (hΩ : IsOpen Ω)
    (x : Rp.Dir.CoordinateSpace (n + 1) 4) (hx : x ∈ Ω)
    {lam L L₁ L₂ V : ℝ} (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 ≤ V) :
    ∃ ρ a C : ℝ, 0 < ρ ∧ 0 < a ∧ a < 1 ∧ 0 < C ∧
      ∀ ψ F : Rp.Dir.CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 4 ψ →
      (∀ y ∈ Ω, (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ y)).PosDef) →
      (∀ y ∈ Ω, Rp.Moore.mooreDet (n + 1) (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ y) = F y) →
      (∀ y ∈ Ω, ∀ v, lam * ‖v‖ ^ 2 ≤ Rp.Dir.logPrincipalSymbol (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ y) v ∧
        Rp.Dir.logPrincipalSymbol (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ y) v ≤ L * ‖v‖ ^ 2) →
      (∀ y ∈ Ω, ‖fderiv ℝ (gradient ψ) y‖ ≤ V) →
      (∀ y ∈ Ω, ∀ z ∈ Ω, |Real.log (F y) - Real.log (F z)| ≤ L₁ * dist y z) →
      (∀ y ∈ Ω, ∀ v, -L₂ * ‖v‖ ^ 2 ≤
        deriv (deriv (fun t : ℝ => Real.log (F (y + t • v)))) 0) →
      ∀ y ∈ closedBall x ρ, ∀ z ∈ closedBall x ρ,
        ‖fderiv ℝ (gradient ψ) y - fderiv ℝ (gradient ψ) z‖ ≤ C * dist y z ^ a := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx)
  obtain ⟨a, C, ha, ha1, hC, hholder⟩ := Rp.Dir.log_equation_uniform_interior_ball
    hlam hL hL₁ hL₂ hV (half_pos hε)
  refine ⟨ε / 8, a, C, by positivity, ha, ha1, hC, ?_⟩
  intro ψ F hψ hpos heq hell hnorm hlog hlog₂ y hy z hz
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  by_cases hyz : y = z
  · subst z
    simp [Real.zero_rpow ha.ne']
  have hd : 0 < dist y z := dist_pos.mpr hyz
  have hdist : dist y z ≤ ε / 2 := by
    have ht := dist_triangle y x z
    have hy' : dist y x ≤ ε / 8 := hy
    have hz' : dist z x ≤ ε / 8 := hz
    rw [dist_comm x z] at ht
    linarith
  have hsub : closedBall y (ε / 2) ⊆ Ω := by
    intro w hw
    apply hball
    have hw' : dist w y ≤ ε / 2 := hw
    have hy' : dist y x ≤ ε / 8 := hy
    have ht := dist_triangle w y x
    change dist w x < ε
    linarith
  have ht := hholder ψ F y hψ
    (fun w hw => hpos w (hsub hw)) (fun w hw => heq w (hsub hw))
    (fun w hw => hell w (hsub hw))
    (fun w hw => by simpa only [norm_fderiv_gradient hψ2] using hnorm w (hsub hw))
    (fun w hw v hv => hlog w (hsub hw) v (hsub hv))
    (fun w hw => hlog₂ w (hsub (ball_subset_closedBall hw)))
    (dist y z) hd hdist y (by simp [hd.le]) z (by simp [dist_comm])
  rwa [← norm_fderiv_gradient_sub hψ2] at ht
end Rp.Ell
end
end
section
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace Rp.Dir Rp.Quat Rp.Moore
open scoped Topology Matrix ComplexOrder
theorem closed_hessian_holder_on_compact {n : ℕ}
    {P : Type*} {r B : Rp.Dir.CoordinateSpace (n + 1) 4 → ℝ}
    (hr : ContDiff ℝ 3 r) (hB : ContDiff ℝ 3 B)
    {U K : Set (Rp.Dir.CoordinateSpace (n + 1) 4)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hKr : ∀ x ∈ K, r x ≤ 0)
    (hreg : ∀ x ∈ K, r x = 0 → fderiv ℝ r x ≠ 0)
    {lam V L₁ L₂ : ℝ} (hlam : 0 < lam) (hV : 0 < V) (hLV : lam ≤ V)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (u f : P → Rp.Dir.CoordinateSpace (n + 1) 4 → ℝ)
    (hu : ∀ p, ContDiff ℝ 4 (u p)) (hf : ∀ p, Continuous (f p))
    (hDu : ∀ p y, y ∈ U → r y ≤ 0 → ‖fderiv ℝ (u p) y‖ ≤ V)
    (hD2u : ∀ p y, y ∈ U → r y ≤ 0 → ‖fderiv ℝ (gradient (u p)) y‖ ≤ V)
    (hpos : ∀ p y, y ∈ U → r y ≤ 0 →
      (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u p) y)).PosDef)
    (hA : ∀ p y, y ∈ U → r y ≤ 0 →
      ‖Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u p) y)‖ ≤ V)
    (hlo : ∀ p y, y ∈ U → r y ≤ 0 → ∀ w,
      lam * ‖w‖ ^ 2 ≤ inner ℝ w (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u p) y) w))
    (hdf : ∀ p y, y ∈ U → r y ≤ 0 → DifferentiableAt ℝ (f p) y)
    (hfne : ∀ p y, y ∈ U → r y ≤ 0 → f p y ≠ 0)
    (hf1 : ∀ p y, y ∈ U → r y ≤ 0 → ‖fderiv ℝ (f p) y‖ / |f p y| ≤ V)
    (heq : ∀ p y, y ∈ U → r y < 0 →
      Rp.Moore.mooreDet (n + 1) (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u p) y) = f p y)
    (hlog : ∀ p y, y ∈ U ∩ {z | r z < 0} → ∀ z, z ∈ U ∩ {z | r z < 0} →
      |Real.log (f p y) - Real.log (f p z)| ≤ L₁ * dist y z)
    (hlog₂ : ∀ p y, y ∈ U ∩ {z | r z < 0} → ∀ v,
      -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ => Real.log (f p (y + t • v)))) 0)
    (hzero : ∀ p y, y ∈ U → r y = 0 → u p y = B y) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ p y, y ∈ K → ∀ z, z ∈ K →
        ‖fderiv ℝ (gradient (u p)) y - fderiv ℝ (gradient (u p)) z‖ ≤
          C * ‖y - z‖ ^ α := by
  have hell (p) (y) (hy : y ∈ U ∩ {z | r z < 0}) (w : Rp.Dir.CoordinateSpace (n + 1) 4) :
      lam * ‖w‖ ^ 2 ≤ Rp.Dir.logPrincipalSymbol (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u p) y) w ∧
      Rp.Dir.logPrincipalSymbol (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u p) y) w ≤ V * ‖w‖ ^ 2 := by
    rw [← Rp.Dir.logRealOperator_symbol]
    refine ⟨hlo p y hy.1 hy.2.le w, ?_⟩
    apply (real_inner_le_norm _ _).trans
    have hh := (Rp.Dir.logRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u p) y)).le_opNorm w
    have hh' := hh.trans (mul_le_mul_of_nonneg_right (hA p y hy.1 hy.2.le) (norm_nonneg w))
    nlinarith [mul_le_mul_of_nonneg_left hh' (norm_nonneg w)]
  obtain ⟨α, C, hα, hα1, hC, hh⟩ := compact_family_holder_of_local hK
    (fun p y => fderiv ℝ (gradient (u p)) y) hV.le
    (fun p y hy => hD2u p y (hKU hy) (hKr y hy)) (by
      intro x hx
      by_cases hrx : r x = 0
      · obtain ⟨ρ, α, C, hρ, hα, hα1, hC, hh⟩ :=
          closed_hessian_holder_near_regular_level hr hB x hrx (hreg x hx hrx)
            hU (hKU hx) hlam hV hLV hL₁ hL₂
        refine ⟨ρ, α, C, hρ, hα, hα1, hC, ?_⟩
        intro p y hy hxy z hz hxz
        simpa only [dist_eq_norm] using hh (u p) (f p) (hu p) (hf p)
          (hDu p) (hD2u p) (hpos p) (hA p) (hlo p) (hdf p) (hfne p) (hf1 p)
          (heq p) (hlog p) (hlog₂ p) (hzero p) y hxy (hKr y hy) z hxz (hKr z hz)
      · have hrx' : r x < 0 := lt_of_le_of_ne (hKr x hx) hrx
        obtain ⟨ρ, α, C, hρ, hα, hα1, hC, hh⟩ :=
          interior_hessian_holder_near_point
            (hU.inter (isOpen_lt hr.continuous continuous_const)) x ⟨hKU hx, hrx'⟩
            hlam hLV hL₁ hL₂ hV.le
        refine ⟨ρ, α, C, hρ, hα, hα1, hC, ?_⟩
        intro p y hy hxy z hz hxz
        exact hh (u p) (f p) (hu p)
          (fun y hy => hpos p y hy.1 hy.2.le)
          (fun y hy => heq p y hy.1 hy.2)
          (hell p) (fun y hy => hD2u p y hy.1 hy.2.le)
          (hlog p) (hlog₂ p) y hxy z hxz)
  exact ⟨α, C, hα, hα1, hC, fun p y hy z hz => by
    simpa only [dist_eq_norm] using hh p y hy z hz⟩
end Rp.Ell
end
end
section
open Set Module Metric InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem uniform_closed_holder_densityPath_lattice {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → Rp.Moore.mooreDet (n + 1) (quaternionHessian Rp.Quat.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef)
    {K' : Set (CoordinateSpace (n + 1) 4)} (hK' : IsCompact K')
    (hK'closed : K' ⊆ {x | r x ≤ 0}) :
    ∃ α D : ℝ, 0 < α ∧ α < 1 ∧ 0 < D ∧
      ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁, ∀ x ∈ K', ∀ y ∈ K',
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)) x -
          fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)) y‖ ≤ D * (dist x y) ^ α := by
  obtain ⟨A₀, G, hA₀, hG, hgrad⟩ := uniform_value_gradient_densityPath_lattice e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨M, hM, hhess⟩ := uniform_hessian_bound_densityPath_lattice e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨c, C, hc, hC, hell⟩ := uniform_ellipticity_densityPath_lattice e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨m, U₀, L, hm, hU₀, hL, hdata⟩ := densityPath_uniform_bounds_lattice e lat hK
    hr.continuous hrper hbounded hne hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨L₂, hL₂, hlog₂⟩ := densityPath_uniform_log_second_lattice e lat hK
    hr.continuous hrper hbounded hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨R, hR, hRK⟩ := exists_compact_norm_bound
    (continuous_id : Continuous (fun x : CoordinateSpace (n + 1) 4 ↦ x)) hK'
  let U := ball (0 : CoordinateSpace (n + 1) 4) (R + 1)
  let S := closedBall (0 : CoordinateSpace (n + 1) 4) (R + 1) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le hr.continuous continuous_const)
  have hKU : K' ⊆ U := by
    intro x hx
    change dist x 0 < R + 1
    rw [dist_zero_right]
    exact lt_of_le_of_lt (show ‖x‖ ≤ R from hRK x hx) (by linarith)
  have hUS : ∀ x ∈ U, r x ≤ 0 → x ∈ S := fun x hx hrx ↦ ⟨ball_subset_closedBall hx, hrx⟩
  obtain ⟨L₁, hL₁, hlog⟩ := densityPath_uniform_log_lipschitz_compact hS hF₀ hF₁
    (fun x hx ↦ hpos₀ x hx.2) (fun x hx ↦ hpos₁ x hx.2)
  let W := 1 + G + M + C + c + L / m
  have hLm : 0 ≤ L / m := div_nonneg hL.le hm.le
  have hW : 0 < W := by dsimp [W]; linarith
  have hGW : G ≤ W := by dsimp [W]; linarith
  have hMW : M ≤ W := by dsimp [W]; linarith
  have hCW : C ≤ W := by dsimp [W]; linarith
  have hcW : c ≤ W := by dsimp [W]; linarith
  have hLW : L / m ≤ W := by dsimp [W]; linarith
  let ψ := fun s : SmoothPathSolution e lat r B₀ F₀ F₁ ↦ fun x ↦ B₀ x + s.u x
  let f := fun s : SmoothPathSolution e lat r B₀ F₀ F₁ ↦ densityPath F₀ F₁ s.t
  have hψ (s) : ContDiff ℝ 4 (ψ s) := hB₀.add s.smooth
  have hψ₂ (s) : ContDiff ℝ 2 (ψ s) := (hψ s).of_le (by norm_num)
  have hfs (s) : ContDiff ℝ 2 (f s) := contDiff_densityPath hF₀ hF₁ s.t
  have hpc (s) : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots (ψ s) x)).PosDef :=
    quaternionHessian_posDef_on_regular_sublevel (hr.of_le (by norm_num)) hreg (hψ₂ s)
      (hfs s).continuous (fun x hx ↦ densityPath_pos (hpos₀ x hx) (hpos₁ x hx) s.parameter)
      s.positive s.equation
  have hsell (s : SmoothPathSolution e lat r B₀ F₀ F₁) (x) (hx : r x ≤ 0) :=
    hell s.t s.parameter s.u s.smooth s.periodic s.zero s.positive s.equation x hx
  obtain ⟨α, D, hα, hα1, hD, hholder⟩ := Rp.Ell.closed_hessian_holder_on_compact
    hr (hB₀.of_le (by norm_num)) (show IsOpen U from isOpen_ball) hK' hKU
    (fun x hx ↦ hK'closed hx) (fun x _ hx ↦ hreg x hx) hc hW hcW hL₁.le hL₂.le ψ f
    hψ (fun s ↦ (hfs s).continuous)
    (fun s x _ hx ↦ ((hgrad s.t s.parameter s.u s.smooth s.periodic s.zero s.positive
      s.equation x hx).2).trans hGW)
    (by
      intro s x _ hx
      rw [Rp.Ell.norm_fderiv_gradient (hψ₂ s)]
      exact (hhess s.t s.parameter s.u s.smooth s.periodic s.zero s.positive s.equation x hx).trans hMW)
    (fun s x _ hx ↦ hpc s x hx)
    (fun s x _ hx ↦ (logRealOperator_norm_le_of_symbol _ hc.le hC.le (hsell s x hx)).trans hCW)
    (by intro s x _ hx w; rw [logRealOperator_symbol]; exact (hsell s x hx w).1)
    (fun s x _ _ ↦ (hfs s).differentiable (by norm_num) x)
    (fun s x _ hx ↦ (densityPath_pos (hpos₀ x hx) (hpos₁ x hx) s.parameter).ne')
    (by
      intro s x _ hx
      have hd := hdata s.t s.parameter x hx
      have hp := densityPath_pos (hpos₀ x hx) (hpos₁ x hx) s.parameter
      change ‖fderiv ℝ (densityPath F₀ F₁ s.t) x‖ / |densityPath F₀ F₁ s.t x| ≤ W
      rw [abs_of_pos hp]
      exact (div_le_div₀ hL.le hd.2.2 hm hd.1).trans hLW)
    (fun s x _ hx ↦ s.equation x hx)
    (fun s x hx y hy ↦ hlog s.t s.parameter x (hUS x hx.1 hx.2.le) y (hUS y hy.1 hy.2.le))
    (fun s x hx w ↦ hlog₂ s.t s.parameter x hx.2.le w)
    (by intro s x _ hx; change B₀ x + s.u x = B₀ x; rw [s.zero x hx, add_zero])
  refine ⟨α, D, hα, hα1, hD, ?_⟩
  intro s x hx y hy
  have hh := hholder s x hx y hy
  rw [Rp.Ell.norm_fderiv_gradient_sub (hψ₂ s)] at hh
  simpa only [ψ, dist_eq_norm] using hh
end Rp.Dir
end
end
section
open Set Module Metric
open scoped Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem uniform_global_holder_densityPath_lattice {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → Rp.Moore.mooreDet (n + 1) (quaternionHessian Rp.Quat.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ α D : ℝ, 0 < α ∧ α < 1 ∧ 0 < D ∧
      ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁, ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)) x -
          fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)) y‖ ≤ D * (dist x y) ^ α := by
  let S := cthickening 1 (latticeSublevelCell e lat K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (isCompact_latticeSublevelCell e lat hK hr.continuous).cthickening.inter_right
      (isClosed_le hr.continuous continuous_const)
  obtain ⟨α, D, hα, hα1, hD, hholder⟩ := uniform_closed_holder_densityPath_lattice e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
    hS inter_subset_right
  obtain ⟨M, hM, hhess⟩ := uniform_hessian_bound_densityPath_lattice e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  refine ⟨α, D + 2 * M, hα, hα1, by positivity, ?_⟩
  exact lattice_holder_of_thickened_cell e lat hrper hbounded
    (fun s : SmoothPathSolution e lat r B₀ F₀ F₁ ↦ fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)))
    (fun s ↦ (hBper.add s.periodic).fderiv.fderiv) hα.le hD.le hM.le
    (fun s x hx ↦ hhess s.t s.parameter s.u s.smooth s.periodic s.zero s.positive s.equation x hx)
    hholder
end Rp.Dir
end
end
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore Rp.Hld
theorem uniform_banach_bound_densityPath_lattice {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → Rp.Moore.mooreDet (n + 1) (quaternionHessian Rp.Quat.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} :
    ∃ α N : ℝ, 0 < α ∧ α < 1 ∧ 0 < N ∧
      ∃ Φ : SmoothPathSolution e lat r B₀ F₀ F₁ → Rp.Hld.C2Holder (F := ℝ) hΩK α,
      ∀ s, ‖Φ s‖ ≤ N ∧
        (∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.value (Φ s) x = B₀ x + s.u x) ∧
        (∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.firstDerivative (Φ s) x =
          fderiv ℝ (fun z ↦ B₀ z + s.u z) x) ∧
        (∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.secondDerivative (Φ s) x =
          fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)) x) ∧
        LatticePeriodic e lat (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value (Φ s))) := by
  obtain ⟨α, H, hα, hα1, hH, hholder⟩ := uniform_global_holder_densityPath_lattice e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨A, B, hA, hB, hgrad⟩ := uniform_value_gradient_densityPath_lattice e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨M, hM, hhess⟩ := uniform_hessian_bound_densityPath_lattice e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  let N := 1 + A + B + M + H
  have hN : 0 < N := by dsimp [N]; linarith
  have hAN : A ≤ N := by dsimp [N]; linarith
  have hBN : B ≤ N := by dsimp [N]; linarith
  have hMN : M ≤ N := by dsimp [N]; linarith
  have hHN : H ≤ N := by dsimp [N]; linarith
  obtain ⟨Φ, hΦ⟩ := Rp.Hld.exists_uniform_C2Holder (isOpen_lt hr.continuous continuous_const)
    hΩK hα.le hN.le (fun s : SmoothPathSolution e lat r B₀ F₀ F₁ ↦ fun z ↦ B₀ z + s.u z)
    (fun s ↦ (hB₀.add s.smooth).of_le (by norm_num))
    (fun s x hx ↦ ((hgrad s.t s.parameter s.u s.smooth s.periodic s.zero s.positive
      s.equation x hx).1).trans hAN)
    (fun s x hx ↦ ((hgrad s.t s.parameter s.u s.smooth s.periodic s.zero s.positive
      s.equation x hx).2).trans hBN)
    (fun s x hx ↦ (hhess s.t s.parameter s.u s.smooth s.periodic s.zero s.positive
      s.equation x hx).trans hMN)
    (fun s x hx y hy ↦ (hholder s x hx y hy).trans
      (mul_le_mul_of_nonneg_right hHN (Real.rpow_nonneg dist_nonneg _)))
  refine ⟨α, N, hα, hα1, hN, Φ, ?_⟩
  intro s
  obtain ⟨hn, hv, hD, hD₂⟩ := hΦ s
  refine ⟨hn, hv, hD, hD₂, ?_⟩
  exact Rp.Hld.latticePeriodic_of_value_eq (hrper.comp (fun t ↦ t ≤ 0)) (Φ s)
    (fun z ↦ B₀ z + s.u z) (hBper.add s.periodic) hv
end Rp.Dir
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
theorem densityPath_uniform_gradient_holder_lattice [ProperSpace E]
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfp : Rp.Dir.LatticePeriodic e b f) (hgp : Rp.Dir.LatticePeriodic e b g)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ B > 0, ∀ t ∈ Icc (0:ℝ) 1,
      (∀ x, r x ≤ 0 → ‖fderiv ℝ (Rp.Dir.densityPath f g t) x‖ ≤ B) ∧
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖fderiv ℝ (Rp.Dir.densityPath f g t) x-fderiv ℝ (Rp.Dir.densityPath f g t) y‖ ≤ B*dist x y^α) := by
  obtain ⟨C,hC,hCn,hCh⟩ := Rp.Dir.periodic_smooth_jet_holder_bound e b hK hr hrp hbounded
    (fderiv ℝ f) (hf.fderiv_right (by norm_num)) hfp.fderiv hα hα1
  obtain ⟨D,hD,hDn,hDh⟩ := Rp.Dir.periodic_smooth_jet_holder_bound e b hK hr hrp hbounded
    (fderiv ℝ g) (hg.fderiv_right (by norm_num)) hgp.fderiv hα hα1
  refine ⟨C+D,add_pos hC hD,?_⟩
  intro t ht
  constructor
  · intro x hx
    rw [fderiv_densityPath f g (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))]
    exact norm_affine_segment_le_sum ht hC.le hD.le (hCn x hx) (hDn x hx)
  · intro x hx y hy
    rw [fderiv_densityPath f g (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)),
      fderiv_densityPath f g (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))]
    have heq : (1-t) • fderiv ℝ f x+t • fderiv ℝ g x-
        ((1-t) • fderiv ℝ f y+t • fderiv ℝ g y) =
        (1-t) • (fderiv ℝ f x-fderiv ℝ f y)+t • (fderiv ℝ g x-fderiv ℝ g y) := by module
    rw [heq]
    have hp := Real.rpow_nonneg (show 0 ≤ dist x y from dist_nonneg) α
    exact (norm_affine_segment_le_sum ht (mul_nonneg hC.le hp) (mul_nonneg hD.le hp)
      (hCh x hx y hy) (hDh x hx y hy)).trans_eq (by ring)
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
theorem nonempty_interiorThirdPathData
    (e : Rp.Dir.CoordinateSpace (n+1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : Rp.Dir.CoordinateSpace (n+1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : Rp.Dir.LatticePeriodic e lat r) (hBper : Rp.Dir.LatticePeriodic e lat B₀)
    (hp₀ : Rp.Dir.LatticePeriodic e lat F₀) (hp₁ : Rp.Dir.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → Rp.Moore.mooreDet (n+1) (Rp.Dir.quaternionHessian Rp.Quat.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots r x-r₀ •
        (1 : Matrix (Fin (n+1)) (Fin (n+1)) (Quaternion ℝ)))).PosSemidef)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} :
    Nonempty (InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) := by
  obtain ⟨α,R,hα,hα1,hR,Φ,hΦ⟩ := Rp.Dir.uniform_banach_bound_densityPath_lattice (hΩK := hΩK)
    e lat hK hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨c,C,hc,hC,hlog⟩ := Rp.Dir.uniform_ellipticity_densityPath_lattice e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨a,A,L,ha,hA,hL,hden⟩ := Rp.Dir.densityPath_uniform_bounds_lattice e lat hK
    hr.continuous hrper hbounded hne hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨B,hB,hgrad⟩ := densityPath_uniform_gradient_holder_lattice e lat hK
    hr.continuous hrper hbounded F₀ F₁ hF₀ hF₁ hp₀ hp₁ hα.le hα1.le
  refine ⟨{
    exponent := α, exponent_pos := hα, exponent_lt_one := hα1
    normBound := R, normBound_pos := hR
    lower := a*c, lower_pos := mul_pos ha hc
    upper := A*C, upper_nonneg := (mul_pos hA hC).le
    densityBound := B, densityBound_nonneg := hB.le
    jets := Φ
    jet_norm := fun s => (hΦ s).1
    jet_value := fun s => (hΦ s).2.1
    jet_first := fun s => (hΦ s).2.2.1
    jet_second := fun s => (hΦ s).2.2.2.1
    coefficient_bounds := ?_
    density_norm := fun t ht => (hgrad t ht).1
    density_holder := fun t ht => (hgrad t ht).2 }⟩
  intro s x hx v
  apply Rp.Dir.detRealOperator_elliptic_bounds _ (s.positive x hx) ha.le hc.le hC.le
  · rw [s.equation x hx]
    exact ⟨(hden s.t s.parameter x hx.le).1,(hden s.t s.parameter x hx.le).2.1⟩
  · exact hlog s.t s.parameter s.u s.smooth s.periodic s.zero s.positive s.equation x hx.le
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
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise RealInnerProductSpace
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem gradientMap_fourSlots_surjective {n : ℕ} :
    Function.Surjective (fun v : CoordinateSpace n 4 => Rp.Quat.gradientMap Rp.Quat.fourSlots v) := by
  intro z
  refine ⟨WithLp.toLp 2 (fun i : Fin n × Fin 4 =>
    ![(z i.1).re, (z i.1).imI, (z i.1).imJ, (z i.1).imK] i.2), ?_⟩
  funext i
  dsimp only
  rw [Rp.Quat.gradientMap_fourSlots]
  ext <;> rfl
theorem quaternionForm_one_gradient {n : ℕ} (v : CoordinateSpace n 4) :
    (quaternionForm (1 : Matrix (Fin n) (Fin n) Q) (Rp.Quat.gradientMap Rp.Quat.fourSlots v)).re =
      ‖v‖ ^ 2 := by
  rw [Rp.Moore.quaternionForm_eq_dotProduct, Matrix.one_mulVec]
  change (quaternionPairing (Rp.Quat.gradientMap Rp.Quat.fourSlots v) (Rp.Quat.gradientMap Rp.Quat.fourSlots v)).re = _
  rw [quaternionPairing_gradient_re, real_inner_self_eq_norm_sq]
theorem compact_positive_quaternion_shift
    {X : Type*} [TopologicalSpace X] {n : ℕ} (hn : 1 ≤ n)
    {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    (A : X → Matrix (Fin n) (Fin n) Q) (hA : Continuous A)
    (hpos : ∀ x ∈ K, (Rp.Moore.complexify (A x)).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K,
      (Rp.Moore.complexify (A x - c • (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef := by
  obtain ⟨c,hc,hlower⟩ := inversePrincipalSymbol_uniform_bound hn hK hne A hA hpos
  refine ⟨c,hc,fun x hx => ?_⟩
  have hH : (A x - c • (1 : Matrix (Fin n) (Fin n) Q)).IsHermitian :=
    (Rp.Moore.isHermitian_of_complexify (hpos x hx).isHermitian).sub
      (by
        change (c • (1 : Matrix (Fin n) (Fin n) Q))ᴴ = c • 1
        rw [Rp.Moore.quaternionMatrix_conjTranspose_real_smul, Matrix.conjTranspose_one])
  apply (Rp.Moore.complexify_posSemidef_iff hH).mpr
  intro z
  obtain ⟨v,rfl⟩ := gradientMap_fourSlots_surjective z
  have h := hlower x hx v
  rw [quaternionForm_sub, quaternionForm_smul_matrix]
  change 0 ≤ (quaternionForm (A x) (Rp.Quat.gradientMap Rp.Quat.fourSlots v)).re -
    c * (quaternionForm (1 : Matrix (Fin n) (Fin n) Q) (Rp.Quat.gradientMap Rp.Quat.fourSlots v)).re
  rw [quaternionForm_one_gradient]
  exact sub_nonneg.mpr h
theorem uniform_defining_hessian_shift
    {n : ℕ} (hn : 1 ≤ n) {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, r x ≤ 0 →
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x -
        c • (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef := by
  have hcell : (latticeSublevelCell e lat K r).Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨latticeRepresentative e lat x,
      latticeRepresentative_mem_sublevelCell e lat hrp hbounded hx⟩
  obtain ⟨c,hc,hshift⟩ := compact_positive_quaternion_shift hn
    (isCompact_latticeSublevelCell e lat hK hr.continuous) hcell
    (quaternionHessian Rp.Quat.fourSlots r) (continuous_quaternionHessian Rp.Quat.fourSlots hr)
    (fun x hx => hpos x hx.2)
  refine ⟨c,hc,fun x hx => ?_⟩
  have hy := latticeRepresentative_mem_sublevelCell e lat hrp hbounded hx
  have h := hshift (latticeRepresentative e lat x) hy
  rwa [(hrp.quaternionHessian Rp.Quat.fourSlots).representative x] at h
end Rp.Dir
end
end
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder
namespace Rp.Dir
open Rp.Quat Rp.Sch Rp.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem nonempty_initialPathData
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
  have hF₀ := contDiff_initialDensity_infty hB₀ hr
  have hp₀ := initialDensity_periodic e lat hBp hrp
  have hpos₀ : ∀ x, r x ≤ 0 → 0 < initialDensity B₀ r x := fun x hx =>
    initialDensity_pos (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hbase x hx) (hrpos x hx)
  obtain ⟨r₀,hr₀,hshift⟩ := uniform_defining_hessian_shift (by omega) e lat hK
    (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hrp hbounded hne hrpos
  exact Rp.Sch.nonempty_interiorThirdPathData e lat hK
    (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hF₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hF.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    hrp hBp hp₀ hFp hbounded hne hreg hr₀ hpos₀ hpos hbase hdet hshift
end Rp.Dir
end
end

open Rp.Dir
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5500 in
theorem OMA.solution : OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1.H1 := by
  intro n P V ι _ _ _ _ _
  dsimp only
  intro e b K r B F hd hne
  obtain ⟨_,hK,hbounded,hr,hB,hF,hrp,hBp,hFp,hreg,hpos,hbase,hdet,hf⟩ := ((dirichletData e b).exists.choose_spec _).mp hd
  have spec := (pathSolutions e b r B F).exists.choose_spec
  obtain ⟨d⟩ := nonempty_initialPathData e b hK (hΩK := fun _ hx => (show r _ < 0 from hx).le)
    hr hB hF hrp hBp hFp hbounded hne hreg hpos hbase hdet hf
  refine ⟨(d.exponent,d.normBound,d.lower,d.upper,d.densityBound),
    ((pathBounds e b r B F).exists.choose_spec _).mpr
    ⟨d.exponent_pos,d.exponent_lt_one,d.normBound_pos,d.lower_pos,d.upper_nonneg,
      d.densityBound_nonneg,?_,?_,d.density_norm,d.density_holder⟩⟩
  · intro t u hs
    obtain ⟨ht,hu,hup,hzero,hpd,he⟩ := (spec (t,u)).mp hs
    let s : SmoothPathSolution e b r B (initialDensity B r) F := ⟨t,ht,u,hu,hup,hzero,hpd,he⟩
    exact ⟨d.jets s,d.jet_norm s,d.jet_value s,d.jet_first s,d.jet_second s⟩
  · intro t u hs x hx v
    obtain ⟨ht,hu,hup,hzero,hpd,he⟩ := (spec (t,u)).mp hs
    let s : SmoothPathSolution e b r B (initialDensity B r) F := ⟨t,ht,u,hu,hup,hzero,hpd,he⟩
    have h := d.coefficient_bounds s x hx v
    rw [detRealOperator_symbol] at h
    exact h
