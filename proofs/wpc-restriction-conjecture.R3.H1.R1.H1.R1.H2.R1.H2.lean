import OMAReductions.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1
/-
改编自 OpenAI 的 Local smoothing for the Euclidean wave equation
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI
及 @laurilehtinen 的 Lean 4.33.1 移植 https://github.com/lefttosolve2/open-math-agents/pull/383245
Apache-2.0。按内核依赖重组，改写方程与估计之间的接口。
-/
open OMA.R_wpc_restriction_conjecture_R3_H1_R1 OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1 OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1
section
open Module Set
open scoped ContDiff Topology
def HypLinear : Prop :=
  ∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [FiniteDimensional ℝ V] [Nontrivial V],
    let E := EuclideanSpace ℝ (Fin n × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r ψ : E → ℝ) (α : ℝ),
    (K,r,ψ,α) ∈ (linearData e b).exists.choose →
    (linearBounds e b r ψ α).exists.choose.Nonempty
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
end Rp.Dir
end
end
section
open Set
open scoped ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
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
open Set Metric
open scoped Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem quaternionForm_smul_vector {n : ℕ} (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (r : ℝ) (g : Fin n → Quaternion ℝ) :
    quaternionForm C (r • g) = r ^ 2 • quaternionForm C g := by
  simp [quaternionForm, Pi.smul_apply, smul_smul, Finset.smul_sum, pow_two]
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
section Lattice
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end Lattice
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
theorem exists_contDiff_extension_near_point {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {k : ℕ} {x : E} (hf : ContDiffAt ℝ k f x) :
    ∃ g : E → ℝ, ContDiff ℝ k g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨g, hg, heq⟩ := Rp.Ell.exists_contDiff_extension_near_compact
    (K := {x}) isCompact_singleton (fun y hy ↦ by
      have hyx : y = x := mem_singleton_iff.mp hy
      simpa only [hyx] using hf)
  exact ⟨g, hg, heq x (mem_singleton x)⟩
theorem quaternionHessian_gap_posDef_of_barrier_at {n : ℕ}
    {f g r : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hr : ContDiffAt ℝ 2 r x)
    {ε : ℝ} (hε : 0 < ε)
    (hrpos : (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef)
    (hmax : IsLocalMax (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) x) :
    (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots g x - quaternionHessian Rp.Quat.fourSlots f x)).PosDef := by
  obtain ⟨f', hf', hfeq⟩ := exists_contDiff_extension_near_point hf
  obtain ⟨g', hg', hgeq⟩ := exists_contDiff_extension_near_point hg
  obtain ⟨r', hr', hreq⟩ := exists_contDiff_extension_near_point hr
  have heq : (fun y ↦ (f' y + (-1 : ℝ) • g' y) + ε • r' y) =ᶠ[𝓝 x]
      (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) := by
    filter_upwards [hfeq, hgeq, hreq] with y hfy hgy hry
    rw [hfy, hgy, hry]
  have hm : IsLocalMax (fun y ↦ (f' y + (-1 : ℝ) • g' y) + ε • r' y) x := by
    have heqx : (f' x + (-1 : ℝ) • g' x) + ε • r' x =
        (f x + (-1 : ℝ) • g x) + ε • r x := heq.self_of_nhds
    filter_upwards [hmax, heq] with y hy heqy
    rw [heqy, heqx]
    exact hy
  have hR : (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r' x)).PosDef := by
    rwa [quaternionHessian_congr_germ Rp.Quat.fourSlots hreq]
  have hh := quaternionHessian_gap_posDef_of_barrier hf' hg' hr' hε hR hm
  simpa only [quaternionHessian_congr_germ Rp.Quat.fourSlots hgeq,
    quaternionHessian_congr_germ Rp.Quat.fourSlots hfeq] using hh
end Rp.Dir
end
end
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem quaternionic_dirichlet_comparison_continuous_representatives {n : ℕ} (hn : 1 ≤ n)
    {f g r : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)}
    (p : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0})
    (hf : ContDiffOn ℝ 2 f {x | r x < 0}) (hg : ContDiffOn ℝ 2 g {x | r x < 0})
    (hr : ContDiff ℝ 2 r)
    (hfc : ContinuousOn f {x | r x ≤ 0}) (hgc : ContinuousOn g {x | r x ≤ 0})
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
    have hF : ContinuousOn F {x | r x ≤ 0} :=
      (hfc.add (hgc.const_smul (-1 : ℝ))).add (hr.continuous.continuousOn.const_smul ε)
    have hFp : ∀ z, r z ≤ 0 → F (p z) = F z := by
      intro z hz
      simp only [F, hfp z hz, hgp z hz, hrp z hz]
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ (hF.mono hKD)
    by_cases hyz : r y = 0
    · have hxy : F (p x) ≤ F y := hmax (hrep x hx)
      rw [hFp x hx] at hxy
      have hby := hbd y hyz
      dsimp only [F, smul_eq_mul] at hxy
      rw [hyz] at hxy
      linarith
    · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
      have hlocal := localMax_of_compact_representatives p hr.continuous hrep hFp hyneg hmax
      have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
      have hgap := quaternionHessian_gap_posDef_of_barrier_at
        (hf.contDiffAt (hΩ.mem_nhds hyneg)) (hg.contDiffAt (hΩ.mem_nhds hyneg))
        hr.contDiffAt hε (hrpos y hyneg) hlocal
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
theorem quaternionic_dirichlet_comparison_continuous_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {f g r : CoordinateSpace n 4 → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | r x < 0}) (hg : ContDiffOn ℝ 2 g {x | r x < 0})
    (hr : ContDiff ℝ 2 r)
    (hfc : ContinuousOn f {x | r x ≤ 0}) (hgc : ContinuousOn g {x | r x ≤ 0})
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : LatticePeriodic e b r) (hfper : LatticePeriodic e b f)
    (hgper : LatticePeriodic e b g)
    (hrpos : ∀ x, r x < 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots f x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots g x) ≤ Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots f x))
    (hbd : ∀ x, r x = 0 → f x ≤ g x) : ∀ x, r x ≤ 0 → f x ≤ g x := by
  exact quaternionic_dirichlet_comparison_continuous_representatives hn (latticeRepresentative e b)
    (isCompact_latticeSublevelCell e b hC hr.continuous) inter_subset_right hf hg hr hfc hgc
    (fun x hx ↦ latticeRepresentative_mem_sublevelCell e b hrper hbounded hx)
    (fun x _ ↦ hrper.representative x) (fun x _ ↦ hfper.representative x)
    (fun x _ ↦ hgper.representative x) hrpos hfpos hdet hbd
theorem quaternionic_dirichlet_uniqueness_continuous_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {f g r : CoordinateSpace n 4 → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | r x < 0}) (hg : ContDiffOn ℝ 2 g {x | r x < 0})
    (hr : ContDiff ℝ 2 r)
    (hfc : ContinuousOn f {x | r x ≤ 0}) (hgc : ContinuousOn g {x | r x ≤ 0})
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : LatticePeriodic e b r) (hfper : LatticePeriodic e b f)
    (hgper : LatticePeriodic e b g)
    (hrpos : ∀ x, r x < 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots f x)).PosDef)
    (hgpos : ∀ x, r x < 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots g x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots f x) = Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots g x))
    (hbd : ∀ x, r x = 0 → f x = g x) : ∀ x, r x ≤ 0 → f x = g x := by
  intro x hx
  apply le_antisymm
  · exact quaternionic_dirichlet_comparison_continuous_lattice hn e b hC hf hg hr hfc hgc hbounded
      hrper hfper hgper hrpos hfpos (fun z hz ↦ (hdet z hz).ge)
      (fun z hz ↦ (hbd z hz).le) x hx
  · exact quaternionic_dirichlet_comparison_continuous_lattice hn e b hC hg hf hr hgc hfc hbounded
      hrper hgper hfper hrpos hgpos (fun z hz ↦ (hdet z hz).le)
      (fun z hz ↦ (hbd z hz).ge) x hx
end Lattice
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
open Set Metric
open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem continuous_quaternionForm_re {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → Matrix (Fin n) (Fin n) Q} {z : X → Fin n → Q}
    (hA : Continuous A) (hz : Continuous z) :
    Continuous (fun x ↦ (quaternionForm (A x) (z x)).re) := by
  apply Quaternion.continuous_re.comp
  unfold quaternionForm
  fun_prop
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
theorem norm_firstDerivative_le (f : C2Holder (F := F) hΩK α) :
    ‖C2Holder.firstDerivative f‖ ≤ ‖f‖ := (le_max_left _ _).trans (le_max_right _ _)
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
public def zeroTrace : Submodule ℝ (C2Holder (F := F) hΩK α) where
  carrier := {f | ∀ x : K, x.val ∉ Ω → C2Holder.value f x = 0}
  zero_mem' := by
    change ∀ x : K, x.val ∉ Ω → C2Holder.value (0 : C2Holder (F := F) hΩK α) x = 0
    intro x hx
    rfl
  add_mem' := by
    intro f g hf hg x hx
    change C2Holder.value f x + C2Holder.value g x = 0
    rw [hf x hx, hg x hx, add_zero]
  smul_mem' := by
    intro c f hf x hx
    change c • C2Holder.value f x = 0
    rw [hf x hx, smul_zero]
theorem isClosed_zeroTrace :
    IsClosed (C2Holder.zeroTrace (F := F) (hΩK := hΩK) (α := α) : Set (C2Holder (F := F) hΩK α)) := by
  change IsClosed {f : C2Holder (F := F) hΩK α | ∀ x : K, x.val ∉ Ω → C2Holder.value f x = 0}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro hx
  exact isClosed_eq ((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp
    (C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := α)).continuous) continuous_const
end Rp.Hld.C2Holder
end
end
section
open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Rp.Hld
open Rp.Dir
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
omit [NormedSpace ℝ E] in
theorem continuous_zeroExtension_evaluation (x : E) :
    Continuous (fun f : K →ᵇ ℝ ↦ boundedZeroExtension f x) := by
  by_cases hx : x ∈ K
  · simp only [boundedZeroExtension_apply _ hx]
    exact (BoundedContinuousFunction.evalCLM ℝ (⟨x, hx⟩ : K)).continuous
  · have heq : (fun f : K →ᵇ ℝ ↦ boundedZeroExtension f x) = fun _ ↦ 0 := by
      funext f
      simp [boundedZeroExtension, Rp.Dir.zeroExtend, hx]
    rw [heq]
    exact continuous_const
public def latticeBCF (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Submodule ℝ (K →ᵇ ℝ) where
  carrier := {f | Rp.Dir.LatticePeriodic e b (boundedZeroExtension f)}
  zero_mem' := by
    change Rp.Dir.LatticePeriodic e b (boundedZeroExtension (0 : K →ᵇ ℝ))
    rw [boundedZeroExtension_zero]
    intro x l
    rfl
  add_mem' := by
    intro f g hf hg
    change Rp.Dir.LatticePeriodic e b (boundedZeroExtension (f + g))
    rw [boundedZeroExtension_add]
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    change Rp.Dir.LatticePeriodic e b (boundedZeroExtension (c • f))
    rw [boundedZeroExtension_smul]
    exact hf.smul c
omit [Fintype ι] in
theorem isClosed_latticeBCF (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (latticeBCF (K := K) e b : Set (K →ᵇ ℝ)) := by
  change IsClosed {f : K →ᵇ ℝ | ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    boundedZeroExtension f (e.symm ((e x).1 + (l : P), (e x).2)) = boundedZeroExtension f x}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro l
  exact isClosed_eq (continuous_zeroExtension_evaluation _) (continuous_zeroExtension_evaluation x)
public def latticeHolder (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Submodule ℝ (HolderMap K ℝ α) :=
  (latticeBCF e b).comap Rp.Hld.HolderMap.valueCLM.toLinearMap
omit [Fintype ι] in
theorem isClosed_latticeHolder (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (latticeHolder (K := K) (α := α) e b : Set (HolderMap K ℝ α)) :=
  (isClosed_latticeBCF e b).preimage Rp.Hld.HolderMap.valueCLM.continuous
public abbrev LatticeHolderSpace (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Type _ :=
  ↥(latticeHolder (K := K) (α := α) e b)
public instance (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    CompleteSpace (LatticeHolderSpace (K := K) (α := α) e b) :=
  (isClosed_latticeHolder (K := K) (α := α) e b).isComplete.completeSpace_coe
namespace C2Holder
public def latticeDirichlet (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Submodule ℝ (C2Holder (F := ℝ) hΩK α) :=
  C2Holder.zeroTrace ⊓ (latticeBCF e b).comap C2Holder.valueCLM.toLinearMap
omit [Fintype ι] in
theorem isClosed_latticeDirichlet (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b : Set (C2Holder (F := ℝ) hΩK α)) :=
  C2Holder.isClosed_zeroTrace.inter ((isClosed_latticeBCF e b).preimage C2Holder.valueCLM.continuous)
public abbrev LatticeDirichletSpace (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Type _ :=
  ↥(C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b)
public instance [Fact (IsOpen Ω)] (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    CompleteSpace (C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :=
  (C2Holder.isClosed_latticeDirichlet (hΩK := hΩK) (α := α) e b).isComplete.completeSpace_coe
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
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
namespace Rp.Dir
open Rp.Hld
variable {E P V ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance jetFirstNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance jetFirstNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance jetSecondNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance jetSecondNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem exists_periodic_C2Holder_jet
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (u : E → ℝ) (hu : ContDiff ℝ 3 u) (hup : LatticePeriodic e b u)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : Rp.Hld.C2Holder (F := ℝ) hΩD α, ∃ C : ℝ, 0 < C ∧ ‖v‖ ≤ C ∧
      (∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.value v x = u x) ∧
      (∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.firstDerivative v x = fderiv ℝ u x) ∧
      (∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x) ∧
      LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value v)) := by
  have hD : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hD₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) := hD.fderiv_right (by norm_num)
  obtain ⟨M₀,hM₀,hm₀⟩ := exists_lattice_norm_bound e b hK hr hrp hbounded hu.continuous.continuousOn hup
  obtain ⟨M₁,hM₁,hm₁⟩ := exists_lattice_norm_bound e b hK hr hrp hbounded hD.continuous.continuousOn hup.fderiv
  obtain ⟨M₂,hM₂,hm₂,hh⟩ := periodic_smooth_jet_holder_bound e b hK hr hrp hbounded
    (fderiv ℝ (fderiv ℝ u)) hD₂ hup.fderiv.fderiv hα hα1
  let v := Rp.Hld.C2Holder.ofContDiff (isOpen_lt hr continuous_const) hΩD hα u
    (hu.of_le (by norm_num)) hm₀ hm₁ hm₂ hh
  have hv (x : {x | r x ≤ 0}) : Rp.Hld.C2Holder.value v x = u x := rfl
  refine ⟨v,M₀+M₁+M₂,by positivity,?_,hv,fun _ ↦ rfl,fun _ ↦ rfl,?_⟩
  · apply Rp.Hld.C2Holder.norm_le_of_bounds hα (by positivity)
    · intro x
      exact (hm₀ x x.property).trans (by linarith)
    · intro x
      exact (hm₁ x x.property).trans (by linarith)
    · intro x
      exact (hm₂ x x.property).trans (by linarith)
    · intro x y
      exact (hh x x.property y y.property).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))
  · exact Rp.Hld.latticePeriodic_of_value_eq (hrp.comp (fun t ↦ t ≤ 0)) v u hup hv
end Rp.Dir
end
end
section
open Set Module
noncomputable section
namespace Rp.Sch
open Rp.Dir Rp.Hld
variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {α : ℝ} {r : E → ℝ}
omit [Fintype ι] in
theorem holder_value_eq_of_periodic
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (T : Rp.Hld.HolderMap {x | r x ≤ 0} F α)
    (hT : Rp.Dir.LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value T)))
    (x y : {x | r x ≤ 0}) (l : Submodule.span ℤ (Set.range b))
    (hy : (y : E) = e.symm ((e (x:E)).1+(l:P),(e (x:E)).2)) :
    Rp.Hld.HolderMap.value T y = Rp.Hld.HolderMap.value T x := by
  have h := hT x l
  rw [← hy,Rp.Hld.boundedZeroExtension_apply _ y.property,Rp.Hld.boundedZeroExtension_apply _ x.property] at h
  exact h
omit [Fintype ι] in
theorem holder_periodic_of_value_eq
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (hr : Rp.Dir.LatticePeriodic e b r)
    (T : Rp.Hld.HolderMap {x | r x ≤ 0} F α)
    (hT : ∀ (x y : {x | r x ≤ 0}) (l : Submodule.span ℤ (Set.range b)),
      (y : E) = e.symm ((e (x:E)).1+(l:P),(e (x:E)).2) →
      Rp.Hld.HolderMap.value T y = Rp.Hld.HolderMap.value T x) :
    Rp.Dir.LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value T)) := by
  intro x l
  by_cases hx : r x ≤ 0
  · have hy : r (e.symm ((e x).1+(l:P),(e x).2)) ≤ 0 := by rw [hr x l]; exact hx
    rw [Rp.Hld.boundedZeroExtension_apply (Rp.Hld.HolderMap.value T)
      (show e.symm ((e x).1+(l:P),(e x).2) ∈ {x | r x ≤ 0} from hy),
      Rp.Hld.boundedZeroExtension_apply (Rp.Hld.HolderMap.value T) (show x ∈ {x | r x ≤ 0} from hx)]
    exact hT ⟨x,hx⟩ ⟨_,hy⟩ l rfl
  · have hy : ¬ r (e.symm ((e x).1+(l:P),(e x).2)) ≤ 0 := by rw [hr x l]; exact hx
    simp only [Rp.Hld.boundedZeroExtension,Rp.Dir.zeroExtend,Set.mem_ofPred_eq,dif_neg hx,dif_neg hy]
omit [Fintype ι] in
theorem holder_periodic_of_actual
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (hr : Rp.Dir.LatticePeriodic e b r)
    (T : Rp.Hld.HolderMap {x | r x ≤ 0} F α) (f : E → F) (hf : Rp.Dir.LatticePeriodic e b f)
    (hT : ∀ x, Rp.Hld.HolderMap.value T x = f x) :
    Rp.Dir.LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value T)) := by
  apply holder_periodic_of_value_eq e b hr T
  intro x y l hy
  rw [hT,hT,hy]
  exact hf x l
end Rp.Sch
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Rp.Sch
open Rp.Hld
variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α : ℝ}
local instance holderCurveGroup : NormedAddCommGroup (Rp.Hld.HolderMap X F α) := inferInstance
local instance holderCurveSpace : NormedSpace ℝ (Rp.Hld.HolderMap X F α) := inferInstance
public def holderNormingEval (i : X ⊕ Rp.Hld.DistinctPairs X) : Rp.Hld.HolderMap X F α →L[ℝ] F :=
  match i with
  | Sum.inl x => (Rp.Hld.boundedEvaluation x).comp Rp.Hld.HolderMap.valueCLM
  | Sum.inr q => (Rp.Hld.boundedEvaluation q).comp
      ((ContinuousLinearMap.snd ℝ (X →ᵇ F) (Rp.Hld.DistinctPairs X →ᵇ F)).comp
        (Rp.Hld.holderGraph X F α).subtypeL)
theorem holderNormingEval_bound (i : X ⊕ Rp.Hld.DistinctPairs X) (v : Rp.Hld.HolderMap X F α) :
    ‖holderNormingEval i v‖ ≤ ‖v‖ := by
  cases i with
  | inl x => exact Rp.Hld.HolderMap.norm_value_le v x
  | inr q => exact (v.val.2.norm_coe_le_norm q).trans (le_max_right _ _)
theorem holderNormingEval_norm (i : X ⊕ Rp.Hld.DistinctPairs X) :
    ‖holderNormingEval (F := F) (α := α) i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa only [one_mul] using holderNormingEval_bound i v
theorem holderNormingEval_norming (v : Rp.Hld.HolderMap X F α) (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ i, ‖holderNormingEval i v‖ ≤ C) : ‖v‖ ≤ C := by
  change max ‖v.val.1‖ ‖v.val.2‖ ≤ C
  apply max_le
  · exact (BoundedContinuousFunction.norm_le hC).mpr (fun x => hv (Sum.inl x))
  · exact (BoundedContinuousFunction.norm_le hC).mpr (fun q => hv (Sum.inr q))
theorem holder_quotient_value (v : Rp.Hld.HolderMap X F α) (q : Rp.Hld.DistinctPairs X) :
    v.val.2 q = (dist q.val.1 q.val.2 ^ α)⁻¹ •
      (Rp.Hld.HolderMap.value v q.val.1-Rp.Hld.HolderMap.value v q.val.2) := by
  change v.val.2 q = (dist q.val.1 q.val.2 ^ α)⁻¹ •
    (v.val.1 q.val.1-v.val.1 q.val.2)
  rw [← v.property q,smul_smul,inv_mul_cancel₀
    (Real.rpow_pos_of_pos (dist_pos.mpr q.property) α).ne',one_smul]
end Rp.Sch
end
end
section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Rp.Sch
theorem hasFDerivAt_of_norming_family
    {Z F G I : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : I → F →L[ℝ] G) (hL : ∀ i, ‖L i‖ ≤ 1)
    (hnorm : ∀ (v : F) (C : ℝ), 0 ≤ C → (∀ i, ‖L i v‖ ≤ C) → ‖v‖ ≤ C)
    {f : Z → F} {g : Z → Z →L[ℝ] F} {U : Set Z} (hU : IsOpen U) {a : Z} (ha : a ∈ U)
    (hg : ContinuousAt g a)
    (hd : ∀ t ∈ U, ∀ i, HasFDerivAt (fun s => L i (f s)) ((L i).comp (g t)) t) :
    HasFDerivAt f (g a) a := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hclose : ∀ᶠ t in 𝓝 a, ‖g t-g a‖ < ε :=
    by simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hg) ε hε
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds ha) hclose)
  filter_upwards [Metric.ball_mem_nhds a hδ] with t ht
  apply hnorm _ _ (mul_nonneg hε.le (norm_nonneg _))
  intro i
  let v : Z → G := fun s => L i (f s) - L i (g a (s-a))
  have hv s (hs : s ∈ ball a δ) :
      HasFDerivAt v ((L i).comp (g s-g a)) s := by
    have hlin : HasFDerivAt (fun s : Z => L i (g a (s-a))) ((L i).comp (g a)) s :=
      ((L i).hasFDerivAt.comp s ((g a).hasFDerivAt.comp s ((hasFDerivAt_id s).sub_const a)))
    simpa only [v,ContinuousLinearMap.comp_sub] using! (hd s (hball hs).1 i).sub hlin
  have hb s (hs : s ∈ ball a δ) : ‖(L i).comp (g s-g a)‖ ≤ ε :=
    ((L i).opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _)).trans
      (by simpa using (hball hs).2.le))
  have h := (convex_ball a δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun s hs => (hv s hs).hasFDerivWithinAt) hb (mem_ball_self hδ) ht
  have heq : L i (f t-f a-g a (t-a)) = v t-v a := by
    simp only [v,map_sub,sub_self,sub_zero]
    abel
  rw [heq]
  exact h
end Rp.Sch
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Rp.Sch
open Rp.Hld
variable {X Z F : Type*} [MetricSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
local instance frechetHolderGroup : NormedAddCommGroup (Rp.Hld.HolderMap X F α) := inferInstance
local instance frechetHolderSpace : NormedSpace ℝ (Rp.Hld.HolderMap X F α) := inferInstance
theorem hasFDerivAt_holder_of_pointwise
    {f : Z → Rp.Hld.HolderMap X F α} {g : Z → Z →L[ℝ] Rp.Hld.HolderMap X F α}
    {U : Set Z} (hU : IsOpen U) {a : Z} (ha : a ∈ U) (hg : ContinuousAt g a)
    (hd : ∀ t ∈ U, ∀ x, HasFDerivAt (fun s => Rp.Hld.HolderMap.value (f s) x)
      (((Rp.Hld.boundedEvaluation x).comp Rp.Hld.HolderMap.valueCLM).comp (g t)) t) :
    HasFDerivAt f (g a) a := by
  have heval : ∀ t ∈ U, ∀ i : X ⊕ Rp.Hld.DistinctPairs X,
      HasFDerivAt (fun s => holderNormingEval i (f s)) ((holderNormingEval i).comp (g t)) t := by
    intro t ht i
    cases i with
    | inl x => exact hd t ht x
    | inr q =>
      have h := ((hd t ht q.val.1).sub (hd t ht q.val.2)).const_smul
        ((dist q.val.1 q.val.2 ^ α)⁻¹)
      have he : (fun s => holderNormingEval (Sum.inr q) (f s)) =
          (fun s => (dist q.val.1 q.val.2 ^ α)⁻¹ •
            (Rp.Hld.HolderMap.value (f s) q.val.1-Rp.Hld.HolderMap.value (f s) q.val.2)) := by
        funext s
        exact holder_quotient_value (f s) q
      rw [he]
      exact h.congr_fderiv (ContinuousLinearMap.ext fun z => by
        change (dist q.val.1 q.val.2 ^ α)⁻¹ • ((g t z).value q.val.1 - (g t z).value q.val.2) = _
        exact (holder_quotient_value (g t z) q).symm)
  exact hasFDerivAt_of_norming_family (f := f) (g := g)
    (holderNormingEval (X := X) (F := F) (α := α))
    holderNormingEval_norm holderNormingEval_norming hU ha hg heval
end Rp.Sch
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
open scoped BoundedContinuousFunction
noncomputable section
namespace Rp.Sch
open Rp.Hld
variable {X Z F : Type*} [MetricSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
local instance transposeFunctionGroup : NormedAddCommGroup (Z →L[ℝ] F) := inferInstance
local instance transposeFunctionSpace : NormedSpace ℝ (Z →L[ℝ] F) := inferInstance
local instance transposeHolderGroup : NormedAddCommGroup (Rp.Hld.HolderMap X F α) := inferInstance
local instance transposeHolderSpace : NormedSpace ℝ (Rp.Hld.HolderMap X F α) := inferInstance
local instance transposeTargetGroup : NormedAddCommGroup (Z →L[ℝ] Rp.Hld.HolderMap X F α) := inferInstance
local instance transposeTargetSpace : NormedSpace ℝ (Z →L[ℝ] Rp.Hld.HolderMap X F α) := inferInstance
public def holderTransposeLinear (A : Rp.Hld.HolderMap X (Z →L[ℝ] F) α) : Z →ₗ[ℝ] Rp.Hld.HolderMap X F α where
  toFun z := Rp.Hld.HolderMap.map (ContinuousLinearMap.apply ℝ F z) A
  map_add' z w := by
    apply Rp.Hld.HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    exact (Rp.Hld.HolderMap.value A x).map_add z w
  map_smul' c z := by
    apply Rp.Hld.HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    exact (Rp.Hld.HolderMap.value A x).map_smul c z
theorem norm_holderTransposeLinear_le (A : Rp.Hld.HolderMap X (Z →L[ℝ] F) α) (z : Z) :
    ‖holderTransposeLinear A z‖ ≤ ‖A‖*‖z‖ := by
  apply (Rp.Hld.HolderMap.norm_map_le _ A).trans
  rw [mul_comm ‖A‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg A)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z)
  intro L
  simpa only [ContinuousLinearMap.apply_apply,mul_comm] using L.le_opNorm z
public def holderTranspose (A : Rp.Hld.HolderMap X (Z →L[ℝ] F) α) : Z →L[ℝ] Rp.Hld.HolderMap X F α :=
  (holderTransposeLinear A).mkContinuous ‖A‖ (norm_holderTransposeLinear_le A)
@[simp] theorem value_holderTranspose (A : Rp.Hld.HolderMap X (Z →L[ℝ] F) α) (z : Z) (x : X) :
    Rp.Hld.HolderMap.value (holderTranspose A z) x = Rp.Hld.HolderMap.value A x z := rfl
public def holderTransposeOperatorLinear :
    Rp.Hld.HolderMap X (Z →L[ℝ] F) α →ₗ[ℝ] (Z →L[ℝ] Rp.Hld.HolderMap X F α) where
  toFun := holderTranspose
  map_add' A B := by
    ext z : 1
    apply Rp.Hld.HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    rfl
  map_smul' c A := by
    ext z : 1
    apply Rp.Hld.HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    rfl
theorem norm_holderTranspose_le (A : Rp.Hld.HolderMap X (Z →L[ℝ] F) α) :
    ‖holderTranspose A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (norm_holderTransposeLinear_le A)
public def holderTransposeCLM :
    Rp.Hld.HolderMap X (Z →L[ℝ] F) α →L[ℝ] (Z →L[ℝ] Rp.Hld.HolderMap X F α) :=
  holderTransposeOperatorLinear.mkContinuous 1 (by
    intro A
    rw [one_mul]
    exact norm_holderTranspose_le A)
end Rp.Sch
end
end
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Operator.ClosedSubspace
universe u
variable {E F G : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
public def postcompIsometry (e : F →ₗᵢ[ℝ] G) :
    (E →L[ℝ] F) →ₗᵢ[ℝ] (E →L[ℝ] G) where
  toLinearMap := (ContinuousLinearMap.compL ℝ E F G e.toContinuousLinearMap).toLinearMap
  norm_map' L := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
      intro x
      simpa using L.le_opNorm x
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      simpa using (e.toContinuousLinearMap.comp L).le_opNorm x
@[simp] theorem postcompIsometry_apply (e : F →ₗᵢ[ℝ] G) (L : E →L[ℝ] F) :
    postcompIsometry e L = e.toContinuousLinearMap.comp L := rfl
theorem hasFDerivAt_of_isometry (e : F →ₗᵢ[ℝ] G) {f : E → F}
    {L : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt (fun y ↦ e (f y)) (e.toContinuousLinearMap.comp L) x) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_tendsto] at h ⊢
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    ← map_sub, LinearIsometry.norm_map] using h
theorem exists_hasFDerivAt_of_isometry [CompleteSpace F]
    (e : F →ₗᵢ[ℝ] G) {f : E → F} {D : E →L[ℝ] G} {x : E}
    (h : HasFDerivAt (fun y ↦ e (f y)) D x) :
    ∃ L : E →L[ℝ] F, HasFDerivAt f L x ∧ e.toContinuousLinearMap.comp L = D := by
  have hclosed : IsClosed (Set.range e) := e.isometry.isClosedEmbedding.isClosed_range
  have hmem (v : E) : D v ∈ e.toLinearMap.range := by
    apply hclosed.mem_of_tendsto (h.lim v tendsto_norm_atTop_atTop)
    exact Filter.Eventually.of_forall fun t : ℝ ↦
      ⟨t • (f (x + t⁻¹ • v) - f x), by simp⟩
  let L : E →L[ℝ] F := e.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (D.codRestrict e.toLinearMap.range hmem)
  have heq : e.toContinuousLinearMap.comp L = D := by
    apply ContinuousLinearMap.ext
    intro v
    have hv := e.equivRange.apply_symm_apply ⟨D v, hmem v⟩
    exact congrArg Subtype.val hv
  exact ⟨L, hasFDerivAt_of_isometry e (heq.symm ▸ h), heq⟩
theorem contDiff_nat_of_isometry [CompleteSpace F]
    (e : F →ₗᵢ[ℝ] G) {f : E → F} (n : ℕ)
    (h : ContDiff ℝ n (fun x ↦ e (f x))) : ContDiff ℝ n f := by
  induction n generalizing F G with
  | zero =>
    exact contDiff_zero.mpr (e.isometry.isEmbedding.continuous_iff.mpr h.continuous)
  | succ n ih =>
    obtain ⟨D, hD, hd⟩ := contDiff_succ_iff_hasFDerivAt.mp h
    choose L hL heq using fun x ↦ exists_hasFDerivAt_of_isometry e (hd x)
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨L, ?_, hL⟩
    apply ih (postcompIsometry e)
    simpa only [postcompIsometry_apply, heq] using hD
theorem contDiff_infty_of_isometry [CompleteSpace F]
    (e : F →ₗᵢ[ℝ] G) {f : E → F}
    (h : ContDiff ℝ ∞ (fun x ↦ e (f x))) : ContDiff ℝ ∞ f := by
  rw [contDiff_infty] at h ⊢
  exact fun n ↦ contDiff_nat_of_isometry e n (h n)
end OAI.Analysis.Normed.Operator.ClosedSubspace
end
end
section
open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Rp.Hld
open Rp.Dir
variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
omit [Fintype ι] [NormedSpace ℝ F] in
theorem latticePeriodic_boundary_field
    (hΩK : Ω ⊆ K) (hKΩ : K ⊆ closure Ω)
    (hΩper : Rp.Dir.LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : Rp.Dir.LatticePeriodic e b (fun x ↦ x ∈ K))
    {f : E → F} (hf : Rp.Dir.LatticePeriodic e b f) (g : K →ᵇ F)
    (heq : EqOn (boundedZeroExtension g) f Ω) :
    Rp.Dir.LatticePeriodic e b (boundedZeroExtension g) := by
  intro x l
  let t : E := e.symm ((l : P), 0)
  have hKmap : MapsTo (fun y : E ↦ t + y) K K := by
    intro y hy
    have h := hKper y l
    rw [Rp.Dir.lattice_translate_eq] at h
    exact h.mpr hy
  have hΩmap : MapsTo (fun y : E ↦ t + y) Ω Ω := by
    intro y hy
    have h := hΩper y l
    rw [Rp.Dir.lattice_translate_eq] at h
    exact h.mpr hy
  have hi : EqOn (fun y : E ↦ boundedZeroExtension g (t + y))
      (boundedZeroExtension g) Ω := by
    intro y hy
    calc
      boundedZeroExtension g (t + y) = f (t + y) := heq (hΩmap hy)
      _ = f y := by simpa only [Rp.Dir.lattice_translate_eq] using hf y l
      _ = boundedZeroExtension g y := (heq hy).symm
  have hc : ContinuousOn (fun y : E ↦ boundedZeroExtension g (t + y)) K :=
    (continuousOn_boundedZeroExtension g).comp
      (continuous_const.add continuous_id).continuousOn hKmap
  have hk := hi.of_subset_closure hc (continuousOn_boundedZeroExtension g) hΩK hKΩ
  rw [Rp.Dir.lattice_translate_eq]
  by_cases hx : x ∈ K
  · exact hk hx
  · have htx : t + x ∉ K := by
      have h := hKper x l
      rw [Rp.Dir.lattice_translate_eq] at h
      exact fun ht ↦ hx (h.mp ht)
    change boundedZeroExtension g (t + x) = boundedZeroExtension g x
    simp [boundedZeroExtension, Rp.Dir.zeroExtend, hx, htx]
namespace C2Holder
local instance periodicFirstNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance periodicFirstNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance periodicSecondNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance periodicSecondNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
omit [Fintype ι] in
theorem latticePeriodic_secondDerivative (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : Rp.Dir.LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : Rp.Dir.LatticePeriodic e b (fun x ↦ x ∈ K))
    (u : C2Holder (F := F) hΩK α)
    (hu : Rp.Dir.LatticePeriodic e b (boundedZeroExtension (C2Holder.value u))) :
    Rp.Dir.LatticePeriodic e b
      (boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative u)) := by
  apply latticePeriodic_boundary_field hΩK hKΩ hΩper hKper hu.fderiv.fderiv
  intro x hx
  rw [boundedZeroExtension_apply _ (hΩK hx)]
  exact (C2Holder.genuine_derivatives hΩ u hx).2.symm
end C2Holder
end Rp.Hld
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
theorem contDiff_bilinear (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H) (n : ℕ∞ω) :
    ContDiff ℝ n (fun p : HolderMap X F α × HolderMap X G α ↦ HolderMap.bilinear hα L p.1 p.2) :=
  (HolderMap.bilinearCLM hα L).isBoundedBilinearMap.contDiff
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
theorem contDiff_listProduct (hα : 0 ≤ α) (l : List ι) (n : ℕ∞ω)
    {f : ι → Y → HolderMap X ℂ α} (hf : ∀ i, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun y ↦ HolderMap.listProduct hα l (fun i ↦ f i y)) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih =>
    have hp : ContDiff ℝ n (fun y : Y ↦ (f i y, HolderMap.listProduct hα l (fun j ↦ f j y))) :=
      (hf i).prodMk ih
    change ContDiff ℝ n ((fun p : HolderMap X ℂ α × HolderMap X ℂ α ↦
      HolderMap.bilinear hα (ContinuousLinearMap.mul ℝ ℂ) p.1 p.2) ∘
      (fun y : Y ↦ (f i y, HolderMap.listProduct hα l (fun j ↦ f j y))))
    exact (HolderMap.contDiff_bilinear (X := X) hα (ContinuousLinearMap.mul ℝ ℂ) n).comp hp
public def finiteProduct (hα : 0 ≤ α) (s : Finset ι) (f : ι → HolderMap X ℂ α) : HolderMap X ℂ α :=
  HolderMap.listProduct hα s.toList f
@[simp] theorem value_finiteProduct (hα : 0 ≤ α) (s : Finset ι)
    (f : ι → HolderMap X ℂ α) (x : X) :
    HolderMap.value (HolderMap.finiteProduct hα s f) x = ∏ i ∈ s, HolderMap.value (f i) x := by
  rw [HolderMap.finiteProduct, HolderMap.value_listProduct, Finset.prod_map_toList]
theorem contDiff_finiteProduct (hα : 0 ≤ α) (s : Finset ι) (n : ℕ∞ω)
    {f : ι → Y → HolderMap X ℂ α} (hf : ∀ i, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun y ↦ HolderMap.finiteProduct hα s (fun i ↦ f i y)) :=
  HolderMap.contDiff_listProduct hα s.toList n hf
end ComplexProducts
end Rp.Hld.HolderMap
end
end
section
open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace Rp.Hld
open Rp.Moore
public def quaternionEntryCLM (n : ℕ) (i j : Fin n) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] Quaternion ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (show (Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] Quaternion ℝ) from
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }).continuous_of_finiteDimensional
public def skewEntryCLM (n : ℕ) (i j : Fin n × Fin 2) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] ℂ :=
  (Rp.Moore.skewQuaternionEntryCLM i.2 j.2).comp (quaternionEntryCLM n i.1 j.1)
variable {X : Type*} [MetricSpace X] {α : ℝ}
public def pfaffianField (hα : 0 ≤ α) (n : ℕ)
    (A : HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) : HolderMap X ℂ α :=
  Rp.Hld.HolderMap.map (ContinuousLinearMap.mul ℝ ℂ ((2 ^ n * (n.factorial : ℂ))⁻¹))
    (∑ σ : Equiv.Perm (Fin n × Fin 2),
      Rp.Hld.HolderMap.map (ContinuousLinearMap.mul ℝ ℂ (((Equiv.Perm.sign σ : ℤ) : ℂ)))
        (Rp.Hld.HolderMap.finiteProduct hα Finset.univ (fun i : Fin n ↦
          Rp.Hld.HolderMap.map (skewEntryCLM n (σ (i, 0)) (σ (i, 1))) A)))
@[simp] theorem value_pfaffianField (hα : 0 ≤ α) (n : ℕ)
    (A : HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) (x : X) :
    Rp.Hld.HolderMap.value (pfaffianField hα n A) x = Rp.Moore.pfaffian n (Rp.Moore.skewComplexify (Rp.Hld.HolderMap.value A x)) := by
  simp only [pfaffianField, Rp.Hld.HolderMap.value_map, Rp.Hld.HolderMap.value_sum,
    Rp.Hld.HolderMap.value_finiteProduct, ContinuousLinearMap.mul_apply', Rp.Moore.pfaffian]
  rfl
theorem contDiff_pfaffianField (hα : 0 ≤ α) (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (pfaffianField (X := X) hα n) := by
  unfold pfaffianField
  apply (Rp.Hld.HolderMap.mapCLM (ContinuousLinearMap.mul ℝ ℂ ((2 ^ n * (n.factorial : ℂ))⁻¹))).contDiff.comp
  apply ContDiff.sum
  intro σ hσ
  apply (Rp.Hld.HolderMap.mapCLM (ContinuousLinearMap.mul ℝ ℂ (((Equiv.Perm.sign σ : ℤ) : ℂ)))).contDiff.comp
  exact Rp.Hld.HolderMap.contDiff_finiteProduct hα Finset.univ k (fun i ↦
    (Rp.Hld.HolderMap.mapCLM (skewEntryCLM n (σ (i, 0)) (σ (i, 1)))).contDiff)
public def mooreDetField (hα : 0 ≤ α) (n : ℕ)
    (A : HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) : HolderMap X ℝ α :=
  Rp.Hld.HolderMap.map Complex.reCLM (pfaffianField hα n A)
@[simp] theorem value_mooreDetField (hα : 0 ≤ α) (n : ℕ)
    (A : HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) (x : X) :
    Rp.Hld.HolderMap.value (mooreDetField hα n A) x = Rp.Moore.mooreDet n (Rp.Hld.HolderMap.value A x) := by
  rw [mooreDetField, Rp.Hld.HolderMap.value_map, value_pfaffianField]
  rfl
theorem contDiff_mooreDetField (hα : 0 ≤ α) (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (mooreDetField (X := X) hα n) :=
  (Rp.Hld.HolderMap.mapCLM Complex.reCLM).contDiff.comp (contDiff_pfaffianField hα n k)
end Rp.Hld
end
end
section
open scoped Matrix.Norms.Elementwise ContDiff BoundedContinuousFunction
noncomputable section
namespace Rp.Hld
open Rp.Moore
variable {X : Type*} [MetricSpace X] {α : ℝ}
public def fieldEvaluation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (x : X) :
    HolderMap X F α →L[ℝ] F :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp Rp.Hld.HolderMap.valueCLM
@[simp] theorem fieldEvaluation_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : X) (f : HolderMap X F α) : fieldEvaluation x f = Rp.Hld.HolderMap.value f x := rfl
theorem fderiv_mooreDetField_value (hα : 0 ≤ α) (n : ℕ)
    (A D : HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) (x : X) :
    Rp.Hld.HolderMap.value (fderiv ℝ (mooreDetField hα n) A D) x =
      Rp.Moore.mooreDifferential n (Rp.Hld.HolderMap.value A x) (Rp.Hld.HolderMap.value D x) := by
  have hp : HasDerivAt (fun t : ℝ ↦ A + t • D) D 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add A
  have hF := ((contDiff_mooreDetField (X := X) hα n 1).differentiable
    (by norm_num) (A + (0 : ℝ) • D)).hasFDerivAt
  have hc := hF.comp_hasDerivAt 0 hp
  have he := (fieldEvaluation (α := α) (F := ℝ) x).hasFDerivAt.comp_hasDerivAt 0 hc
  have he' : HasDerivAt (fun t : ℝ ↦ Rp.Moore.mooreDet n (Rp.Hld.HolderMap.value (A + t • D) x))
      (Rp.Hld.HolderMap.value (fderiv ℝ (mooreDetField hα n) A D) x) 0 := by
    simpa only [Function.comp_def, fieldEvaluation_apply, value_mooreDetField,
      zero_smul, add_zero] using he
  have hentry (i j : Fin n) :
      HasDerivAt (fun t : ℝ ↦ Rp.Hld.HolderMap.value (A + t • D) x i j)
        (Rp.Hld.HolderMap.value D x i j) 0 := by
    change HasDerivAt (fun t : ℝ ↦ Rp.Hld.HolderMap.value A x i j + t • Rp.Hld.HolderMap.value D x i j)
      (Rp.Hld.HolderMap.value D x i j) 0
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (Rp.Hld.HolderMap.value D x i j)).const_add
        (Rp.Hld.HolderMap.value A x i j)
  have hr := Rp.Moore.hasDerivAt_mooreDet_path n (fun t : ℝ ↦ Rp.Hld.HolderMap.value (A + t • D) x)
    (Rp.Hld.HolderMap.value D x) 0 hentry
  exact he'.unique (by simpa only [zero_smul, add_zero] using hr)
end Rp.Hld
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
theorem quaternionHessianField_eq {m s : ℕ} {Ω K : Set (CoordinateSpace m s)}
    (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (α : ℝ) (e : Fin s → Q)
    (f : Rp.Hld.C2Holder (F := ℝ) hΩK α) {x : CoordinateSpace m s} (hx : x ∈ Ω) :
    Rp.Hld.HolderMap.value (quaternionHessianField hΩK α e f) ⟨x, hΩK hx⟩ =
      quaternionHessian e (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value f)) x := by
  change Rp.Quat.hessianMap e (fun i j ↦ Rp.Hld.C2Holder.secondDerivative f ⟨x, hΩK hx⟩
    (coordinateVector i) (coordinateVector j)) = _
  rw [← (Rp.Hld.C2Holder.genuine_derivatives hΩ f hx).2]
  rfl
end Rp.Dir
end
end
section
open Set
open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Hld Rp.Moore
variable {m s : ℕ} {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
local instance nonlinearC2NormedGroup : NormedAddCommGroup (Rp.Hld.C2Holder (F := ℝ) hΩK α) :=
  inferInstance
local instance nonlinearC2NormedSpace : NormedSpace ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) :=
  inferInstance
local instance nonlinearC2Module : Module ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance nonlinearC2BoundedSMul : IsBoundedSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance nonlinearC2ContinuousSMul : ContinuousSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
public def mooreDirichletOperator (hα : 0 ≤ α) (e : Fin s → Q)
    (f : Rp.Hld.C2Holder (F := ℝ) hΩK α) : Rp.Hld.HolderMap K ℝ α :=
  Rp.Hld.mooreDetField hα m (quaternionHessianField hΩK α e f)
theorem contDiff_mooreDirichletOperator (hα : 0 ≤ α) (e : Fin s → Q) (k : ℕ∞ω) :
    ContDiff ℝ k (mooreDirichletOperator (hΩK := hΩK) hα e) :=
  (Rp.Hld.contDiff_mooreDetField hα m k).comp (quaternionHessianField hΩK α e).contDiff
theorem mooreDirichletOperator_eq (hΩ : IsOpen Ω) (hα : 0 ≤ α) (e : Fin s → Q)
    (f : Rp.Hld.C2Holder (F := ℝ) hΩK α) {x : CoordinateSpace m s} (hx : x ∈ Ω) :
    Rp.Hld.HolderMap.value (mooreDirichletOperator hα e f) ⟨x, hΩK hx⟩ =
      Rp.Moore.mooreDet m (quaternionHessian e (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value f)) x) := by
  rw [mooreDirichletOperator, Rp.Hld.value_mooreDetField, quaternionHessianField_eq hΩ hΩK α e f hx]
end Rp.Dir
end
end
section
open Set Module
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Hld Rp.Moore
variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
omit [Fintype ι] in
theorem mooreDirichletOperator_latticePeriodic
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (f : Rp.Hld.C2Holder (F := ℝ) hΩK α)
    (hf : LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value f))) :
    LatticePeriodic e b
      (Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value (mooreDirichletOperator hα slots f))) := by
  apply Rp.Hld.latticePeriodic_boundary_field hΩK hKΩ hΩper hKper
    ((hf.quaternionHessian slots).comp (Rp.Moore.mooreDet m))
  intro x hx
  rw [Rp.Hld.boundedZeroExtension_apply _ (hΩK hx)]
  exact mooreDirichletOperator_eq hΩ hα slots f hx
public def periodicMooreDirichletOperator
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : Rp.Hld.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value v)))
    (u : Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    Rp.Hld.LatticeHolderSpace (K := K) (α := α) e b := by
  refine ⟨mooreDirichletOperator hα slots (v + u.val), ?_⟩
  apply mooreDirichletOperator_latticePeriodic hΩ hKΩ hΩper hKper hα slots
  change LatticePeriodic e b
    (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value v + Rp.Hld.C2Holder.value u.val))
  rw [Rp.Hld.boundedZeroExtension_add]
  exact hv.add u.property.2
end Rp.Dir
end
end
section
open Set Module
open scoped ContDiff
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Hld Rp.Moore
variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
local instance periodicC2NormedGroup : NormedAddCommGroup (Rp.Hld.C2Holder (F := ℝ) hΩK α) :=
  inferInstance
local instance periodicC2NormedSpace : NormedSpace ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) :=
  inferInstance
local instance periodicC2Module : Module ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance periodicC2BoundedSMul : IsBoundedSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance periodicC2ContinuousSMul : ContinuousSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
omit [Fintype ι] in
theorem contDiff_periodicMooreDirichletOperator
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : Rp.Hld.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value v))) :
    ContDiff ℝ ∞ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) := by
  apply OAI.Analysis.Normed.Operator.ClosedSubspace.contDiff_infty_of_isometry
    (Rp.Hld.latticeHolder (K := K) (α := α) e b).subtypeₗᵢ
  change ContDiff ℝ ∞ (fun u : Rp.Hld.C2Holder.LatticeDirichletSpace
    (hΩK := hΩK) (α := α) e b ↦ mooreDirichletOperator hα slots (v + u.val))
  let inclusion : Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b →L[ℝ]
      Rp.Hld.C2Holder (F := ℝ) hΩK α :=
    (Rp.Hld.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL
  have hin : ContDiff ℝ ∞ (fun u : Rp.Hld.C2Holder.LatticeDirichletSpace
      (hΩK := hΩK) (α := α) e b ↦ v + inclusion u) :=
    contDiff_const.add inclusion.contDiff
  exact (contDiff_mooreDirichletOperator hα slots ∞).comp hin
end Rp.Dir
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
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Rp.Sch
variable {Z E F : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def parameterFDerivative (f : Z × E → F) (p : Z × E) : Z →L[ℝ] F :=
  fderiv ℝ (fun t => f (t,p.2)) p.1
theorem hasFDerivAt_parameter_slice {f : Z × E → F} {t : Z} {x : E}
    (hf : DifferentiableAt ℝ f (t,x)) :
    HasFDerivAt (fun s => f (s,x))
      ((fderiv ℝ f (t,x)).comp (ContinuousLinearMap.inl ℝ Z E)) t := by
  have hi : HasFDerivAt (fun s : Z => (s,x)) (ContinuousLinearMap.inl ℝ Z E) t := by
    change HasFDerivAt (fun s : Z => (s,x))
      ((ContinuousLinearMap.id ℝ Z).prod (0 : Z →L[ℝ] E)) t
    simpa only [id_eq] using (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  exact hf.hasFDerivAt.comp t hi
theorem parameterFDerivative_eq {f : Z × E → F} {p : Z × E}
    (hf : DifferentiableAt ℝ f p) :
    parameterFDerivative f p =
      (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ Z E) :=
  (hasFDerivAt_parameter_slice hf).fderiv
theorem fderiv_space_slice {f : Z × E → F} {p : Z × E}
    (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (fun x => f (p.1,x)) p.2 =
      (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ Z E) := by
  have hi : HasFDerivAt (fun x : E => (p.1,x)) (ContinuousLinearMap.inr ℝ Z E) p.2 := by
    change HasFDerivAt (fun x : E => (p.1,x))
      ((0 : E →L[ℝ] Z).prod (ContinuousLinearMap.id ℝ E)) p.2
    simpa only [id_eq] using (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact (hf.hasFDerivAt.comp p.2 hi).fderiv
theorem contDiffOn_parameterFDerivative {f : Z × E → F} {U : Set Z}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U}) :
    ContDiffOn ℝ ∞ (parameterFDerivative f) {p | p.1 ∈ U} := by
  have hopen : IsOpen {p : Z × E | p.1 ∈ U} := hU.preimage continuous_fst
  have hd := hf.fderiv_of_isOpen hopen (m := ∞) (by simp)
  apply (hd.clm_comp contDiffOn_const).congr
  intro p hp
  exact parameterFDerivative_eq ((hf p hp).contDiffAt (hopen.mem_nhds hp) |>.differentiableAt (by simp))
theorem contDiffOn_space_fderiv {f : Z × E → F} {U : Set Z}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U}) :
    ContDiffOn ℝ ∞ (fun p : Z × E => fderiv ℝ (fun x => f (p.1,x)) p.2)
      {p | p.1 ∈ U} := by
  have hopen : IsOpen {p : Z × E | p.1 ∈ U} := hU.preimage continuous_fst
  have hd := hf.fderiv_of_isOpen hopen (m := ∞) (by simp)
  apply (hd.clm_comp contDiffOn_const).congr
  intro p hp
  exact fderiv_space_slice ((hf p hp).contDiffAt (hopen.mem_nhds hp) |>.differentiableAt (by simp))
theorem contDiff_fixed_parameter_slice {f : Z × E → F} {U : Set Z}
    (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U}) {t : Z} (ht : t ∈ U) :
    ContDiff ℝ ∞ (fun x => f (t,x)) := by
  rw [← contDiffOn_univ]
  exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ht)
end Rp.Sch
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
open Set Metric Module
noncomputable section
namespace Rp.Sch
open Rp.Dir Rp.Hld
variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
theorem exists_periodic_holder_control_ball
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ (f : E → F) (T : Rp.Hld.HolderMap {x | r x ≤ 0} F α) (M : ℝ),
      0 ≤ M → Rp.Dir.LatticePeriodic e b f →
      (∀ x ∈ closedBall 0 R, DifferentiableAt ℝ f x) →
      (∀ x ∈ closedBall 0 R, ‖f x‖ ≤ M) →
      (∀ x ∈ closedBall 0 R, ‖fderiv ℝ f x‖ ≤ M) →
      (∀ x, Rp.Hld.HolderMap.value T x = f x) → ‖T‖ ≤ 4 * M := by
  let S := Rp.Dir.latticeSublevelCell e b K r
  have hS : IsCompact S := Rp.Dir.isCompact_latticeSublevelCell e b hK hr
  obtain ⟨R₀,hR₀⟩ := hS.cthickening.exists_bound_of_continuousOn
    (f := fun x : E => x) continuous_id.continuousOn
  let R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hball : cthickening 1 S ⊆ closedBall 0 R := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right] using (hR₀ x hx).trans (le_max_left R₀ 1)
  have hsub : S ⊆ cthickening 1 S := by
    intro x hx
    exact ((closedBall_subset_cthickening_singleton x 1).trans
      (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hx))) (by simp)
  refine ⟨R,hR,?_⟩
  intro f T M hM hp hd hf hD hT
  have hnorm (x) (hx : r x ≤ 0) : ‖f x‖ ≤ M := by
    rw [← hp.representative x]
    exact hf _ (hball (hsub (Rp.Dir.latticeRepresentative_mem_sublevelCell e b hrp hbounded hx)))
  have hlocal : ∀ x ∈ cthickening 1 S, ∀ y ∈ cthickening 1 S,
      ‖f x-f y‖ ≤ (2*M)*dist x y^α := by
    intro x hx y hy
    by_cases hxy : dist x y ≤ 1
    · have h := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
        hd hD (hball hy) (hball hx)
      have hm : ‖f x-f y‖ ≤ M*dist x y := by simpa only [dist_eq_norm] using h
      have hpw := Real.self_le_rpow_of_le_one dist_nonneg hxy hα1
      exact hm.trans ((mul_le_mul_of_nonneg_left hpw hM).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α)))
    · have hpw : 1 ≤ dist x y^α := Real.one_le_rpow (le_of_not_ge hxy) hα
      have hn : ‖f x-f y‖ ≤ 2*M := (norm_sub_le _ _).trans
        (by linarith [hf x (hball hx),hf y (hball hy)])
      exact hn.trans (le_mul_of_one_le_right (by positivity) hpw)
  have hholder := Rp.Dir.lattice_holder_of_thickened_cell e b hrp hbounded
    (fun _ : Unit => f) (fun _ => hp) hα (by positivity : 0 ≤ 2*M) hM
    (fun _ => hnorm) (fun _ x hx y hy => hlocal x hx.1 y hy.1)
  apply Rp.Hld.HolderMap.norm_le_of_bounds hα (by positivity : 0 ≤ 4*M)
  · intro x
    rw [hT]
    exact (hnorm x x.property).trans (by linarith)
  · intro x y
    rw [hT,hT]
    simpa only [show 2*M+2*M = 4*M by ring,Subtype.dist_eq] using
      hholder () x x.property y y.property
end Rp.Sch
end
end
section
open Set Filter Metric Module
open scoped Topology
noncomputable section
namespace Rp.Sch
open Rp.Dir Rp.Hld
variable {E P V F I A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I]
  [TopologicalSpace A]
public def compactParameterCurry {S : Set E} (f : A → E → F)
    (hf : Continuous (fun z : A × E => f z.1 z.2)) (a : A) : C(S,F) :=
  ⟨fun x => f a x, hf.comp (continuous_const.prodMk continuous_subtype_val)⟩
omit [NormedSpace ℝ E] [ProperSpace E] [NormedSpace ℝ F] in
theorem continuous_compactParameterCurry {S : Set E} [CompactSpace S]
    (f : A → E → F) (hf : Continuous (fun z : A × E => f z.1 z.2)) :
    Continuous (compactParameterCurry (S := S) f hf) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
theorem continuous_periodic_holder_family
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (f : A → E → F) (T : A → Rp.Hld.HolderMap {x | r x ≤ 0} F α)
    (hf : Continuous (fun z : A × E => f z.1 z.2))
    (hD : Continuous (fun z : A × E => fderiv ℝ (f z.1) z.2))
    (hd : ∀ a x, DifferentiableAt ℝ (f a) x)
    (hp : ∀ a, Rp.Dir.LatticePeriodic e b (f a))
    (hT : ∀ a x, Rp.Hld.HolderMap.value (T a) x = f a x) : Continuous T := by
  obtain ⟨R,hR,hcontrol⟩ := exists_periodic_holder_control_ball
    (F := F) e b hK hr hrp hbounded hα hα1
  let S := closedBall (0 : E) R
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) R)
  let c := compactParameterCurry (S := S) f hf
  let d := compactParameterCurry (S := S) (fun a x => fderiv ℝ (f a) x) hD
  have hc : Continuous c := continuous_compactParameterCurry f hf
  have hdc : Continuous d := continuous_compactParameterCurry _ hD
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hce : ∀ᶠ t in 𝓝 a, dist (c t) (c a) < ε/8 :=
    (Metric.tendsto_nhds.mp (hc.continuousAt (x := a))) (ε/8) (by positivity)
  have hde : ∀ᶠ t in 𝓝 a, dist (d t) (d a) < ε/8 :=
    (Metric.tendsto_nhds.mp (hdc.continuousAt (x := a))) (ε/8) (by positivity)
  filter_upwards [hce,hde] with t ht hdt
  have hB x (hx : x ∈ S) : ‖f t x-f a x‖ ≤ ε/8 := by
    have h := ContinuousMap.norm_coe_le_norm (c t-c a) ⟨x,hx⟩
    exact h.trans (le_of_lt (by simpa only [dist_eq_norm] using ht))
  have hDB x (hx : x ∈ S) : ‖fderiv ℝ (f t) x-fderiv ℝ (f a) x‖ ≤ ε/8 := by
    have h := ContinuousMap.norm_coe_le_norm (d t-d a) ⟨x,hx⟩
    exact h.trans (le_of_lt (by simpa only [dist_eq_norm] using hdt))
  have hnorm := hcontrol (fun x => f t x-f a x) (T t-T a) (ε/8) (by positivity)
    (fun x l => by dsimp only; rw [hp t x l,hp a x l])
    (fun x _ => (hd t x).sub (hd a x)) hB
    (fun x hx => by
      have he : fderiv ℝ (fun x => f t x-f a x) x =
          fderiv ℝ (f t) x-fderiv ℝ (f a) x := by
        simpa only [Pi.sub_apply] using! fderiv_sub (hd t x) (hd a x)
      rw [he]
      exact hDB x hx)
    (fun x => by change Rp.Hld.HolderMap.value (T t) x-Rp.Hld.HolderMap.value (T a) x = _; rw [hT,hT])
  rw [dist_eq_norm]
  exact hnorm.trans_lt (by linarith)
end Rp.Sch
end
end
section
open Set Filter Metric Module
open scoped Topology ContDiff
noncomputable section
namespace Rp.Sch
open Rp.Dir Rp.Hld
variable {Z E P V F ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
theorem exists_periodic_parameter_family
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    {U : Set Z} (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, Rp.Dir.LatticePeriodic e b (fun x => f (t,x))) :
    ∃ T : Z → Rp.Hld.HolderMap {x | r x ≤ 0} F α,
      ∀ t ∈ U, ∀ x, Rp.Hld.HolderMap.value (T t) x = f (t,x) := by
  classical
  have he t (ht : t ∈ U) := Rp.Dir.exists_periodic_holder_field e b hK hr hrp hbounded
    (fun x => f (t,x)) ((contDiff_fixed_parameter_slice hf ht).of_le (by norm_cast))
    (hp t ht) hα hα1
  let T (t : Z) : Rp.Hld.HolderMap {x | r x ≤ 0} F α :=
    if ht : t ∈ U then (he t ht).choose else 0
  refine ⟨T,?_⟩
  intro t ht x
  simpa only [T,dif_pos ht] using (he t ht).choose_spec x
theorem continuousOn_periodic_parameter_family
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, Rp.Dir.LatticePeriodic e b (fun x => f (t,x)))
    (T : Z → Rp.Hld.HolderMap {x | r x ≤ 0} F α)
    (hT : ∀ t ∈ U, ∀ x, Rp.Hld.HolderMap.value (T t) x = f (t,x)) : ContinuousOn T U := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_periodic_holder_family e b hK hr hrp hbounded hα hα1
    (fun t : U => fun x => f (t,x)) (fun t : U => T t)
  · exact hf.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) (fun p => p.1.property)
  · exact (contDiffOn_space_fderiv hU hf).continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) (fun p => p.1.property)
  · intro t x
    exact (contDiff_fixed_parameter_slice hf t.property).differentiable (by simp) x
  · intro t
    exact hp t t.property
  · intro t x
    exact hT t t.property x
omit [ProperSpace E] [Fintype ι] in
theorem parameterFDerivative_latticePeriodic
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {U : Set Z} (hU : IsOpen U)
    {f : Z × E → F} (hp : ∀ t ∈ U, Rp.Dir.LatticePeriodic e b (fun x => f (t,x)))
    {t : Z} (ht : t ∈ U) :
    Rp.Dir.LatticePeriodic e b (fun x => parameterFDerivative f (t,x)) := by
  intro x l
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hU.mem_nhds ht] with s hs
  exact hp s hs x l
theorem hasFDerivAt_periodic_parameter_family
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, Rp.Dir.LatticePeriodic e b (fun x => f (t,x)))
    (T : Z → Rp.Hld.HolderMap {x | r x ≤ 0} F α)
    (S : Z → Rp.Hld.HolderMap {x | r x ≤ 0} (Z →L[ℝ] F) α)
    (hT : ∀ t ∈ U, ∀ x, Rp.Hld.HolderMap.value (T t) x = f (t,x))
    (hS : ∀ t ∈ U, ∀ x, Rp.Hld.HolderMap.value (S t) x = parameterFDerivative f (t,x))
    {a : Z} (ha : a ∈ U) : HasFDerivAt T (holderTranspose (S a)) a := by
  have hpD : ∀ t ∈ U, Rp.Dir.LatticePeriodic e b (fun x => parameterFDerivative f (t,x)) :=
    fun t ht => parameterFDerivative_latticePeriodic e b hU hp ht
  have hcS := continuousOn_periodic_parameter_family e b hK hr hrp hbounded hα hα1 hU
    (parameterFDerivative f) (contDiffOn_parameterFDerivative hU hf) hpD S hS
  apply hasFDerivAt_holder_of_pointwise hU ha
    (holderTransposeCLM.continuous.continuousAt.comp (hcS.continuousAt (hU.mem_nhds ha)))
  intro t ht x
  have hdiff : DifferentiableAt ℝ f (t,(x : E)) :=
    ((hf (t,x) ht).contDiffAt ((hU.preimage continuous_fst).mem_nhds ht)).differentiableAt (by simp)
  have hd := hasFDerivAt_parameter_slice hdiff
  rw [← parameterFDerivative_eq hdiff,← hS t ht x] at hd
  have hd' : HasFDerivAt (fun s => Rp.Hld.HolderMap.value (T s) x) (Rp.Hld.HolderMap.value (S t) x) t := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds ht] with s hs
    exact hT s hs x
  convert hd' using 1
  ext z
  rfl
end Rp.Sch
end
end
section
open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace Rp.Sch
open Rp.Dir Rp.Hld
universe u
variable {Z : Type} {E P V : Type*} {F : Type u} {ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
local instance smoothParameterFunctionGroup : NormedAddCommGroup (Z →L[ℝ] F) := inferInstance
local instance smoothParameterFunctionSpace : NormedSpace ℝ (Z →L[ℝ] F) := inferInstance
local instance smoothParameterHolderGroup {S : Set E} {a : ℝ} :
    NormedAddCommGroup (Rp.Hld.HolderMap S F a) := inferInstance
local instance smoothParameterHolderSpace {S : Set E} {a : ℝ} :
    NormedSpace ℝ (Rp.Hld.HolderMap S F a) := inferInstance
local instance smoothParameterTargetGroup {S : Set E} {a : ℝ} :
    NormedAddCommGroup (Z →L[ℝ] Rp.Hld.HolderMap S F a) := inferInstance
local instance smoothParameterTargetSpace {S : Set E} {a : ℝ} :
    NormedSpace ℝ (Z →L[ℝ] Rp.Hld.HolderMap S F a) := inferInstance
theorem contDiffOn_periodic_parameter_family_nat
    (q : ℕ) (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, Rp.Dir.LatticePeriodic e b (fun x => f (t,x)))
    (T : Z → Rp.Hld.HolderMap {x | r x ≤ 0} F α)
    (hT : ∀ t ∈ U, ∀ x, Rp.Hld.HolderMap.value (T t) x = f (t,x)) :
    ContDiffOn ℝ q T U := by
  induction q generalizing F with
  | zero =>
      exact contDiffOn_zero.mpr (continuousOn_periodic_parameter_family
        e b hK hr hrp hbounded hα hα1 hU f hf hp T hT)
  | succ q ih =>
      have hfD := contDiffOn_parameterFDerivative hU hf
      have hpD : ∀ t ∈ U, Rp.Dir.LatticePeriodic e b (fun x => parameterFDerivative f (t,x)) :=
        fun t ht => parameterFDerivative_latticePeriodic e b hU hp ht
      obtain ⟨S,hS⟩ := exists_periodic_parameter_family e b hK hr hrp hbounded hα hα1
        (parameterFDerivative f) hfD hpD
      have hd t (ht : t ∈ U) : HasFDerivAt T (holderTranspose (S t)) t :=
        hasFDerivAt_periodic_parameter_family e b hK hr hrp hbounded hα hα1 hU
          f hf hp T S hT hS ht
      have hs := ih (parameterFDerivative f) hfD hpD S hS
      have hg : ContDiffOn ℝ q (fun t => holderTranspose (S t)) U :=
        by
          let L : Rp.Hld.HolderMap {x | r x ≤ 0} (Z →L[ℝ] F) α →L[ℝ]
              (Z →L[ℝ] Rp.Hld.HolderMap {x | r x ≤ 0} F α) := holderTransposeCLM
          have hL : ContDiff ℝ q L := L.contDiff
          simpa only [Function.comp_def] using! hL.comp_contDiffOn hs
      rw [show (↑(q+1) : ℕ∞ω) = (q : ℕ∞ω)+1 by simp,
        contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt,by simp,?_⟩
      exact hg.congr (fun t ht => (hd t ht).fderiv)
theorem contDiffOn_periodic_parameter_family
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, Rp.Dir.LatticePeriodic e b (fun x => f (t,x)))
    (T : Z → Rp.Hld.HolderMap {x | r x ≤ 0} F α)
    (hT : ∀ t ∈ U, ∀ x, Rp.Hld.HolderMap.value (T t) x = f (t,x)) :
    ContDiffOn ℝ ∞ T U := by
  rw [contDiffOn_infty]
  intro q
  exact contDiffOn_periodic_parameter_family_nat q e b hK hr hrp hbounded hα hα1 hU f hf hp T hT
theorem exists_smooth_periodic_parameter_family
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, Rp.Dir.LatticePeriodic e b (fun x => f (t,x))) :
    ∃ T : Z → Rp.Hld.HolderMap {x | r x ≤ 0} F α, ContDiffOn ℝ ∞ T U ∧
      ∀ t ∈ U, ∀ x, Rp.Hld.HolderMap.value (T t) x = f (t,x) := by
  obtain ⟨T,hT⟩ := exists_periodic_parameter_family e b hK hr hrp hbounded hα hα1 f hf hp
  exact ⟨T,contDiffOn_periodic_parameter_family e b hK hr hrp hbounded hα hα1 hU f hf hp T hT,hT⟩
end Rp.Sch
end
end
section
open Set Module
open scoped ContDiff
noncomputable section
namespace Rp.Sch
open Rp.Dir Rp.Hld
variable {Z : Type} {E P V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public structure ParameterJetFields (r : E → ℝ) (α : ℝ) (U : Set Z)
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) where
  jacobian : Z → Rp.Hld.HolderMap {x | r x ≤ 0} (E →L[ℝ] E) α
  curvature : Z → Rp.Hld.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E) α
  background : Z → Rp.Hld.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] ℝ) α
  source : Z → Rp.Hld.HolderMap {x | r x ≤ 0} ℝ α
  jacobian_smooth : ContDiffOn ℝ ∞ jacobian U
  curvature_smooth : ContDiffOn ℝ ∞ curvature U
  background_smooth : ContDiffOn ℝ ∞ background U
  source_smooth : ContDiffOn ℝ ∞ source U
  jacobian_periodic : ∀ z ∈ U, Rp.Dir.LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value (jacobian z)))
  curvature_periodic : ∀ z ∈ U, Rp.Dir.LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value (curvature z)))
  background_periodic : ∀ z ∈ U, Rp.Dir.LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value (background z)))
  source_periodic : ∀ z ∈ U, Rp.Dir.LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value (source z)))
theorem exists_parameterJetFields
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (J : Z × E → E →L[ℝ] E) (T : Z × E → E →L[ℝ] E →L[ℝ] E)
    (B : Z × E → E →L[ℝ] E →L[ℝ] ℝ) (f : Z × E → ℝ)
    (hJ : ContDiffOn ℝ ∞ J {p | p.1 ∈ U}) (hT : ContDiffOn ℝ ∞ T {p | p.1 ∈ U})
    (hB : ContDiffOn ℝ ∞ B {p | p.1 ∈ U}) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hpJ : ∀ z ∈ U, Rp.Dir.LatticePeriodic e b (fun x => J (z,x)))
    (hpT : ∀ z ∈ U, Rp.Dir.LatticePeriodic e b (fun x => T (z,x)))
    (hpB : ∀ z ∈ U, Rp.Dir.LatticePeriodic e b (fun x => B (z,x)))
    (hpf : ∀ z ∈ U, Rp.Dir.LatticePeriodic e b (fun x => f (z,x))) :
    ∃ C : ParameterJetFields r α U e b,
      (∀ z ∈ U, ∀ x, Rp.Hld.HolderMap.value (C.jacobian z) x = J (z,x)) ∧
      (∀ z ∈ U, ∀ x, Rp.Hld.HolderMap.value (C.curvature z) x = T (z,x)) ∧
      (∀ z ∈ U, ∀ x, Rp.Hld.HolderMap.value (C.background z) x = B (z,x)) ∧
      (∀ z ∈ U, ∀ x, Rp.Hld.HolderMap.value (C.source z) x = f (z,x)) := by
  obtain ⟨Jh,hJs,hJv⟩ := exists_smooth_periodic_parameter_family e b hK hr hrp hbounded hα hα1 hU J hJ hpJ
  obtain ⟨Th,hTs,hTv⟩ := exists_smooth_periodic_parameter_family e b hK hr hrp hbounded hα hα1 hU T hT hpT
  obtain ⟨Bh,hBs,hBv⟩ := exists_smooth_periodic_parameter_family e b hK hr hrp hbounded hα hα1 hU B hB hpB
  obtain ⟨fh,hfs,hfv⟩ := exists_smooth_periodic_parameter_family e b hK hr hrp hbounded hα hα1 hU f hf hpf
  refine ⟨⟨Jh,Th,Bh,fh,hJs,hTs,hBs,hfs,?_,?_,?_,?_⟩,hJv,hTv,hBv,hfv⟩
  · exact fun z hz => holder_periodic_of_actual e b hrp (Jh z) _ (hpJ z hz) (hJv z hz)
  · exact fun z hz => holder_periodic_of_actual e b hrp (Th z) _ (hpT z hz) (hTv z hz)
  · exact fun z hz => holder_periodic_of_actual e b hrp (Bh z) _ (hpB z hz) (hBv z hz)
  · exact fun z hz => holder_periodic_of_actual e b hrp (fh z) _ (hpf z hz) (hfv z hz)
end Rp.Sch
end
end
section
open Set Module
open scoped ContDiff
noncomputable section
namespace Rp.Sch
open Rp.Dir Rp.Hld
variable {E P V I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I]
omit [ProperSpace E] [Fintype I] in
theorem latticePeriodic_comp_equivariant {F : Type*}
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {g : E → F} (hg : Rp.Dir.LatticePeriodic e b g)
    (φ : E → E) (hφ : ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      φ (x+e.symm ((l:P),0)) = φ x+e.symm ((l:P),0)) :
    Rp.Dir.LatticePeriodic e b (g ∘ φ) := by
  intro x l
  change g (φ (e.symm ((e x).1+(l:P),(e x).2))) = g (φ x)
  rw [Rp.Dir.lattice_translate_eq,add_comm (e.symm ((l:P),0)) x,hφ l]
  have h := hg (φ x) l
  simpa only [Rp.Dir.lattice_translate_eq,add_comm (e.symm ((l:P),0)) (φ x)] using h
end Rp.Sch
end
end
section
open Set Module
open scoped ContDiff
noncomputable section
namespace Rp.Sch
open Rp.Dir Rp.Hld
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : E → ℝ} {α : ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
public def physicalPushback (B₀ : E → ℝ) (Ψ : E → E)
    (v : Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) (x : E) : ℝ :=
  B₀ x + Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value v.val) (Ψ x)
omit [ProperSpace E] [Fintype ι] in
theorem contDiffOn_physicalPushback_of_mapsTo {B₀ : E → ℝ} {Ψ : E → E}
    (hr : Continuous r) (hB : ContDiff ℝ 2 B₀) (hΨ : ContDiff ℝ 2 Ψ)
    (hmap : MapsTo Ψ {x | r x < 0} {x | r x < 0})
    (v : Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    ContDiffOn ℝ 2 (physicalPushback B₀ Ψ v) {x | r x < 0} :=
  hB.contDiffOn.add ((Rp.Hld.C2Holder.contDiffOn_value
    (isOpen_lt hr continuous_const) v.val).comp hΨ.contDiffOn hmap)
omit [ProperSpace E] [Fintype ι] in
theorem continuousOn_physicalPushback_of_mapsTo {B₀ : E → ℝ} {Ψ : E → E}
    (hB : Continuous B₀) (hΨ : Continuous Ψ)
    (hmap : MapsTo Ψ {x | r x ≤ 0} {x | r x ≤ 0})
    (v : Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    ContinuousOn (physicalPushback B₀ Ψ v) {x | r x ≤ 0} :=
  hB.continuousOn.add ((Rp.Hld.continuousOn_boundedZeroExtension _).comp hΨ.continuousOn hmap)
omit [ProperSpace E] [Fintype ι] in
theorem physicalPushback_boundary_of_mapsTo {B₀ : E → ℝ} {Ψ : E → E}
    (hmap : MapsTo Ψ {x | r x = 0} {x | r x = 0})
    (v : Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
    {x : E} (hx : r x = 0) : physicalPushback B₀ Ψ v x = B₀ x := by
  have hΨx : r (Ψ x) = 0 := hmap hx
  unfold physicalPushback
  rw [Rp.Hld.boundedZeroExtension_apply (Rp.Hld.C2Holder.value v.val)
    (show Ψ x ∈ {x | r x ≤ 0} from hΨx.le)]
  have hz := v.property.1 (⟨Ψ x,hΨx.le⟩ : {x | r x ≤ 0})
    (show Ψ x ∉ {x | r x < 0} by simp only [Set.mem_ofPred_eq,hΨx,lt_self_iff_false,not_false_eq_true])
  rw [hz,add_zero]
omit [ProperSpace E] [Fintype ι] in
theorem latticePeriodic_physicalPushback {B₀ : E → ℝ} {Ψ : E → E}
    (hB : Rp.Dir.LatticePeriodic e b B₀)
    (hΨ : ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      Ψ (x+e.symm ((l:P),0)) = Ψ x+e.symm ((l:P),0))
    (v : Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    Rp.Dir.LatticePeriodic e b (physicalPushback B₀ Ψ v) :=
  hB.add (latticePeriodic_comp_equivariant e b v.property.2 Ψ hΨ)
omit [ProperSpace E] [Fintype ι] in
theorem physicalPushback_pullback {B₀ : E → ℝ} {Φ Ψ : E → E}
    (hinv : Function.LeftInverse Ψ Φ)
    (v : Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
    (x : {x | r x ≤ 0}) :
    physicalPushback B₀ Ψ v (Φ x) - B₀ (Φ x) = Rp.Hld.C2Holder.value v.val x := by
  simp only [physicalPushback,hinv x,Rp.Hld.boundedZeroExtension_apply _ x.property,add_sub_cancel_left]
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
open Set Filter
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace Rp.Hld.C2Holder
end Rp.Hld.C2Holder
namespace Rp.Dir
open Rp.Quat Rp.Hld Rp.Moore
theorem quaternionHessianField_eq_of_secondDerivative_eq {n s : ℕ}
    {Ω K : Set (Rp.Dir.CoordinateSpace n s)} {hΩK : Ω ⊆ K} {α : ℝ} (slots : Fin s → Rp.Dir.Q)
    (g : C2Holder (F := ℝ) hΩK α) (f : Rp.Dir.CoordinateSpace n s → ℝ) (x : K)
    (h : Rp.Hld.C2Holder.secondDerivative g x = fderiv ℝ (fderiv ℝ f) x) :
    Rp.Hld.HolderMap.value (Rp.Dir.quaternionHessianField hΩK α slots g) x = Rp.Dir.quaternionHessian slots f x := by
  change Rp.Quat.hessianMap slots (fun i j ↦ Rp.Hld.C2Holder.secondDerivative g x
    (Rp.Dir.coordinateVector i) (Rp.Dir.coordinateVector j)) = _
  rw [h]
  rfl
end Rp.Dir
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
namespace Rp.Ell
open Set Metric
theorem compact_family_fixed_holder_of_local
    {X E P : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    {K : Set X} (hK : IsCompact K) (F : P → X → E)
    (N : P → ℝ) (hN : ∀ p, 0 ≤ N p) {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ x ∈ K, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ p y, y ∈ K → dist y x ≤ r →
        ‖F p y‖ ≤ C * N p ∧
        ∀ z, z ∈ K → dist z x ≤ r →
          ‖F p y - F p z‖ ≤ C * N p * dist y z ^ α) :
    ∃ C : ℝ, 0 < C ∧
      (∀ p x, x ∈ K → ‖F p x‖ ≤ C * N p) ∧
      (∀ p x, x ∈ K → ∀ y, y ∈ K → ‖F p x - F p y‖ ≤ C * N p * dist x y ^ α) := by
  classical
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · subst K
    exact ⟨1, zero_lt_one, by simp, by simp⟩
  choose r C hr hC hloc using fun x : K => hlocal x x.property
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball (x : X) (r x / 2))
    (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, by simpa using half_pos (hr ⟨x, hx⟩)⟩)
  have htn : t.Nonempty := by
    obtain ⟨x, hx⟩ := hKn
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨i, hi⟩
  let δ := t.inf' htn (fun i => r i / 2)
  let C₀ := t.sup' htn C
  have hδ : 0 < δ := (Finset.lt_inf'_iff htn).2 (fun i _ => half_pos (hr i))
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ _
  have hC₀ : 0 < C₀ := by
    obtain ⟨i, hi⟩ := htn
    exact lt_of_lt_of_le (hC i) (Finset.le_sup' C hi)
  have hnorm : ∀ p y, y ∈ K → ‖F p y‖ ≤ C₀ * N p := by
    intro p y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (ht hy)
    have hyi' : dist y (i : X) < r i / 2 := hyi
    exact (hloc i p y hy (by linarith [hr i])).1.trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' C hi) (hN p))
  let D := C₀ + 2 * C₀ / δ ^ α + 1
  have hterm : 0 ≤ 2 * C₀ / δ ^ α := by positivity
  have hCD : C₀ ≤ D := by dsimp [D]; linarith
  have hDD : 2 * C₀ / δ ^ α ≤ D := by dsimp [D]; linarith
  refine ⟨D, by dsimp [D]; positivity, ?_, ?_⟩
  · intro p x hx
    exact (hnorm p x hx).trans (mul_le_mul_of_nonneg_right hCD (hN p))
  · intro p x hx y hy
    by_cases hclose : dist x y < δ
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
      have hδi : δ ≤ r i / 2 := Finset.inf'_le _ hi
      have hxi' : dist x (i : X) < r i / 2 := hxi
      have hyi : dist y (i : X) ≤ r i := by
        have ht' := dist_triangle y x (i : X)
        rw [dist_comm y x] at ht'
        linarith
      have hh := (hloc i p x hx (by linarith)).2 y hy hyi
      exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((Finset.le_sup' C hi).trans hCD) (hN p))
          (Real.rpow_nonneg dist_nonneg _))
    · have hfar : δ ≤ dist x y := le_of_not_gt hclose
      have hp : δ ^ α ≤ dist x y ^ α := Real.rpow_le_rpow hδ.le hfar hα.le
      calc
        ‖F p x - F p y‖ ≤ ‖F p x‖ + ‖F p y‖ := norm_sub_le _ _
        _ ≤ 2 * C₀ * N p := by linarith [hnorm p x hx, hnorm p y hy]
        _ = (2 * C₀ / δ ^ α) * N p * δ ^ α := by field_simp
        _ ≤ (2 * C₀ / δ ^ α) * N p * dist x y ^ α :=
          mul_le_mul_of_nonneg_left hp (mul_nonneg hterm (hN p))
        _ ≤ D * N p * dist x y ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDD (hN p))
            (Real.rpow_nonneg dist_nonneg _)
end Rp.Ell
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
end Rp.Hld.C2Holder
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
end Rp.Ell
end
end
section
noncomputable section
open Set Metric
namespace Rp.Hld.C2Holder
open Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance gradientLocalFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance gradientLocalFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance gradientLocalSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance gradientLocalSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem chart_first_jet_holder_bound
    {Ω K S : Set E} (hΩK : Ω ⊆ K) (hS : IsOpen S) (hconv : Convex ℝ S)
    (hcompact : IsCompact (closure S)) {G P : E → E}
    (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {a : E} {ρ α : ℝ} (hρ : ρ ≤ 1/2) (hα1 : α ≤ 1)
    (hPK : MapsTo P (closedBall a ρ ∩ K) (closure S))
    (hleft : ∀ x ∈ closedBall a ρ ∩ K, G (P x) = x) :
    ∃ C > 0, ∀ U : C2Holder (F := ℝ) hΩK α,
      ∀ x ∈ closedBall a ρ, x ∈ K → ∀ y ∈ closedBall a ρ, y ∈ K →
      ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
        C*‖U‖*dist x y^α := by
  obtain ⟨L₀,hL₀⟩ := hcompact.exists_bound_of_continuousOn (hG.continuous_fderiv one_ne_zero).continuousOn
  let L := max 1 L₀
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hDG (x) (hx : x ∈ closure S) : ‖fderiv ℝ G x‖ ≤ L :=
    (hL₀ x hx).trans (le_max_right _ _)
  obtain ⟨M,hM,_,hLip⟩ := Rp.Dir.smooth_jet_compact_holder_bound P hP (isCompact_closedBall a ρ)
    (by norm_num : (0 : ℝ) ≤ 1) le_rfl
  refine ⟨L*M, mul_pos hL hM, ?_⟩
  intro U x hx hxK y hy hyK
  have hxP := hPK ⟨hx,hxK⟩
  have hyP := hPK ⟨hy,hyK⟩
  have hh := U.chart_first_lipschitz hS hconv hG hGK hGΩ hL.le hDG hxP hyP
  have hfirst :
      ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
        L*‖U‖*‖P x-P y‖ := by
    rw [boundedZeroExtension_apply _ hxK, boundedZeroExtension_apply _ hyK]
    simpa only [hleft x ⟨hx,hxK⟩, hleft y ⟨hy,hyK⟩] using hh
  have hp : ‖P x-P y‖ ≤ M*dist x y := by
    simpa only [Real.rpow_one] using hLip x hx y hy
  have hdist : dist x y ≤ 1 := by
    have hxy := dist_triangle x a y
    have hxa : dist x a ≤ ρ := hx
    have hay : dist a y ≤ ρ := by simpa only [mem_closedBall, dist_comm] using hy
    linarith
  have hrpow : dist x y ≤ dist x y^α := Real.self_le_rpow_of_le_one dist_nonneg hdist hα1
  calc
    _ ≤ L*‖U‖*(M*dist x y) := hfirst.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    _ ≤ L*‖U‖*(M*(dist x y^α)) := by gcongr
    _ = _ := by ring
end Rp.Hld.C2Holder
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Rp.Hld.C2Holder
open Rp.Ell
variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
local instance gradientBoundaryFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance gradientBoundaryFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
omit [DecidableEq I] in
theorem boundary_first_jet_holder_bound
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ I)) (k : Fin m) {r : (EuclideanSpace ℝ I) → ℝ}
    (hr : ContDiff ℝ ∞ r)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {a : (EuclideanSpace ℝ I)} (ha : r a = 0) (hreg : fderiv ℝ r a ≠ 0)
    {α : ℝ} (hα1 : α ≤ 1) :
    ∃ ρ > 0, ∃ C > 0, ∀ U : C2Holder (F := ℝ) hΩK α,
      ∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
      ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
        C*‖U‖*dist x y^α := by
  obtain ⟨c,G,P,hc,hG,hP,hG0,hchart⟩ :=
    Rp.Ell.exists_physical_smooth_coordinate_chart e k hr a hreg
  let S := Rp.Ell.positiveIsometryHalfPatch e k
  have hclosed (z : (EuclideanSpace ℝ I)) (hz : z ∈ closure S) :
      e.symm z ∈ Rp.Ell.closedCoordinateHalfPatch k 0 (1/2) := by
    simpa only [S, Rp.Ell.closure_positiveIsometryHalfPatch, mem_preimage] using hz
  have hball (z : (EuclideanSpace ℝ I)) (hz : z ∈ closure S) : z ∈ closedBall 0 2 := by
    have hn : ‖z‖ ≤ (1/2 : ℝ) := by
      simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using (hclosed z hz).1
    simpa only [mem_closedBall, dist_zero_right] using hn.trans (by norm_num)
  have hGK : MapsTo G (closure S) {x | r x ≤ 0} := by
    intro z hz
    have h := (hchart z (hball z hz)).2
    have hp : 0 ≤ e.symm z k := (hclosed z hz).2
    change r (G z) ≤ 0
    rw [ha, sub_zero] at h
    nlinarith
  have hGΩ : MapsTo G S {x | r x < 0} := by
    intro z hz
    have hp : 0 < e.symm z k := hz.2
    have h := (hchart z (hball z (subset_closure hz))).2
    change r (G z) < 0
    rw [ha, sub_zero] at h
    nlinarith
  obtain ⟨R,hR,V,_,_,hRV,hleft,hPV⟩ := Rp.Ell.exists_level_chart_coverage hc
    (hP.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hG0
    (hchart 0 (mem_closedBall_self (by norm_num))).1
    (fun z hz => (hchart z hz).2) ha (by norm_num : (0 : ℝ) < 1/4)
  let ρ := min R (1/2)
  have hρ : 0 < ρ := lt_min hR (by norm_num)
  have hsmall : closedBall a ρ ⊆ closedBall a R := closedBall_subset_closedBall (min_le_left _ _)
  have hmaps : MapsTo P (closedBall a ρ ∩ {x | r x ≤ 0}) (closure S) := by
    intro x hx
    have hp := hPV ⟨hsmall hx.1,hx.2⟩
    change P x ∈ closure (Rp.Ell.positiveIsometryHalfPatch e k)
    rw [Rp.Ell.closure_positiveIsometryHalfPatch]
    change e.symm (P x) ∈ Rp.Ell.closedCoordinateHalfPatch k 0 (1/2)
    refine ⟨?_,hp.2⟩
    have hn : ‖P x‖ < (1/4 : ℝ) := by simpa only [mem_ball, dist_zero_right] using hp.1
    simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hn.le.trans (by norm_num)
  obtain ⟨C,hC,hbound⟩ := C2Holder.chart_first_jet_holder_bound hΩK
    (Rp.Ell.isOpen_positiveIsometryHalfPatch e k) (Rp.Ell.convex_positiveIsometryHalfPatch e k)
    (Rp.Ell.isCompact_closure_positiveIsometryHalfPatch e k)
    (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hP.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hGK hGΩ
    (min_le_right R (1/2)) hα1 hmaps
    (fun x hx => hleft x (hRV (hsmall hx.1)))
  exact ⟨ρ,hρ,C,hC,hbound⟩
end Rp.Hld.C2Holder
end
end
section
noncomputable section
open Set Module
namespace Rp.Hld.C2Holder
open Rp.Dir
variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
local instance gradientPeriodFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance gradientPeriodFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
omit [Fintype ι] in
theorem latticePeriodic_firstDerivative (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : Rp.Dir.LatticePeriodic e b (fun x => x ∈ Ω))
    (hKper : Rp.Dir.LatticePeriodic e b (fun x => x ∈ K))
    (u : C2Holder (F := F) hΩK α)
    (hu : Rp.Dir.LatticePeriodic e b (boundedZeroExtension (C2Holder.value u))) :
    Rp.Dir.LatticePeriodic e b (boundedZeroExtension (C2Holder.firstDerivative u)) := by
  apply latticePeriodic_boundary_field hΩK hKΩ hΩper hKper hu.fderiv
  intro x hx
  rw [boundedZeroExtension_apply _ (hΩK hx)]
  exact (C2Holder.genuine_derivatives hΩ u hx).1.symm
end Rp.Hld.C2Holder
end
end
section
noncomputable section
open Set Metric Module
open scoped BoundedContinuousFunction
namespace Rp.Hld.C2Holder
open Rp.Dir
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance gradientGlobalFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance gradientGlobalFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
theorem uniform_lattice_gradient_holder_of_local
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    (hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ a, r a ≤ 0 → ∃ ρ > 0, ∃ C > 0,
      ∀ U : C2Holder (F := ℝ) hΩK α,
        ∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
        ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
          C*‖U‖*dist x y^α) :
    ∃ C > 0, ∀ U : C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b,
      ∀ x y : {x | r x ≤ 0},
        ‖C2Holder.firstDerivative U.val x-C2Holder.firstDerivative U.val y‖ ≤ C*‖U‖*dist x y^α := by
  let Z := C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b
  let g : Z → E → (E →L[ℝ] ℝ) := fun U => boundedZeroExtension (C2Holder.firstDerivative U.val)
  have hnorm (U : Z) (x : E) (hx : r x ≤ 0) : ‖g U x‖ ≤ ‖U‖ := by
    change ‖boundedZeroExtension (C2Holder.firstDerivative U.val) x‖ ≤ ‖U‖
    rw [boundedZeroExtension_apply (C2Holder.firstDerivative U.val) (show x ∈ {x | r x ≤ 0} from hx)]
    exact ((C2Holder.firstDerivative U.val).norm_coe_le_norm ⟨x,hx⟩).trans (C2Holder.norm_firstDerivative_le U.val)
  have hperiod (U : Z) : Rp.Dir.LatticePeriodic e b (g U) := by
    apply C2Holder.latticePeriodic_firstDerivative (isOpen_lt hr continuous_const) hKΩ
    · intro x l
      change (r (e.symm ((e x).1+(l : P),(e x).2)) < 0) = (r x < 0)
      rw [hrp x l]
    · intro x l
      change (r (e.symm ((e x).1+(l : P),(e x).2)) ≤ 0) = (r x ≤ 0)
      rw [hrp x l]
    · exact U.property.2
  let S := cthickening 1 (Rp.Dir.latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (Rp.Dir.isCompact_latticeSublevelCell e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  have hloc : ∀ a ∈ S, ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ (U : Z) x, x ∈ S → dist x a ≤ ρ →
        ‖g U x‖ ≤ C*‖U‖ ∧ ∀ y, y ∈ S → dist y a ≤ ρ →
          ‖g U x-g U y‖ ≤ C*‖U‖*dist x y^α := by
    intro a ha
    obtain ⟨ρ,hρ,C,hC,hbound⟩ := hlocal a ha.2
    refine ⟨ρ,max 1 C,hρ,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
    intro U x hx hxa
    constructor
    · exact (hnorm U x hx.2).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    · intro y hy hya
      exact (hbound U.val x hxa hx.2 y hya hy.2).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (by positivity))
  obtain ⟨C,hC,_,hh⟩ := Rp.Ell.compact_family_fixed_holder_of_local hS g
    (fun U : Z => ‖U‖) (fun U => norm_nonneg U) hα hloc
  refine ⟨C+2,by linarith,?_⟩
  intro U x y
  have hhglobal := Rp.Dir.lattice_holder_of_thickened_cell e b hrp hbounded
    (fun _ : Unit => g U) (fun _ => hperiod U) hα.le
    (mul_nonneg hC.le (norm_nonneg U)) (norm_nonneg U)
    (fun _ => hnorm U) (fun _ x hx y hy => hh U x hx y hy)
  have hb := hhglobal () x x.property y y.property
  change ‖boundedZeroExtension (C2Holder.firstDerivative U.val) x-
    boundedZeroExtension (C2Holder.firstDerivative U.val) y‖ ≤ (C*‖U‖+2*‖U‖)*dist (x : E) y^α at hb
  rw [boundedZeroExtension_apply _ x.property, boundedZeroExtension_apply _ y.property] at hb
  simpa only [Subtype.dist_eq, add_mul, mul_assoc,
    one_mul] using hb
omit [ProperSpace E] [Fintype ι] in
theorem exists_lattice_gradient_holder_clm_of_bound
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {Ω D : Set E} (hΩD : Ω ⊆ D) {α C : ℝ} (hα : 0 ≤ α) (hC : 0 < C)
    (hbound : ∀ U : C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e b,
      ∀ x y : D,
      ‖C2Holder.firstDerivative U.val x-C2Holder.firstDerivative U.val y‖ ≤ C*‖U‖*dist x y^α) :
    ∃ L : C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e b →L[ℝ]
        HolderMap D (E →L[ℝ] ℝ) α,
      ∀ U, Rp.Hld.HolderMap.value (L U) = C2Holder.firstDerivative U.val := by
  let Z := C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e b
  let T (U : Z) : HolderMap D (E →L[ℝ] ℝ) α :=
    Rp.Hld.HolderMap.ofBounded hα (C2Holder.firstDerivative U.val) (hbound U)
  have hT (U : Z) : Rp.Hld.HolderMap.value (T U) = C2Holder.firstDerivative U.val := rfl
  let L₀ : Z →ₗ[ℝ] HolderMap D (E →L[ℝ] ℝ) α := {
    toFun := T
    map_add' := by
      intro U W
      apply Rp.Hld.HolderMap.value_injective
      rfl
    map_smul' := by
      intro c U
      apply Rp.Hld.HolderMap.value_injective
      rfl }
  have hn (U : Z) : ‖L₀ U‖ ≤ max 1 C*‖U‖ := by
    have ht := Rp.Hld.HolderMap.norm_ofBounded_le hα (C2Holder.firstDerivative U.val)
      (mul_nonneg hC.le (norm_nonneg U)) (hbound U)
    refine ht.trans (max_le ?_ ?_)
    · exact (C2Holder.norm_firstDerivative_le U.val).trans
        (le_mul_of_one_le_left (norm_nonneg U) (le_max_left _ _))
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg U)
  exact ⟨L₀.mkContinuous (max 1 C) hn,hT⟩
theorem exists_lattice_gradient_holder_clm_of_local
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    (hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ a, r a ≤ 0 → ∃ ρ > 0, ∃ C > 0,
      ∀ U : C2Holder (F := ℝ) hΩK α,
        ∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
        ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
          C*‖U‖*dist x y^α) :
    ∃ L : C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b →L[ℝ]
        HolderMap {x | r x ≤ 0} (E →L[ℝ] ℝ) α,
      ∀ U, Rp.Hld.HolderMap.value (L U) = C2Holder.firstDerivative U.val := by
  obtain ⟨C,hC,hbound⟩ := C2Holder.uniform_lattice_gradient_holder_of_local e b hK hr
    hrp hbounded hΩK hKΩ hα hlocal
  exact C2Holder.exists_lattice_gradient_holder_clm_of_bound e b hΩK hα.le hC hbound
end Rp.Hld.C2Holder
end
end
section
noncomputable section
open Set Metric
namespace Rp.Hld.C2Holder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance gradientInteriorFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance gradientInteriorFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
theorem interior_first_jet_holder_bound
    {Ω K : Set E} (hΩK : Ω ⊆ K) (hΩ : IsOpen Ω)
    {a : E} (ha : a ∈ Ω) {α : ℝ} (hα1 : α ≤ 1) :
    ∃ ρ > 0, ∃ C > 0, ∀ U : C2Holder (F := ℝ) hΩK α,
      ∀ x ∈ closedBall a ρ, x ∈ K → ∀ y ∈ closedBall a ρ, y ∈ K →
      ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
        C*‖U‖*dist x y^α := by
  obtain ⟨r,hr,hrΩ⟩ := Metric.isOpen_iff.mp hΩ a ha
  let ρ := min (r/4) (1/4)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρr : ρ ≤ r/4 := min_le_left _ _
  have hρ1 : ρ ≤ 1/4 := min_le_right _ _
  have hclosure : closure (ball a (2*ρ)) = closedBall a (2*ρ) :=
    closure_ball a (by positivity)
  have hsmall : closedBall a (2*ρ) ⊆ Ω := by
    intro x hx
    apply hrΩ
    have hx' : dist x a ≤ 2*ρ := hx
    change dist x a < r
    linarith
  have hGK : MapsTo (id : E → E) (closure (ball a (2*ρ))) K := by
    rw [hclosure]
    exact fun x hx => hΩK (hsmall hx)
  obtain ⟨C,hC,hbound⟩ := C2Holder.chart_first_jet_holder_bound hΩK isOpen_ball (convex_ball a (2*ρ))
    (by rw [hclosure]; exact isCompact_closedBall _ _)
    (G := id) (P := id) contDiff_id contDiff_id hGK
    (fun x hx => hsmall (ball_subset_closedBall hx))
    (a := a) (ρ := ρ) (by linarith) hα1
    (by intro x hx; rw [hclosure]; exact closedBall_subset_closedBall (by linarith) hx.1)
    (by intro x hx; rfl)
  exact ⟨ρ,hρ,C,hC,hbound⟩
end Rp.Hld.C2Holder
end
end
section
noncomputable section
open Set Metric Module
open scoped ContDiff
namespace Rp.Hld.C2Holder
open Rp.Dir Rp.Quat Rp.Ell
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance gradientLiftFirstGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance gradientLiftFirstSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
theorem physical_first_jet_local_holder
    (hn : 0 < n) {r : (Rp.Dir.CoordinateSpace n 4) → ℝ} (hr : ContDiff ℝ ∞ r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {α : ℝ} (hα1 : α ≤ 1) :
    ∀ a, r a ≤ 0 → ∃ ρ > 0, ∃ C > 0,
      ∀ U : C2Holder (F := ℝ) hΩK α,
        ∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
        ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
          C*‖U‖*dist x y^α := by
    intro a ha
    rcases lt_or_eq_of_le ha with hneg | hzero
    · exact C2Holder.interior_first_jet_holder_bound hΩK (isOpen_lt hr.continuous continuous_const) hneg hα1
    · let e₀ : (EuclideanSpace ℝ (Fin (n*4))) ≃ₗᵢ[ℝ] (Rp.Dir.CoordinateSpace n 4) := (Rp.Dir.flattenFourSlots n).symm
      let k : Fin (n*4) := ⟨0,by omega⟩
      exact C2Holder.boundary_first_jet_holder_bound e₀ k hr hΩK hzero (hreg a hzero) hα1
theorem exists_lattice_gradient_holder_clm
    (hn : 0 < n) (e : (Rp.Dir.CoordinateSpace n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : (Rp.Dir.CoordinateSpace n 4) → ℝ} (hr : ContDiff ℝ ∞ r)
    (hrp : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ L : C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b →L[ℝ]
        HolderMap {x | r x ≤ 0} ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α,
      ∀ U, Rp.Hld.HolderMap.value (L U) = C2Holder.firstDerivative U.val := by
  have hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [Rp.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hreg]
  exact C2Holder.exists_lattice_gradient_holder_clm_of_local e b hK hr.continuous
    hrp hbounded hΩK hKΩ hα (C2Holder.physical_first_jet_local_holder hn hr hreg hΩK hα1)
end Rp.Hld.C2Holder
end
end
section
open Set Metric
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore Rp.Hld
theorem isOpen_positive_compact_family {Z P : Type*} [TopologicalSpace Z]
    [TopologicalSpace P] [CompactSpace P] (q : Z → P → ℝ)
    (hq : Continuous (fun p : Z × P ↦ q p.1 p.2)) :
    IsOpen {z | ∀ p, 0 < q z p} := by
  classical
  have hc : IsClosed (Prod.fst '' {p : Z × P | q p.1 p.2 ≤ 0}) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_le hq continuous_const)
  have he : {z | ∀ p, 0 < q z p} =
      (Prod.fst '' {p : Z × P | q p.1 p.2 ≤ 0})ᶜ := by
    ext z
    change (∀ p, 0 < q z p) ↔ ¬ z ∈ Prod.fst '' {p : Z × P | q p.1 p.2 ≤ 0}
    constructor
    · intro hz ⟨⟨z', p⟩, hp, heq⟩
      change z' = z at heq
      subst z'
      exact (not_le_of_gt (hz p)) hp
    · intro hz p
      apply lt_of_not_ge
      intro hp
      exact hz ⟨(z, p), hp, rfl⟩
  rw [he]
  exact hc.isOpen_compl
theorem complexify_posDef_iff_unit_sphere {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Q) (hA : A.IsHermitian) :
    (Rp.Moore.complexify A).PosDef ↔
      ∀ z ∈ sphere (0 : Fin n → Q) 1, 0 < (quaternionForm A z).re := by
  rw [Rp.Moore.complexify_posDef_iff hA]
  constructor
  · intro h z hz
    apply h z
    intro hzero
    simp [hzero] at hz
  · intro h z hz
    let u : Fin n → Q := ‖z‖⁻¹ • z
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hz]
    have hzu : ‖z‖ • u = z := by simp [u, smul_smul, norm_ne_zero_iff.mpr hz]
    have hpos : 0 < (quaternionForm A u).re := h u (by simpa [mem_sphere, dist_zero_right] using hu)
    have hs := congrArg (fun q : Q ↦ q.re) (quaternionForm_smul_vector A ‖z‖ u)
    rw [hzu] at hs
    change (quaternionForm A z).re = ‖z‖ ^ 2 * (quaternionForm A u).re at hs
    rw [hs]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hz) 2) hpos
end Rp.Dir
end
end
section
open Set
open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Hld Rp.Moore
variable {m s : ℕ} {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
local instance closedC2NormedGroup : NormedAddCommGroup (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance closedC2NormedSpace : NormedSpace ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance closedC2Module : Module ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance closedC2BoundedSMul : IsBoundedSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance closedC2ContinuousSMul : ContinuousSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
theorem fderiv_mooreDirichletOperator_eq
    (hα : 0 ≤ α) (slots : Fin s → Q) (f : Rp.Hld.C2Holder (F := ℝ) hΩK α) :
    fderiv ℝ (mooreDirichletOperator hα slots) f =
      (fderiv ℝ (Rp.Hld.mooreDetField hα m) (quaternionHessianField hΩK α slots f)).comp
        (quaternionHessianField hΩK α slots) := by
  let J := quaternionHessianField hΩK α slots
  have hF := ((Rp.Hld.contDiff_mooreDetField (X := K) hα m 1).differentiable
    (by norm_num) (J f)).hasFDerivAt
  have hchain : HasFDerivAt (mooreDirichletOperator hα slots)
      ((fderiv ℝ (Rp.Hld.mooreDetField hα m) (J f)).comp J) f :=
    hF.comp f J.hasFDerivAt
  exact hchain.fderiv
theorem fderiv_mooreDirichletOperator_closed_value
    (hα : 0 ≤ α) (slots : Fin s → Q) (f w : Rp.Hld.C2Holder (F := ℝ) hΩK α) (x : K) :
    Rp.Hld.HolderMap.value (fderiv ℝ (mooreDirichletOperator hα slots) f w) x =
      Rp.Moore.mooreDifferential m
        (Rp.Hld.HolderMap.value (quaternionHessianField hΩK α slots f) x)
        (Rp.Hld.HolderMap.value (quaternionHessianField hΩK α slots w) x) := by
  rw [fderiv_mooreDirichletOperator_eq, ContinuousLinearMap.comp_apply]
  exact Rp.Hld.fderiv_mooreDetField_value hα m
    (quaternionHessianField hΩK α slots f) (quaternionHessianField hΩK α slots w) x
end Rp.Dir
end
end
section
noncomputable section
namespace Rp.Dir
theorem derivative_commuting_inclusions
    {X Y E G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (i : X →L[ℝ] E) (j : Y →L[ℝ] G)
    (F : X → Y) (H : E → G) (v : E) (u w : X)
    (hF : DifferentiableAt ℝ F u) (hH : DifferentiableAt ℝ H (v + i u))
    (heq : ∀ z, j (F z) = H (v + i z)) :
    j (fderiv ℝ F u w) = fderiv ℝ H (v + i u) (i w) := by
  have hleft : HasFDerivAt (fun z ↦ j (F z)) (j.comp (fderiv ℝ F u)) u :=
    j.hasFDerivAt.comp u hF.hasFDerivAt
  have hin : HasFDerivAt (fun z ↦ v + i z) i u := i.hasFDerivAt.const_add v
  have hright : HasFDerivAt (fun z ↦ j (F z))
      ((fderiv ℝ H (v + i u)).comp i) u := by
    simp_rw [heq]
    exact hH.hasFDerivAt.comp u hin
  exact congrArg (fun T : X →L[ℝ] G ↦ T w) (hleft.unique hright)
end Rp.Dir
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Hld Rp.Moore
variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
local instance derivativeC2NormedGroup : NormedAddCommGroup (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance derivativeC2NormedSpace : NormedSpace ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance derivativeC2Module : Module ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance derivativeC2BoundedSMul : IsBoundedSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance derivativeC2ContinuousSMul : ContinuousSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
omit [Fintype ι] in
theorem fderiv_periodicMooreDirichletOperator_coe
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : Rp.Hld.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value v)))
    (u w : Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    (fderiv ℝ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) u w).val =
      fderiv ℝ (mooreDirichletOperator hα slots) (v + u.val) w.val := by
  let X := Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b
  let Y := Rp.Hld.LatticeHolderSpace (K := K) (α := α) e b
  let iX : X →L[ℝ] Rp.Hld.C2Holder (F := ℝ) hΩK α :=
    (Rp.Hld.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL
  let iY : Y →L[ℝ] Rp.Hld.HolderMap K ℝ α := (Rp.Hld.latticeHolder (K := K) (α := α) e b).subtypeL
  let F : X → Y := periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv
  have hF : DifferentiableAt ℝ F u :=
    (contDiff_periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv).differentiable
      (by simp) u
  have hout : DifferentiableAt ℝ (mooreDirichletOperator hα slots) (v + u.val) :=
    (contDiff_mooreDirichletOperator hα slots 1).differentiable (by norm_num) _
  exact derivative_commuting_inclusions iX iY F (mooreDirichletOperator hα slots)
    v u w hF hout (fun _ ↦ rfl)
omit [Fintype ι] in
theorem fderiv_periodicMooreDirichletOperator_closed_value
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : Rp.Hld.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value v)))
    (u w : Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) (x : K) :
    Rp.Hld.HolderMap.value
      (fderiv ℝ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) u w).val x =
      Rp.Moore.mooreDifferential m
        (Rp.Hld.HolderMap.value (quaternionHessianField hΩK α slots (v + u.val)) x)
        (Rp.Hld.HolderMap.value (quaternionHessianField hΩK α slots w.val) x) := by
  rw [fderiv_periodicMooreDirichletOperator_coe]
  exact fderiv_mooreDirichletOperator_closed_value hα slots (v + u.val) w.val x
end Rp.Dir
end
end
section
open Set Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem mooreLinearization_congr_germ {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f g : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (h : f =ᶠ[𝓝 x] g) : mooreLinearization A f x = mooreLinearization A g x := by
  simp only [mooreLinearization, quaternionHessian_congr_germ Rp.Quat.fourSlots h]
theorem mooreLinearization_add_smul_at {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f g : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (c : ℝ) :
    mooreLinearization A (fun y ↦ f y + c • g y) x =
      mooreLinearization A f x + c * mooreLinearization A g x := by
  obtain ⟨f', hf', hfeq⟩ := exists_contDiff_extension_near_point hf
  obtain ⟨g', hg', hgeq⟩ := exists_contDiff_extension_near_point hg
  have heq : (fun y ↦ f' y + c • g' y) =ᶠ[𝓝 x] (fun y ↦ f y + c • g y) := by
    filter_upwards [hfeq, hgeq] with y hfy hgy
    rw [hfy, hgy]
  rw [← mooreLinearization_congr_germ A heq, mooreLinearization_add_smul A hf' hg',
    mooreLinearization_congr_germ A hfeq, mooreLinearization_congr_germ A hgeq]
theorem mooreLinearization_nonpos_of_localMax_at {n : ℕ}
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hA : (Rp.Moore.complexify (A x)).PosDef) (hf : ContDiffAt ℝ 2 f x)
    (hmax : IsLocalMax f x) : mooreLinearization A f x ≤ 0 := by
  obtain ⟨f', hf', hfeq⟩ := exists_contDiff_extension_near_point hf
  have hm : IsLocalMax f' x := by
    filter_upwards [hmax, hfeq] with y hy hfy
    rw [hfy, hfeq.self_of_nhds]
    exact hy
  obtain ⟨C, hAC, hCA⟩ := Rp.Moore.exists_quaternion_inverse_of_complexify_posDef (A x) hA
  have hn := mooreLinearization_nonpos_of_localMax C hA hAC hCA
    (Rp.Moore.mooreDet_pos_of_complexify_posDef (A x) hA).le hf' hm
  rwa [mooreLinearization_congr_germ A hfeq] at hn
theorem mooreLinearization_smul_at {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    mooreLinearization A (fun y ↦ c • f y) x = c * mooreLinearization A f x := by
  obtain ⟨f', hf', hfeq⟩ := exists_contDiff_extension_near_point hf
  have heq : (fun y ↦ c • f' y) =ᶠ[𝓝 x] (fun y ↦ c • f y) := by
    filter_upwards [hfeq] with y hy
    rw [hy]
  rw [← mooreLinearization_congr_germ A heq, mooreLinearization_smul A hf',
    mooreLinearization_congr_germ A hfeq]
end Rp.Dir
end
end
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem moore_strict_maximum_continuous_representatives {n : ℕ}
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)} {M : ℝ}
    (p : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0}) (hr : Continuous r)
    (hf : ContDiffOn ℝ 2 f {x | r x < 0})
    (hfc : ContinuousOn f {x | r x ≤ 0})
    (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (hA : ∀ x, r x < 0 → (Rp.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 < mooreLinearization A f x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ (hfc.mono hKD)
  by_cases hyz : r y = 0
  · rw [← hfp x hx]
    exact (hmax (hrep x hx)).trans (hbd y hyz)
  · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
    have hlocal := localMax_of_compact_representatives p hr hrep hfp hyneg hmax
    have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
    have hnonpos := mooreLinearization_nonpos_of_localMax_at (hA y hyneg)
      (hf.contDiffAt (hΩ.mem_nhds hyneg)) hlocal
    exact False.elim (not_lt_of_ge hnonpos (hL y hyneg))
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem moore_maximum_continuous_lattice {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {M : ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiffOn ℝ 2 f {x | r x < 0})
    (hfc : ContinuousOn f {x | r x ≤ 0})
    (hrper : LatticePeriodic e lat r) (hfper : LatticePeriodic e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (Rp.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 ≤ mooreLinearization A f x)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : f x + ε * r x ≤ M := by
    apply moore_strict_maximum_continuous_representatives (A := A)
      (latticeRepresentative e lat)
      (isCompact_latticeSublevelCell e lat hC hr.continuous) inter_subset_right hr.continuous
      (hf.add (hr.contDiffOn.const_smul ε))
      (hfc.add (hr.continuous.continuousOn.const_smul ε))
      (fun z hz ↦ latticeRepresentative_mem_sublevelCell e lat hrper hbounded hz)
      (fun z _ ↦ (hfper.add (hrper.smul ε)).representative z) hA _ _ x hx
    · intro z hz
      rw [mooreLinearization_add_smul_at A (hf.contDiffAt (hΩ.mem_nhds hz)) hr.contDiffAt]
      exact add_pos_of_nonneg_of_pos (hL z hz) (mul_pos hε (hrL z hz))
    · intro z hz
      simpa only [hz, smul_zero, add_zero] using hbd z hz
  have ht : Tendsto (fun ε : ℝ ↦ f x + ε * r x) (𝓝[>] 0) (𝓝 (f x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x + ε * r x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht (Eventually.mono self_mem_nhdsWithin (fun ε hε ↦ heps ε hε))
theorem moore_linearized_zero_continuous_lattice {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiffOn ℝ 2 f {x | r x < 0})
    (hfc : ContinuousOn f {x | r x ≤ 0})
    (hrper : LatticePeriodic e lat r) (hfper : LatticePeriodic e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (Rp.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → mooreLinearization A f x = 0)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    (hbd : ∀ x, r x = 0 → f x = 0) : ∀ x, r x ≤ 0 → f x = 0 := by
  have hp := moore_maximum_continuous_lattice e lat hC hr hf hfc hrper hfper hbounded hA
    (fun x hx ↦ (hL x hx).ge) hrL (fun x hx ↦ (hbd x hx).le)
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hm := moore_maximum_continuous_lattice (M := 0) e lat hC hr (hf.const_smul (-1 : ℝ))
    (hfc.const_smul (-1 : ℝ)) hrper (hfper.smul (-1)) hbounded hA
    (by
      intro x hx
      rw [mooreLinearization_smul_at A (hf.contDiffAt (hΩ.mem_nhds hx)), hL x hx]
      simp)
    hrL (by intro x hx; simp only [hbd x hx, smul_zero, le_refl])
  intro x hx
  have h₁ := hp x hx
  have h₂ := hm x hx
  change -1 * f x ≤ 0 at h₂
  linarith
end Rp.Dir
end
end
section
open Set Module
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Hld Rp.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem moore_linearized_banach_eq_zero
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, r x < 0 → (Rp.Moore.complexify (A x)).PosDef)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (u : Rp.Hld.C2Holder (F := ℝ) hΩK α)
    (hu : u ∈ Rp.Hld.C2Holder.latticeDirichlet e lat)
    (hLu : ∀ x : {x | r x ≤ 0}, Rp.Moore.mooreDifferential n (A x)
      (Rp.Hld.HolderMap.value (quaternionHessianField hΩK α Rp.Quat.fourSlots u) x) = 0) :
    u = 0 := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hL (x) (hx : r x < 0) :
      mooreLinearization A (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value u)) x = 0 := by
    unfold mooreLinearization
    rw [← quaternionHessianField_eq hΩ hΩK α Rp.Quat.fourSlots u hx]
    exact hLu ⟨x, hΩK hx⟩
  have hb (x) (hx : r x = 0) : Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value u) x = 0 := by
    rw [Rp.Hld.boundedZeroExtension_apply (Rp.Hld.C2Holder.value u) hx.le]
    exact hu.1 ⟨x, hx.le⟩ (by simp only [Set.mem_ofPred_eq, hx, lt_self_iff_false, not_false_eq_true])
  have hz := moore_linearized_zero_continuous_lattice e lat hC hr
    (Rp.Hld.C2Holder.contDiffOn_value hΩ u) (Rp.Hld.continuousOn_boundedZeroExtension _) hrper hu.2
    hbounded hA hL hrL hb
  apply Rp.Hld.C2Holder.value_injective hclosure
  apply BoundedContinuousFunction.ext
  intro x
  change Rp.Hld.C2Holder.value u x = 0
  have h := hz x x.property
  simpa only [Rp.Hld.boundedZeroExtension_apply _ x.property] using h
end Rp.Dir
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Hld Rp.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance injectiveC2NormedGroup {Ω K : Set (CoordinateSpace n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : NormedAddCommGroup (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance injectiveC2NormedSpace {Ω K : Set (CoordinateSpace n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : NormedSpace ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance injectiveC2Module {Ω K : Set (CoordinateSpace n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : Module ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance injectiveC2BoundedSMul {Ω K : Set (CoordinateSpace n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : IsBoundedSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance injectiveC2ContinuousSMul {Ω K : Set (CoordinateSpace n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : ContinuousSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
theorem periodic_linearMap_injective_of_barrier
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, r x < 0 → (Rp.Moore.complexify (A x)).PosDef)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (L : Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e lat →L[ℝ] Z)
    (hL : ∀ w, L w = 0 → ∀ x : {x | r x ≤ 0},
      Rp.Moore.mooreDifferential n (A x)
        (Rp.Hld.HolderMap.value (quaternionHessianField hΩK α Rp.Quat.fourSlots w.val) x) = 0) :
    Function.Injective L := by
  have hker (w) (hw : L w = 0) : w = 0 := by
    apply Subtype.ext
    exact moore_linearized_banach_eq_zero e lat hC hr hrper hbounded hclosure
      A hA hrL w.val w.property (hL w hw)
  intro w z hwz
  apply sub_eq_zero.mp
  apply hker (w - z)
  rw [map_sub, hwz, sub_self]
theorem fderiv_periodicMooreDirichletOperator_injective_of_barrier
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hΩper : LatticePeriodic e lat (fun x ↦ r x < 0))
    (hKper : LatticePeriodic e lat (fun x ↦ r x ≤ 0))
    (hα : 0 ≤ α) (v : Rp.Hld.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e lat (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value v)))
    (u : Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e lat)
    (hpos : ∀ x (hx : r x < 0), (Rp.Moore.complexify
      (Rp.Hld.HolderMap.value (quaternionHessianField hΩK α Rp.Quat.fourSlots (v + u.val)) ⟨x, hΩK hx⟩)).PosDef)
    (hbarrier : ∀ x (hx : r x < 0), 0 < Rp.Moore.mooreDifferential n
      (Rp.Hld.HolderMap.value (quaternionHessianField hΩK α Rp.Quat.fourSlots (v + u.val)) ⟨x, hΩK hx⟩)
      (quaternionHessian Rp.Quat.fourSlots r x)) :
    Function.Injective (fderiv ℝ (periodicMooreDirichletOperator
      (isOpen_lt hr.continuous continuous_const) hclosure hΩper hKper hα Rp.Quat.fourSlots v hv) u) := by
  let hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  let F := periodicMooreDirichletOperator hΩ hclosure hΩper hKper hα Rp.Quat.fourSlots v hv
  let A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q :=
    Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value (quaternionHessianField hΩK α Rp.Quat.fourSlots (v + u.val)))
  have hA : ∀ x, r x < 0 → (Rp.Moore.complexify (A x)).PosDef := by
    intro x hx
    dsimp [A]
    rw [Rp.Hld.boundedZeroExtension_apply _ (hΩK hx)]
    exact hpos x hx
  have hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x := by
    intro x hx
    change 0 < Rp.Moore.mooreDifferential n (A x) (quaternionHessian Rp.Quat.fourSlots r x)
    dsimp [A]
    rw [Rp.Hld.boundedZeroExtension_apply _ (hΩK hx)]
    exact hbarrier x hx
  change Function.Injective (fderiv ℝ F u)
  refine periodic_linearMap_injective_of_barrier e lat hC hr hrper hbounded hclosure
    A hA hrL (hΩK := hΩK) (α := α) (fderiv ℝ F u) ?_
  intro w hw x
  dsimp [A]
  rw [Rp.Hld.boundedZeroExtension_apply _ x.property]
  have heq := fderiv_periodicMooreDirichletOperator_closed_value
    hΩ hclosure hΩper hKper hα Rp.Quat.fourSlots v hv u w x
  have heq0 : Rp.Hld.HolderMap.value (fderiv ℝ F u w).val x = 0 := by
    rw [hw]
    rfl
  exact heq.symm.trans heq0
end Rp.Dir
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Hld Rp.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem fderiv_periodicMooreDirichletOperator_injective
    (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hΩper : LatticePeriodic e lat (fun x ↦ r x < 0))
    (hKper : LatticePeriodic e lat (fun x ↦ r x ≤ 0))
    (hα : 0 ≤ α) (v : Rp.Hld.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e lat (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value v)))
    (u : Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e lat)
    (hpos : ∀ x (hx : r x < 0), (Rp.Moore.complexify
      (Rp.Hld.HolderMap.value (quaternionHessianField hΩK α Rp.Quat.fourSlots (v + u.val)) ⟨x, hΩK hx⟩)).PosDef)
    (hrpos : ∀ x, r x < 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef) :
    Function.Injective (fderiv ℝ (periodicMooreDirichletOperator
      (isOpen_lt hr.continuous continuous_const) hclosure hΩper hKper hα Rp.Quat.fourSlots v hv) u) := by
  apply fderiv_periodicMooreDirichletOperator_injective_of_barrier
    e lat hC hr hrper hbounded hclosure hΩper hKper hα v hv u hpos
  intro x hx
  apply Rp.Moore.mooreDifferential_pos_of_posDef _ _ (hpos x hx) (hrpos x hx).posSemidef
  intro he
  have hd := (hrpos x hx).diag_pos (i := (⟨0, hn⟩, 0))
  rw [he, Rp.Moore.complexify_zero] at hd
  exact (lt_irrefl 0) (by simp at hd)
end Rp.Dir
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Hld Rp.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def MooreDirichletSolvable
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ)
    (A : D → Matrix (Fin n) (Fin n) Q) : Prop :=
  ∀ f : Rp.Hld.LatticeHolderSpace (K := D) (α := α) e lat,
    ∃ w : Rp.Hld.C2Holder (F := ℝ) hΩD α, w ∈ Rp.Hld.C2Holder.latticeDirichlet e lat ∧
      ∀ x, Rp.Moore.mooreDifferential n (A x)
        (Rp.Hld.HolderMap.value (quaternionHessianField hΩD α Rp.Quat.fourSlots w) x) = Rp.Hld.HolderMap.value f.val x
omit [Fintype ι] in
theorem MooreDirichletSolvable.congr
    {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α : ℝ}
    {A B : D → Matrix (Fin n) (Fin n) Q}
    (h : MooreDirichletSolvable e lat hΩD α A) (hAB : ∀ x, B x = A x) :
    MooreDirichletSolvable e lat hΩD α B := by
  have he : B = A := funext hAB
  rwa [he]
omit [Fintype ι] in
theorem mooreDirichletSolvable_of_bounded
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α : ℝ}
    (A : D → Matrix (Fin n) (Fin n) Q)
    (h : ∃ C : ℝ, 0 < C ∧
      ∀ f : Rp.Hld.LatticeHolderSpace (K := D) (α := α) e lat,
      ∃ w : Rp.Hld.C2Holder (F := ℝ) hΩD α, ‖w‖ ≤ C * ‖f‖ ∧
        w ∈ Rp.Hld.C2Holder.latticeDirichlet e lat ∧
        ∀ x, Rp.Moore.mooreDifferential n (A x)
          (Rp.Hld.HolderMap.value (quaternionHessianField hΩD α Rp.Quat.fourSlots w) x) = Rp.Hld.HolderMap.value f.val x) :
    MooreDirichletSolvable e lat hΩD α A := by
  obtain ⟨C, hC, h⟩ := h
  intro f
  obtain ⟨w, hwC, hw, hwe⟩ := h f
  exact ⟨w, hw, hwe⟩
variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
end Rp.Dir
end
end
section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Hld Rp.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance inverseC2NormedGroup {Ω D : Set (CoordinateSpace n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : NormedAddCommGroup (Rp.Hld.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance inverseC2NormedSpace {Ω D : Set (CoordinateSpace n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : NormedSpace ℝ (Rp.Hld.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance inverseC2Module {Ω D : Set (CoordinateSpace n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : Module ℝ (Rp.Hld.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance inverseC2BoundedSMul {Ω D : Set (CoordinateSpace n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : IsBoundedSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩD α) :=
  NormedSpace.toIsBoundedSMul
local instance inverseC2ContinuousSMul {Ω D : Set (CoordinateSpace n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : ContinuousSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩD α) :=
  IsBoundedSMul.continuousSMul
omit [Fintype ι] in
theorem fderiv_periodicMooreDirichletOperator_surjective_of_solvability
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α : ℝ}
    (hΩ : IsOpen Ω) (hclosure : D ⊆ closure Ω)
    (hΩp : LatticePeriodic e lat (fun x ↦ x ∈ Ω))
    (hDp : LatticePeriodic e lat (fun x ↦ x ∈ D))
    (hα : 0 ≤ α) (v : Rp.Hld.C2Holder (F := ℝ) hΩD α)
    (hv : LatticePeriodic e lat (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value v)))
    (u : Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat)
    (hsolve : MooreDirichletSolvable e lat hΩD α
      (fun x ↦ Rp.Hld.HolderMap.value (quaternionHessianField hΩD α Rp.Quat.fourSlots (v + u.val)) x)) :
    Function.Surjective (fderiv ℝ
      (periodicMooreDirichletOperator hΩ hclosure hΩp hDp hα Rp.Quat.fourSlots v hv) u) := by
  intro f
  obtain ⟨w, hw, hwe⟩ := hsolve f
  refine ⟨⟨w, hw⟩, ?_⟩
  apply Subtype.ext
  apply Rp.Hld.HolderMap.value_injective
  ext x
  rw [fderiv_periodicMooreDirichletOperator_closed_value]
  exact hwe x
variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
end Rp.Dir
end
end
section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Hld Rp.Moore
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5500 in
omit [FiniteDimensional ℝ P] in
theorem exists_C3_moore_dirichlet_solution_unconditional [hLinear : Fact HypLinear]
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : Rp.Hld.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat,
      ∃ v : Rp.Hld.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ C * ‖f‖ ∧
        v ∈ Rp.Hld.C2Holder.latticeDirichlet e lat ∧
        ∀ x : {x | r x ≤ 0}, Rp.Moore.mooreDifferential n (quaternionHessian Rp.Quat.fourSlots ψ x)
          (Rp.Hld.HolderMap.value (quaternionHessianField hΩD α Rp.Quat.fourSlots v) x) =
            Rp.Hld.HolderMap.value f.val x := by
  obtain ⟨C,hC⟩ := hLinear.out n P V ι e lat K r ψ α
    (((linearData e lat).exists.choose_spec _).mpr ⟨hn,hK,hr,hrp,hbounded,hreg,hrpos,
      inferInstance,hα,hα1,hψ,hψp,hψpos⟩)
  exact ⟨C, ((linearBounds e lat r ψ α).exists.choose_spec C).mp hC⟩
omit [FiniteDimensional ℝ P] in
theorem mooreDirichletSolvable_unconditional [hLinear : Fact HypLinear]
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef) :
    MooreDirichletSolvable e lat hΩD α (fun x ↦ quaternionHessian Rp.Quat.fourSlots ψ x) :=
  mooreDirichletSolvable_of_bounded e lat _
    (exists_C3_moore_dirichlet_solution_unconditional
      hn e lat hK hr hrp hbounded hreg hrpos hα hα1 ψ hψ hψp hψpos)
omit [FiniteDimensional ℝ P] in
theorem exists_periodicMooreDirichlet_derivative_equiv_unconditional [hLinear : Fact HypLinear]
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef)
    (v : Rp.Hld.C2Holder (F := ℝ) hΩD α)
    (hv : LatticePeriodic e lat (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value v)))
    (u : Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat)
    (hH : ∀ x : {x | r x ≤ 0},
      Rp.Hld.HolderMap.value (quaternionHessianField hΩD α Rp.Quat.fourSlots (v + u.val)) x =
        quaternionHessian Rp.Quat.fourSlots ψ x) :
    ∃ L : Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat ≃L[ℝ]
        Rp.Hld.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat,
      fderiv ℝ (periodicMooreDirichletOperator
        (isOpen_lt hr.continuous continuous_const) hclosure
        (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le Rp.Quat.fourSlots v hv) u =
          L.toContinuousLinearMap := by
  let : Fact (IsOpen {x | r x < 0}) := ⟨isOpen_lt hr.continuous continuous_const⟩
  let X := Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat
  let Y := Rp.Hld.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat
  let T : X →L[ℝ] Y := fderiv ℝ (periodicMooreDirichletOperator
    (isOpen_lt hr.continuous continuous_const) hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le Rp.Quat.fourSlots v hv) u
  have hbij : Function.Bijective T := by
    constructor
    · apply fderiv_periodicMooreDirichletOperator_injective hn e lat hK
        (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hrp hbounded hclosure
        (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le v hv u
      · intro x hx
        rw [hH]
        exact hψpos x hx.le
      · intro x hx
        exact hrpos x hx.le
    · apply fderiv_periodicMooreDirichletOperator_surjective_of_solvability
        e lat (isOpen_lt hr.continuous continuous_const) hclosure
        (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le v hv u
      exact (mooreDirichletSolvable_unconditional
        hn e lat hK hr hrp hbounded hreg hrpos hα hα1 ψ hψ hψp hψpos).congr hH
  let L : X ≃L[ℝ] Y := ContinuousLinearEquiv.ofBijective
    (E := X) (F := Y) (σ := RingHom.id ℝ) (σ' := RingHom.id ℝ) T
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  refine ⟨L, ?_⟩
  apply ContinuousLinearMap.ext
  intro w
  rfl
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
theorem cutoffShift_eq_self {η : E → ℝ} (v : E) (t : ℝ) {x : E} (hx : η x = 0) :
    cutoffShift η v t x = x := by simp [cutoffShift, hx]
theorem cutoffShift_preserves_linear (η : E → ℝ) (v : E) (t : ℝ)
    (ℓ : E →L[ℝ] ℝ) (hv : ℓ v = 0) (x : E) :
    ℓ (cutoffShift η v t x) = ℓ x := by simp [cutoffShift, hv]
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
theorem deriv_affine_line {f : E → F} {x : E} (v : E)
    (hf : DifferentiableAt ℝ f x) :
    deriv (fun t : ℝ ↦ f (x + t • v)) 0 = fderiv ℝ f x v := by
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hp : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact (hp.comp_hasDerivAt 0 hl).deriv
variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance parameterHolderGroup : NormedAddCommGroup (Rp.Hld.C2Holder (F := F) hΩK α) := inferInstance
local instance parameterHolderSpace : NormedSpace ℝ (Rp.Hld.C2Holder (F := F) hΩK α) := inferInstance
public def jetValueEvaluation (x : K) : Rp.Hld.C2Holder (F := F) hΩK α →L[ℝ] F :=
  (BoundedContinuousFunction.evalCLM ℝ x : (K →ᵇ F) →L[ℝ] F).comp
    (Rp.Hld.C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := α))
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
end Rp.Dir
end
end
section
noncomputable section
open scoped ContDiff
namespace Rp.Sch
open Rp.Hld
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : ℝ}
local instance transformedDualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance transformedDualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance transformedEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance transformedEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance transformedSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance transformedSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance transformedMapSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance transformedMapSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
public def transformedHessianField (hα : 0 ≤ α)
    (J : Rp.Hld.HolderMap X (E →L[ℝ] E) α) (T : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (p : Rp.Hld.HolderMap X (E →L[ℝ] ℝ) α) (B : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α :=
  Rp.Hld.HolderMap.bilinear hα (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ))
    (Rp.Hld.HolderMap.map (ContinuousLinearMap.compL ℝ E E ℝ).flip J)
    (Rp.Hld.HolderMap.bilinear hα (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)) B J) +
  Rp.Hld.HolderMap.bilinear hα (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] ℝ))
    (Rp.Hld.HolderMap.map (ContinuousLinearMap.compL ℝ E E ℝ) p) T
@[simp] theorem value_transformedHessianField (hα : 0 ≤ α)
    (J : Rp.Hld.HolderMap X (E →L[ℝ] E) α) (T : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (p : Rp.Hld.HolderMap X (E →L[ℝ] ℝ) α) (B : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) (x : X) (v w : E) :
    Rp.Hld.HolderMap.value (transformedHessianField hα J T p B) x v w =
      Rp.Hld.HolderMap.value B x (Rp.Hld.HolderMap.value J x v) (Rp.Hld.HolderMap.value J x w) +
        Rp.Hld.HolderMap.value p x (Rp.Hld.HolderMap.value T x v w) := rfl
theorem transformedHessianField_identity (hα : 0 ≤ α)
    (p : Rp.Hld.HolderMap X (E →L[ℝ] ℝ) α) (B : Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) :
    transformedHessianField hα (Rp.Hld.HolderMap.constant (ContinuousLinearMap.id ℝ E))
      (Rp.Hld.HolderMap.constant 0) p B = B := by
  apply Rp.Hld.HolderMap.value_injective
  apply BoundedContinuousFunction.ext
  intro x
  ext v w
  simp only [value_transformedHessianField,Rp.Hld.HolderMap.value_constant,
    ContinuousLinearMap.id_apply,zero_apply,map_zero,add_zero]
theorem contDiffOn_transformedHessianField
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : ℕ∞ω} {S : Set Y}
    (hα : 0 ≤ α) {J : Y → Rp.Hld.HolderMap X (E →L[ℝ] E) α} {T : Y → Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] E) α}
    {p : Y → Rp.Hld.HolderMap X (E →L[ℝ] ℝ) α} {B : Y → Rp.Hld.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α}
    (hJ : ContDiffOn ℝ q J S) (hT : ContDiffOn ℝ q T S)
    (hp : ContDiffOn ℝ q p S) (hB : ContDiffOn ℝ q B S) :
    ContDiffOn ℝ q (fun y => transformedHessianField hα (J y) (T y) (p y) (B y)) S := by
  have hright := (Rp.Hld.HolderMap.contDiff_bilinear (X := X) hα (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)) q).comp_contDiffOn (hB.prodMk hJ)
  have hleft := (Rp.Hld.HolderMap.mapCLM (X := X) (α := α) (ContinuousLinearMap.compL ℝ E E ℝ).flip).contDiff.comp_contDiffOn hJ
  have hprincipal := (Rp.Hld.HolderMap.contDiff_bilinear (X := X) hα (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ)) q).comp_contDiffOn (hleft.prodMk hright)
  have hpost := (Rp.Hld.HolderMap.mapCLM (X := X) (α := α) (ContinuousLinearMap.compL ℝ E E ℝ)).contDiff.comp_contDiffOn hp
  have hcurvature := (Rp.Hld.HolderMap.contDiff_bilinear (X := X) hα (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] ℝ)) q).comp_contDiffOn (hpost.prodMk hT)
  exact hprincipal.add hcurvature
end Rp.Sch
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
public def transformedBackgroundMooreField (hα : 0 ≤ α)
    (B₀ : Rp.Hld.HolderMap X ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (J : Rp.Hld.HolderMap X ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) α) (T : Rp.Hld.HolderMap X ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) α)
    (p : Rp.Hld.HolderMap X ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α) (B : Rp.Hld.HolderMap X ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α) :
    Rp.Hld.HolderMap X ℝ α :=
  Rp.Hld.mooreDetField hα n (Rp.Hld.HolderMap.map (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)
    (B₀+transformedHessianField hα J T p B))
theorem contDiffOn_transformedBackgroundMooreField
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : ℕ∞ω} {S : Set Y}
    (hα : 0 ≤ α) {B₀ : Y → Rp.Hld.HolderMap X ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α}
    {J : Y → Rp.Hld.HolderMap X ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) α} {T : Y → Rp.Hld.HolderMap X ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) α}
    {p : Y → Rp.Hld.HolderMap X ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α} {B : Y → Rp.Hld.HolderMap X ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α}
    (hB₀ : ContDiffOn ℝ q B₀ S) (hJ : ContDiffOn ℝ q J S) (hT : ContDiffOn ℝ q T S)
    (hp : ContDiffOn ℝ q p S) (hB : ContDiffOn ℝ q B S) :
    ContDiffOn ℝ q (fun y => transformedBackgroundMooreField hα (B₀ y) (J y) (T y) (p y) (B y)) S := by
  let L : Rp.Hld.HolderMap X ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α →L[ℝ]
      Rp.Hld.HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α :=
    Rp.Hld.HolderMap.mapCLM (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)
  have hH := hB₀.add (contDiffOn_transformedHessianField hα hJ hT hp hB)
  have hQ := L.contDiff.comp_contDiffOn hH
  exact (Rp.Hld.contDiff_mooreDetField (X := X) hα n q).comp_contDiffOn hQ
end Rp.Sch
end
end
section
open Set Module
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Sch
open Rp.Dir Rp.Hld Rp.Quat Rp.Moore
variable {n : ℕ} {X : Type*} [MetricSpace X] {α : ℝ}
local instance transformedValueDualGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance transformedValueDualSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance transformedValueEndGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance transformedValueEndSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance transformedValueSecondGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance transformedValueSecondSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance transformedValueMapGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance transformedValueMapSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
public def transformedJetMoore
    (B₀ : (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) (J : (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) (T : (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4))
    (p : (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) (B : (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) : ℝ :=
  Rp.Moore.mooreDet n (Rp.Quat.hessianMap Rp.Quat.fourSlots (fun i j =>
    B₀ (Rp.Dir.coordinateVector i) (Rp.Dir.coordinateVector j) +
      (B (J (Rp.Dir.coordinateVector i)) (J (Rp.Dir.coordinateVector j)) +
        p (T (Rp.Dir.coordinateVector i) (Rp.Dir.coordinateVector j)))))
theorem value_transformedBackgroundMooreField (hα : 0 ≤ α)
    (B₀ : Rp.Hld.HolderMap X ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (J : Rp.Hld.HolderMap X ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) α) (T : Rp.Hld.HolderMap X ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) α)
    (p : Rp.Hld.HolderMap X ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α) (B : Rp.Hld.HolderMap X ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α) (x : X) :
    Rp.Hld.HolderMap.value (transformedBackgroundMooreField hα B₀ J T p B) x =
      transformedJetMoore (Rp.Hld.HolderMap.value B₀ x) (Rp.Hld.HolderMap.value J x) (Rp.Hld.HolderMap.value T x)
        (Rp.Hld.HolderMap.value p x) (Rp.Hld.HolderMap.value B x) := by
  rw [transformedBackgroundMooreField,Rp.Hld.value_mooreDetField]
  rfl
theorem transformedBackgroundMooreField_periodic
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : (Rp.Dir.CoordinateSpace n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P) {r : (Rp.Dir.CoordinateSpace n 4) → ℝ} (hr : Rp.Dir.LatticePeriodic e b r)
    (hα : 0 ≤ α)
    (B₀ : Rp.Hld.HolderMap {x | r x ≤ 0} ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (J : Rp.Hld.HolderMap {x | r x ≤ 0} ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) α)
    (T : Rp.Hld.HolderMap {x | r x ≤ 0} ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) α)
    (p : Rp.Hld.HolderMap {x | r x ≤ 0} ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (B : Rp.Hld.HolderMap {x | r x ≤ 0} ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (hB₀ : Rp.Dir.LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value B₀)))
    (hJ : Rp.Dir.LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value J)))
    (hT : Rp.Dir.LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value T)))
    (hp : Rp.Dir.LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value p)))
    (hB : Rp.Dir.LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value B))) :
    Rp.Dir.LatticePeriodic e b (Rp.Hld.boundedZeroExtension
      (Rp.Hld.HolderMap.value (transformedBackgroundMooreField hα B₀ J T p B))) := by
  apply holder_periodic_of_value_eq e b hr
  intro x y l hy
  rw [value_transformedBackgroundMooreField,value_transformedBackgroundMooreField,
    holder_value_eq_of_periodic e b B₀ hB₀ x y l hy,
    holder_value_eq_of_periodic e b J hJ x y l hy,
    holder_value_eq_of_periodic e b T hT x y l hy,
    holder_value_eq_of_periodic e b p hp x y l hy,
    holder_value_eq_of_periodic e b B hB x y l hy]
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
open Set Filter Module
open scoped Topology ContDiff
namespace Rp.Dir
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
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
open scoped ContDiff
namespace Rp.Dir
open Rp.Hld Rp.Quat Rp.Moore
variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
local instance shiftFirstGroup : NormedAddCommGroup (CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
local instance shiftFirstSpace : NormedSpace ℝ (CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
local instance shiftSecondGroup : NormedAddCommGroup
    (CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
local instance shiftSecondSpace : NormedSpace ℝ
    (CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
local instance shiftC2Group : NormedAddCommGroup (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance shiftC2Space : NormedSpace ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance shiftC2AddZeroClass : AddZeroClass (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance shiftC2Module : Module ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance shiftC2Bounded : IsBoundedSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance shiftC2Continuous : ContinuousSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
omit [Fintype ι] in
theorem fderiv_periodicMooreDirichletOperator_shift
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (B g : (Rp.Hld.C2Holder (F := ℝ) hΩK α))
    (hB : LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value B)))
    (hg : LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value g)))
    (u : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (he : g = B + u.val) :
    fderiv ℝ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots g hg) 0 =
      fderiv ℝ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots B hB) u := by
  ext w : 1
  apply Subtype.ext
  have hleft := fderiv_periodicMooreDirichletOperator_coe hΩ hKΩ hΩper hKper hα slots g hg (0 : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) w
  have hright := fderiv_periodicMooreDirichletOperator_coe hΩ hKΩ hΩper hKper hα slots B hB u w
  have heq : g + (0 : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)).val = B + u.val := by simpa only [ZeroMemClass.coe_zero,add_zero] using he
  exact hleft.trans ((congrArg
    (fun z : (Rp.Hld.C2Holder (F := ℝ) hΩK α) ↦ fderiv ℝ (mooreDirichletOperator hα slots) z w.val) heq).trans hright.symm)
end Rp.Dir
end
end
section
noncomputable section
namespace Rp.Sch
variable {X Y W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
theorem hasFDerivAt_affine_map_sub
    (L : X →L[ℝ] Y) (F : Y → W) (a : Y) (c : W) (x : X)
    (hF : DifferentiableAt ℝ F (a+L x)) :
    HasFDerivAt (fun y => F (a+L y)-c) ((fderiv ℝ F (a+L x)).comp L) x :=
  (hF.hasFDerivAt.comp x (L.hasFDerivAt.const_add a)).sub_const c
end Rp.Sch
end
end
section
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Sch
open Rp.Hld
variable {X Y : Type*} [MetricSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} {α : ℝ}
local instance fieldMatrixGroup : NormedAddCommGroup (Matrix (Fin n) (Fin n) (Quaternion ℝ)) := inferInstance
local instance fieldMatrixSpace : NormedSpace ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) := inferInstance
local instance fieldHolderGroup : NormedAddCommGroup (Rp.Hld.HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) := inferInstance
local instance fieldHolderSpace : NormedSpace ℝ (Rp.Hld.HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) := inferInstance
local instance fieldRealHolderGroup : NormedAddCommGroup (Rp.Hld.HolderMap X ℝ α) := inferInstance
local instance fieldRealHolderSpace : NormedSpace ℝ (Rp.Hld.HolderMap X ℝ α) := inferInstance
theorem differentiableAt_mooreDetField (hα : 0 ≤ α) (a : (Rp.Hld.HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α)) :
    DifferentiableAt ℝ (Rp.Hld.mooreDetField hα n) a :=
  (Rp.Hld.contDiff_mooreDetField hα n 1).differentiable (by norm_num) a
theorem hasFDerivAt_mooreDetField_affine (hα : 0 ≤ α)
    (L : Y →L[ℝ] (Rp.Hld.HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α)) (a : (Rp.Hld.HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α)) (c : Rp.Hld.HolderMap X ℝ α) (y : Y) :
    HasFDerivAt (fun z => Rp.Hld.mooreDetField hα n (a+L z)-c)
      ((fderiv ℝ (Rp.Hld.mooreDetField hα n) (a+L y)).comp L) y :=
  hasFDerivAt_affine_map_sub L (Rp.Hld.mooreDetField hα n) a c y
    (differentiableAt_mooreDetField hα (a+L y))
theorem hasFDerivAt_mooreDetField_comp (hα : 0 ≤ α)
    (L : Y →L[ℝ] (Rp.Hld.HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α)) (y : Y) :
    HasFDerivAt (fun z => Rp.Hld.mooreDetField hα n (L z))
      ((fderiv ℝ (Rp.Hld.mooreDetField hα n) (L y)).comp L) y :=
  (differentiableAt_mooreDetField hα (L y)).hasFDerivAt.comp y L.hasFDerivAt
end Rp.Sch
end
end
section
open Set Module
open scoped ContDiff
noncomputable section
namespace Rp.Sch
open Rp.Dir Rp.Hld Rp.Quat
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance latticeJetsDualGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance latticeJetsDualSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance latticeJetsSecondGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance latticeJetsSecondSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
public structure LatticeJetLifts {r : (Rp.Dir.CoordinateSpace n 4) → ℝ} (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    (α : ℝ) (e : (Rp.Dir.CoordinateSpace n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P) where
  first : Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b →L[ℝ]
    Rp.Hld.HolderMap {x | r x ≤ 0} ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α
  second : Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b →L[ℝ]
    Rp.Hld.HolderMap {x | r x ≤ 0} ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α
  first_value : ∀ U, Rp.Hld.HolderMap.value (first U) = Rp.Hld.C2Holder.firstDerivative U.val
  second_value : ∀ U, Rp.Hld.HolderMap.value (second U) = Rp.Hld.C2Holder.secondDerivative U.val
  first_periodic : ∀ U, Rp.Dir.LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value (first U)))
  second_periodic : ∀ U, Rp.Dir.LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value (second U)))
theorem nonempty_latticeJetLifts
    (hn : 0 < n) (e : (Rp.Dir.CoordinateSpace n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : (Rp.Dir.CoordinateSpace n 4) → ℝ} (hr : ContDiff ℝ ∞ r)
    (hrp : Rp.Dir.LatticePeriodic e b r) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    Nonempty (LatticeJetLifts hΩK α e b) := by
  obtain ⟨D₁,hD₁⟩ := Rp.Hld.C2Holder.exists_lattice_gradient_holder_clm hn e b hK hr hrp hbounded hreg hΩK hα hα1
  let D₂ := Rp.Hld.C2Holder.hessianCLM.comp (Rp.Hld.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL
  have hD₂ U : Rp.Hld.HolderMap.value (D₂ U) = Rp.Hld.C2Holder.secondDerivative U.val := rfl
  have hopen : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [Rp.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hreg]
  have hpΩ : Rp.Dir.LatticePeriodic e b (fun x => x ∈ {x | r x < 0}) := by
    intro x l
    change (r (e.symm ((e x).1+(l:P),(e x).2)) < 0) = (r x < 0)
    rw [hrp x l]
  have hpK : Rp.Dir.LatticePeriodic e b (fun x => x ∈ {x | r x ≤ 0}) := by
    intro x l
    change (r (e.symm ((e x).1+(l:P),(e x).2)) ≤ 0) = (r x ≤ 0)
    rw [hrp x l]
  refine ⟨⟨D₁,D₂,hD₁,hD₂,?_,?_⟩⟩
  · intro U
    rw [hD₁]
    exact Rp.Hld.C2Holder.latticePeriodic_firstDerivative hopen hKΩ hpΩ hpK U.val U.property.2
  · intro U
    rw [hD₂]
    exact Rp.Hld.C2Holder.latticePeriodic_secondDerivative hopen hKΩ hpΩ hpK U.val U.property.2
end Rp.Sch
end
end
section
open Set Metric Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace Rp.Sch
open Rp.Dir Rp.Hld Rp.Quat Rp.Moore
variable {n : ℕ} {Z P V ι : Type*} [TopologicalSpace Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : Rp.Dir.CoordinateSpace n 4 → ℝ} {α : ℝ}
theorem isOpen_unit_positive_holder_on_compact
    {S : Set (Rp.Dir.CoordinateSpace n 4)} (hS : IsCompact S) (hSD : S ⊆ {x | r x ≤ 0}) :
    IsOpen {A : Rp.Hld.HolderMap {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α |
      ∀ x : S, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
        0 < (Rp.Dir.quaternionForm (Rp.Hld.HolderMap.value A ⟨x,hSD x.property⟩) z).re} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace (sphere (0 : Fin n → Quaternion ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let q : Rp.Hld.HolderMap {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α →
      (S × sphere (0 : Fin n → Quaternion ℝ) 1) → ℝ :=
    fun A p => (Rp.Dir.quaternionForm (Rp.Hld.HolderMap.value A ⟨p.1,hSD p.1.property⟩) p.2).re
  have hq : Continuous (fun p :
      Rp.Hld.HolderMap {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α ×
        (S × sphere (0 : Fin n → Quaternion ℝ) 1) => q p.1 p.2) := by
    apply Rp.Dir.continuous_quaternionForm_re
    · exact continuous_eval.comp
        ((Rp.Hld.HolderMap.valueCLM.continuous.comp continuous_fst).prodMk (by fun_prop))
    · fun_prop
  have he : {A : Rp.Hld.HolderMap {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α |
      ∀ x : S, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
        0 < (Rp.Dir.quaternionForm (Rp.Hld.HolderMap.value A ⟨x,hSD x.property⟩) z).re} =
      {A | ∀ p, 0 < q A p} := by
    ext A
    exact ⟨fun h p => h p.1 p.2 p.2.property,fun h x z hz => h (x,⟨z,hz⟩)⟩
  rw [he]
  exact Rp.Dir.isOpen_positive_compact_family q hq
theorem eventually_unit_positive_periodic_holder
    (e : Rp.Dir.CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) (hr : Continuous r) (hrp : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (A : Z → Rp.Hld.HolderMap {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α)
    {p₀ : Z} (hA : ContinuousAt A p₀)
    (hper : ∀ᶠ p in 𝓝 p₀, Rp.Dir.LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value (A p))))
    (hpos : ∀ x : {x | r x ≤ 0}, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
      0 < (Rp.Dir.quaternionForm (Rp.Hld.HolderMap.value (A p₀) x) z).re) :
    ∀ᶠ p in 𝓝 p₀, ∀ x : {x | r x ≤ 0}, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
      0 < (Rp.Dir.quaternionForm (Rp.Hld.HolderMap.value (A p) x) z).re := by
  have ho := isOpen_unit_positive_holder_on_compact
    (α := α) (Rp.Dir.isCompact_latticeSublevelCell e b hK hr) inter_subset_right
  have hn := hA.tendsto (ho.mem_nhds (fun x => hpos ⟨x,x.property.2⟩))
  filter_upwards [hn,hper] with p hp hpp x z hz
  let y := Rp.Dir.latticeRepresentative e b x
  have hy : y ∈ Rp.Dir.latticeSublevelCell e b K r :=
    Rp.Dir.latticeRepresentative_mem_sublevelCell e b hrp hbounded x.property
  have he := hpp.representative x
  change Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value (A p)) y =
    Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value (A p)) (x : Rp.Dir.CoordinateSpace n 4) at he
  rw [Rp.Hld.boundedZeroExtension_apply _ hy.2,Rp.Hld.boundedZeroExtension_apply _ x.property] at he
  rw [← he]
  exact hp ⟨y,hy⟩ z hz
end Rp.Sch
end
end
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Operator.ClosedSubspace
universe u
variable {E F G : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
theorem contDiffOn_nat_of_isometry
    (e : F →ₗᵢ[ℝ] G) {f : E → F} {S : Set E} (hS : IsOpen S) (n : ℕ)
    (h : ContDiffOn ℝ n (fun x => e (f x)) S) : ContDiffOn ℝ n f S := by
  induction n generalizing F G with
  | zero =>
      change ContDiffOn ℝ 0 f S
      rw [contDiffOn_zero,continuousOn_iff_continuous_domRestrict]
      apply e.isometry.isEmbedding.continuous_iff.mpr
      exact continuousOn_iff_continuous_domRestrict.mp h.continuousOn
  | succ n ih =>
      have hd x (hx : x ∈ S) : ∃ L : E →L[ℝ] F,
          HasFDerivAt f L x ∧ e.toContinuousLinearMap.comp L = fderiv ℝ (fun y => e (f y)) x :=
        exists_hasFDerivAt_of_isometry e
          (((h x hx).contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      classical
      let L (x : E) : E →L[ℝ] F := if hx : x ∈ S then (hd x hx).choose else 0
      have hL x (hx : x ∈ S) : HasFDerivAt f (L x) x ∧
          e.toContinuousLinearMap.comp (L x) = fderiv ℝ (fun y => e (f y)) x := by
        simpa only [L,dif_pos hx] using (hd x hx).choose_spec
      have hD : ContDiffOn ℝ n (fderiv ℝ (fun y => e (f y))) S :=
        h.fderiv_of_isOpen hS (by simp)
      have hLC : ContDiffOn ℝ n L S := ih (postcompIsometry e) (hD.congr
        (fun x hx => (hL x hx).2))
      rw [show (↑(n+1) : ℕ∞ω) = (n : ℕ∞ω)+1 by simp,
        contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS.uniqueDiffOn]
      exact ⟨by simp, L,hLC,fun x hx => (hL x hx).1.hasFDerivWithinAt⟩
theorem contDiffOn_infty_of_isometry
    (e : F →ₗᵢ[ℝ] G) {f : E → F} {S : Set E} (hS : IsOpen S)
    (h : ContDiffOn ℝ ∞ (fun x => e (f x)) S) : ContDiffOn ℝ ∞ f S := by
  rw [contDiffOn_infty] at h ⊢
  exact fun n => contDiffOn_nat_of_isometry e hS n (h n)
end OAI.Analysis.Normed.Operator.ClosedSubspace
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Sch
open Rp.Dir Rp.Hld Rp.Quat
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : Rp.Dir.CoordinateSpace n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × Rp.Dir.CoordinateSpace n 4 → Rp.Dir.CoordinateSpace n 4}
  {B₀ f : Rp.Dir.CoordinateSpace n 4 → ℝ}
  {e : Rp.Dir.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

local instance : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance diffEndGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance diffEndSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance diffMapGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance diffMapSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance diffC2Group : NormedAddCommGroup (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance diffC2Space : NormedSpace ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance diffC2Module : Module ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance diffC2Bounded : IsBoundedSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance diffC2Continuous : ContinuousSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
local instance diffC2AddZero : AddZeroClass (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
theorem mooreDirichlet_fderiv_factorization (hα : 0 ≤ α) (g : (Rp.Hld.C2Holder (F := ℝ) hΩK α)) :
    fderiv ℝ (Rp.Dir.mooreDirichletOperator hα Rp.Quat.fourSlots) g =
      (fderiv ℝ (Rp.Hld.mooreDetField hα n) (Rp.Dir.quaternionHessianField hΩK α Rp.Quat.fourSlots g)).comp
        (Rp.Dir.quaternionHessianField hΩK α Rp.Quat.fourSlots) := by
  exact (hasFDerivAt_mooreDetField_comp hα (Rp.Dir.quaternionHessianField hΩK α Rp.Quat.fourSlots) g).fderiv
omit [Fintype ι] in
theorem LatticeJetLifts.hessian_map_eq (J : LatticeJetLifts hΩK α e b) :
    Rp.Hld.C2Holder.hessianCLM.comp
      (Rp.Hld.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL = J.second := by
  ext v : 1
  exact (Rp.Hld.HolderMap.value_injective (J.second_value v)).symm
omit [Fintype ι] in
theorem LatticeJetLifts.quaternion_map_eq (J : LatticeJetLifts hΩK α e b) :
    (Rp.Dir.quaternionHessianField hΩK α Rp.Quat.fourSlots).comp
        (Rp.Hld.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL =
      (Rp.Hld.HolderMap.mapCLM (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)).comp J.second := by
  have hh := congrArg
    (fun L => (Rp.Hld.HolderMap.mapCLM (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)).comp L)
    J.hessian_map_eq
  simpa only [Rp.Dir.quaternionHessianField,ContinuousLinearMap.comp_assoc] using! hh
end Rp.Sch
end
end
section
open Set Metric Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Sch
open Rp.Dir Rp.Hld Rp.Quat Rp.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : Rp.Dir.CoordinateSpace n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × Rp.Dir.CoordinateSpace n 4 → Rp.Dir.CoordinateSpace n 4}
  {B₀ f : Rp.Dir.CoordinateSpace n 4 → ℝ}
  {e : Rp.Dir.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
theorem physicalPushback_identified_of_domain
    (hn : 1 ≤ n) (e : (Rp.Dir.CoordinateSpace n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {ψ : (Rp.Dir.CoordinateSpace n 4) → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hrpos : ∀ x, r x < 0 → (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots r x)).PosDef)
    (hB : ContDiff ℝ 2 B₀) (hBp : Rp.Dir.LatticePeriodic e b B₀)
    (hψ : ContDiffOn ℝ 2 ψ {x | r x < 0}) (hψc : ContinuousOn ψ {x | r x ≤ 0})
    (hψp : Rp.Dir.LatticePeriodic e b ψ)
    (hψpos : ∀ x, r x < 0 → (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef)
    (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    {F Ψ : (Rp.Dir.CoordinateSpace n 4) → (Rp.Dir.CoordinateSpace n 4)} (hΨ : ContDiff ℝ 2 Ψ) (hleft : Function.LeftInverse Ψ F)
    (hFclosed : MapsTo F {x | r x ≤ 0} {x | r x ≤ 0})
    (hΨdom : MapsTo Ψ {x | r x < 0} {x | r x < 0})
    (hΨclosed : MapsTo Ψ {x | r x ≤ 0} {x | r x ≤ 0})
    (hΨbd : MapsTo Ψ {x | r x = 0} {x | r x = 0})
    (hΨp : ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      Ψ (x+e.symm ((l:P),0)) = Ψ x+e.symm ((l:P),0))
    (v : Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
    (hvpos : ∀ x, r x < 0 →
      (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (physicalPushback B₀ Ψ v) x)).PosDef)
    (hvdet : ∀ x, r x < 0 → Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (physicalPushback B₀ Ψ v) x) =
      Rp.Moore.mooreDet n (Rp.Dir.quaternionHessian Rp.Quat.fourSlots ψ x)) :
    ∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.value v.val x = ψ (F x)-B₀ (F x) := by
  have heq := Rp.Dir.quaternionic_dirichlet_uniqueness_continuous_lattice hn e b hK
    (contDiffOn_physicalPushback_of_mapsTo hr.continuous hB hΨ hΨdom v) hψ hr
    (continuousOn_physicalPushback_of_mapsTo hB.continuous hΨ.continuous hΨclosed v) hψc hbounded
    hrp (latticePeriodic_physicalPushback hBp hΨp v) hψp hrpos hvpos hψpos hvdet
    (fun x hx => (physicalPushback_boundary_of_mapsTo hΨbd v hx).trans (hψbd x hx).symm)
  intro x
  rw [← physicalPushback_pullback hleft v x,heq (F x) (hFclosed x.property)]
end Rp.Sch
end
end
section
noncomputable section
open Set Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace Rp.Dir
open Rp.Hld Rp.Quat Rp.Moore
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance smoothDataDualGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance smoothDataDualSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance smoothDataSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance smoothDataSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance smoothDataC2Group : NormedAddCommGroup (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance smoothDataC2Space : NormedSpace ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance smoothDataC2Module : Module ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance smoothDataC2Bounded : IsBoundedSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance smoothDataC2Continuous : ContinuousSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
local instance smoothDataC2AddZero : AddZeroClass (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V] in
theorem exists_smooth_moore_jet_data
    {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 < α) (hα1 : α < 1)
    (B₀ ψ : (CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 3 B₀) (hψ : ContDiff ℝ 3 ψ)
    (hB₀p : LatticePeriodic e b B₀) (hψp : LatticePeriodic e b ψ)
    (hψbd : ∀ x, r x = 0 → ψ x = B₀ x) :
    ∃ (B : (Rp.Hld.C2Holder (F := ℝ) hΩK α)) (u : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (_ : LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value B))),
      (∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.secondDerivative B x = fderiv ℝ (fderiv ℝ B₀) x) ∧
      (∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.secondDerivative (B+u.val) x =
        fderiv ℝ (fderiv ℝ ψ) x) := by
  obtain ⟨B,_,_,_,hBv,_,hB₂,hBp⟩ := exists_periodic_C2Holder_jet e b hK hr.continuous
    hrp hbounded (hΩD := hΩK) B₀ hB₀ hB₀p hα.le hα1.le
  obtain ⟨g,_,_,_,hgv,_,hg₂,hgp⟩ := exists_periodic_C2Holder_jet e b hK hr.continuous
    hrp hbounded (hΩD := hΩK) ψ hψ hψp hα.le hα1.le
  have humem : g-B ∈ Rp.Hld.C2Holder.latticeDirichlet e b := by
    constructor
    · intro x hx
      change Rp.Hld.C2Holder.value g x - Rp.Hld.C2Holder.value B x = 0
      rw [hgv,hBv,hψbd x (le_antisymm x.property (not_lt.mp hx)),sub_self]
    · change LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value g-Rp.Hld.C2Holder.value B))
      have hext : Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value g-Rp.Hld.C2Holder.value B) =
          fun x ↦ Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value g) x -
            Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value B) x := by
        funext x
        by_cases hx : r x ≤ 0 <;> simp [Rp.Hld.boundedZeroExtension,zeroExtend,hx]
      rw [hext]
      intro x l
      dsimp only
      rw [hgp x l,hBp x l]
  let u : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) := ⟨g-B,humem⟩
  have hfull : B+u.val = g := by
    change B+(g-B)=g
    abel
  have hjet (x : {x | r x ≤ 0}) : Rp.Hld.C2Holder.secondDerivative (B+u.val) x =
      fderiv ℝ (fderiv ℝ ψ) x := by
    rw [hfull]
    exact hg₂ x
  exact ⟨B,u,hBp,hB₂,hjet⟩
omit [FiniteDimensional ℝ P] in
theorem smooth_moore_data_invertible [hLinear : Fact HypLinear]
    (hn : 1 ≤ n) {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    (hα : 0 < α) (hα1 : α < 1)
    (ψ : (CoordinateSpace n 4) → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e b ψ)
    (hpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (B : (Rp.Hld.C2Holder (F := ℝ) hΩK α)) (u : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hBp : LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value B)))
    (hjet : ∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.secondDerivative (B+u.val) x =
      fderiv ℝ (fderiv ℝ ψ) x) :
    (fderiv ℝ (periodicMooreDirichletOperator (isOpen_lt hr.continuous continuous_const)
      hclosure (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le Rp.Quat.fourSlots B hBp) u).IsInvertible := by
  have hH (x : {x | r x ≤ 0}) :
      Rp.Hld.HolderMap.value (quaternionHessianField hΩK α Rp.Quat.fourSlots (B+u.val)) x =
      quaternionHessian Rp.Quat.fourSlots ψ x :=
    quaternionHessianField_eq_of_secondDerivative_eq Rp.Quat.fourSlots (B+u.val) ψ x (hjet x)
  obtain ⟨L,hL⟩ := exists_periodicMooreDirichlet_derivative_equiv_unconditional
    hn e b hK hr hrp hbounded hreg hrpos hclosure hα hα1 ψ hψ hψp hpos B hBp u hH
  rw [hL]
  exact ⟨L,rfl⟩
end Rp.Dir
end
end
section
noncomputable section
open Polynomial
open scoped BigOperators
namespace OAI.Analysis.Calculus.SmoothExtension
public def momentNode (n : ℕ) (j : Fin (n+1)) : ℝ := -((j.val : ℝ)+1)
public def topMomentWeight (n : ℕ) (j : Fin (n+1)) : ℝ :=
  (Lagrange.basis Finset.univ (momentNode n) j).coeff n
theorem momentNode_neg (n : ℕ) (j : Fin (n+1)) : momentNode n j < 0 := by
  dsimp [momentNode]
  linarith [Nat.cast_nonneg (α := ℝ) j.val]
theorem one_le_abs_momentNode (n : ℕ) (j : Fin (n+1)) : 1 ≤ |momentNode n j| := by
  rw [abs_of_neg (momentNode_neg n j)]
  dsimp [momentNode]
  linarith [Nat.cast_nonneg (α := ℝ) j.val]
theorem momentNode_injective (n : ℕ) : Function.Injective (momentNode n) := by
  intro i j hij
  apply Fin.ext
  dsimp [momentNode] at hij
  have h : (i.val : ℝ) = j.val := by linarith
  exact_mod_cast h
theorem topMomentWeight_moment (n q : ℕ) (hq : q ≤ n) :
    (∑ j : Fin (n+1), topMomentWeight n j * momentNode n j ^ q) =
      if q=n then 1 else 0 := by
  have hinj : Set.InjOn (momentNode n) (Finset.univ : Finset (Fin (n+1))) :=
    (momentNode_injective n).injOn
  have hdeg : ((X : ℝ[X])^q).degree < (Finset.univ : Finset (Fin (n+1))).card := by
    rw [Polynomial.degree_X_pow]
    simpa using (show (q : WithBot ℕ) < n+1 by exact_mod_cast (Nat.lt_succ_of_le hq))
  have he := congrArg (fun p : ℝ[X] => p.coeff n) (Lagrange.eq_interpolate hinj hdeg)
  simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.eval_pow, Polynomial.eval_X] at he
  simpa [topMomentWeight, Polynomial.coeff_X_pow, eq_comm, mul_comm] using he.symm
public def scaledMomentNode (n : ℕ) (R : ℝ) (j : Fin (n+1)) : ℝ := R*momentNode n j
public def scaledMomentWeight (n : ℕ) (c R : ℝ) (j : Fin (n+1)) : ℝ :=
  c / R^n * topMomentWeight n j
theorem scaledMomentWeight_moment (n q : ℕ) (hq : q ≤ n)
    (c R : ℝ) (hR : R ≠ 0) :
    (∑ j : Fin (n+1), scaledMomentWeight n c R j * scaledMomentNode n R j ^ q) =
      if q=n then c else 0 := by
  simp only [scaledMomentWeight, scaledMomentNode, mul_pow]
  have he : (∑ j : Fin (n+1), c/R^n*topMomentWeight n j*(R^q*momentNode n j^q)) =
      (c/R^n*R^q) * ∑ j : Fin (n+1), topMomentWeight n j*momentNode n j^q := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,topMomentWeight_moment n q hq]
  by_cases hqn : q=n
  · simp only [hqn,ite_true,mul_one]
    field_simp
  · simp [hqn]
theorem scaledMomentWeight_abs_moment (n q : ℕ) (hq : q ≤ n)
    (c R : ℝ) (hR : 0 < R) :
    (∑ j : Fin (n+1), |scaledMomentWeight n c R j| * |scaledMomentNode n R j| ^ q) =
      (|c| * ∑ j : Fin (n+1), |topMomentWeight n j| * |momentNode n j| ^ q) /
        R^(n-q) := by
  simp only [scaledMomentWeight, scaledMomentNode, abs_mul, abs_div, abs_pow,
    abs_of_pos hR]
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hn : R^n = R^q * R^(n-q) := by rw [← pow_add, Nat.add_sub_of_le hq]
  rw [hn]
  field_simp
  simp only [mul_pow]
  ring
theorem exists_scale_small_moments (n : ℕ) (c ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ q : ℕ, q < n →
      (∑ j : Fin (n+1), |scaledMomentWeight n c R j| *
        |scaledMomentNode n R j| ^ q) ≤ ε := by
  open Filter in
  have he : ∀ q : Fin n, ∀ᶠ R : ℝ in atTop,
      (∑ j : Fin (n+1), |scaledMomentWeight n c R j| *
        |scaledMomentNode n R j| ^ (q:ℕ)) ≤ ε := by
    intro q
    have ht : Tendsto (fun R : ℝ =>
        (|c| * ∑ j : Fin (n+1), |topMomentWeight n j| *
          |momentNode n j|^(q:ℕ)) / R^(n-(q:ℕ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
    filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_gt_atTop (0:ℝ)] with R he hR
    rw [scaledMomentWeight_abs_moment n q q.isLt.le c R hR]
    exact he.le
  open Filter in
  obtain ⟨R, hR, h⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (Filter.eventually_all.2 he)).exists
  exact ⟨R,hR,fun q hq => h ⟨q,hq⟩⟩
end OAI.Analysis.Calculus.SmoothExtension
end
end
section
noncomputable section
open scoped BigOperators
open Filter
namespace OAI.Analysis.Calculus.SmoothExtension
public def momentScale (n : ℕ) (c : ℝ) : ℝ :=
  (exists_scale_small_moments n c ((1/2:ℝ)^n) (by positivity)).choose
theorem momentScale_ge_one (n : ℕ) (c : ℝ) : 1 ≤ momentScale n c :=
  (exists_scale_small_moments n c ((1/2:ℝ)^n) (by positivity)).choose_spec.1
public def blockWeight (n : ℕ) (c : ℝ) (j : Fin (n+1)) : ℝ :=
  scaledMomentWeight n c (momentScale n c) j
public def blockNode (n : ℕ) (c : ℝ) (j : Fin (n+1)) : ℝ :=
  scaledMomentNode n (momentScale n c) j
public def blockMoment (n : ℕ) (c : ℝ) (q : ℕ) : ℝ :=
  ∑ j : Fin (n+1), blockWeight n c j * blockNode n c j ^ q
theorem blockMoment_eq (n : ℕ) (c : ℝ) (q : ℕ) (hq : q ≤ n) :
    blockMoment n c q = if q=n then c else 0 :=
  scaledMomentWeight_moment n q hq c (momentScale n c)
    (ne_of_gt (lt_of_lt_of_le zero_lt_one (momentScale_ge_one n c)))
theorem block_abs_moment_small (n : ℕ) (c : ℝ) (q : ℕ) (hq : q < n) :
    (∑ j : Fin (n+1), |blockWeight n c j| * |blockNode n c j| ^ q) ≤ (1/2:ℝ)^n :=
  (exists_scale_small_moments n c ((1/2:ℝ)^n) (by positivity)).choose_spec.2 q hq
public def momentResidual : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, q => momentResidual n q - blockMoment n (momentResidual n n) q
theorem momentResidual_zero (n q : ℕ) (hq : q < n) : momentResidual n q = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [momentResidual]
    rw [blockMoment_eq n _ q (by omega)]
    by_cases h : q=n
    · simp [h]
    · rw [if_neg h, ih (by omega), sub_zero]
public def seeleyWeight (i : Σ n : ℕ, Fin (n+1)) : ℝ :=
  blockWeight i.1 (momentResidual i.1 i.1) i.2
public def seeleyNode (i : Σ n : ℕ, Fin (n+1)) : ℝ :=
  blockNode i.1 (momentResidual i.1 i.1) i.2
theorem seeleyNode_le_neg_one (i : Σ n : ℕ, Fin (n+1)) : seeleyNode i ≤ -1 := by
  have hR := momentScale_ge_one i.1 (momentResidual i.1 i.1)
  have hd := one_le_abs_momentNode i.1 i.2
  rw [abs_of_neg (momentNode_neg i.1 i.2)] at hd
  dsimp [seeleyNode,blockNode,scaledMomentNode]
  nlinarith
theorem block_abs_moments_summable (q : ℕ) :
    Summable (fun n : ℕ => ∑ j : Fin (n+1),
      |blockWeight n (momentResidual n n) j| * |blockNode n (momentResidual n n) j|^q) := by
  apply Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_norm_lt_one (show ‖(1/2:ℝ)‖ < 1 by norm_num))
  filter_upwards [eventually_gt_atTop q] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))]
  exact block_abs_moment_small n _ q hn
theorem seeley_abs_moment_summable (q : ℕ) :
    Summable (fun i : Σ n : ℕ, Fin (n+1) => |seeleyWeight i| * |seeleyNode i|^q) := by
  apply (summable_sigma_of_nonneg (fun i => by positivity)).2
  constructor
  · intro n
    exact Summable.of_finite
  · simpa only [tsum_fintype,seeleyWeight,seeleyNode] using block_abs_moments_summable q
theorem blockMoment_partial_sum (N q : ℕ) :
    (∑ n ∈ Finset.range N, blockMoment n (momentResidual n n) q) = 1-momentResidual N q := by
  induction N with
  | zero => simp [momentResidual]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    simp only [momentResidual]
    ring
theorem seeley_moment_summable (q : ℕ) :
    Summable (fun i : Σ n : ℕ, Fin (n+1) => seeleyWeight i * seeleyNode i^q) := by
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs,abs_mul,abs_pow] using seeley_abs_moment_summable q
theorem seeley_moment (q : ℕ) :
    (∑' i : Σ n : ℕ, Fin (n+1), seeleyWeight i * seeleyNode i^q) = 1 := by
  rw [(seeley_moment_summable q).tsum_sigma]
  have he : (fun n : ℕ => ∑' j : Fin (n+1), seeleyWeight ⟨n,j⟩ * seeleyNode ⟨n,j⟩^q) =
      fun n => blockMoment n (momentResidual n n) q := by
    funext n
    simp only [tsum_fintype,seeleyWeight,seeleyNode,blockMoment]
  rw [he, tsum_eq_sum (s := Finset.range (q+1))]
  · rw [blockMoment_partial_sum, momentResidual_zero (q+1) q (by omega),sub_zero]
  · intro n hn
    rw [Finset.mem_range] at hn
    rw [blockMoment_eq n _ q (by omega), if_neg (by omega)]
end OAI.Analysis.Calculus.SmoothExtension
end
end
section
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.Calculus.FiniteExtension
public abbrev ReflectionIndex := Σ n : ℕ, Fin (n+1)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
public def seeleyReflection (ℓ : E →L[ℝ] ℝ) (ν : E) (f : E → F) (x : E) : F :=
  ∑' i : ReflectionIndex, seeleyWeight i • f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) x)
theorem reflectionLinear_norm_le (ℓ : E →L[ℝ] ℝ) (ν : E) (i : ReflectionIndex) :
    ‖OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)‖ ≤
      (‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ + ‖ℓ.smulRight ν‖) * |seeleyNode i| := by
  have hi : 1 ≤ |seeleyNode i| := by
    rw [abs_of_nonpos ((seeleyNode_le_neg_one i).trans (by norm_num))]
    linarith [seeleyNode_le_neg_one i]
  calc
    _ ≤ ‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ +
      ‖seeleyNode i • ℓ.smulRight ν‖ := norm_add_le _ _
    _ = ‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ +
      |seeleyNode i| * ‖ℓ.smulRight ν‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ _ := by nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ E - ℓ.smulRight ν)]
theorem seeley_jet_summable (ℓ : E →L[ℝ] ℝ) (ν : E) (q : ℕ)
    (A : ReflectionIndex → ContinuousMultilinearMap ℝ (fun _ : Fin q => E) F)
    (B : ℝ) (hB : 0 ≤ B) (hA : ∀ i, ‖A i‖ ≤ B) :
    Summable (fun i => seeleyWeight i • (A i).compContinuousLinearMap
      (fun _ => OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i))) := by
  let C := ‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ + ‖ℓ.smulRight ν‖
  have hC : 0 ≤ C := add_nonneg (norm_nonneg _) (norm_nonneg _)
  apply Summable.of_norm_bounded ((seeley_abs_moment_summable q).mul_left (B*C^q))
  intro i
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |seeleyWeight i| * (‖A i‖ * ‖OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)‖^q) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa using (A i).norm_compContinuousLinearMap_le
        (fun _ : Fin q => OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i))
    _ ≤ |seeleyWeight i| * (B * (C * |seeleyNode i|)^q) := by
      gcongr
      · exact hA i
      · exact reflectionLinear_norm_le ℓ ν i
    _ = _ := by rw [mul_pow]; ring
omit [CompleteSpace F] in
theorem seeley_multilinear_moments {q : ℕ}
    (A : MultilinearMap ℝ (fun _ : Fin q => E) F) (t v : Fin q → E) :
    (∑' i : ReflectionIndex, seeleyWeight i •
      A (fun j => t j + seeleyNode i • v j)) = A (fun j => t j + v j) := by
  classical
  have hexpand (a : ℝ) : A (fun i => t i + a • v i) =
      ∑ s : Finset (Fin q), a ^ s.card • A (s.piecewise v t) := by
    have he : (fun i => t i + a • v i) = (fun i => a • v i) + t := by
      funext i
      simp only [Pi.add_apply, add_comm]
    rw [he,A.map_add_univ]
    apply Finset.sum_congr rfl
    intro s _
    exact OAI.Analysis.Calculus.FiniteExtension.multilinear_piecewise_smul A t v s a
  simp_rw [hexpand,Finset.smul_sum,smul_smul]
  rw [Summable.tsum_finsetSum]
  · simp_rw [(seeley_moment_summable _).tsum_smul_const, seeley_moment, one_smul]
    have he : (fun i => t i+v i) = v+t := by funext i; simp [add_comm]
    rw [he,A.map_add_univ]
  · intro s _
    exact (seeley_moment_summable s.card).smul_const _
theorem seeley_jet_moments {q : ℕ} (ℓ : E →L[ℝ] ℝ) (ν : E)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) F) :
    (∑' i : ReflectionIndex, seeleyWeight i • A.compContinuousLinearMap
      (fun _ => OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i))) = A := by
  ext v
  rw [ContinuousMultilinearMap.tsum_eval
    (seeley_jet_summable ℓ ν q (fun _ => A) ‖A‖ (norm_nonneg _) (fun _ => le_rfl))]
  simp only [smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,OAI.Analysis.Calculus.FiniteExtension.reflectionLinear_apply]
  have h := seeley_multilinear_moments A.toMultilinearMap
    (fun i => v i - ℓ (v i) • ν) (fun i => ℓ (v i) • ν)
  have heval (w : Fin q → E) : A.toMultilinearMap w = A w := rfl
  simpa only [heval,sub_add_cancel] using h
end OAI.Analysis.Calculus.SmoothExtension
end
end
section
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.Calculus.FiniteExtension Rp.Sch
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
omit [CompleteSpace F] in
theorem seeleyTerm_iteratedFDeriv {N q : ℕ} (hq : q ≤ N)
    (ℓ : E →L[ℝ] ℝ) (ν : E) {f : E → F} (hf : ContDiff ℝ N f)
    (i : ReflectionIndex) (x : E) :
    iteratedFDeriv ℝ q (fun y => seeleyWeight i • f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) y)) x =
      seeleyWeight i • (iteratedFDeriv ℝ q f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) x)).compContinuousLinearMap
        (fun _ => OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)) := by
  have hc : ContDiff ℝ q (fun y => f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) y)) :=
    (hf.of_le (by exact_mod_cast hq)).comp (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)).contDiff
  rw [iteratedFDeriv_const_smul_apply' (a := seeleyWeight i) hc.contDiffAt]
  exact congrArg (fun A => seeleyWeight i • A)
    ((OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)).iteratedFDeriv_comp_right hf x (by exact_mod_cast hq))
omit [CompleteSpace F] in
theorem seeleyTerm_jet_bound {N q : ℕ} (hq : q ≤ N)
    (ℓ : E →L[ℝ] ℝ) (ν : E) {f : E → F} (hf : ContDiff ℝ N f)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, ‖iteratedFDeriv ℝ q f x‖ ≤ B)
    (i : ReflectionIndex) (x : E) :
    ‖iteratedFDeriv ℝ q (fun y => seeleyWeight i • f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) y)) x‖ ≤
      (B*(‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ + ‖ℓ.smulRight ν‖)^q) *
        (|seeleyWeight i| * |seeleyNode i|^q) := by
  rw [seeleyTerm_iteratedFDeriv hq ℓ ν hf i x,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |seeleyWeight i| * (‖iteratedFDeriv ℝ q f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) x)‖ *
        ‖OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)‖^q) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa using (iteratedFDeriv ℝ q f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) x)).norm_compContinuousLinearMap_le
        (fun _ : Fin q => OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i))
    _ ≤ |seeleyWeight i| * (B *
        ((‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ + ‖ℓ.smulRight ν‖) * |seeleyNode i|)^q) := by
      gcongr
      · exact hb _
      · exact reflectionLinear_norm_le ℓ ν i
    _ = _ := by rw [mul_pow]; ring
theorem seeleyReflection_contDiff_and_jet {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) {f : E → F} (hf : ContDiff ℝ N f)
    (B : ℕ → ℝ) (hB : ∀ q ≤ N, 0 ≤ B q)
    (hb : ∀ q ≤ N, ∀ x, ‖iteratedFDeriv ℝ q f x‖ ≤ B q) :
    ContDiff ℝ N (seeleyReflection ℓ ν f) ∧
      ∀ q ≤ N, ∀ x,
        iteratedFDeriv ℝ q (seeleyReflection ℓ ν f) x =
          ∑' i : ReflectionIndex, seeleyWeight i •
            (iteratedFDeriv ℝ q f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) x)).compContinuousLinearMap
              (fun _ => OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)) := by
  let v (q : ℕ) (i : ReflectionIndex) :=
    (B q*(‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ + ‖ℓ.smulRight ν‖)^q) *
      (|seeleyWeight i| * |seeleyNode i|^q)
  have hv (q : ℕ) (_ : (q : ℕ∞) ≤ N) : Summable (v q) :=
    (seeley_abs_moment_summable q).mul_left _
  have hs (i : ReflectionIndex) : ContDiff ℝ N
      (fun y => seeleyWeight i • f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) y)) :=
    (hf.comp (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)).contDiff).const_smul _
  have hd (q : ℕ) (i : ReflectionIndex) (x : E) (hq : (q : ℕ∞) ≤ N) :
      ‖iteratedFDeriv ℝ q (fun y => seeleyWeight i • f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) y)) x‖ ≤ v q i := by
    have hqn : q ≤ N := by exact_mod_cast hq
    exact seeleyTerm_jet_bound hqn ℓ ν hf (B q) (hB q hqn) (hb q hqn) i x
  constructor
  · exact contDiff_tsum (N := (N : ℕ∞)) hs hv hd
  · intro q hq x
    unfold seeleyReflection
    rw [iteratedFDeriv_tsum_apply (N := (N : ℕ∞)) hs hv hd (by exact_mod_cast hq)]
    apply tsum_congr
    intro i
    exact seeleyTerm_iteratedFDeriv hq ℓ ν hf i x
theorem seeleyExtension_contDiff_of_bounded_jets {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) {f : E → F} (hf : ContDiff ℝ N f)
    (B : ℕ → ℝ) (hB : ∀ q ≤ N, 0 ≤ B q)
    (hb : ∀ q ≤ N, ∀ x, ‖iteratedFDeriv ℝ q f x‖ ≤ B q) :
    ContDiff ℝ N (Rp.Sch.levelGlue ℓ f (seeleyReflection ℓ ν f)) := by
  obtain ⟨hs,hjet⟩ := seeleyReflection_contDiff_and_jet ℓ ν hf B hB hb
  apply HasFTaylorSeriesUpTo.contDiff
  apply OAI.Analysis.Calculus.FiniteExtension.hasFTaylorSeriesUpTo_levelGlue ℓ ℓ.continuous f (seeleyReflection ℓ ν f)
    (ftaylorSeries ℝ f) (ftaylorSeries ℝ (seeleyReflection ℓ ν f))
    (hf.ftaylorSeries.hasFTaylorSeriesUpToOn _) (hs.ftaylorSeries.hasFTaylorSeriesUpToOn _)
  intro q hq x hx
  change iteratedFDeriv ℝ q f x = iteratedFDeriv ℝ q (seeleyReflection ℓ ν f) x
  rw [hjet q hq x]
  simp_rw [OAI.Analysis.Calculus.FiniteExtension.reflectionLinear_boundary ℓ ν _ hx]
  exact (seeley_jet_moments ℓ ν (iteratedFDeriv ℝ q f x)).symm
theorem seeleyExtension_contDiff_of_compact {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) {f : E → F} (hf : ContDiff ℝ N f)
    (hc : HasCompactSupport f) : ContDiff ℝ N (Rp.Sch.levelGlue ℓ f (seeleyReflection ℓ ν f)) := by
  have hb (q : ℕ) (hq : q ≤ N) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ q f x‖ ≤ B := by
    obtain ⟨B,hB⟩ := (hf.continuous_iteratedFDeriv (by exact_mod_cast hq)).bounded_above_of_compact_support
      (hc.iteratedFDeriv q)
    exact ⟨max 0 B,le_max_left _ _,fun x => (hB x).trans (le_max_right _ _)⟩
  choose B hB0 hB using hb
  let C (q : ℕ) := if hq : q ≤ N then B q hq else 0
  apply seeleyExtension_contDiff_of_bounded_jets ℓ ν hf C
  · intro q hq
    simpa only [C,dif_pos hq] using hB0 q hq
  · intro q hq x
    simpa only [C,dif_pos hq] using hB q hq x
end OAI.Analysis.Calculus.SmoothExtension
end
end
section
noncomputable section
open Set Metric
open scoped ContDiff Topology
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.Calculus.FiniteExtension Rp.Sch
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
omit [CompleteSpace F] in
theorem exists_compact_finite_halfspace_extension {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (hf : ContDiffOn ℝ N f {x | 0 ≤ ℓ x}) (hc : HasCompactSupport f) :
    ∃ g : E → F, ContDiff ℝ N g ∧ HasCompactSupport g ∧ EqOn g f {x | 0 ≤ ℓ x} := by
  obtain ⟨g,hg,heq⟩ := OAI.Analysis.Calculus.FiniteExtension.exists_contDiff_extension_of_contDiffOn_halfspace ℓ ν hν f hf
  obtain ⟨R,hR,hbound⟩ := hc.isBounded.exists_pos_norm_le
  let θ : ContDiffBump (0:E) := ⟨R,R+1,hR,by linarith⟩
  refine ⟨fun x => θ x • g x, θ.contDiff.smul hg, θ.hasCompactSupport.smul_right, ?_⟩
  intro x hx
  dsimp only
  rw [heq hx]
  by_cases hfx : f x = 0
  · simp [hfx]
  · rw [θ.one_of_mem_closedBall]
    · simp
    · change dist x 0 ≤ R
      rw [dist_zero_right]
      exact hbound x (subset_tsupport _ (Function.mem_support.mpr hfx))
omit [FiniteDimensional ℝ E] [CompleteSpace F] in
theorem seeleyExtension_congr_on_halfspace (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    (f g : E → F) (heq : EqOn f g {x | 0 ≤ ℓ x}) :
    Rp.Sch.levelGlue ℓ f (seeleyReflection ℓ ν f) = Rp.Sch.levelGlue ℓ g (seeleyReflection ℓ ν g) := by
  funext x
  by_cases hx : 0 ≤ ℓ x
  · simp only [Rp.Sch.levelGlue,if_pos hx,heq hx]
  · simp only [Rp.Sch.levelGlue,if_neg hx,seeleyReflection]
    apply tsum_congr
    intro i
    rw [heq]
    rw [Set.mem_ofPred_eq,OAI.Analysis.Calculus.FiniteExtension.reflectionLinear_normal ℓ ν hν]
    exact mul_nonneg_of_nonpos_of_nonpos ((seeleyNode_le_neg_one i).trans (by norm_num))
      (le_of_not_ge hx)
omit [FiniteDimensional ℝ E] in
theorem seeleyExtension_contDiff_infty_of_finite_extensions
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (hf : ∀ N : ℕ, ∃ g : E → F,
      ContDiff ℝ N g ∧ HasCompactSupport g ∧ EqOn g f {x | 0 ≤ ℓ x}) :
    ContDiff ℝ ∞ (Rp.Sch.levelGlue ℓ f (seeleyReflection ℓ ν f)) := by
  rw [contDiff_infty]
  intro N
  obtain ⟨g,hg,hgc,hgf⟩ := hf N
  rw [seeleyExtension_congr_on_halfspace ℓ ν hν f g hgf.symm]
  exact seeleyExtension_contDiff_of_compact ℓ ν hg hgc
theorem exists_smooth_compact_data_halfspace_extension
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (hf : ContDiffOn ℝ ∞ f {x | 0 ≤ ℓ x}) (hc : HasCompactSupport f) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ EqOn g f {x | 0 ≤ ℓ x} := by
  refine ⟨Rp.Sch.levelGlue ℓ f (seeleyReflection ℓ ν f), ?_, ?_⟩
  · apply seeleyExtension_contDiff_infty_of_finite_extensions ℓ ν hν f
    intro N
    exact exists_compact_finite_halfspace_extension ℓ ν hν f
      (hf.of_le (by exact_mod_cast (show (N:ℕ∞) ≤ ⊤ from le_top))) hc
  · intro x hx
    exact if_pos hx
theorem exists_smooth_extension_of_halfball
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (R : ℝ) (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ f (ball 0 R ∩ {x | 0 ≤ ℓ x})) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧
      EqOn g f (ball 0 (R/4) ∩ {x | 0 ≤ ℓ x}) := by
  let η : ContDiffBump (0:E) := ⟨R/4,R/2,by positivity,by linarith⟩
  have hs : tsupport (η : E → ℝ) ⊆ ball 0 R := by
    rw [η.tsupport_eq]
    exact closedBall_subset_ball (by dsimp [η]; linarith)
  have hlocal : ContDiffOn ℝ ∞ (fun x => η x • f x) {x | 0 ≤ ℓ x} := by
    rw [contDiffOn_infty]
    intro N
    have hfn : ContDiffOn ℝ N f ({x | 0 ≤ ℓ x} ∩ ball 0 R) := by
      simpa only [inter_comm] using
        (hf.of_le (show (N:ℕ∞ω) ≤ ∞ by exact_mod_cast (show (N:ℕ∞) ≤ ⊤ from le_top)))
    exact OAI.Analysis.Calculus.FiniteExtension.contDiffOn_cutoff_smul isOpen_ball f hfn (η : E → ℝ) η.contDiff hs
  obtain ⟨g,hg,heq⟩ := exists_smooth_compact_data_halfspace_extension ℓ ν hν
    (fun x => η x • f x) hlocal η.hasCompactSupport.smul_right
  refine ⟨g,hg,?_⟩
  intro x hx
  rw [heq hx.2]
  dsimp only
  rw [η.one_of_mem_closedBall (ball_subset_closedBall hx.1),one_smul]
end OAI.Analysis.Calculus.SmoothExtension
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance higherBootstrapFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance higherBootstrapFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance higherBootstrapSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance higherBootstrapSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
public def iteratedConstantDirectional (f : E → ℝ) : List E → E → ℝ
  | [] => f
  | v :: vs => iteratedConstantDirectional (constantDirectional f v) vs
omit [FiniteDimensional ℝ E] in
theorem contDiff_differentiatedResidual_order {k : ℕ}
    {F : NonlinearJet E → ℝ} {f : E → ℝ}
    (hF : ContDiff ℝ (k+1) F) (hf : ContDiff ℝ (k+2) f) (v : E) :
    ContDiff ℝ k (differentiatedResidual F f v) := by
  exact ((hF.fderiv_right (m := k) (by norm_cast)).comp
    ((contDiff_nonlinearTwoJet hf).comp contDiff_fst.fst)).clm_apply
      ((contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd)
theorem contDiffOn_higher_of_iterated_tangents (k : ℕ)
    (F : NonlinearJet E → ℝ) (hF : ContDiff ℝ (k+1) F)
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f : E → ℝ}
    (hf : ContDiff ℝ (k+2) f)
    (ht : ∀ vs : List E, vs.length = k+1 → (∀ v ∈ vs, ℓ v = 0) →
      ContDiffOn ℝ 2 (iteratedConstantDirectional f vs) S)
    (he : ∀ x ∈ S, F (nonlinearTwoJet f x) = 0)
    (hell : ∀ x ∈ S, fderiv ℝ F (nonlinearTwoJet f x) (0,ℓ.smulRight ℓ) ≠ 0) :
    ContDiffOn ℝ (k+3) f S := by
  induction k generalizing F f with
  | zero =>
      apply contDiffOn_of_nonlinear_equation_and_tangents F ℓ ν hν hS
        (k := 1) (by norm_num) hf.contDiffOn (fun x hx ↦ hf.contDiffAt)
      · intro v hv
        exact ht [v] rfl (by simpa using hv)
      · exact fun x hx ↦ hF.contDiffAt
      · exact he
      · exact hell
  | succ k ih =>
      have hf3 : ContDiff ℝ 3 f := hf.of_le (by exact_mod_cast (by omega : 3 ≤ k+1+2))
      have hF2 : ContDiff ℝ 2 F := hF.of_le (by exact_mod_cast (by omega : 2 ≤ k+1+1))
      have ht' (v : E) (hv : ℓ v = 0) :
          ContDiffOn ℝ (k+3) (constantDirectional f v) S := by
        have hg : ContDiff ℝ (k+2) (constantDirectional f v) :=
          (hf.fderiv_right (m := k+2) (by norm_cast)).clm_apply contDiff_const
        have hG : ContDiff ℝ (k+1) (differentiatedResidual F f v) :=
          contDiff_differentiatedResidual_order hF hf v
        apply ih (differentiatedResidual F f v) hG hg
        · intro vs hlen hvs
          exact ht (v::vs) (by simp only [List.length_cons,hlen])
            (by intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hv; exact hvs w hw)
        · exact fun x hx ↦ differentiatedResidual_equation hF2 hf3 hS he v hx
        · intro x hx
          rw [differentiatedResidual_normal_symbol hF2 hf3]
          exact hell x hx
      apply contDiffOn_of_nonlinear_equation_and_tangents F ℓ ν hν hS
        (k := k+2) (by omega) hf.contDiffOn (fun x hx ↦ hf3.contDiffAt.of_le (by norm_num))
      · exact ht'
      · exact fun x hx ↦ hF.contDiffAt
      · exact he
      · exact hell
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
public def reverseDirections : (vs : List E) → Fin vs.length → E
  | [] => Fin.elim0
  | v :: vs => Fin.snoc (reverseDirections vs) v
omit [FiniteDimensional ℝ E] in
theorem iteratedConstantDirectional_eq_tensor (vs : List E)
    {f : E → ℝ} (hf : ContDiff ℝ vs.length f) (x : E) :
    iteratedConstantDirectional f vs x =
      iteratedFDeriv ℝ vs.length f x (reverseDirections vs) := by
  induction vs generalizing f with
  | nil =>
      exact (iteratedFDeriv_zero_apply _).symm
  | cons v vs ih =>
      have hd : ContDiff ℝ vs.length (fderiv ℝ f) :=
        hf.fderiv_right (m := vs.length)
          (by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; exact le_rfl)
      have hg : ContDiff ℝ vs.length (constantDirectional f v) :=
        hd.clm_apply contDiff_const
      rw [iteratedConstantDirectional, ih hg]
      change iteratedFDeriv ℝ vs.length (constantDirectional f v) x (reverseDirections vs) =
        iteratedFDeriv ℝ (vs.length+1) f x (Fin.snoc (reverseDirections vs) v)
      rw [iteratedFDeriv_succ_apply_right]
      simp only [Fin.init_snoc, Fin.snoc_last]
      exact congrArg
        (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin vs.length ↦ E) ℝ ↦
          B (reverseDirections vs))
        ((ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left
          hd.contDiffAt (i := vs.length) le_rfl)
omit [FiniteDimensional ℝ E] in
theorem iteratedFDeriv_affine_parameter {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {f : E → ℝ} (hf : ContDiff ℝ N f)
    (A : Z →L[ℝ] E) (x : E) (v : Fin N → Z) :
    iteratedFDeriv ℝ N (fun t : Z ↦ f (x+A t)) 0 v =
      iteratedFDeriv ℝ N f x (fun i ↦ A (v i)) := by
  have hs : ContDiff ℝ N (fun y : E ↦ f (x+y)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have he := A.iteratedFDeriv_comp_right hs (0 : Z) (i := N) le_rfl
  have hev := congrArg
    (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ Z) ℝ ↦ B v) he
  simpa only [Function.comp_def, map_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_left, add_zero] using hev
end Rp.Dir
end
end
section
noncomputable section
open Set
open scoped ContDiff
namespace Rp.Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem reverseDirections_mem (vs : List E) (i : Fin vs.length) :
    reverseDirections vs i ∈ vs := by
  induction vs with
  | nil => exact Fin.elim0 i
  | cons v vs ih =>
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [reverseDirections, Fin.snoc_last, List.mem_cons, true_or]
      · simpa only [reverseDirections, Fin.snoc_castSucc] using List.mem_cons_of_mem v (ih j)
omit [FiniteDimensional ℝ E] in
theorem contDiffOn_iterated_tangent_of_parameter_tensors
    (ℓ : E →L[ℝ] ℝ) {S : Set E} {f : E → ℝ} (vs : List E)
    (hf : ContDiff ℝ vs.length f) (hvs : ∀ v ∈ vs, ℓ v = 0)
    (ht : ∀ v : Fin vs.length → ℓ.ker,
      ContDiffOn ℝ 2 (fun z ↦ iteratedFDeriv ℝ vs.length
        (fun t : ℓ.ker ↦ f (z+(t:E))) 0 v) S) :
    ContDiffOn ℝ 2 (iteratedConstantDirectional f vs) S := by
  let v : Fin vs.length → ℓ.ker := fun i ↦
    ⟨reverseDirections vs i, hvs _ (reverseDirections_mem vs i)⟩
  apply (ht v).congr
  intro z hz
  have he := iteratedFDeriv_affine_parameter hf ℓ.ker.subtypeL z v
  exact (iteratedConstantDirectional_eq_tensor vs hf z).trans he.symm
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace Rp.Dir
variable {m N : ℕ}
theorem exists_contDiff_extension_halfball_at
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {a : (EuclideanSpace ℝ (Fin m))} (ha : ℓ a = 0) {R : ℝ} (hR : 0 < R) (f : (EuclideanSpace ℝ (Fin m)) → ℝ)
    (hf : ContDiffOn ℝ N f ({x | 0 ≤ ℓ x} ∩ ball a R)) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ N g ∧
      EqOn g f ({x | 0 ≤ ℓ x} ∩ closedBall a (R/2)) := by
  have hs : ContDiffOn ℝ N (fun z : (EuclideanSpace ℝ (Fin m)) ↦ f (a+z)) ({x | 0 ≤ ℓ x} ∩ ball 0 R) := by
    apply hf.comp (contDiff_const.add contDiff_id).contDiffOn
    intro z hz
    constructor
    · simpa only [Set.mem_ofPred_eq, map_add, ha, zero_add, id_eq] using hz.1
    · simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, id_eq] using hz.2
  obtain ⟨g,hg,he⟩ := OAI.Analysis.Calculus.FiniteExtension.exists_contDiff_extension_halfball ℓ ν hν hR _ hs
  refine ⟨fun x ↦ g (x-a), hg.comp (contDiff_id.sub contDiff_const), ?_⟩
  intro x hx
  have hsub : x-a ∈ {z | 0 ≤ ℓ z} ∩ closedBall 0 (R/2) := by
    constructor
    · simpa only [Set.mem_ofPred_eq, map_sub, ha, sub_zero] using hx.1
    · simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hx.2
  change g (x-a) = f x
  rw [he hsub]
  simp only [← add_sub_assoc, add_sub_cancel_left]
theorem tangent_parameter_tensors_congr
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) {a : (EuclideanSpace ℝ (Fin m))} {R : ℝ} {f g : (EuclideanSpace ℝ (Fin m)) → ℝ}
    (he : EqOn g f ({x | 0 ≤ ℓ x} ∩ ball a R))
    {x : (EuclideanSpace ℝ (Fin m))} (hx : x ∈ {x | 0 ≤ ℓ x} ∩ ball a R)
    (N : ℕ) (v : Fin N → ℓ.ker) :
    iteratedFDeriv ℝ N (fun t : ℓ.ker ↦ g (x+(t:(EuclideanSpace ℝ (Fin m))))) 0 v =
      iteratedFDeriv ℝ N (fun t : ℓ.ker ↦ f (x+(t:(EuclideanSpace ℝ (Fin m))))) 0 v := by
  have hgerm : (fun t : ℓ.ker ↦ g (x+(t:(EuclideanSpace ℝ (Fin m))))) =ᶠ[𝓝 0]
      (fun t : ℓ.ker ↦ f (x+(t:(EuclideanSpace ℝ (Fin m))))) := by
    have hc : Continuous (fun t : ℓ.ker ↦ x+(t:(EuclideanSpace ℝ (Fin m)))) :=
      continuous_const.add continuous_subtype_val
    have hb : ∀ᶠ t : ℓ.ker in 𝓝 0, x+(t:(EuclideanSpace ℝ (Fin m))) ∈ ball a R := by
      apply hc.continuousAt.eventually_mem
      simpa only [ZeroMemClass.coe_zero, add_zero] using isOpen_ball.mem_nhds hx.2
    filter_upwards [hb] with t ht
    apply he
    refine ⟨?_,ht⟩
    change 0 ≤ ℓ (x+(t:(EuclideanSpace ℝ (Fin m))))
    rw [map_add, show ℓ (t:(EuclideanSpace ℝ (Fin m))) = 0 from t.property, add_zero]
    exact hx.1
  exact congrArg
    (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ ℓ.ker) ℝ ↦ B v)
    ((hgerm.iteratedFDeriv ℝ N).eq_of_nhds)
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Rp.Dir
variable {m : ℕ}
local instance fixedBootstrapFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance fixedBootstrapFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance fixedBootstrapSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance fixedBootstrapSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem contDiffWithinAt_higher_at_boundary (k : ℕ)
    (F : NonlinearJet (EuclideanSpace ℝ (Fin m)) → ℝ) (hF : ContDiff ℝ (k+1) F)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {a : (EuclideanSpace ℝ (Fin m))} (ha : a ∈ O) (hℓa : ℓ a = 0)
    {f : (EuclideanSpace ℝ (Fin m)) → ℝ} (hf : ContDiff ℝ 2 f)
    (hh : ContDiffOn ℝ (k+2) f ({x | 0 ≤ ℓ x} ∩ O))
    (ht : ∀ v : Fin (k+1) → ℓ.ker, ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ (k+1) (fun t : ℓ.ker ↦ f (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 v)
      ({x | 0 ≤ ℓ x} ∩ O))
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O), F (nonlinearTwoJet f x) = 0)
    (hell : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      fderiv ℝ F (nonlinearTwoJet f x) (0,ℓ.smulRight ℓ) ≠ 0) :
    ContDiffWithinAt ℝ (k+3) f ({x | 0 ≤ ℓ x} ∩ O) a := by
  obtain ⟨R,hR,hRO⟩ := Metric.isOpen_iff.mp hO a ha
  have hRS : {x | 0 ≤ ℓ x} ∩ ball a R ⊆ {x | 0 ≤ ℓ x} ∩ O :=
    fun x hx ↦ ⟨hx.1,hRO hx.2⟩
  obtain ⟨g,hg,hgf⟩ := exists_contDiff_extension_halfball_at ℓ ν hν hℓa hR f (hh.mono hRS)
  let T : Set (EuclideanSpace ℝ (Fin m)) := {x | 0 ≤ ℓ x} ∩ ball a (R/2)
  have hTS : T ⊆ {x | 0 ≤ ℓ x} ∩ O := fun x hx ↦
    hRS ⟨hx.1,ball_subset_ball (by linarith) hx.2⟩
  have hT : UniqueDiffOn ℝ T :=
    (OAI.Analysis.Calculus.FiniteExtension.uniqueDiffOn_positive_halfspace ℓ ν hν).inter isOpen_ball
  have h0 : EqOn g f T := fun x hx ↦ hgf ⟨hx.1,ball_subset_closedBall hx.2⟩
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by exact_mod_cast (by omega : 2 ≤ k+2))
  have h1 : EqOn (fderiv ℝ g) (fderiv ℝ f) T := eqOn_fderiv_of_uniqueDiff hT h0
    (fun x _ ↦ hf.differentiable (by norm_num) x)
    (fun x _ ↦ hg2.differentiable (by norm_num) x)
  have h2 : EqOn (fderiv ℝ (fderiv ℝ g)) (fderiv ℝ (fderiv ℝ f)) T :=
    eqOn_fderiv_of_uniqueDiff hT h1
      (fun x _ ↦ (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
      (fun x _ ↦ (hg2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
  have hjet (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ T) : nonlinearTwoJet g x = nonlinearTwoJet f x := by
    simp only [nonlinearTwoJet,h1 hx,h2 hx]
  have htensor (v : Fin (k+1) → ℓ.ker) : ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ (k+1) (fun t : ℓ.ker ↦ g (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 v) T := by
    apply ((ht v).mono hTS).congr
    intro z hz
    exact tangent_parameter_tensors_congr ℓ h0 hz (k+1) v
  have hgup : ContDiffOn ℝ (k+3) g T := by
    apply contDiffOn_higher_of_iterated_tangents k F hF ℓ ν hν hT hg
    · intro vs hlen hvs
      apply contDiffOn_iterated_tangent_of_parameter_tensors ℓ vs
        (hg.of_le (by rw [hlen]; exact_mod_cast (by omega : k+1 ≤ k+2))) hvs
      intro v
      have hall : ∀ (N : ℕ), N = k+1 → ∀ w : Fin N → ℓ.ker,
          ContDiffOn ℝ 2 (fun z ↦ iteratedFDeriv ℝ N
            (fun t : ℓ.ker ↦ g (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 w) T := by
        intro N hN
        subst N
        exact htensor
      exact hall vs.length hlen v
    · exact fun x hx ↦ by rw [hjet x hx]; exact he x (hTS hx)
    · exact fun x hx ↦ by rw [hjet x hx]; exact hell x (hTS hx)
  have haT : a ∈ T := ⟨by simp only [Set.mem_ofPred_eq,hℓa,le_refl],mem_ball_self (half_pos hR)⟩
  have hfup : ContDiffWithinAt ℝ (k+3) f T a :=
    (hgup a haT).congr (fun x hx ↦ (h0 hx).symm) (h0 haT).symm
  apply hfup.mono_of_mem_nhdsWithin
  have hhalf : {x | 0 ≤ ℓ x} ∈ 𝓝[{x | 0 ≤ ℓ x} ∩ O] a :=
    Filter.mem_of_superset self_mem_nhdsWithin inter_subset_left
  exact Filter.inter_mem hhalf (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a (half_pos hR)))
end Rp.Dir
end
end
section
noncomputable section
open Set
open scoped ContDiff
namespace Rp.Dir
variable {m : ℕ}
local instance fixedSmoothFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance fixedSmoothFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance fixedSmoothSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance fixedSmoothSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem contDiffOn_infty_halfspace_of_mixed_tangents
    (F : NonlinearJet (EuclideanSpace ℝ (Fin m)) → ℝ) (hF : ContDiff ℝ ∞ F)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {f : (EuclideanSpace ℝ (Fin m)) → ℝ} (hf : ContDiff ℝ 2 f)
    (hi : ∀ x ∈ O, 0 < ℓ x → ContDiffAt ℝ ∞ f x)
    (ht : ∀ (N : ℕ) (v : Fin N → ℓ.ker), ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ N (fun t : ℓ.ker ↦ f (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 v)
      ({x | 0 ≤ ℓ x} ∩ O))
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O), F (nonlinearTwoJet f x) = 0)
    (hell : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      fderiv ℝ F (nonlinearTwoJet f x) (0,ℓ.smulRight ℓ) ≠ 0) :
    ContDiffOn ℝ ∞ f ({x | 0 ≤ ℓ x} ∩ O) := by
  have hall : ∀ k : ℕ, ContDiffOn ℝ (k+2) f ({x | 0 ≤ ℓ x} ∩ O) := by
    intro k
    induction k with
    | zero => exact hf.contDiffOn
    | succ k ih =>
        intro x hx
        by_cases hx0 : ℓ x = 0
        · have h := contDiffWithinAt_higher_at_boundary k F (hF.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
            ℓ ν hν hO hx.2 hx0 hf ih (ht (k+1)) he hell
          convert h using 1 ; norm_num [Nat.succ_eq_add_one, add_assoc]
        · have hpos : 0 < ℓ x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
          exact ((hi x hx.2 hpos).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).contDiffWithinAt
  rw [contDiffOn_infty]
  intro N
  exact (hall N).of_le (by exact_mod_cast (by omega : N ≤ N+2))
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
local instance smoothLocalFirstGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
local instance smoothLocalFirstSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
local instance smoothLocalSecondGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance
local instance smoothLocalSecondSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance
theorem mooreChartMatrix_background_of_local_inverse
    {ψ B : (CoordinateSpace n 4) → ℝ} {G : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4)} {P : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin m))} {x : (EuclideanSpace ℝ (Fin m))}
    (hψ : ContDiffAt ℝ 2 ψ (G x)) (hB : ContDiffAt ℝ 2 B (G x))
    (hG : ContDiffAt ℝ 2 G x) (hP : ContDiffAt ℝ 2 P (G x))
    (hPG : P (G x) = x) (hGP : (fun y ↦ G (P y)) =ᶠ[𝓝 (G x)] id) :
    mooreChartMatrix (fderiv ℝ (fderiv ℝ B) (G x))
      (fderiv ℝ P (G x)) (fderiv ℝ (fderiv ℝ P) (G x))
      (fderiv ℝ (fun z ↦ ψ (G z) - B (G z)) x)
      (fderiv ℝ (fderiv ℝ (fun z ↦ ψ (G z) - B (G z))) x) =
      quaternionHessian Rp.Quat.fourSlots ψ (G x) := by
  have hf : ContDiffAt ℝ 2 (fun z ↦ ψ (G z) - B (G z)) (P (G x)) := by
    rw [hPG]
    exact (hψ.comp x hG).sub (hB.comp x hG)
  have hm := mooreChartMatrix_eq_quaternionHessian hB hf hP
  rw [hPG] at hm
  refine hm.trans (quaternionHessian_congr_germ Rp.Quat.fourSlots ?_)
  filter_upwards [hGP] with y hy
  simp only [hy,id_eq]
  ring
theorem contDiffOn_infty_moore_halfpatch
    (Bg : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) (J : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (T : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (load : (EuclideanSpace ℝ (Fin m)) → ℝ)
    (hBg : ContDiff ℝ ∞ Bg) (hJ : ContDiff ℝ ∞ J)
    (hT : ContDiff ℝ ∞ T) (hl : ContDiff ℝ ∞ load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {f : (EuclideanSpace ℝ (Fin m)) → ℝ} (hf : ContDiff ℝ 2 f)
    (hi : ∀ x ∈ O, 0 < ℓ x → ContDiffAt ℝ ∞ f x)
    (ht : ∀ (N : ℕ) (v : Fin N → ℓ.ker), ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ N (fun t : ℓ.ker ↦ f (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 v)
      ({x | 0 ≤ ℓ x} ∩ O))
    (honto : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O), Function.Surjective (J x))
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      (Rp.Moore.complexify (mooreChartMatrix (Bg x) (J x) (T x) (fderiv ℝ f x)
        (fderiv ℝ (fderiv ℝ f) x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      Rp.Moore.mooreDet n (mooreChartMatrix (Bg x) (J x) (T x) (fderiv ℝ f x)
        (fderiv ℝ (fderiv ℝ f) x)) = load x) :
    ContDiffOn ℝ ∞ f ({x | 0 ≤ ℓ x} ∩ O) := by
  have hF := contDiff_mooreChartResidual hBg hJ hT hl
  apply contDiffOn_infty_halfspace_of_mixed_tangents
    (mooreChartResidual Bg J T load) hF ℓ ν hν hO hf hi ht
  · intro x hx
    exact sub_eq_zero.mpr (he x hx)
  · intro x hx
    have hℓ : ℓ ≠ 0 := by
      intro hz
      simp [hz] at hν
    exact (mooreChartResidual_normal_pos (nonlinearTwoJet f x) ℓ hℓ (honto x hx)
      (hpos x hx) (hF.differentiable (by simp) _)).ne'
theorem contDiffOn_infty_moore_chart
    {ψ B : (CoordinateSpace n 4) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ ∞ B)
    (G : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4)) (P : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O)
    (hPG : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O), (fun y ↦ P (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O), (fun y ↦ G (P y)) =ᶠ[𝓝 (G x)] id)
    (hi : ∀ x ∈ O, 0 < ℓ x → ContDiffAt ℝ ∞ ψ (G x))
    (ht : ∀ (N : ℕ) (v : Fin N → ℓ.ker), ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ N
        (fun t : ℓ.ker ↦ ψ (G (z+(t:(EuclideanSpace ℝ (Fin m))))) - B (G (z+(t:(EuclideanSpace ℝ (Fin m)))))) 0 v)
      ({x | 0 ≤ ℓ x} ∩ O))
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ (G x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ (G x)) = load (G x)) :
    ContDiffOn ℝ ∞ (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ O) := by
  let f : (EuclideanSpace ℝ (Fin m)) → ℝ := fun z ↦ ψ (G z) - B (G z)
  let Bg : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ := fun x ↦ fderiv ℝ (fderiv ℝ B) (G x)
  let J : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m)) := fun x ↦ fderiv ℝ P (G x)
  let T : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m)) := fun x ↦ fderiv ℝ (fderiv ℝ P) (G x)
  have hBg : ContDiff ℝ ∞ Bg :=
    ((hB.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp hG
  have hJ : ContDiff ℝ ∞ J := (hP.fderiv_right (m := ∞) (by simp)).comp hG
  have hT : ContDiff ℝ ∞ T :=
    ((hP.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp hG
  have hm (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ ({x | 0 ≤ ℓ x} ∩ O)) :
      mooreChartMatrix (Bg x) (J x) (T x) (fderiv ℝ f x)
        (fderiv ℝ (fderiv ℝ f) x) = quaternionHessian Rp.Quat.fourSlots ψ (G x) :=
    mooreChartMatrix_background_of_local_inverse hψ.contDiffAt
      (hB.contDiffAt.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hG.contDiffAt.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      (hP.contDiffAt.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hPG x hx).eq_of_nhds (hGP x hx)
  have hf : ContDiff ℝ 2 f :=
    (hψ.comp (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))).sub ((hB.comp hG).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
  have hs : ContDiffOn ℝ ∞ f ({x | 0 ≤ ℓ x} ∩ O) := by
    apply contDiffOn_infty_moore_halfpatch Bg J T (load ∘ G) hBg hJ hT (hl.comp hG)
      ℓ ν hν hO hf
    · intro x hx hp
      exact ((hi x hx hp).comp x hG.contDiffAt).sub (hB.comp hG).contDiffAt
    · exact ht
    · intro x hx
      exact fderiv_left_inverse_surjective (hG.differentiable (by simp) x)
        (hP.differentiable (by simp) (G x)) (hPG x hx)
    · intro x hx
      rw [hm x hx]
      exact hpos x hx
    · intro x hx
      rw [hm x hx]
      exact he x hx
  have heq : (ψ ∘ G) = fun z ↦ f z + B (G z) := by
    funext z
    simp [f]
  rw [heq]
  exact hs.add (hB.comp hG).contDiffOn
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Rp.Dir
namespace ParameterDeformation
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace Z] [CompleteSpace E] in
theorem fderiv_slice_right {h : Z × E → E} (hh : Differentiable ℝ h) (t : Z) (x : E) :
    fderiv ℝ (fun y ↦ h (t, y)) x =
      (fderiv ℝ h (t, x)).comp (ContinuousLinearMap.inr ℝ Z E) := by
  have hi : HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ Z E) x := by
    change HasFDerivAt (fun y : E ↦ (t, y))
      ((0 : E →L[ℝ] Z).prod (ContinuousLinearMap.id ℝ E)) x
    simpa only [id_eq] using (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact ((hh (t, x)).hasFDerivAt.comp x hi).fderiv
omit [CompleteSpace Z] [CompleteSpace E] in
theorem eventually_uniform_fderiv_small
    {h : Z × E → E} (hh : ContDiff ℝ ∞ h) {K : Set E} (hK : IsCompact K)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : Z), ∀ x, ‖fderiv ℝ (fun y ↦ h (t, y)) x‖ < ε := by
  let D : Z × E → E →L[ℝ] E := fun p ↦
    (fderiv ℝ h p).comp (ContinuousLinearMap.inr ℝ Z E)
  have hD : Continuous D :=
    (hh.continuous_fderiv (by simp)).clm_comp continuous_const
  have hslice (t : Z) (x : E) : fderiv ℝ (fun y ↦ h (t, y)) x = D (t, x) :=
    ParameterDeformation.fderiv_slice_right (hh.differentiable (by simp)) t x
  have hDzero (x : E) : D (0, x) = 0 := by
    rw [← hslice]
    have he : (fun y ↦ h (0, y)) = fun _ ↦ (0 : E) := funext hzero
    rw [he]
    exact (hasFDerivAt_const (0 : E) x).fderiv
  have hk : ∀ᶠ t in 𝓝 (0 : Z), ∀ x ∈ K, ‖D (t, x)‖ < ε := by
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
    {h : Z × E → E} (hh : ContDiff ℝ ∞ h) {K : Set E} (hK : IsCompact K)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ x + h (t, x))) ∧
      ContDiffOn ℝ ∞
        (fun p : Z × E ↦ Function.invFun (fun x ↦ x + h (p.1, x)) p.2)
        {p | ‖p.1‖ < d} := by
  let ε : ℝ := 1
  have hε : 0 < ε := one_pos
  let c : NNReal := ⟨min (1/2) ε, lt_min (by norm_num) hε |>.le⟩
  have hc : 0 < (c : ℝ) := lt_min (by norm_num) hε
  obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp (ParameterDeformation.eventually_uniform_fderiv_small hh hK hs hzero hc)
  have hsmall (t : Z) (ht : ‖t‖ < d) (x : E) :
      ‖fderiv ℝ (fun y ↦ h (t, y)) x‖ < (c : ℝ) := by
    apply hb
    simpa only [mem_ball, dist_zero_right] using ht
  have hbij (t : Z) (ht : ‖t‖ < d) : Function.Bijective (fun x ↦ x + h (t, x)) := by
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
  apply contDiffAt_parametric_invFun (fun p : Z × E ↦ p.2 + h p) (by simp)
  · have hopen : IsOpen {t : Z | ‖t‖ < d} := isOpen_lt continuous_norm continuous_const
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
end ParameterDeformation
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Rp.Dir
namespace ParameterDeformation
open OAI.Analysis.Calculus.SmoothExtension
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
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
    {K : Set E} (hK : IsCompact K) (h : Z × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0)
    (p : Z × E) {q : ℕ∞ω} (hh : ∀ z, ContDiffAt ℝ q h (p.1, p.2 + L z)) :
    ContDiffAt ℝ q (fun a : Z × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2) p := by
  classical
  obtain ⟨U, hU, hfin⟩ := ParameterDeformation.locallyFinite_compact_translates L hL hK p.2
  have heq : (fun a : Z × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2) =ᶠ[𝓝 p]
      (fun a ↦ ∑ z ∈ hfin.toFinset, h (a.1, a.2 + L z)) := by
    filter_upwards [(continuous_snd.tendsto p).eventually hU] with a ha
    apply tsum_eq_sum
    intro z hz
    apply hs
    intro hmem
    exact hz (hfin.mem_toFinset.mpr ⟨a.2, hmem, ha⟩)
  have hf : ContDiffAt ℝ q (fun a : Z × E ↦ ∑ z ∈ hfin.toFinset, h (a.1, a.2 + L z)) p := by
    apply ContDiffAt.sum
    intro z hz
    exact (hh z).comp p (contDiffAt_fst.prodMk (contDiffAt_snd.add contDiffAt_const))
  exact hf.congr_of_eventuallyEq heq
theorem contDiffOn_parametricPeriodization
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : Z × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0)
    {I : Set Z} (hI : IsOpen I) {q : ℕ∞ω}
    (hh : ContDiffOn ℝ q h {p | p.1 ∈ I}) :
    ContDiffOn ℝ q (fun a : Z × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2)
      {p | p.1 ∈ I} := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply ParameterDeformation.contDiffAt_parametricPeriodization L hL hK h hs p
  intro z
  exact (hh (p.1, p.2 + L z) hp).contDiffAt
    ((hI.preimage continuous_fst).mem_nhds hp)
theorem contDiff_parametricPeriodization
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : Z × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) {q : ℕ∞ω}
    (hh : ContDiff ℝ q h) :
    ContDiff ℝ q (fun a : Z × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  exact ParameterDeformation.contDiffAt_parametricPeriodization L hL hK h hs p (fun _ ↦ hh.contDiffAt)
end ParameterDeformation
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Rp.Dir
namespace ParameterDeformation
open OAI.Analysis.Calculus.SmoothExtension
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Nontrivial E] [AddCommGroup T]
theorem exists_smooth_periodic_deformation_inverse
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (h : Z × E → E) (hh : ContDiff ℝ ∞ h)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (periodicPerturbation L (fun x ↦ h (t, x)))) ∧
      ContDiffOn ℝ ∞
        (fun p : Z × E ↦ Function.invFun (periodicPerturbation L (fun x ↦ h (p.1, x))) p.2)
        {p | ‖p.1‖ < d} := by
  classical
  obtain ⟨d, hd, hbij, hInv⟩ := ParameterDeformation.exists_smooth_compact_deformation_inverse hh hK hs hzero
  let g : Z × E → E := fun p ↦
    if ‖p.1‖ < d then Function.invFun (fun x ↦ x + h (p.1, x)) p.2 - p.2 else 0
  have hfg (t : Z) (ht : ‖t‖ < d) (x : E) :
      (x + g (t, x)) + h (t, x + g (t, x)) = x := by
    have he := Function.invFun_eq ((hbij t ht).surjective x)
    simpa only [g, if_pos ht, add_sub_cancel] using he
  have hgf (t : Z) (ht : ‖t‖ < d) (x : E) :
      (x + h (t, x)) + g (t, x + h (t, x)) = x := by
    apply (hbij t ht).injective
    exact hfg t ht (x + h (t, x))
  have gs : ∀ t x, x ∉ K → g (t, x) = 0 := by
    intro t x hx
    by_cases ht : ‖t‖ < d
    · have he : x + g (t, x) = x := by
        apply (hbij t ht).injective
        dsimp only
        rw [hfg t ht, hs t x hx, add_zero]
      exact (add_eq_left.mp he)
    · simp [g, ht]
  have hI : IsOpen {t : Z | ‖t‖ < d} := isOpen_lt continuous_norm continuous_const
  have hg : ContDiffOn ℝ ∞ g {p | ‖p.1‖ < d} := by
    apply (hInv.sub contDiffOn_snd).congr
    intro p hp
    change ‖p.1‖ < d at hp
    simp [g, hp]
  have hperbij (t : Z) (ht : ‖t‖ < d) :
      Function.Bijective (periodicPerturbation L (fun x ↦ h (t, x))) :=
    periodicPerturbation_bijective L _ _ (hs t) (gs t) hdis (hgf t ht) (hfg t ht)
  refine ⟨d, hd, hperbij, ?_⟩
  have hpG : ContDiffOn ℝ ∞
      (fun p : Z × E ↦ periodicPerturbation L (fun x ↦ g (p.1, x)) p.2)
      {p | ‖p.1‖ < d} := by
    exact contDiffOn_snd.add (ParameterDeformation.contDiffOn_parametricPeriodization L hL hK g gs hI hg)
  apply hpG.congr
  intro p hp
  apply (hperbij p.1 hp).injective
  rw [Function.invFun_eq ((hperbij p.1 hp).surjective p.2)]
  exact (periodicPerturbation_leftInverse L _ _ (gs p.1) (hs p.1) hdis (hfg p.1 hp) p.2).symm
end ParameterDeformation
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Rp.Dir
namespace ParameterDeformation
open OAI.Analysis.Calculus.SmoothExtension Rp.Ell
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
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
    (A : Z →L[ℝ] E) (hA : ∀ t, ℓ (A t) = 0) :
    ∃ Φ : Z × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0, x) = x) ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ Φ (t, x))) ∧
      ContDiffOn ℝ ∞ (fun p : Z × E ↦ Function.invFun (fun x ↦ Φ (p.1, x)) p.2)
        {p | ‖p.1‖ < d} ∧
      (∀ t x z, Φ (t, x + L z) = Φ (t, x) + L z) ∧
      (∀ t : Z, ‖t‖ < d → ∀ x, r (Φ (t, x)) = r x) ∧
      ((fun p : Z × E ↦ Φ (p.1, G p.2)) =ᶠ[𝓝 (0, (0 : E))]
        (fun p ↦ G (p.2 + A p.1))) := by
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
  let h : Z × E → E := fun p ↦ chartShiftDisplacement G P ρ η (A p.1) 1 p.2
  have hh : ContDiff ℝ ∞ h := by
    simp only [h, chartShiftDisplacement, cutoffShift, one_mul]
    fun_prop
  have hs : ∀ t x, x ∉ K → h (t, x) = 0 := by
    intro t x hx
    exact chartShiftDisplacement_eq_zero G P ρ η (A t) 1
      (hρoff x (le_of_not_ge hx))
  have hz : ∀ x, h (0, x) = 0 := by
    intro x
    simp only [h, chartShiftDisplacement, cutoffShift, map_zero, smul_zero,
      add_zero, sub_self]
  obtain ⟨d₀, hd₀, hb, hInv⟩ := ParameterDeformation.exists_smooth_periodic_deformation_inverse L hL hK hdis h hh hs hz
  let s : Z × E → E := fun p ↦ η p.2 • A p.1
  have hsmooth : ContDiff ℝ ∞ s :=
    (hη.comp contDiff_snd).smul (A.contDiff.comp contDiff_fst)
  have hsoff : ∀ t x, x ∉ tsupport η → s (t, x) = 0 := by
    intro t x hx
    simp only [s, image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hszero : ∀ x, s (0, x) = 0 := by
    intro x
    simp only [s, map_zero, smul_zero]
  obtain ⟨d₁, hd₁, hsb, _⟩ :=
    ParameterDeformation.exists_smooth_compact_deformation_inverse hsmooth hηc hsoff hszero
  let d : ℝ := min d₀ d₁
  have hd : 0 < d := lt_min hd₀ hd₁
  let Φ : Z × E → E := fun p ↦ periodicPerturbation L (fun x ↦ h (p.1, x)) p.2
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_snd.add (ParameterDeformation.contDiff_parametricPeriodization L hL hK h hs hh)
  refine ⟨Φ, d, hd, hΦ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change x + (∑' z, h (0, x + L z)) = x
    simp only [hz, tsum_zero, add_zero]
  · intro t ht
    exact hb t (ht.trans_le (min_le_left _ _))
  · apply hInv.mono
    intro p hp
    change ‖p.1‖ < d₀
    exact (show ‖p.1‖ < d from hp).trans_le (min_le_left _ _)
  · intro t x z
    exact periodicPerturbation_add L _ z x
  · intro t ht x
    apply periodicPerturbation_preserves_level L _ r (hs t) hdis hrp
    intro y
    apply chartShiftDisplacement_preserves_level G P ρ η r (A t) 1 hρU hηW hPU hGP
    · intro z hz hne
      rw [← hGP z hz]
      exact hplateau (P z) hne
    · change Function.Injective (fun x ↦ x + (1 * η x) • A t)
      simp only [one_mul]
      exact (hsb t (ht.trans_le (min_le_right _ _))).injective
    · exact hlevel
    · exact hA t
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
    change G p.2 + ρ (G p.2) • (G (cutoffShift η (A p.1) 1 (P (G p.2))) - G (P (G p.2))) = _
    change P (G p.2) = p.2 at hpg
    rw [hrho, one_smul, hpg]
    simp only [cutoffShift, heta, one_mul, one_smul, add_sub_cancel]
end ParameterDeformation
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace Rp.Dir
namespace ParameterDeformation
variable {Z E F : Type*} [TopologicalSpace Z] [Zero Z] [TopologicalSpace E]
theorem exists_open_parameter_germ_slices
    {f g : Z × E → F} {x : E} (h : f =ᶠ[𝓝 (0, x)] g) :
    ∃ O : Set E, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O,
      (fun t : Z ↦ f (t, y)) =ᶠ[𝓝 0] fun t ↦ g (t, y) := by
  rw [nhds_prod_eq] at h
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨O, hOV, hO, hxO⟩ := mem_nhds_iff.mp hV
  refine ⟨O, hO, hxO, ?_⟩
  intro y hy
  filter_upwards [hU] with t ht
  exact hUV ⟨ht, hOV hy⟩
end ParameterDeformation
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Rp.Dir
namespace ParameterDeformation
open Rp.Hld
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
theorem translation_curve_germs
    {Φ : Z × E → E} {G : V → E} {S : Set V} (hGS : MapsTo G S K)
    {ψ B : E → ℝ} {U : Z → Rp.Hld.C2Holder (F := ℝ) hΩK α}
    {a : V} (A : Z →L[ℝ] V)
    (hvalue : ∀ᶠ t in 𝓝 (0 : Z), ∀ x : K,
      Rp.Hld.C2Holder.value (U t) x = ψ (Φ (t,x)) - B (Φ (t,x)))
    (hflow : (fun p : Z × V ↦ Φ (p.1,G p.2)) =ᶠ[𝓝 (0,a)]
      (fun p ↦ G (p.2 + A p.1))) :
    ∃ O : Set V, IsOpen O ∧ a ∈ O ∧ ∀ z (hz : z ∈ S ∩ O),
      (fun t ↦ Rp.Hld.C2Holder.value (U t) ⟨G z,hGS hz.1⟩) =ᶠ[𝓝 0]
        fun t ↦ ψ (G (z + A t)) - B (G (z + A t)) := by
  obtain ⟨O,hO,ha,hgerm⟩ := ParameterDeformation.exists_open_parameter_germ_slices hflow
  refine ⟨O,hO,ha,?_⟩
  intro z hz
  filter_upwards [hvalue,hgerm z hz.2] with t ht htz
  rw [ht ⟨G z,hGS hz.1⟩]
  change ψ (Φ (t,G z)) - B (Φ (t,G z)) = _
  rw [htz]
end ParameterDeformation
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Rp.Dir
namespace ParameterDeformation
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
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
    (A : Z →L[ℝ] X) (hA : ∀ t, ℓ (A t) = 0) :
    ∃ Φ : Z × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0, x) = x) ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ Φ (t, x))) ∧
      ContDiffOn ℝ ∞ (fun p : Z × E ↦ Function.invFun (fun x ↦ Φ (p.1, x)) p.2)
        {p | ‖p.1‖ < d} ∧
      (∀ t x z, Φ (t, x + L z) = Φ (t, x) + L z) ∧
      (∀ t : Z, ‖t‖ < d → ∀ x, r (Φ (t, x)) = r x) ∧
      ((fun p : Z × X ↦ Φ (p.1, G p.2)) =ᶠ[𝓝 (0, (0 : X))]
        (fun p ↦ G (p.2 + A p.1))) := by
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
  let A' : Z →L[ℝ] E := e.toContinuousLinearEquiv.toContinuousLinearMap.comp A
  have hA' : ∀ t, ℓ' (A' t) = 0 := by
    intro t
    simpa [ℓ', A'] using hA t
  obtain ⟨Φ,d,hd,hΦ,hΦ0,hbij,hi,hper,hlev,hgerm⟩ :=
    ParameterDeformation.exists_periodic_chart_shift L hLi hL r hrp hG' hP' hzero hinv' ℓ' c hlevel' A' hA'
  refine ⟨Φ,d,hd,hΦ,hΦ0,hbij,hi,hper,hlev,?_⟩
  have ht : Tendsto (fun p : Z × X ↦ (p.1,e p.2))
      (𝓝 (0,(0 : X))) (𝓝 (0,(0 : E))) := by
    simpa only [Function.comp_apply,map_zero] using
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)).tendsto ((0 : Z),(0 : X))
  filter_upwards [ht.eventually hgerm] with p hp
  simpa only [G',A',ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.coe_toContinuousLinearEquiv,Function.comp_apply,e.symm_apply_apply,map_add] using hp
end ParameterDeformation
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Rp.Dir
namespace ParameterDeformation
open OAI.Analysis.Calculus.SmoothExtension
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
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
    {a : E} (ha : a ∈ S) (A : Z →L[ℝ] E) :
    ∃ Φ : Z × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0,x) = x) ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ Φ (t,x))) ∧
      ContDiffOn ℝ ∞ (fun p : Z × E ↦ Function.invFun (fun x ↦ Φ (p.1,x)) p.2)
        {p | ‖p.1‖ < d} ∧
      (∀ t x z, Φ (t,x + L z) = Φ (t,x) + L z) ∧
      (∀ t x, x ∉ S → Φ (t,x) = x) ∧
      (∀ t : Z, ‖t‖ < d → ∀ x, Φ (t,x) ∈ S ↔ x ∈ S) ∧
      ((fun p : Z × E ↦ Φ p) =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + A p.1)) := by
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
  let h : Z × E → E := fun p ↦ b p.2 • A p.1
  have hh : ContDiff ℝ ∞ h := (b.contDiff.comp contDiff_snd).smul (A.contDiff.comp contDiff_fst)
  have hs (t : Z) (x : E) (hx : x ∉ K) : h (t,x) = 0 := by
    have hxb : b x = 0 := b.zero_of_le_dist (le_of_not_ge hx)
    simp only [h,hxb,zero_smul]
  have hz (x : E) : h (0,x) = 0 := by simp [h]
  obtain ⟨d,hd,hbij,hi⟩ := ParameterDeformation.exists_smooth_periodic_deformation_inverse L hL hK hdis h hh hs hz
  let Φ : Z × E → E := fun p ↦ periodicPerturbation L (fun x ↦ h (p.1,x)) p.2
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_snd.add (ParameterDeformation.contDiff_parametricPeriodization L hL hK h hs hh)
  have hoff (t : Z) (x : E) (hx : x ∉ S) : Φ (t,x) = x := by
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
    exact ParameterDeformation.mem_iff_of_injective_eq_self_off (hbij t ht).injective (hoff t) x
  · have hb : closedBall a (R/2) ∈ 𝓝 a := closedBall_mem_nhds a (by positivity)
    filter_upwards [(continuous_snd.tendsto ((0 : Z),a)).eventually hb] with p hp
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
    {a : E} (ha : r a < 0) (A : Z →L[ℝ] E) :
    ∃ Φ : Z × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0,x) = x) ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ Φ (t,x))) ∧
      ContDiffOn ℝ ∞ (fun p : Z × E ↦ Function.invFun (fun x ↦ Φ (p.1,x)) p.2)
        {p | ‖p.1‖ < d} ∧
      (∀ t x z, Φ (t,x + L z) = Φ (t,x) + L z) ∧
      (∀ t x, 0 ≤ r x → Φ (t,x) = x) ∧
      (∀ t : Z, ‖t‖ < d → ∀ x,
        (r (Φ (t,x)) < 0 ↔ r x < 0) ∧ (r (Φ (t,x)) ≤ 0 ↔ r x ≤ 0)) ∧
      ((fun p : Z × E ↦ Φ p) =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + A p.1)) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hoff,hdom,hgerm⟩ :=
    ParameterDeformation.exists_periodic_interior_shift L hLi hL {x | r x < 0}
      (isOpen_lt hr continuous_const) (by intro x z; simp only [Set.mem_ofPred_eq,hrp x z]) ha A
  refine ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,?_,?_,hgerm⟩
  · intro t x hx
    exact hoff t x (not_lt.mpr hx)
  · intro t ht x
    have hlt : r (Φ (t,x)) < 0 ↔ r x < 0 := hdom t ht x
    refine ⟨hlt,?_⟩
    by_cases hx : r x < 0
    · exact ⟨fun _ ↦ hx.le,fun _ ↦ (hlt.mpr hx).le⟩
    · rw [hoff t x hx]
end ParameterDeformation
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Rp.Dir
namespace ParameterDeformation
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem fderiv_slice_right_at {f : Z × E → F} {t : Z} {x : E}
    (hf : DifferentiableAt ℝ f (t, x)) :
    fderiv ℝ (fun y ↦ f (t, y)) x =
      (fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ Z E) := by
  have hi : HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ Z E) x := by
    change HasFDerivAt (fun y : E ↦ (t, y))
      ((0 : E →L[ℝ] Z).prod (ContinuousLinearMap.id ℝ E)) x
    simpa only [id_eq] using (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact (hf.hasFDerivAt.comp x hi).fderiv
theorem contDiffOn_slice_fderiv {f : Z × E → F} {I : Set Z}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ I}) :
    ContDiffOn ℝ ∞ (fun p : Z × E ↦ fderiv ℝ (fun y ↦ f (p.1, y)) p.2)
      {p | p.1 ∈ I} := by
  have hopen : IsOpen {p : Z × E | p.1 ∈ I} := hI.preimage continuous_fst
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) {p | p.1 ∈ I} :=
    hf.fderiv_of_isOpen hopen (by simp)
  apply (hd.clm_comp contDiffOn_const).congr
  intro p hp
  exact ParameterDeformation.fderiv_slice_right_at ((hf p hp).contDiffAt (hopen.mem_nhds hp) |>.differentiableAt (by simp))
public def inverseFamily (Φ : Z × E → E) (t : Z) (x : E) : E :=
  Function.invFun (fun y ↦ Φ (t, y)) x
public def inverseJacobian (Φ : Z × E → E) (p : Z × E) : E →L[ℝ] E :=
  fderiv ℝ (ParameterDeformation.inverseFamily Φ p.1) (Φ p)
public def inverseHessian (Φ : Z × E → E) (p : Z × E) : E →L[ℝ] E →L[ℝ] E :=
  fderiv ℝ (fderiv ℝ (ParameterDeformation.inverseFamily Φ p.1)) (Φ p)
theorem contDiffOn_inverseJacobian {Φ : Z × E → E} {I : Set Z}
    (hI : IsOpen I) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : Z × E ↦ ParameterDeformation.inverseFamily Φ p.1 p.2) {p | p.1 ∈ I}) :
    ContDiffOn ℝ ∞ (ParameterDeformation.inverseJacobian Φ) {p | p.1 ∈ I} := by
  exact (ParameterDeformation.contDiffOn_slice_fderiv hI hi).comp (contDiff_fst.prodMk hΦ).contDiffOn
    (fun p hp ↦ hp)
theorem contDiffOn_inverseHessian {Φ : Z × E → E} {I : Set Z}
    (hI : IsOpen I) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : Z × E ↦ ParameterDeformation.inverseFamily Φ p.1 p.2) {p | p.1 ∈ I}) :
    ContDiffOn ℝ ∞ (ParameterDeformation.inverseHessian Φ) {p | p.1 ∈ I} := by
  exact (ParameterDeformation.contDiffOn_slice_fderiv hI (ParameterDeformation.contDiffOn_slice_fderiv hI hi)).comp
    (contDiff_fst.prodMk hΦ).contDiffOn (fun p hp ↦ hp)
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℝ E] in
theorem inverseFamily_equivariant {Φ : Z × E → E} (t : Z)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    ParameterDeformation.inverseFamily Φ t (x + v) = ParameterDeformation.inverseFamily Φ t x + v := by
  apply hb.injective
  change Φ (t, ParameterDeformation.inverseFamily Φ t (x + v)) = Φ (t, ParameterDeformation.inverseFamily Φ t x + v)
  rw [hp]
  exact (Function.invFun_eq (hb.surjective (x + v))).trans
    (congrArg (fun y ↦ y + v) (Function.invFun_eq (hb.surjective x))).symm
theorem fderiv_equivariant {f : E → F} (v : E) (w : F)
    (hp : ∀ x, f (x + v) = f x + w) (x : E) :
    fderiv ℝ f (x + v) = fderiv ℝ f x := by
  have he : (fun y ↦ f (y + v)) = fun y ↦ f y + w := funext hp
  calc
    _ = fderiv ℝ (fun y ↦ f (y + v)) x := (fderiv_comp_add_right v).symm
    _ = fderiv ℝ (fun y ↦ f y + w) x := by rw [he]
    _ = _ := fderiv_add_const w
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem inverseJacobian_periodic {Φ : Z × E → E} (t : Z)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    ParameterDeformation.inverseJacobian Φ (t, x + v) = ParameterDeformation.inverseJacobian Φ (t, x) := by
  change fderiv ℝ (ParameterDeformation.inverseFamily Φ t) (Φ (t, x + v)) = _
  rw [hp]
  exact ParameterDeformation.fderiv_equivariant v v (ParameterDeformation.inverseFamily_equivariant t hb v hp) _
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem inverseHessian_periodic {Φ : Z × E → E} (t : Z)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    ParameterDeformation.inverseHessian Φ (t, x + v) = ParameterDeformation.inverseHessian Φ (t, x) := by
  change fderiv ℝ (fderiv ℝ (ParameterDeformation.inverseFamily Φ t)) (Φ (t, x + v)) = _
  rw [hp]
  apply ParameterDeformation.fderiv_equivariant v 0
  intro y
  rw [add_zero]
  exact ParameterDeformation.fderiv_equivariant v v (ParameterDeformation.inverseFamily_equivariant t hb v hp) y
omit [NormedSpace ℝ Z] [NormedSpace ℝ E] in
theorem inverseFamily_zero {Φ : Z × E → E} (hzero : ∀ x, Φ (0, x) = x) :
    ParameterDeformation.inverseFamily Φ 0 = id := by
  funext x
  change ParameterDeformation.inverseFamily Φ 0 x = x
  have he : Φ (0, ParameterDeformation.inverseFamily Φ 0 x) = x :=
    Function.invFun_eq (show ∃ y, Φ (0, y) = x from ⟨x, hzero x⟩)
  exact (hzero (ParameterDeformation.inverseFamily Φ 0 x)).symm.trans he
omit [NormedSpace ℝ Z] in
theorem inverseJacobian_zero {Φ : Z × E → E} (hzero : ∀ x, Φ (0, x) = x) (x : E) :
    ParameterDeformation.inverseJacobian Φ (0, x) = ContinuousLinearMap.id ℝ E := by
  change fderiv ℝ (ParameterDeformation.inverseFamily Φ 0) (Φ (0, x)) = _
  rw [ParameterDeformation.inverseFamily_zero hzero, fderiv_id]
omit [NormedSpace ℝ Z] in
theorem inverseHessian_zero {Φ : Z × E → E} (hzero : ∀ x, Φ (0, x) = x) (x : E) :
    ParameterDeformation.inverseHessian Φ (0, x) = 0 := by
  change fderiv ℝ (fderiv ℝ (ParameterDeformation.inverseFamily Φ 0)) (Φ (0, x)) = 0
  rw [ParameterDeformation.inverseFamily_zero hzero]
  have he : fderiv ℝ (id : E → E) = fun _ ↦ ContinuousLinearMap.id ℝ E := by
    funext y
    exact fderiv_id
  rw [he, fderiv_const_apply]
end ParameterDeformation
end Rp.Dir
end
end
section
noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff
namespace Rp.Dir
namespace ParameterDeformation
open Rp.Hld OAI.Analysis.Calculus.SmoothExtension
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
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
  map : Z × E → E
  radius : ℝ
  radius_pos : 0 < radius
  smooth : ContDiff ℝ ∞ map
  at_zero : ∀ x, map (0,x) = x
  bijective : ∀ t : Z, ‖t‖ < radius → Function.Bijective (fun x ↦ map (t,x))
  inverse_smooth : ContDiffOn ℝ ∞
    (fun p : Z × E ↦ ParameterDeformation.inverseFamily map p.1 p.2) {p | ‖p.1‖ < radius}
  equivariant : ∀ t (l : Submodule.span ℤ (Set.range b)) x,
    map (t,x+e.symm ((l:P),0)) = map (t,x)+e.symm ((l:P),0)
  open_domain : ∀ t : Z, ‖t‖ < radius → ∀ x, r (map (t,x)) < 0 ↔ r x < 0
  closed_domain : ∀ t : Z, ‖t‖ < radius → ∀ x, r (map (t,x)) ≤ 0 ↔ r x ≤ 0
public def HasGeometricSolutionFamilies
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r ψ B : E → ℝ)
    (hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α : ℝ) : Prop :=
  ∀ D : ParameterDeformation.PeriodicDomainDeformation (Z := Z) e b r,
    ∃ U : Z → Rp.Hld.C2Holder (F := ℝ) hΩD α, ContDiffAt ℝ ∞ U 0 ∧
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
    {a : E} (ha : r a < 0) (A : Z →L[ℝ] E) :
    ∃ D : ParameterDeformation.PeriodicDomainDeformation (Z := Z) e b r,
      D.map =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + A p.1) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hoff,hdom,hgerm⟩ :=
    ParameterDeformation.exists_periodic_sublevel_interior_shift (OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b)
      (ParameterDeformation.latticeShiftHom_injective e b) (OAI.Analysis.Calculus.SmoothExtension.finite_latticeShiftHom_norm e b)
      r hr (ParameterDeformation.latticePeriodic_add_shift e b hrp) ha A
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
    (A : Z →L[ℝ] X) (hA : ∀ t, ℓ (A t) = 0) :
    ∃ D : ParameterDeformation.PeriodicDomainDeformation (Z := Z) e b r,
      (fun p : Z × X ↦ D.map (p.1,G p.2)) =ᶠ[𝓝 (0,(0 : X))]
        (fun p ↦ G (p.2 + A p.1)) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hlevel',hgerm⟩ :=
    ParameterDeformation.exists_periodic_chart_shift_isometry j (OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b)
      (ParameterDeformation.latticeShiftHom_injective e b) (OAI.Analysis.Calculus.SmoothExtension.finite_latticeShiftHom_norm e b)
      r (ParameterDeformation.latticePeriodic_add_shift e b hrp) hG hP hG0 hinv ℓ c hlevel A hA
  refine ⟨⟨Φ,d,hd,hΦ,hzero,hbij,hi,(fun t l x ↦ hper t x l),?_,?_⟩,hgerm⟩
  · intro t ht x
    rw [hlevel' t ht x]
  · intro t ht x
    rw [hlevel' t ht x]
end Geometry
end ParameterDeformation
end Rp.Dir
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Rp.Dir.ParameterDeformation
open Rp.Hld
variable {Z X Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem iteratedFDeriv_clm_family (L : X →L[ℝ] Y) {U : Z → X} {t : Z}
    (hU : ContDiffAt ℝ ∞ U t) (N : ℕ) (v : Fin N → Z) :
    iteratedFDeriv ℝ N (fun s ↦ L (U s)) t v =
      L (iteratedFDeriv ℝ N U t v) := by
  exact congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ Z) Y ↦ A v)
    (L.iteratedFDeriv_comp_left hU (i := N) (WithTop.coe_le_coe.mpr (le_top : (N : ℕ∞) ≤ ⊤)))
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {r : E → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
local instance mixedParamFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance mixedParamFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance mixedParamSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance mixedParamSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance mixedParamHolderGroup : NormedAddCommGroup (Rp.Hld.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance mixedParamHolderSpace : NormedSpace ℝ (Rp.Hld.C2Holder (F := ℝ) hΩD α) := inferInstance
omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem value_iteratedFDeriv_family {U : Z → Rp.Hld.C2Holder (F := ℝ) hΩD α}
    {t : Z} (hU : ContDiffAt ℝ ∞ U t) (N : ℕ) (v : Fin N → Z)
    (x : {x | r x ≤ 0}) :
    Rp.Hld.C2Holder.value (iteratedFDeriv ℝ N U t v) x =
      iteratedFDeriv ℝ N (fun s ↦ Rp.Hld.C2Holder.value (U s) x) t v := by
  exact (ParameterDeformation.iteratedFDeriv_clm_family (jetValueEvaluation x) hU N v).symm
omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem exists_mixed_tangent_jet_of_parameter_family
    {U : Z → Rp.Hld.C2Holder (F := ℝ) hΩD α} (hU : ContDiffAt ℝ ∞ U 0)
    {S : Set V} (G : V → E) (hG : MapsTo G S {x | r x ≤ 0})
    (f : V → ℝ) (A : Z →L[ℝ] V)
    (he : ∀ z (hz : z ∈ S),
      (fun t ↦ Rp.Hld.C2Holder.value (U t) ⟨G z,hG hz⟩) =ᶠ[𝓝 0] fun t ↦ f (z+A t))
    (N : ℕ) (v : Fin N → Z) :
    ∃ W : Rp.Hld.C2Holder (F := ℝ) hΩD α, ∀ z (hz : z ∈ S),
      Rp.Hld.C2Holder.value W ⟨G z,hG hz⟩ =
        iteratedFDeriv ℝ N (fun t : Z ↦ f (z+A t)) 0 v := by
  refine ⟨iteratedFDeriv ℝ N U 0 v,?_⟩
  intro z hz
  rw [ParameterDeformation.value_iteratedFDeriv_family hU]
  exact congrArg (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ Z) ℝ ↦ B v)
    (((he z hz).iteratedFDeriv ℝ N).eq_of_nhds)
omit [Nontrivial E] in
theorem mixed_tangent_contDiffOn_of_parameter_family
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {U : Z → Rp.Hld.C2Holder (F := ℝ) hΩD α} (hU : ContDiffAt ℝ ∞ U 0)
    {S : Set V} {G : V → E} (hG : ContDiffOn ℝ 2 G S)
    (hGS : MapsTo G S {x | r x ≤ 0}) {f : V → ℝ} (A : Z →L[ℝ] V)
    (he : ∀ z (hz : z ∈ S),
      (fun t ↦ Rp.Hld.C2Holder.value (U t) ⟨G z,hGS hz⟩) =ᶠ[𝓝 0] fun t ↦ f (z+A t))
    (N : ℕ) (v : Fin N → Z) :
    ContDiffOn ℝ 2 (fun z ↦ iteratedFDeriv ℝ N (fun t : Z ↦ f (z+A t)) 0 v) S := by
  obtain ⟨W,hW⟩ := ParameterDeformation.exists_mixed_tangent_jet_of_parameter_family hU G hGS f A he N v
  exact closed_tangent_contDiffOn_of_jet hr hreg hG hGS W hW
end Rp.Dir.ParameterDeformation
end
end
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace Rp.Dir.ParameterDeformation
open Rp.Hld
variable {Z E X P V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance parameterRegularityFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance parameterRegularityFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance parameterRegularitySecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance parameterRegularitySecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance parameterRegularityHolderGroup {Ω K : Set E} (h : Ω ⊆ K) (α : ℝ) :
    NormedAddCommGroup (Rp.Hld.C2Holder (F := ℝ) h α) := inferInstance
local instance parameterRegularityHolderSpace {Ω K : Set E} (h : Ω ⊆ K) (α : ℝ) :
    NormedSpace ℝ (Rp.Hld.C2Holder (F := ℝ) h α) := inferInstance
theorem HasGeometricSolutionFamilies.all_mixed_tangent_orders
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : E → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : ParameterDeformation.HasGeometricSolutionFamilies (Z := Z) e b r ψ B hΩD α)
    (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (j : X ≃ₗᵢ[ℝ] E) (G : X → E) (P' : E → X)
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    (hinv : (fun z ↦ P' (G z)) =ᶠ[𝓝 (0 : X)] id)
    (ℓ : X →L[ℝ] ℝ) (c : ℝ)
    (hlevel : ∀ z ∈ ball (0 : X) 1, r (G z) = c+ℓ z)
    (A : Z →L[ℝ] X) (hA : ∀ t, ℓ (A t) = 0)
    {S : Set X} (hGS : MapsTo G S {x | r x ≤ 0}) :
    ∃ O : Set X, IsOpen O ∧ (0 : X) ∈ O ∧
      ∀ (N : ℕ) (v : Fin N → Z), ContDiffOn ℝ 2
        (fun z ↦ iteratedFDeriv ℝ N
          (fun t : Z ↦ ψ (G (z+A t))-B (G (z+A t))) 0 v) (S ∩ O) := by
  obtain ⟨D,hD⟩ := ParameterDeformation.exists_boundary_periodicDomainDeformation j e b r hrp hG hP rfl
    hinv ℓ c hlevel A hA
  obtain ⟨U,hU,he⟩ := hc D
  obtain ⟨O,hO,hzero,hgerm⟩ := ParameterDeformation.translation_curve_germs hGS A he hD
  refine ⟨O,hO,hzero,?_⟩
  intro N v
  exact ParameterDeformation.mixed_tangent_contDiffOn_of_parameter_family (S := S ∩ O) (G := G)
    (f := fun z ↦ ψ (G z)-B (G z)) hr hreg hU
    (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).contDiffOn (fun z hz ↦ hGS hz.1) A hgerm N v
theorem HasGeometricSolutionFamilies.contDiffAt_interior
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : E → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : ParameterDeformation.HasGeometricSolutionFamilies (Z := E) e b r ψ B hΩD α)
    (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hB : ContDiff ℝ ∞ B) {a : E} (ha : r a < 0) :
    ContDiffAt ℝ ∞ ψ a := by
  obtain ⟨D,hD⟩ := ParameterDeformation.exists_interior_periodicDomainDeformation e b r hr hrp ha
    (ContinuousLinearMap.id ℝ E)
  obtain ⟨U,hU,hvalue⟩ := hc D
  have hgerm : (fun t : E ↦ Rp.Hld.C2Holder.value (U t) ⟨a,ha.le⟩) =ᶠ[𝓝 0]
      (fun t ↦ ψ (a+t)-B (a+t)) := by
    have ht : Tendsto (fun t : E ↦ (t,a)) (𝓝 0) (𝓝 (0,a)) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hvalue,ht.eventually hD] with t hv hd
    rw [hv ⟨a,ha.le⟩]
    change ψ (D.map (t,a))-B (D.map (t,a)) = _
    rw [hd]
    rfl
  let L : Rp.Hld.C2Holder (F := ℝ) hΩD α →L[ℝ] ℝ := jetValueEvaluation ⟨a,ha.le⟩
  have hs : ContDiffAt ℝ ∞ (fun t : E ↦ ψ (a+t)-B (a+t)) 0 :=
    (L.contDiff.contDiffAt.comp 0 hU).congr_of_eventuallyEq hgerm.symm
  have hsum : ContDiffAt ℝ ∞ (fun t : E ↦ ψ (a+t)) 0 := by
    have hb : ContDiffAt ℝ ∞ (fun t : E ↦ B (a+t)) 0 :=
      hB.contDiffAt.comp 0 (contDiffAt_const.add contDiffAt_id)
    simpa only [sub_add_cancel] using hs.add hb
  have hsuma : ContDiffAt ℝ ∞ (fun t : E ↦ ψ (a+t)) (a-a) := by
    simpa only [sub_self] using hsum
  have ht : ContDiffAt ℝ ∞ (fun x : E ↦ x-a) a := contDiffAt_id.sub contDiffAt_const
  convert hsuma.comp a (f := fun x : E ↦ x-a) ht using 1
  ext x
  congr 1
  simp only [← add_sub_assoc, add_sub_cancel_left]
end Rp.Dir.ParameterDeformation
end
end
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace Rp.Dir.ParameterDeformation
open Rp.Hld Rp.Quat Rp.Moore
variable {m n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem HasGeometricSolutionFamilies.exists_smooth_chart_representative
    [Nontrivial (CoordinateSpace n 4)] (j : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (CoordinateSpace n 4))
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : (CoordinateSpace n 4) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    (hc : ParameterDeformation.HasGeometricSolutionFamilies (Z := ℓ.ker) e b r ψ B hΩD α)
    (hi : ∀ x, r x < 0 → ContDiffAt ℝ ∞ ψ x)
    (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ ∞ B)
    (G : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4)) (P' : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hGS : MapsTo G ({x | 0 ≤ ℓ x} ∩ ball 0 R) {x | r x ≤ 0})
    (hPG : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ P' (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ G (P' y)) =ᶠ[𝓝 (G x)] id)
    (c : ℝ) (hcpos : 0 < c)
    (hlevel : ∀ z ∈ ball (0 : (EuclideanSpace ℝ (Fin m))) 1, r (G z) = -c * ℓ z)
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ (G x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ (G x)) = load (G x)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ ∞ g ∧
      EqOn g (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ closedBall 0 ρ) := by
  have hzero : (0 : (EuclideanSpace ℝ (Fin m))) ∈ {x | 0 ≤ ℓ x} ∩ ball 0 R := by
    simp only [mem_inter_iff,Set.mem_ofPred_eq,map_zero,le_refl,true_and,mem_ball,dist_self]
    exact hR
  obtain ⟨O,hO,hzeroO,ht⟩ := hc.all_mixed_tangent_orders hr hrp hreg
    j G P' hG hP (hPG 0 hzero) ((-c) • ℓ) 0 (by
      intro z hz
      simpa only [zero_add,smul_apply,smul_eq_mul] using hlevel z hz)
    ℓ.ker.subtypeL (by
      intro t
      change (-c) * ℓ (t : (EuclideanSpace ℝ (Fin m))) = 0
      rw [show ℓ (t : (EuclideanSpace ℝ (Fin m))) = 0 from t.property,mul_zero]) hGS
  obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.mp hO 0 hzeroO
  let R₀ := min R ε
  have hR₀ : 0 < R₀ := lt_min hR hε
  have hsmall : {x | 0 ≤ ℓ x} ∩ ball 0 R₀ ⊆ {x | 0 ≤ ℓ x} ∩ ball 0 R :=
    fun x hx ↦ ⟨hx.1,ball_subset_ball (min_le_left _ _) hx.2⟩
  have hsmallO : {x | 0 ≤ ℓ x} ∩ ball 0 R₀ ⊆
      ({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O :=
    fun x hx ↦ ⟨hsmall hx,hεO (ball_subset_ball (min_le_right _ _) hx.2)⟩
  have hs : ContDiffOn ℝ ∞ (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ ball 0 R₀) := by
    apply contDiffOn_infty_moore_chart hψ hB G P' hG hP load hl ℓ ν hν isOpen_ball
      (fun x hx ↦ hPG x (hsmall hx)) (fun x hx ↦ hGP x (hsmall hx))
    · intro x hx hp
      apply hi (G x)
      rw [hlevel x (ball_subset_ball ((min_le_left _ _).trans hR1) hx)]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hcpos) hp
    · intro N v
      exact (ht N v).mono hsmallO
    · exact fun x hx ↦ hpos x (hsmall hx)
    · exact fun x hx ↦ he x (hsmall hx)
  obtain ⟨g,hg,hgeq⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_smooth_extension_of_halfball
    ℓ ν hν (ψ ∘ G) R₀ hR₀ (by simpa only [inter_comm] using hs)
  refine ⟨R₀/8,by positivity,?_,g,hg,?_⟩
  · have hle : R₀ ≤ R := min_le_left _ _
    linarith
  · intro x hx
    exact hgeq ⟨closedBall_subset_ball (by linarith : R₀/8 < R₀/4) hx.2,hx.1⟩
end Rp.Dir.ParameterDeformation
end
end
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace Rp.Dir.ParameterDeformation
open Rp.Hld Rp.Quat Rp.Moore Rp.Ell
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_smooth_boundary_representative_of_parameter_families
    [Nontrivial (CoordinateSpace n 4)] (hn : 1 ≤ n)
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : (CoordinateSpace n 4) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : ∀ k : Fin (n*4), ParameterDeformation.HasGeometricSolutionFamilies
      (Z := (EuclideanSpace.proj k : (EuclideanSpace ℝ (Fin (n*4))) →L[ℝ] ℝ).ker) e b r ψ B hΩD α)
    (hi : ∀ x, r x < 0 → ContDiffAt ℝ ∞ ψ x)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ ∞ B)
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (hpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef)
    (he : ∀ x, r x ≤ 0 → Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ x) = load x)
    {a : (CoordinateSpace n 4)} (ha : r a = 0) :
    ∃ O : Set (CoordinateSpace n 4), IsOpen O ∧ a ∈ O ∧ ∃ g : (CoordinateSpace n 4) → ℝ, ContDiff ℝ ∞ g ∧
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
  obtain ⟨ρ,hρ,hρR,g,hg,hgeq⟩ := (hc k).exists_smooth_chart_representative j
    (EuclideanSpace.proj k) (EuclideanSpace.single k 1) (by simp) hi
    (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hrp hreg hψ hB G P' hG hP load hl hR hR1
    hside hPG hGP c hcpos hlevel (fun z hz ↦ hpos _ (hside z hz)) (fun z hz ↦ he _ (hside z hz))
  let O : Set (Rp.Dir.CoordinateSpace n 4) := (j.symm ⁻¹' W) ∩ P' ⁻¹' ball 0 ρ
  have hO : IsOpen O := (hW.preimage j.symm.continuous).inter (isOpen_ball.preimage hP.continuous)
  have haO : a ∈ O := by
    refine ⟨haW,?_⟩
    change dist (P₀ (j.symm a)) 0 < ρ
    rw [show P₀ (j.symm a) = 0 from hPa,dist_self]
    exact hρ
  refine ⟨O,hO,haO,fun x ↦ g (P' x),hg.comp hP,?_⟩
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
end Rp.Dir.ParameterDeformation
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace OAI.Analysis.Calculus.SmoothExtension
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_smooth_extension_of_local_on {K : Set E} (hK : IsClosed K)
    (u : E → F)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → F, ContDiffOn ℝ ∞ g U ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → F, ContDiff ℝ ∞ g ∧ ∀x ∈ K, g x = u x := by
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
open Set Filter Module
open scoped Topology ContDiff Manifold
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
open Rp.Dir Rp.Var
section Periodic
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]
theorem contDiff_discretePeriodization_infty (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (Rp.Var.discretePeriodization L φ) := by
  rw [contDiff_infty]
  intro q
  exact contDiff_discretePeriodization_order L hL (hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hc
theorem exists_smooth_periodic_extension_of_weight
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : ∀ x ∈ K, ∀ z, x + L z ∈ K)
    (u g ρ : E → ℝ) (hu : ∀ x ∈ K, ∀ z, u (x + L z) = u x)
    (hg : ContDiff ℝ ∞ g) (hgu : ∀ x ∈ K, g x = u x)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∀ x ∈ K, ∃ z, ρ (x + L z) = 1) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
      (∀ x z, f (x + L z) = f x) ∧ ∀ x ∈ K, f x = u x := by
  let D := Rp.Var.discretePeriodization L ρ
  let B := Rp.Var.discretePeriodization L (fun x ↦ ρ x * g x)
  have hDc : ContDiff ℝ ∞ D := contDiff_discretePeriodization_infty L hL hρ hρc
  have hBc : ContDiff ℝ ∞ B :=
    contDiff_discretePeriodization_infty L hL (hρ.mul hg) hρc.mul_right
  refine ⟨fun x ↦ smoothReciprocal (D x) * B x,
    (contDiff_smoothReciprocal.comp hDc).mul hBc, ?_, ?_⟩
  · intro x z
    simp only [D,B,Rp.Var.discretePeriodization_add]
  · intro x hx
    have hD1 : 1 ≤ D x := by
      obtain ⟨z,hz⟩ := hρ1 x hx
      rw [← hz]
      exact (summable_discrete_translates L hL hρc x).le_tsum z (fun j _ ↦ hρ0 _)
    have hB : B x = D x * u x := by
      calc
        B x = ∑' z, ρ (x + L z) * u x := by
          apply tsum_congr
          intro z
          change ρ (x + L z) * g (x + L z) = _
          rw [hgu _ (hK x hx z),hu x hx z]
        _ = D x * u x := by rw [tsum_mul_right]; rfl
    change smoothReciprocal (D x) * B x = u x
    rw [hB,← mul_assoc,smoothReciprocal_mul hD1,one_mul]
theorem exists_smooth_periodic_extension_of_local_on [FiniteDimensional ℝ E]
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K C : Set E} (hK : IsClosed K) (hC : IsCompact C)
    (hKper : ∀ x ∈ K, ∀ z, x + L z ∈ K)
    (hcover : ∀ x ∈ K, ∃ z, x + L z ∈ C)
    (u : E → ℝ) (huper : ∀ x ∈ K, ∀ z, u (x + L z) = u x)
    (hl : ∀ x ∈ K, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ g : E → ℝ, ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ K ∩ U, g y = u y) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x z, g (x + L z) = g x) ∧ ∀ x ∈ K, g x = u x := by
  obtain ⟨g,hg,hgu⟩ := exists_smooth_extension_of_local_on hK u hl
  obtain ⟨ρ,hρ,hρc,hρ0,hρ1⟩ := exists_smooth_compact_one_on_compact hC
  apply exists_smooth_periodic_extension_of_weight L hL hKper u g ρ huper hg hgu
    hρ hρc hρ0
  intro x hx
  obtain ⟨z,hz⟩ := hcover x hx
  exact ⟨z,hρ1 _ hz⟩
end Periodic
section Lattice
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_latticePeriodic_smooth_extension_of_local_on
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K C : Set E} (hK : IsClosed K) (hC : IsCompact C)
    (hKper : Rp.Dir.LatticePeriodic e b (fun x ↦ x ∈ K))
    (hrep : ∀ x ∈ K, Rp.Dir.latticeRepresentative e b x ∈ C)
    (u : E → ℝ) (huper : Rp.Dir.LatticePeriodic e b u)
    (hl : ∀ x ∈ K, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ g : E → ℝ, ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ K ∩ U, g y = u y) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ Rp.Dir.LatticePeriodic e b g ∧ ∀ x ∈ K, g x = u x := by
  have hshift (x : E) (z : Submodule.span ℤ (Set.range b)) :
      x + latticeShiftHom e b z = e.symm ((e x).1 + (z : P),(e x).2) := by
    change x + e.symm ((z : P),0) = _
    simpa only [add_comm] using (Rp.Dir.lattice_translate_eq e x (z : P)).symm
  have hcover : ∀ x ∈ K, ∃ z, x + latticeShiftHom e b z ∈ C := by
    intro x hx
    refine ⟨-ZSpan.floor b (e x).1,?_⟩
    rw [hshift]
    simpa only [Rp.Dir.latticeRepresentative,ZSpan.fract_apply,Submodule.coe_neg,sub_eq_add_neg]
      using hrep x hx
  obtain ⟨g,hg,hgp,hgK⟩ := exists_smooth_periodic_extension_of_local_on
    (latticeShiftHom e b) (finite_latticeShiftHom_norm e b) hK hC
    (fun x hx z ↦ by rw [hshift]; exact Eq.mpr (hKper x z) hx)
    hcover u (fun x _ z ↦ by rw [hshift]; exact huper x z) hl
  refine ⟨g,hg,?_,hgK⟩
  intro x z
  rw [← hshift]
  exact hgp x z
theorem exists_latticePeriodic_smooth_sublevel_extension_on
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (u : E → ℝ) (huper : Rp.Dir.LatticePeriodic e b u)
    (hl : ∀ x, r x ≤ 0 → ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ g : E → ℝ, ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ U, r y ≤ 0 → g y = u y) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ Rp.Dir.LatticePeriodic e b g ∧
      ∀ x, r x ≤ 0 → g x = u x := by
  apply exists_latticePeriodic_smooth_extension_of_local_on e b
    (isClosed_le hr continuous_const) (Rp.Dir.isCompact_latticeSublevelCell e b hC hr)
    (hrper.comp (fun t ↦ t ≤ 0))
    (fun x hx ↦ Rp.Dir.latticeRepresentative_mem_sublevelCell e b hrper hbounded hx) u huper
  intro x hx
  obtain ⟨U,hU,hxU,g,hg,hgu⟩ := hl x hx
  exact ⟨U,hU,hxU,g,hg,fun y hy ↦ hgu y hy.2 hy.1⟩
end Lattice
end OAI.Analysis.Calculus.SmoothExtension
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
theorem exists_smooth_periodic_representative_of_local_regularities
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {C : Set V} (hC : IsCompact C)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (f : E → ℝ) (hfp : LatticePeriodic e b f)
    (hint : ∀ x, r x < 0 → ContDiffAt ℝ ∞ f x)
    (hbd : ∀ a, r a = 0 → ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      ∃ g : E → ℝ, ContDiffOn ℝ ∞ g O ∧ ∀ x ∈ O, r x ≤ 0 → g x = f x) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ LatticePeriodic e b g ∧
      ∀ x, r x ≤ 0 → g x = f x := by
  apply OAI.Analysis.Calculus.SmoothExtension.exists_latticePeriodic_smooth_sublevel_extension_on
    e b hC hr hrp hbounded f hfp
  intro x hx
  by_cases hi : r x < 0
  · refine ⟨{x | r x < 0},isOpen_lt hr continuous_const,hi,f,?_,?_⟩
    · intro y hy
      exact (hint y hy).contDiffWithinAt
    · intro y hy hyr
      rfl
  · exact hbd x (le_antisymm hx (le_of_not_gt hi))
theorem exists_smooth_periodic_representative_with_jets
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {C : Set V} (hC : IsCompact C)
    {r : E → ℝ} (hr : ContDiff ℝ 1 r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (hfp : LatticePeriodic e b f)
    (hint : ∀ x, r x < 0 → ContDiffAt ℝ ∞ f x)
    (hbd : ∀ a, r a = 0 → ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      ∃ g : E → ℝ, ContDiffOn ℝ ∞ g O ∧ ∀ x ∈ O, r x ≤ 0 → g x = f x) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ LatticePeriodic e b g ∧
      (∀ x, r x ≤ 0 → g x = f x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ g x = fderiv ℝ f x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ f) x) := by
  obtain ⟨g,hg,hgp,hge⟩ := exists_smooth_periodic_representative_of_local_regularities
    e b hC hr.continuous hrp hbounded f hfp hint hbd
  have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [Rp.Weak.closure_strict_sublevel_of_regular r hr hreg]
  have hjet := first_second_eqOn_of_eqOn_dense_interior
    (isOpen_lt hr.continuous continuous_const)
    (show {x | r x < 0} ⊆ {x | r x ≤ 0} by
      intro x hx
      change r x < 0 at hx
      change r x ≤ 0
      exact hx.le)
    hclosure (hg.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hf (fun x hx => hge x hx)
  exact ⟨g,hg,hgp,hge,fun x hx => hjet.1 hx,fun x hx => hjet.2 hx⟩
end Rp.Dir
end
end
section
noncomputable section
open Set Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace Rp.Dir.ParameterDeformation
open Rp.Hld Rp.Quat Rp.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_smooth_periodic_representative_of_parameter_families
    [Nontrivial (CoordinateSpace n 4)] (hn : 1 ≤ n)
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {K : Set V} (hK : IsCompact K)
    {r ψ B : (CoordinateSpace n 4) → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hci : ParameterDeformation.HasGeometricSolutionFamilies (Z := (CoordinateSpace n 4)) e b r ψ B hΩD α)
    (hct : ∀ k : Fin (n*4), ParameterDeformation.HasGeometricSolutionFamilies
      (Z := (EuclideanSpace.proj k : (EuclideanSpace ℝ (Fin (n*4))) →L[ℝ] ℝ).ker) e b r ψ B hΩD α)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hψp : LatticePeriodic e b ψ) (hB : ContDiff ℝ ∞ B)
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (hpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef)
    (he : ∀ x, r x ≤ 0 → Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ x) = load x) :
    ∃ g : (CoordinateSpace n 4) → ℝ, ContDiff ℝ ∞ g ∧ LatticePeriodic e b g ∧
      (∀ x, r x ≤ 0 → g x = ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ g x = fderiv ℝ ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ ψ) x) := by
  have hi : ∀ x, r x < 0 → ContDiffAt ℝ ∞ ψ x :=
    fun x hx ↦ hci.contDiffAt_interior hr.continuous hrp hB hx
  apply exists_smooth_periodic_representative_with_jets e b hK (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    hrp hbounded hreg ψ hψ hψp hi
  intro a ha
  obtain ⟨O,hO,haO,g,hg,heq⟩ := ParameterDeformation.exists_smooth_boundary_representative_of_parameter_families
    hn hct hi hr hrp hreg hψ hB load hl hpos he ha
  exact ⟨O,hO,haO,g,hg.contDiffOn,heq⟩
end Rp.Dir.ParameterDeformation
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Sch
open Rp.Dir Rp.Hld Rp.Quat
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : Rp.Dir.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : Rp.Dir.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance parameterOpDualGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterOpDualSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterOpSecondGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterOpSecondSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterOpEndGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance parameterOpEndSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance parameterOpMapGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance parameterOpMapSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
public def ParameterJetFields.mooreOperator (C : ParameterJetFields r α U e b)
    (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (p : Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    Rp.Hld.HolderMap {x | r x ≤ 0} ℝ α :=
  transformedBackgroundMooreField hα (C.background p.1) (C.jacobian p.1)
    (C.curvature p.1) (J.first p.2) (J.second p.2) - C.source p.1
omit [Fintype ι] in
theorem ParameterJetFields.contDiffOn_mooreOperator
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) :
    ContDiffOn ℝ ∞ (C.mooreOperator J hα) {p | p.1 ∈ U} := by
  have hB₀ : ContDiffOn ℝ ∞ (fun p : Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.background p.1) {p | p.1 ∈ U} :=
    C.background_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hJ : ContDiffOn ℝ ∞ (fun p : Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.jacobian p.1) {p | p.1 ∈ U} :=
    C.jacobian_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hT : ContDiffOn ℝ ∞ (fun p : Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.curvature p.1) {p | p.1 ∈ U} :=
    C.curvature_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hF : ContDiffOn ℝ ∞ (fun p : Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.source p.1) {p | p.1 ∈ U} :=
    C.source_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hp : ContDiffOn ℝ ∞ (fun p : Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => J.first p.2) {p | p.1 ∈ U} :=
    (J.first.contDiff.comp contDiff_snd).contDiffOn
  have hB : ContDiffOn ℝ ∞ (fun p : Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => J.second p.2) {p | p.1 ∈ U} :=
    (J.second.contDiff.comp contDiff_snd).contDiffOn
  exact (contDiffOn_transformedBackgroundMooreField hα hB₀ hJ hT hp hB).sub hF
theorem ParameterJetFields.mooreOperator_periodic
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hr : Rp.Dir.LatticePeriodic e b r) (hα : 0 ≤ α) {z : Z} (hz : z ∈ U) (v : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    C.mooreOperator J hα (z,v) ∈ Rp.Hld.latticeHolder e b := by
  have hmain := transformedBackgroundMooreField_periodic e b hr hα
    (C.background z) (C.jacobian z) (C.curvature z) (J.first v) (J.second v)
    (C.background_periodic z hz) (C.jacobian_periodic z hz)
    (C.curvature_periodic z hz) (J.first_periodic v) (J.second_periodic v)
  exact (Rp.Hld.latticeHolder e b).sub_mem hmain (C.source_periodic z hz)
public def ParameterJetFields.periodicOperator (C : ParameterJetFields r α U e b)
    (J : LatticeJetLifts hΩK α e b) (hr : Rp.Dir.LatticePeriodic e b r) (hα : 0 ≤ α)
    (p : Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) : Rp.Hld.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e b := by
  classical
  exact if hz : p.1 ∈ U then
    ⟨C.mooreOperator J hα p,C.mooreOperator_periodic J hr hα hz p.2⟩ else 0
theorem ParameterJetFields.coe_periodicOperator (C : ParameterJetFields r α U e b)
    (J : LatticeJetLifts hΩK α e b) (hr : Rp.Dir.LatticePeriodic e b r) (hα : 0 ≤ α)
    (p : Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hp : p.1 ∈ U) :
    (C.periodicOperator J hr hα p).val = C.mooreOperator J hα p := by
  simp only [ParameterJetFields.periodicOperator,dif_pos hp]
theorem ParameterJetFields.contDiffOn_periodicOperator (C : ParameterJetFields r α U e b)
    (J : LatticeJetLifts hΩK α e b) (hr : Rp.Dir.LatticePeriodic e b r) (hα : 0 ≤ α)
    (hU : IsOpen U) : ContDiffOn ℝ ∞ (C.periodicOperator J hr hα) {p | p.1 ∈ U} := by
  apply OAI.Analysis.Normed.Operator.ClosedSubspace.contDiffOn_infty_of_isometry
    (Rp.Hld.latticeHolder (K := {x | r x ≤ 0}) (α := α) e b).subtypeₗᵢ (hU.preimage continuous_fst)
  exact (C.contDiffOn_mooreOperator J hα).congr
    (fun p hp => C.coe_periodicOperator J hr hα p hp)
end Rp.Sch
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Sch
open Rp.Dir Rp.Hld Rp.Quat
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : Rp.Dir.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : Rp.Dir.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance parameterHessianDualGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterHessianDualSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterHessianSecondGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterHessianSecondSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterHessianEndGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance parameterHessianEndSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance parameterHessianMapGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance parameterHessianMapSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
public def ParameterJetFields.hessianField (C : ParameterJetFields r α U e b)
    (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (p : Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    Rp.Hld.HolderMap {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α :=
  Rp.Hld.HolderMap.map (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)
    (C.background p.1 + transformedHessianField hα (C.jacobian p.1)
      (C.curvature p.1) (J.first p.2) (J.second p.2))
omit [Fintype ι] in
theorem ParameterJetFields.contDiffOn_hessianField
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) :
    ContDiffOn ℝ ∞ (C.hessianField J hα) {p | p.1 ∈ U} := by
  have hB₀ : ContDiffOn ℝ ∞ (fun p : Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.background p.1) {p | p.1 ∈ U} :=
    C.background_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hJ : ContDiffOn ℝ ∞ (fun p : Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.jacobian p.1) {p | p.1 ∈ U} :=
    C.jacobian_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hT : ContDiffOn ℝ ∞ (fun p : Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.curvature p.1) {p | p.1 ∈ U} :=
    C.curvature_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hp : ContDiffOn ℝ ∞ (fun p : Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => J.first p.2) {p | p.1 ∈ U} :=
    (J.first.contDiff.comp contDiff_snd).contDiffOn
  have hB : ContDiffOn ℝ ∞ (fun p : Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => J.second p.2) {p | p.1 ∈ U} :=
    (J.second.contDiff.comp contDiff_snd).contDiffOn
  let L : Rp.Hld.HolderMap {x | r x ≤ 0} ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α →L[ℝ]
      Rp.Hld.HolderMap {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α :=
    Rp.Hld.HolderMap.mapCLM (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)
  exact L.contDiff.comp_contDiffOn (hB₀.add (contDiffOn_transformedHessianField hα hJ hT hp hB))
omit [Fintype ι] in
theorem ParameterJetFields.hessianField_periodic
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hr : Rp.Dir.LatticePeriodic e b r) (hα : 0 ≤ α) {z : Z} (hz : z ∈ U) (v : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    Rp.Dir.LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value (C.hessianField J hα (z,v)))) := by
  apply holder_periodic_of_value_eq e b hr
  intro x y l hy
  have hBg := holder_value_eq_of_periodic e b (C.background z) (C.background_periodic z hz) x y l hy
  have hJ := holder_value_eq_of_periodic e b (C.jacobian z) (C.jacobian_periodic z hz) x y l hy
  have hT := holder_value_eq_of_periodic e b (C.curvature z) (C.curvature_periodic z hz) x y l hy
  have hp := holder_value_eq_of_periodic e b (J.first v) (J.first_periodic v) x y l hy
  have hB := holder_value_eq_of_periodic e b (J.second v) (J.second_periodic v) x y l hy
  change Rp.Quat.hessianMap Rp.Quat.fourSlots (fun i j =>
    (Rp.Hld.HolderMap.value (C.background z) y +
      Rp.Hld.HolderMap.value (transformedHessianField hα (C.jacobian z)
        (C.curvature z) (J.first v) (J.second v)) y) (Rp.Dir.coordinateVector i) (Rp.Dir.coordinateVector j)) =
    Rp.Quat.hessianMap Rp.Quat.fourSlots (fun i j =>
    (Rp.Hld.HolderMap.value (C.background z) x +
      Rp.Hld.HolderMap.value (transformedHessianField hα (C.jacobian z)
        (C.curvature z) (J.first v) (J.second v)) x) (Rp.Dir.coordinateVector i) (Rp.Dir.coordinateVector j))
  congr 1
  funext i j
  simp only [add_apply,value_transformedHessianField,hBg,hJ,hT,hp,hB]
end Rp.Sch
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Sch
open Rp.Dir Rp.Hld Rp.Quat
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : Rp.Dir.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : Rp.Dir.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

local instance : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterZeroEndGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance parameterZeroEndSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance parameterZeroMapGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance parameterZeroMapSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
theorem transformedHessianField_eq_of_identity
    {Y : Type*} [MetricSpace Y] (hα : 0 ≤ α)
    (J : Rp.Hld.HolderMap Y ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) α)
    (T : Rp.Hld.HolderMap Y ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) α)
    (p : Rp.Hld.HolderMap Y ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (B : Rp.Hld.HolderMap Y ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (hJ : J = Rp.Hld.HolderMap.constant (ContinuousLinearMap.id ℝ (Rp.Dir.CoordinateSpace n 4)))
    (hT : T = Rp.Hld.HolderMap.constant 0) :
    transformedHessianField hα J T p B = B := by
  rw [hJ,hT,transformedHessianField_identity]
omit [Fintype ι] in
theorem ParameterJetFields.hessianField_base
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (z₀ : Z) (hJ : C.jacobian z₀ = Rp.Hld.HolderMap.constant (ContinuousLinearMap.id ℝ (Rp.Dir.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = Rp.Hld.HolderMap.constant 0) (v : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    C.hessianField J hα (z₀,v) =
      Rp.Hld.HolderMap.map (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots) (C.background z₀ + J.second v) := by
  exact congrArg (fun H => Rp.Hld.HolderMap.map (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)
    (C.background z₀ + H))
    (transformedHessianField_eq_of_identity hα _ _ (J.first v) (J.second v) hJ hK)
omit [Fintype ι] in
theorem ParameterJetFields.mooreOperator_base
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (z₀ : Z) (hJ : C.jacobian z₀ = Rp.Hld.HolderMap.constant (ContinuousLinearMap.id ℝ (Rp.Dir.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = Rp.Hld.HolderMap.constant 0) (v : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    C.mooreOperator J hα (z₀,v) =
      Rp.Hld.mooreDetField hα n (Rp.Hld.HolderMap.map (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)
        (C.background z₀ + J.second v)) - C.source z₀ := by
  exact congrArg (fun H => Rp.Hld.mooreDetField hα n
    (Rp.Hld.HolderMap.map (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots) (C.background z₀ + H)) - C.source z₀)
    (transformedHessianField_eq_of_identity hα _ _ (J.first v) (J.second v) hJ hK)
omit [Fintype ι] in
theorem ParameterJetFields.mooreOperator_base_affine
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (z₀ : Z) (hJ : C.jacobian z₀ = Rp.Hld.HolderMap.constant (ContinuousLinearMap.id ℝ (Rp.Dir.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = Rp.Hld.HolderMap.constant 0) (v : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    C.mooreOperator J hα (z₀,v) =
      Rp.Hld.mooreDetField hα n
        ((Rp.Hld.HolderMap.mapCLM (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)) (C.background z₀) +
          ((Rp.Hld.HolderMap.mapCLM (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)).comp J.second) v) -
        C.source z₀ := by
  exact (C.mooreOperator_base J hα z₀ hJ hK v).trans
    (congrArg (fun H => Rp.Hld.mooreDetField hα n H - C.source z₀)
      ((Rp.Hld.HolderMap.mapCLM (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)).map_add _ _))
omit [Fintype ι] in
theorem ParameterJetFields.hasFDerivAt_base
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (z₀ : Z) (hJ : C.jacobian z₀ = Rp.Hld.HolderMap.constant (ContinuousLinearMap.id ℝ (Rp.Dir.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = Rp.Hld.HolderMap.constant 0) (v : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    HasFDerivAt (fun w => C.mooreOperator J hα (z₀,w))
      ((fderiv ℝ (Rp.Hld.mooreDetField hα n)
        ((Rp.Hld.HolderMap.mapCLM (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)) (C.background z₀) +
          ((Rp.Hld.HolderMap.mapCLM (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)).comp J.second) v)).comp
        ((Rp.Hld.HolderMap.mapCLM (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)).comp J.second)) v := by
  exact (hasFDerivAt_mooreDetField_affine hα
    ((Rp.Hld.HolderMap.mapCLM (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)).comp J.second)
    ((Rp.Hld.HolderMap.mapCLM (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)) (C.background z₀))
    (C.source z₀) v).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun w => C.mooreOperator_base_affine J hα z₀ hJ hK w))
end Rp.Sch
end
end
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Rp.Sch
variable {Z X Y : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
theorem exists_smooth_implicit_family
    (Q : Z × X → Y) (z₀ : Z) (v₀ : X)
    (hQ : ContDiffAt ℝ ∞ Q (z₀,v₀)) (hzero : Q (z₀,v₀) = 0)
    (hder : ((fderiv ℝ Q (z₀,v₀)).comp (ContinuousLinearMap.inr ℝ Z X)).IsInvertible)
    {N : Set (Z × X)} (hN : N ∈ 𝓝 (z₀,v₀)) :
    ∃ v : Z → X, ContDiffAt ℝ ∞ v z₀ ∧ v z₀ = v₀ ∧
      ∀ᶠ z in 𝓝 z₀, (z,v z) ∈ N ∧ Q (z,v z) = 0 := by
  let v := hQ.implicitFunction (by simp) hder
  have hv : ContDiffAt ℝ ∞ v z₀ := hQ.contDiffAt_implicitFunction (by simp) hder
  have hv0 : v z₀ = v₀ := hQ.implicitFunction_apply_self (by simp) hder
  have hp : Tendsto (fun z => (z,v z)) (𝓝 z₀) (𝓝 (z₀,v₀)) := by
    simpa only [hv0,id_eq] using continuousAt_id.tendsto.prodMk_nhds hv.continuousAt.tendsto
  refine ⟨v,hv,hv0,?_⟩
  filter_upwards [hp hN,hQ.eventually_apply_implicitFunction (by simp) hder] with z hz he
  exact ⟨hz,he.trans hzero⟩
end Rp.Sch
end
end
section
open Set Metric Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Sch
open Rp.Dir Rp.Hld Rp.Quat
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : Rp.Dir.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : Rp.Dir.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance familyPositiveDualGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance familyPositiveDualSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance familyPositiveSecondGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance familyPositiveSecondSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
public def ParameterJetFields.PositiveAt (C : ParameterJetFields r α U e b)
    (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (p : Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) : Prop :=
  ∀ x : {x | r x ≤ 0}, ∀ q ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
    0 < (Rp.Dir.quaternionForm (Rp.Hld.HolderMap.value (C.hessianField J hα p) x) q).re
omit [CompleteSpace Z] in
theorem ParameterJetFields.eventually_positive_hessianField
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    {K : Set V} (hK : IsCompact K) (hr : Continuous r) (hrp : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 ≤ α) (hU : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U) (v₀ : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hpos : C.PositiveAt J hα (z₀,v₀)) :
    ∀ᶠ p : Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) in 𝓝 (z₀,v₀), p.1 ∈ U ∧ C.PositiveAt J hα p := by
  have hopen : IsOpen {p : Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) | p.1 ∈ U} := hU.preimage continuous_fst
  have hA : ContinuousAt (C.hessianField J hα) (z₀,v₀) :=
    ((C.contDiffOn_hessianField J hα (z₀,v₀) hz₀).contDiffAt
      (hopen.mem_nhds hz₀)).continuousAt
  have hnear : ∀ᶠ p : Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) in 𝓝 (z₀,v₀), p.1 ∈ U := hopen.mem_nhds hz₀
  have hp := eventually_unit_positive_periodic_holder e b hK hr hrp hbounded
    (C.hessianField J hα) hA
    (hnear.mono (fun p hp => C.hessianField_periodic J hrp hα hp p.2)) hpos
  exact hnear.and hp
theorem ParameterJetFields.exists_implicit_family_near
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hr : Continuous r) (hrp : Rp.Dir.LatticePeriodic e b r)
    (hα : 0 ≤ α) (hU : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U) (v₀ : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hzero : C.periodicOperator J hrp hα (z₀,v₀) = 0)
    (hder : ((fderiv ℝ (C.periodicOperator J hrp hα) (z₀,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible)
    {N : Set (Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))} (hN : N ∈ 𝓝 (z₀,v₀)) :
    ∃ v : Z → (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b), ContDiffAt ℝ ∞ v z₀ ∧ v z₀ = v₀ ∧
      ∀ᶠ z in 𝓝 z₀, (z,v z) ∈ N ∧ C.periodicOperator J hrp hα (z,v z) = 0 := by
  let : Fact (IsOpen {x | r x < 0}) := ⟨isOpen_lt hr continuous_const⟩
  have hopen : IsOpen {p : Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) | p.1 ∈ U} := hU.preimage continuous_fst
  have hQ := (C.contDiffOn_periodicOperator J hrp hα hU (z₀,v₀) hz₀).contDiffAt
    (hopen.mem_nhds hz₀)
  exact exists_smooth_implicit_family (C.periodicOperator J hrp hα) z₀ v₀ hQ hzero hder hN
theorem ParameterJetFields.exists_positive_implicit_family
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    {K : Set V} (hK : IsCompact K) (hr : Continuous r) (hrp : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 ≤ α) (hU : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U) (v₀ : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hzero : C.periodicOperator J hrp hα (z₀,v₀) = 0)
    (hder : ((fderiv ℝ (C.periodicOperator J hrp hα) (z₀,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible)
    (hpos : C.PositiveAt J hα (z₀,v₀)) :
    ∃ v : Z → (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b), ContDiffAt ℝ ∞ v z₀ ∧ v z₀ = v₀ ∧
      ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ C.periodicOperator J hrp hα (z,v z) = 0 ∧
        C.PositiveAt J hα (z,v z) := by
  let N : Set (Z × (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) := {p | p.1 ∈ U ∧ C.PositiveAt J hα p}
  have hN : N ∈ 𝓝 (z₀,v₀) := C.eventually_positive_hessianField J hK hr hrp hbounded hα hU hz₀ v₀ hpos
  obtain ⟨v,hv,hv0,hev⟩ := C.exists_implicit_family_near J hr hrp hα hU hz₀ v₀ hzero hder hN
  refine ⟨v,hv,hv0,?_⟩
  filter_upwards [hev] with z hz
  exact ⟨hz.1.1,hz.2,hz.1.2⟩
end Rp.Sch
end
end
section
noncomputable section
namespace Rp.Pkt
open Set Module Rp.Quat Rp.Dir Rp.Moore
open Rp.Sch Rp.Hld
open scoped ContDiff Matrix.Norms.Elementwise
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : Rp.Dir.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {r : Rp.Dir.CoordinateSpace m 4 → ℝ} {α : ℝ} {U : Set Z}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

local instance : NormedAddCommGroup ((Rp.Dir.CoordinateSpace m 4) →L[ℝ] (Rp.Dir.CoordinateSpace m 4) →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ ((Rp.Dir.CoordinateSpace m 4) →L[ℝ] (Rp.Dir.CoordinateSpace m 4) →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup ((Rp.Dir.CoordinateSpace m 4) →L[ℝ] (Rp.Dir.CoordinateSpace m 4)) := inferInstance
local instance : NormedSpace ℝ ((Rp.Dir.CoordinateSpace m 4) →L[ℝ] (Rp.Dir.CoordinateSpace m 4)) := inferInstance
local instance : NormedAddCommGroup ((Rp.Dir.CoordinateSpace m 4) →L[ℝ] (Rp.Dir.CoordinateSpace m 4) →L[ℝ] (Rp.Dir.CoordinateSpace m 4)) := inferInstance
local instance : NormedSpace ℝ ((Rp.Dir.CoordinateSpace m 4) →L[ℝ] (Rp.Dir.CoordinateSpace m 4) →L[ℝ] (Rp.Dir.CoordinateSpace m 4)) := inferInstance
set_option maxHeartbeats 400000 in
omit [CompleteSpace Z] [Fintype ι] in
theorem parameter_hessianField_base (C : Rp.Sch.ParameterJetFields r α U e b)
    (J : Rp.Sch.LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (z₀ : Z) (v₀ : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (g : (Rp.Hld.C2Holder (F := ℝ) hΩK α))
    (hj : C.jacobian z₀ = Rp.Hld.HolderMap.constant (ContinuousLinearMap.id ℝ (Rp.Dir.CoordinateSpace m 4)))
    (hk : C.curvature z₀ = Rp.Hld.HolderMap.constant 0)
    (hbase : C.background z₀ + J.second v₀ = Rp.Hld.C2Holder.hessianCLM g) :
    C.hessianField J hα (z₀,v₀) = Rp.Dir.quaternionHessianField hΩK α Rp.Quat.fourSlots g := by
  exact (C.hessianField_base J hα z₀ hj hk v₀).trans
    (congrArg (Rp.Hld.HolderMap.map (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)) hbase)
omit [CompleteSpace Z] [Fintype ι] in
theorem parameter_mooreOperator_eq_hessianField (C : Rp.Sch.ParameterJetFields r α U e b)
    (J : Rp.Sch.LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (z : Z) (v : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    C.mooreOperator J hα (z,v) = Rp.Hld.mooreDetField hα m (C.hessianField J hα (z,v)) - C.source z := rfl
omit [CompleteSpace Z] in
theorem parameter_periodicOperator_zero (C : Rp.Sch.ParameterJetFields r α U e b)
    (J : Rp.Sch.LatticeJetLifts hΩK α e b) (hr : Rp.Dir.LatticePeriodic e b r) (hα : 0 ≤ α)
    {z₀ : Z} (hz₀ : z₀ ∈ U) (v₀ : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (heq : ∀ x : {x | r x ≤ 0}, Rp.Moore.mooreDet m (Rp.Hld.HolderMap.value (C.hessianField J hα (z₀,v₀)) x) =
      Rp.Hld.HolderMap.value (C.source z₀) x) :
    C.periodicOperator J hr hα (z₀,v₀) = 0 := by
  apply Subtype.ext
  rw [C.coe_periodicOperator J hr hα (z₀,v₀) hz₀,parameter_mooreOperator_eq_hessianField]
  apply Rp.Hld.HolderMap.value_injective
  apply BoundedContinuousFunction.ext
  intro x
  change Rp.Hld.HolderMap.value (Rp.Hld.mooreDetField hα m (C.hessianField J hα (z₀,v₀))) x -
    Rp.Hld.HolderMap.value (C.source z₀) x = 0
  rw [Rp.Hld.value_mooreDetField,heq x,sub_self]
end Rp.Pkt
end
end
section
noncomputable section
open Set Module
open scoped ContDiff
namespace Rp.Dir.ParameterDeformation
open Rp.Hld Rp.Sch
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
omit [CompleteSpace Z] in
theorem PeriodicDomainDeformation.exists_parameter_fields
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r : E → ℝ}
    (D : ParameterDeformation.PeriodicDomainDeformation (Z := Z) e b r) {K : Set V} (hK : IsCompact K)
    (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (B f : E → ℝ) (hB : ContDiff ℝ ∞ B) (hf : ContDiff ℝ ∞ f)
    (hBp : LatticePeriodic e b (fderiv ℝ (fderiv ℝ B))) (hfp : LatticePeriodic e b f) :
    ∃ C : Rp.Sch.ParameterJetFields r α {t : Z | ‖t‖ < D.radius} e b,
      (∀ t, ‖t‖ < D.radius → ∀ x, Rp.Hld.HolderMap.value (C.jacobian t) x =
        ParameterDeformation.inverseJacobian D.map (t,x)) ∧
      (∀ t, ‖t‖ < D.radius → ∀ x, Rp.Hld.HolderMap.value (C.curvature t) x =
        ParameterDeformation.inverseHessian D.map (t,x)) ∧
      (∀ t, ‖t‖ < D.radius → ∀ x, Rp.Hld.HolderMap.value (C.background t) x =
        fderiv ℝ (fderiv ℝ B) (D.map (t,x))) ∧
      (∀ t, ‖t‖ < D.radius → ∀ x, Rp.Hld.HolderMap.value (C.source t) x = f (D.map (t,x))) := by
  have hI : IsOpen {t : Z | ‖t‖ < D.radius} := isOpen_lt continuous_norm continuous_const
  have hJ := ParameterDeformation.contDiffOn_inverseJacobian hI D.smooth D.inverse_smooth
  have hT := ParameterDeformation.contDiffOn_inverseHessian hI D.smooth D.inverse_smooth
  have hpJ (t : Z) (ht : ‖t‖ < D.radius) :
      LatticePeriodic e b (fun x ↦ ParameterDeformation.inverseJacobian D.map (t,x)) := by
    intro x l
    rw [lattice_translate_eq,add_comm (e.symm ((l:P),0)) x]
    exact ParameterDeformation.inverseJacobian_periodic t (D.bijective t ht) _ (D.equivariant t l) x
  have hpT (t : Z) (ht : ‖t‖ < D.radius) :
      LatticePeriodic e b (fun x ↦ ParameterDeformation.inverseHessian D.map (t,x)) := by
    intro x l
    rw [lattice_translate_eq,add_comm (e.symm ((l:P),0)) x]
    exact ParameterDeformation.inverseHessian_periodic t (D.bijective t ht) _ (D.equivariant t l) x
  have hBB : ContDiff ℝ ∞ (fun p ↦ fderiv ℝ (fderiv ℝ B) (D.map p)) :=
    ((hB.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp D.smooth
  exact Rp.Sch.exists_parameterJetFields e b hK hr hrp hbounded hα hα1 hI
    (ParameterDeformation.inverseJacobian D.map) (ParameterDeformation.inverseHessian D.map)
    (fun p ↦ fderiv ℝ (fderiv ℝ B) (D.map p)) (fun p ↦ f (D.map p))
    hJ hT hBB.contDiffOn (hf.comp D.smooth).contDiffOn hpJ hpT
    (fun t _ ↦ Rp.Sch.latticePeriodic_comp_equivariant e b hBp _ (D.equivariant t))
    (fun t _ ↦ Rp.Sch.latticePeriodic_comp_equivariant e b hfp _ (D.equivariant t))
end Rp.Dir.ParameterDeformation
end
end
section
noncomputable section
open Set
open scoped ContDiff Matrix.Norms.Elementwise
namespace Rp.Sch
open Rp.Dir Rp.Hld Rp.Quat Rp.Moore
variable {n : ℕ} {X : Type*} [MetricSpace X] {α : ℝ}
local instance parameterCoreDualGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterCoreDualSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterCoreSecondGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterCoreSecondSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterCoreEndGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance parameterCoreEndSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance parameterCoreMapGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance parameterCoreMapSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
theorem transformedBackgroundHessianField_eq_composition (hα : 0 ≤ α)
    (B₀ : Rp.Hld.HolderMap X ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (J : Rp.Hld.HolderMap X ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) α) (T : Rp.Hld.HolderMap X ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) α)
    (p : Rp.Hld.HolderMap X ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α) (B : Rp.Hld.HolderMap X ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (u₀ u : (Rp.Dir.CoordinateSpace n 4) → ℝ) (Ψ : (Rp.Dir.CoordinateSpace n 4) → (Rp.Dir.CoordinateSpace n 4)) (x : X) (y z : (Rp.Dir.CoordinateSpace n 4))
    (hu₀ : ContDiffAt ℝ 2 u₀ z) (hu : ContDiffAt ℝ 2 u y)
    (hΨ : ContDiffAt ℝ 2 Ψ z) (hinv : Ψ z = y)
    (hB₀ : Rp.Hld.HolderMap.value B₀ x = fderiv ℝ (fderiv ℝ u₀) z)
    (hJ : Rp.Hld.HolderMap.value J x = fderiv ℝ Ψ z)
    (hT : Rp.Hld.HolderMap.value T x = fderiv ℝ (fderiv ℝ Ψ) z)
    (hp : Rp.Hld.HolderMap.value p x = fderiv ℝ u y)
    (hB : Rp.Hld.HolderMap.value B x = fderiv ℝ (fderiv ℝ u) y) :
    Rp.Hld.HolderMap.value (Rp.Hld.HolderMap.map (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)
      (B₀ + transformedHessianField hα J T p B)) x =
      Rp.Dir.quaternionHessian Rp.Quat.fourSlots (fun z => u₀ z+u (Ψ z)) z := by
  change Rp.Quat.hessianMap Rp.Quat.fourSlots (fun i j =>
    (Rp.Hld.HolderMap.value B₀ x + Rp.Hld.HolderMap.value (transformedHessianField hα J T p B) x)
      (Rp.Dir.coordinateVector i) (Rp.Dir.coordinateVector j)) = _
  unfold Rp.Dir.quaternionHessian Rp.Dir.realHessian
  congr 1
  funext i j
  have hu' : ContDiffAt ℝ 2 u (Ψ z) := by simpa only [hinv] using hu
  have hadd : fderiv ℝ (fderiv ℝ (fun z => u₀ z+u (Ψ z))) z =
      fderiv ℝ (fderiv ℝ u₀) z+fderiv ℝ (fderiv ℝ (fun z => u (Ψ z))) z := by
    simpa only [Function.comp_def] using! second_fderiv_add_at hu₀ (hu'.comp z hΨ)
  rw [hadd]
  simp only [add_apply,value_transformedHessianField,hB₀,hJ,hT,hp,hB]
  congr 1
  simpa only [hinv] using! (Rp.Ell.second_fderiv_comp hu' hΨ
    (Rp.Dir.coordinateVector i) (Rp.Dir.coordinateVector j)).symm
end Rp.Sch
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Sch
open Rp.Dir Rp.Hld Rp.Quat Rp.Moore
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : Rp.Dir.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : Rp.Dir.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance parameterValueDualGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterValueDualSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterValueSecondGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterValueSecondSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterValueEndGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance parameterValueEndSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance parameterValueMapGroup : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
local instance parameterValueMapSpace : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4)) := inferInstance
omit [Fintype ι] in
theorem ParameterJetFields.hessianField_value
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (z : Z) (v : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (B₀ u : (Rp.Dir.CoordinateSpace n 4) → ℝ) (Ψ : (Rp.Dir.CoordinateSpace n 4) → (Rp.Dir.CoordinateSpace n 4)) (x : {x | r x ≤ 0}) (y : (Rp.Dir.CoordinateSpace n 4))
    (hB₀ : ContDiffAt ℝ 2 B₀ y) (hu : ContDiffAt ℝ 2 u x)
    (hi : ContDiffAt ℝ 2 Ψ y) (hinv : Ψ y = x)
    (hBg : Rp.Hld.HolderMap.value (C.background z) x = fderiv ℝ (fderiv ℝ B₀) y)
    (hJ : Rp.Hld.HolderMap.value (C.jacobian z) x = fderiv ℝ Ψ y)
    (hK : Rp.Hld.HolderMap.value (C.curvature z) x = fderiv ℝ (fderiv ℝ Ψ) y)
    (hD₁ : Rp.Hld.HolderMap.value (J.first v) x = fderiv ℝ u x)
    (hD₂ : Rp.Hld.HolderMap.value (J.second v) x = fderiv ℝ (fderiv ℝ u) x) :
    Rp.Hld.HolderMap.value (C.hessianField J hα (z,v)) x =
      Rp.Dir.quaternionHessian Rp.Quat.fourSlots (fun y => B₀ y + u (Ψ y)) y := by
  exact transformedBackgroundHessianField_eq_composition hα (C.background z)
    (C.jacobian z) (C.curvature z) (J.first v) (J.second v) B₀ u Ψ x x y
    hB₀ hu hi hinv hBg hJ hK hD₁ hD₂
end Rp.Sch
end
end
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace Rp.Dir.ParameterDeformation
open Rp.Hld Rp.Sch Rp.Quat Rp.Moore
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {Φ : Z × CoordinateSpace n 4 → CoordinateSpace n 4}
  {B₀ f : CoordinateSpace n 4 → ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem inverseFamily_preserves_domain {t : Z}
    (hb : Function.Bijective (fun x ↦ Φ (t,x)))
    (hdom : ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0) (y : (CoordinateSpace n 4)) :
    r (ParameterDeformation.inverseFamily Φ t y) < 0 ↔ r y < 0 := by
  simpa only [ParameterDeformation.inverseFamily, Function.invFun_eq (hb.surjective y)] using
    (hdom (ParameterDeformation.inverseFamily Φ t y)).symm
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem inverseFamily_preserves_closed_domain {t : Z}
    (hb : Function.Bijective (fun x ↦ Φ (t,x)))
    (hdom : ∀ x, r (Φ (t,x)) ≤ 0 ↔ r x ≤ 0) (y : (CoordinateSpace n 4)) :
    r (ParameterDeformation.inverseFamily Φ t y) ≤ 0 ↔ r y ≤ 0 := by
  simpa only [ParameterDeformation.inverseFamily, Function.invFun_eq (hb.surjective y)] using
    (hdom (ParameterDeformation.inverseFamily Φ t y)).symm
theorem contDiff_inverseFamily_slice
    (hi : ContDiffOn ℝ ∞ (fun p : Z × (CoordinateSpace n 4) ↦ ParameterDeformation.inverseFamily Φ p.1 p.2) {p | p.1 ∈ U})
    {t : Z} (ht : t ∈ U) : ContDiff ℝ ∞ (ParameterDeformation.inverseFamily Φ t) := by
  apply contDiffOn_univ.mp
  exact hi.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ ↦ ht)
local instance parameterPushDualGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterPushDualSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterPushSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterPushSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
omit [Fintype ι] in
theorem parameter_hessianField_eq_pushback
    (C : Rp.Sch.ParameterJetFields r α U e b) (J : Rp.Sch.LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (hB : ContDiff ℝ 2 B₀)
    {t : Z} (hbij : Function.Bijective (fun x ↦ Φ (t,x)))
    (hi : ContDiff ℝ 2 (ParameterDeformation.inverseFamily Φ t))
    (hJ : ∀ x, Rp.Hld.HolderMap.value (C.jacobian t) x = ParameterDeformation.inverseJacobian Φ (t,x))
    (hT : ∀ x, Rp.Hld.HolderMap.value (C.curvature t) x = ParameterDeformation.inverseHessian Φ (t,x))
    (hBg : ∀ x, Rp.Hld.HolderMap.value (C.background t) x = fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)))
    (v : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) {x : (CoordinateSpace n 4)} (hx : r x < 0) :
    Rp.Hld.HolderMap.value (C.hessianField J hα (t,v)) ⟨x,hx.le⟩ =
      quaternionHessian Rp.Quat.fourSlots (Rp.Sch.physicalPushback B₀ (ParameterDeformation.inverseFamily Φ t) v) (Φ (t,x)) := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
  apply C.hessianField_value J hα t v B₀
    (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value v.val)) (ParameterDeformation.inverseFamily Φ t) ⟨x,hx.le⟩ (Φ (t,x))
    hB.contDiffAt ((Rp.Hld.C2Holder.contDiffOn_value hΩ v.val).contDiffAt (hΩ.mem_nhds hx))
    hi.contDiffAt (Function.leftInverse_invFun hbij.injective x) (hBg _)
    (hJ _) (hT _)
  · rw [J.first_value]
    exact (Rp.Hld.C2Holder.genuine_derivatives hΩ v.val hx).1.symm
  · rw [J.second_value]
    exact (Rp.Hld.C2Holder.genuine_derivatives hΩ v.val hx).2.symm
theorem parameter_pushback_equation
    (C : Rp.Sch.ParameterJetFields r α U e b) (J : Rp.Sch.LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (hrp : LatticePeriodic e b r) (hB : ContDiff ℝ 2 B₀)
    {t : Z} (ht : t ∈ U) (hbij : Function.Bijective (fun x ↦ Φ (t,x)))
    (hi : ContDiff ℝ 2 (ParameterDeformation.inverseFamily Φ t))
    (hdom : ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0)
    (hJ : ∀ x, Rp.Hld.HolderMap.value (C.jacobian t) x = ParameterDeformation.inverseJacobian Φ (t,x))
    (hT : ∀ x, Rp.Hld.HolderMap.value (C.curvature t) x = ParameterDeformation.inverseHessian Φ (t,x))
    (hBg : ∀ x, Rp.Hld.HolderMap.value (C.background t) x = fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)))
    (hF : ∀ x, Rp.Hld.HolderMap.value (C.source t) x = f (Φ (t,x)))
    (v : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hzero : C.periodicOperator J hrp hα (t,v) = 0) :
    ∀ y, r y < 0 → Rp.Moore.mooreDet n
      (quaternionHessian Rp.Quat.fourSlots (Rp.Sch.physicalPushback B₀ (ParameterDeformation.inverseFamily Φ t) v) y) = f y := by
  intro y hy
  let x := ParameterDeformation.inverseFamily Φ t y
  have hx : r x < 0 := (ParameterDeformation.inverseFamily_preserves_domain hbij hdom y).mpr hy
  have hxy : Φ (t,x) = y := Function.invFun_eq (hbij.surjective y)
  have hfield := ParameterDeformation.parameter_hessianField_eq_pushback C J hα hr hB hbij hi hJ hT hBg v hx
  have hz : C.mooreOperator J hα (t,v) = 0 := by
    rw [← C.coe_periodicOperator J hrp hα (t,v) ht,hzero]
    rfl
  have hv := congrArg (fun A ↦ Rp.Hld.HolderMap.value A (⟨x,hx.le⟩ : {x | r x ≤ 0})) hz
  change Rp.Hld.HolderMap.value (Rp.Sch.transformedBackgroundMooreField hα (C.background t)
    (C.jacobian t) (C.curvature t) (J.first v) (J.second v)) ⟨x,hx.le⟩ -
      Rp.Hld.HolderMap.value (C.source t) ⟨x,hx.le⟩ = 0 at hv
  rw [Rp.Sch.transformedBackgroundMooreField,Rp.Hld.value_mooreDetField] at hv
  change Rp.Moore.mooreDet n (Rp.Hld.HolderMap.value (C.hessianField J hα (t,v))
    ⟨x,hx.le⟩) - Rp.Hld.HolderMap.value (C.source t) ⟨x,hx.le⟩ = 0 at hv
  rw [hfield,hF,hxy] at hv
  exact sub_eq_zero.mp hv
omit [Fintype ι] in
theorem parameter_pushback_positive
    (C : Rp.Sch.ParameterJetFields r α U e b) (J : Rp.Sch.LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (hB : ContDiff ℝ 2 B₀)
    {t : Z} (hbij : Function.Bijective (fun x ↦ Φ (t,x)))
    (hi : ContDiff ℝ 2 (ParameterDeformation.inverseFamily Φ t))
    (hdom : ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0)
    (hJ : ∀ x, Rp.Hld.HolderMap.value (C.jacobian t) x = ParameterDeformation.inverseJacobian Φ (t,x))
    (hT : ∀ x, Rp.Hld.HolderMap.value (C.curvature t) x = ParameterDeformation.inverseHessian Φ (t,x))
    (hBg : ∀ x, Rp.Hld.HolderMap.value (C.background t) x = fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)))
    (v : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hpos : C.PositiveAt J hα (t,v)) :
    ∀ y, r y < 0 → (Rp.Moore.complexify
      (quaternionHessian Rp.Quat.fourSlots (Rp.Sch.physicalPushback B₀ (ParameterDeformation.inverseFamily Φ t) v) y)).PosDef := by
  intro y hy
  let x := ParameterDeformation.inverseFamily Φ t y
  have hx : r x < 0 := (ParameterDeformation.inverseFamily_preserves_domain hbij hdom y).mpr hy
  have hxy : Φ (t,x) = y := Function.invFun_eq (hbij.surjective y)
  have hc := Rp.Sch.contDiffOn_physicalPushback_of_mapsTo hr hB hi
    (fun y hy ↦ (ParameterDeformation.inverseFamily_preserves_domain hbij hdom y).mpr hy) v
  have hherm := quaternionHessian_isHermitian Rp.Quat.fourSlots
    (hc.contDiffAt ((isOpen_lt hr continuous_const).mem_nhds hy))
  apply (complexify_posDef_iff_unit_sphere _ hherm).mpr
  intro z hz
  have hh := ParameterDeformation.parameter_hessianField_eq_pushback C J hα hr hB hbij hi hJ hT hBg v hx
  rw [hxy] at hh
  rw [← hh]
  exact hpos ⟨x,hx.le⟩ z hz
end Rp.Dir.ParameterDeformation
end
end
section
noncomputable section
open Set Metric Filter Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace Rp.Dir.ParameterDeformation
open Rp.Hld Rp.Sch Rp.Quat Rp.Moore
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {Φ : Z × CoordinateSpace n 4 → CoordinateSpace n 4}
  {B₀ f : CoordinateSpace n 4 → ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
theorem exists_smooth_geometric_solution_family
    (hn : 1 ≤ n) (C : Rp.Sch.ParameterJetFields r α U e b)
    (J : Rp.Sch.LatticeJetLifts hΩK α e b) {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hrpos : ∀ x, r x < 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef)
    (hB : ContDiff ℝ 2 B₀) (hBp : LatticePeriodic e b B₀)
    (ψ : (CoordinateSpace n 4) → ℝ) (hψ : ContDiffOn ℝ 2 ψ {x | r x < 0})
    (hψc : ContinuousOn ψ {x | r x ≤ 0}) (hψp : LatticePeriodic e b ψ)
    (hψpos : ∀ x, r x < 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef)
    (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    (hψeq : ∀ x, r x < 0 → Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ x) = f x)
    (hbij : ∀ t ∈ U, Function.Bijective (fun x ↦ Φ (t,x)))
    (hi : ContDiffOn ℝ ∞ (fun p : Z × (CoordinateSpace n 4) ↦ ParameterDeformation.inverseFamily Φ p.1 p.2) {p | p.1 ∈ U})
    (hper : ∀ t ∈ U, ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      Φ (t,x+e.symm ((l:P),0)) = Φ (t,x)+e.symm ((l:P),0))
    (hdom : ∀ t ∈ U, ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0)
    (hclosed : ∀ t ∈ U, ∀ x, r (Φ (t,x)) ≤ 0 ↔ r x ≤ 0)
    (hJ : ∀ t ∈ U, ∀ x, Rp.Hld.HolderMap.value (C.jacobian t) x = ParameterDeformation.inverseJacobian Φ (t,x))
    (hT : ∀ t ∈ U, ∀ x, Rp.Hld.HolderMap.value (C.curvature t) x = ParameterDeformation.inverseHessian Φ (t,x))
    (hBg : ∀ t ∈ U, ∀ x, Rp.Hld.HolderMap.value (C.background t) x =
      fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)))
    (hF : ∀ t ∈ U, ∀ x, Rp.Hld.HolderMap.value (C.source t) x = f (Φ (t,x)))
    (hα : 0 ≤ α) (hU : IsOpen U) (h0 : (0 : Z) ∈ U) (v₀ : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hzero : C.periodicOperator J hrp hα (0,v₀) = 0)
    (hder : ((fderiv ℝ (C.periodicOperator J hrp hα) (0,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible)
    (hpos : C.PositiveAt J hα (0,v₀)) :
    ∃ v : Z → (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b), ContDiffAt ℝ ∞ v 0 ∧ v 0 = v₀ ∧
      ∀ᶠ t in 𝓝 0, ∀ x : {x | r x ≤ 0},
        Rp.Hld.C2Holder.value (v t).val x = ψ (Φ (t,x))-B₀ (Φ (t,x)) := by
  obtain ⟨v,hv,hv0,he⟩ := C.exists_positive_implicit_family J hK hr.continuous hrp
    hbounded hα hU h0 v₀ hzero hder hpos
  refine ⟨v,hv,hv0,?_⟩
  filter_upwards [he] with t ht
  have hit : ContDiff ℝ 2 (ParameterDeformation.inverseFamily Φ t) :=
    (ParameterDeformation.contDiff_inverseFamily_slice hi ht.1).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  have hipt := ParameterDeformation.inverseFamily_preserves_domain (hbij t ht.1) (hdom t ht.1)
  have hipc := ParameterDeformation.inverseFamily_preserves_closed_domain (hbij t ht.1) (hclosed t ht.1)
  have hiv : Function.LeftInverse (ParameterDeformation.inverseFamily Φ t) (fun x ↦ Φ (t,x)) :=
    Function.leftInverse_invFun (hbij t ht.1).injective
  apply Rp.Sch.physicalPushback_identified_of_domain hn e b hK hr hrp hbounded hrpos hB hBp
    hψ hψc hψp hψpos hψbd hit hiv
    (fun x hx ↦ (hclosed t ht.1 x).mpr hx)
    (fun x hx ↦ (hipt x).mpr hx) (fun x hx ↦ (hipc x).mpr hx)
    (fun x hx ↦ le_antisymm ((hipc x).mpr hx.le)
      (not_lt.mp (fun h ↦ (ne_of_lt ((hipt x).mp h)) hx)))
    (fun l x ↦ ParameterDeformation.inverseFamily_equivariant t (hbij t ht.1) _ (hper t ht.1 l) x) (v t)
  · exact ParameterDeformation.parameter_pushback_positive C J hα hr.continuous hB (hbij t ht.1) hit
      (hdom t ht.1) (hJ t ht.1) (hT t ht.1) (hBg t ht.1) (v t) ht.2.2
  · intro y hy
    exact (ParameterDeformation.parameter_pushback_equation C J hα hr.continuous hrp hB ht.1 (hbij t ht.1) hit
      (hdom t ht.1) (hJ t ht.1) (hT t ht.1) (hBg t ht.1) (hF t ht.1) (v t) ht.2.1 y hy).trans
      (hψeq y hy).symm
end Rp.Dir.ParameterDeformation
end
end
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace Rp.Dir.ParameterDeformation
open Rp.Hld Rp.Sch Rp.Quat Rp.Moore
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {Φ : Z × CoordinateSpace n 4 → CoordinateSpace n 4}
  {B₀ : CoordinateSpace n 4 → ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance parameterBaseDualGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterBaseDualSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterBaseSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterBaseSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterBaseEndGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
local instance parameterBaseEndSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
local instance parameterBaseMapGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
local instance parameterBaseMapSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
local instance parameterBaseC2Group : NormedAddCommGroup (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance parameterBaseC2Space : NormedSpace ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance parameterBaseC2Module : Module ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance parameterBaseC2Bounded : IsBoundedSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance parameterBaseC2Continuous : ContinuousSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
local instance parameterBaseC2AddZero : AddZeroClass (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
omit [Fintype ι] in
theorem parameter_jacobian_zero
    (C : Rp.Sch.ParameterJetFields r α U e b) (hΦ : ∀ x, Φ (0,x) = x)
    (hJ : ∀ x, Rp.Hld.HolderMap.value (C.jacobian 0) x = ParameterDeformation.inverseJacobian Φ (0,x)) :
    C.jacobian 0 = Rp.Hld.HolderMap.constant (ContinuousLinearMap.id ℝ (CoordinateSpace n 4)) := by
  apply Rp.Hld.HolderMap.value_injective
  apply BoundedContinuousFunction.ext
  intro x
  rw [hJ,Rp.Hld.HolderMap.value_constant,ParameterDeformation.inverseJacobian_zero hΦ]
omit [Fintype ι] in
theorem parameter_curvature_zero
    (C : Rp.Sch.ParameterJetFields r α U e b) (hΦ : ∀ x, Φ (0,x) = x)
    (hT : ∀ x, Rp.Hld.HolderMap.value (C.curvature 0) x = ParameterDeformation.inverseHessian Φ (0,x)) :
    C.curvature 0 = Rp.Hld.HolderMap.constant 0 := by
  apply Rp.Hld.HolderMap.value_injective
  apply BoundedContinuousFunction.ext
  intro x
  rw [hT,Rp.Hld.HolderMap.value_constant,ParameterDeformation.inverseHessian_zero hΦ]
omit [Fintype ι] in
theorem parameter_background_add_second_eq
    (C : Rp.Sch.ParameterJetFields r α U e b) (J : Rp.Sch.LatticeJetLifts hΩK α e b)
    (hΦ : ∀ x, Φ (0,x) = x) (B : (Rp.Hld.C2Holder (F := ℝ) hΩK α))
    (hB : ∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.secondDerivative B x = fderiv ℝ (fderiv ℝ B₀) x)
    (hBg : ∀ x, Rp.Hld.HolderMap.value (C.background 0) x = fderiv ℝ (fderiv ℝ B₀) (Φ (0,x)))
    (v : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) : C.background 0 + J.second v = Rp.Hld.C2Holder.hessianCLM (B+v.val) := by
  have hb : C.background 0 = B.val.2.2 := by
    apply Rp.Hld.HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    rw [hBg,hΦ]
    exact (hB x).symm
  have hv : J.second v = v.val.val.2.2 :=
    Rp.Hld.HolderMap.value_injective (J.second_value v)
  change C.background 0 + J.second v = B.val.2.2 + v.val.val.2.2
  exact congrArg₂ (· + ·) hb hv
end Rp.Dir.ParameterDeformation
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Sch
open Rp.Dir Rp.Hld Rp.Quat
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : Rp.Dir.CoordinateSpace n 4 → ℝ} {α : ℝ}
  {e : Rp.Dir.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

local instance : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance latticeLinearC2Group : NormedAddCommGroup (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance latticeLinearC2Space : NormedSpace ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance latticeLinearC2Module : Module ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance latticeLinearC2Bounded : IsBoundedSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance latticeLinearC2Continuous : ContinuousSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
local instance latticeLinearC2AddZero : AddZeroClass (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
omit [Fintype ι] in
theorem LatticeJetLifts.quaternion_base_relation
    (J : LatticeJetLifts hΩK α e b)
    (B : Rp.Hld.HolderMap {x | r x ≤ 0} ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (g : (Rp.Hld.C2Holder (F := ℝ) hΩK α)) (v₀ : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hbase : B + J.second v₀ = Rp.Hld.C2Holder.hessianCLM g) :
    (Rp.Hld.HolderMap.mapCLM (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)) B +
      ((Rp.Hld.HolderMap.mapCLM (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)).comp J.second) v₀ =
        Rp.Dir.quaternionHessianField hΩK α Rp.Quat.fourSlots g := by
  have hb := congrArg (Rp.Hld.HolderMap.mapCLM (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)) hbase
  simpa only [map_add] using! hb
omit [Fintype ι] in
theorem LatticeJetLifts.affine_linearization_eq
    (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (B : Rp.Hld.HolderMap {x | r x ≤ 0} ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (g : (Rp.Hld.C2Holder (F := ℝ) hΩK α)) (v₀ : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hbase : B + J.second v₀ = Rp.Hld.C2Holder.hessianCLM g) :
    (fderiv ℝ (Rp.Hld.mooreDetField hα n)
      ((Rp.Hld.HolderMap.mapCLM (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)) B +
        ((Rp.Hld.HolderMap.mapCLM (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)).comp J.second) v₀)).comp
      ((Rp.Hld.HolderMap.mapCLM (Rp.Dir.secondJetToQuaternionCLM Rp.Quat.fourSlots)).comp J.second) =
      ((fderiv ℝ (Rp.Dir.mooreDirichletOperator hα Rp.Quat.fourSlots) g).comp
        (Rp.Hld.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL) := by
  let pin := (Rp.Hld.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL
  have hb := congrArg (fderiv ℝ (Rp.Hld.mooreDetField hα n))
    (J.quaternion_base_relation B g v₀ hbase)
  have hm := congrArg (fun T => T.comp pin)
    (mooreDirichlet_fderiv_factorization hα g)
  have hh := congrArg₂ (fun F L => F.comp L) hb J.quaternion_map_eq.symm
  exact hh.trans ((ContinuousLinearMap.comp_assoc _ _ _).symm.trans hm.symm)
end Rp.Sch
end
end
section
noncomputable section
namespace Rp.Sch
variable {Z X Y W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
theorem coe_parameter_partial_fderiv_of_slice
    (L : Y →L[ℝ] W) (Q : Z × X → Y) (F : X → W) (M : X →L[ℝ] W)
    (z : Z) (x : X)
    (hQ : DifferentiableAt ℝ Q (z,x)) (hF : HasFDerivAt F M x)
    (he : ∀ y, L (Q (z,y)) = F y) :
    L.comp ((fderiv ℝ Q (z,x)).comp (ContinuousLinearMap.inr ℝ Z X)) = M := by
  have hi : HasFDerivAt (fun y : X => (z,y)) (ContinuousLinearMap.inr ℝ Z X) x := by
    change HasFDerivAt (fun y : X => (z,y))
      ((0 : X →L[ℝ] Z).prod (ContinuousLinearMap.id ℝ X)) x
    simpa only [id_eq] using (hasFDerivAt_const z x).prodMk (hasFDerivAt_id x)
  have hs := hQ.hasFDerivAt.comp x hi
  have hl := L.hasFDerivAt.comp x hs
  have hfun : (fun y : X => L (Q (z,y))) = F := funext he
  change HasFDerivAt (fun y : X => L (Q (z,y))) _ x at hl
  rw [hfun] at hl
  exact hl.unique hF
end Rp.Sch
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Sch
open Rp.Dir Rp.Hld Rp.Quat
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : Rp.Dir.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : Rp.Dir.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

local instance : NormedAddCommGroup ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ ((Rp.Dir.CoordinateSpace n 4) →L[ℝ] (Rp.Dir.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterInverseC2Group : NormedAddCommGroup (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance parameterInverseC2Space : NormedSpace ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance parameterInverseC2Module : Module ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance parameterInverseC2AddZero : AddZeroClass (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance parameterInverseC2Bounded : IsBoundedSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance parameterInverseC2Continuous : ContinuousSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
omit [Fintype ι] in
theorem ParameterJetFields.hasFDerivAt_base_slice
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (z₀ : Z) (hJ : C.jacobian z₀ = Rp.Hld.HolderMap.constant (ContinuousLinearMap.id ℝ (Rp.Dir.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = Rp.Hld.HolderMap.constant 0) (g : (Rp.Hld.C2Holder (F := ℝ) hΩK α)) (v₀ : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hbase : C.background z₀ + J.second v₀ = Rp.Hld.C2Holder.hessianCLM g) :
    HasFDerivAt (fun v : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.mooreOperator J hα (z₀,v))
      ((fderiv ℝ (Rp.Dir.mooreDirichletOperator hα Rp.Quat.fourSlots) g).comp
        (Rp.Hld.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL) v₀ := by
  exact (C.hasFDerivAt_base J hα z₀ hJ hK v₀).congr_fderiv
    (J.affine_linearization_eq hα (C.background z₀) g v₀ hbase)
theorem ParameterJetFields.coe_partial_fderiv_base
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hr : Rp.Dir.LatticePeriodic e b r) (hα : 0 ≤ α) (hU : IsOpen U)
    (z₀ : Z) (hz₀ : z₀ ∈ U)
    (hJ : C.jacobian z₀ = Rp.Hld.HolderMap.constant (ContinuousLinearMap.id ℝ (Rp.Dir.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = Rp.Hld.HolderMap.constant 0) (g : (Rp.Hld.C2Holder (F := ℝ) hΩK α)) (v₀ w : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hbase : C.background z₀ + J.second v₀ = Rp.Hld.C2Holder.hessianCLM g) :
    (((fderiv ℝ (C.periodicOperator J hr hα) (z₀,v₀)).comp
        (ContinuousLinearMap.inr ℝ Z (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))) w).val =
      fderiv ℝ (Rp.Dir.mooreDirichletOperator hα Rp.Quat.fourSlots) g w.val := by
  have hQ : DifferentiableAt ℝ (C.periodicOperator J hr hα) (z₀,v₀) :=
    ((C.contDiffOn_periodicOperator J hr hα hU (z₀,v₀) hz₀).contDiffAt
      ((hU.preimage continuous_fst).mem_nhds hz₀)).differentiableAt (by simp)
  have he := coe_parameter_partial_fderiv_of_slice
    (Rp.Hld.latticeHolder (K := {x | r x ≤ 0}) (α := α) e b).subtypeL
    (C.periodicOperator J hr hα) (fun v : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.mooreOperator J hα (z₀,v))
    _ z₀ v₀ hQ (C.hasFDerivAt_base_slice J hα z₀ hJ hK g v₀ hbase)
    (fun v => C.coe_periodicOperator J hr hα (z₀,v) hz₀)
  exact congrArg (fun L => L w) he
theorem ParameterJetFields.partial_fderiv_base
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hr : Rp.Dir.LatticePeriodic e b r) (hα : 0 ≤ α) (hU : IsOpen U)
    (z₀ : Z) (hz₀ : z₀ ∈ U)
    (hJ : C.jacobian z₀ = Rp.Hld.HolderMap.constant (ContinuousLinearMap.id ℝ (Rp.Dir.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = Rp.Hld.HolderMap.constant 0)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hΩper : Rp.Dir.LatticePeriodic e b (fun x => r x < 0))
    (hKper : Rp.Dir.LatticePeriodic e b (fun x => r x ≤ 0))
    (g : (Rp.Hld.C2Holder (F := ℝ) hΩK α)) (hg : Rp.Dir.LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value g)))
    (v₀ : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hbase : C.background z₀ + J.second v₀ = Rp.Hld.C2Holder.hessianCLM g) :
    (fderiv ℝ (C.periodicOperator J hr hα) (z₀,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) =
        fderiv ℝ (Rp.Dir.periodicMooreDirichletOperator hΩ hclosure hΩper hKper hα Rp.Quat.fourSlots g hg) 0 := by
  ext w : 1
  apply Subtype.ext
  have hleft := C.coe_partial_fderiv_base J hr hα hU z₀ hz₀ hJ hK g v₀ w hbase
  have hright := Rp.Dir.fderiv_periodicMooreDirichletOperator_coe
    hΩ hclosure hΩper hKper hα Rp.Quat.fourSlots g hg (0 : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) w
  have heq : g + (0 : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)).val = g := by simp only [ZeroMemClass.coe_zero,add_zero]
  exact hleft.trans ((congrArg
    (fun z : (Rp.Hld.C2Holder (F := ℝ) hΩK α) => fderiv ℝ (Rp.Dir.mooreDirichletOperator hα Rp.Quat.fourSlots) z w.val) heq).symm.trans
      hright.symm)
theorem ParameterJetFields.partial_fderiv_base_isInvertible
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hr : Rp.Dir.LatticePeriodic e b r) (hα : 0 ≤ α) (hU : IsOpen U)
    (z₀ : Z) (hz₀ : z₀ ∈ U)
    (hJ : C.jacobian z₀ = Rp.Hld.HolderMap.constant (ContinuousLinearMap.id ℝ (Rp.Dir.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = Rp.Hld.HolderMap.constant 0)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hΩper : Rp.Dir.LatticePeriodic e b (fun x => r x < 0))
    (hKper : Rp.Dir.LatticePeriodic e b (fun x => r x ≤ 0))
    (g : (Rp.Hld.C2Holder (F := ℝ) hΩK α)) (hg : Rp.Dir.LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value g)))
    (v₀ : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hbase : C.background z₀ + J.second v₀ = Rp.Hld.C2Holder.hessianCLM g)
    (hinv : (fderiv ℝ (Rp.Dir.periodicMooreDirichletOperator hΩ hclosure hΩper hKper hα Rp.Quat.fourSlots g hg) 0).IsInvertible) :
    ((fderiv ℝ (C.periodicOperator J hr hα) (z₀,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible := by
  rw [C.partial_fderiv_base J hr hα hU z₀ hz₀ hJ hK hΩ hclosure hΩper hKper g hg v₀ hbase]
  exact hinv
end Rp.Sch
end
end
section
noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace Rp.Dir.ParameterDeformation
open Rp.Hld Rp.Sch Rp.Quat Rp.Moore
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance parameterIFTDualGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterIFTDualSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterIFTSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterIFTSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterIFTC2Group : NormedAddCommGroup (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance parameterIFTC2Space : NormedSpace ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance parameterIFTC2Module : Module ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance parameterIFTC2Bounded : IsBoundedSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance parameterIFTC2Continuous : ContinuousSMul ℝ (Rp.Hld.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
local instance parameterIFTC2AddZero : AddZeroClass (Rp.Hld.C2Holder (F := ℝ) hΩK α) := inferInstance
theorem hasGeometricSolutionFamilies_of_invertible
    (hn : 1 ≤ n) {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x < 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (B₀ f : (CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ ∞ B₀) (hf : ContDiff ℝ ∞ f)
    (hB₀p : LatticePeriodic e b B₀) (hfp : LatticePeriodic e b f)
    (B : (Rp.Hld.C2Holder (F := ℝ) hΩK α)) (hBp : LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value B)))
    (hB₂ : ∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.secondDerivative B x = fderiv ℝ (fderiv ℝ B₀) x)
    (u : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (ψ : (CoordinateSpace n 4) → ℝ) (hψ : ContDiff ℝ 2 ψ) (hψp : LatticePeriodic e b ψ)
    (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    (hψ₂ : ∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.secondDerivative (B+u.val) x =
      fderiv ℝ (fderiv ℝ ψ) x)
    (hpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef)
    (heq : ∀ x, r x ≤ 0 → Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ x) = f x)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hinv : (fderiv ℝ (periodicMooreDirichletOperator hΩ hclosure
      (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le Rp.Quat.fourSlots B hBp) u).IsInvertible) :
    ParameterDeformation.HasGeometricSolutionFamilies (Z := Z) e b r ψ B₀ hΩK α := by
  obtain ⟨J⟩ := Rp.Sch.nonempty_latticeJetLifts (by omega) e b hK hr hrp hbounded hreg hΩK hα hα1
  have hgp : LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value (B+u.val))) := by
    change LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.C2Holder.value B+Rp.Hld.C2Holder.value u.val))
    rw [Rp.Hld.boundedZeroExtension_add]
    exact hBp.add u.property.2
  have hH (x : {x | r x ≤ 0}) :
      Rp.Hld.HolderMap.value (quaternionHessianField hΩK α Rp.Quat.fourSlots (B+u.val)) x =
        quaternionHessian Rp.Quat.fourSlots ψ x :=
    quaternionHessianField_eq_of_secondDerivative_eq Rp.Quat.fourSlots (B+u.val) ψ x (hψ₂ x)
  intro D
  obtain ⟨C,hCJ,hCT,hCB,hCF⟩ := D.exists_parameter_fields hK hr.continuous hrp hbounded
    hα.le hα1 B₀ f hB₀ hf hB₀p.fderiv.fderiv hfp
  have hI : IsOpen {t : Z | ‖t‖ < D.radius} := isOpen_lt continuous_norm continuous_const
  have h0 : (0 : Z) ∈ {t | ‖t‖ < D.radius} := by simpa using D.radius_pos
  have hj := ParameterDeformation.parameter_jacobian_zero C D.at_zero (hCJ 0 h0)
  have hk := ParameterDeformation.parameter_curvature_zero C D.at_zero (hCT 0 h0)
  have hbase := ParameterDeformation.parameter_background_add_second_eq C J D.at_zero B hB₂ (hCB 0 h0) u
  have hh := Rp.Pkt.parameter_hessianField_base C J hα.le 0 u (B+u.val) hj hk hbase
  have hzero : C.periodicOperator J hrp hα.le (0,u) = 0 := by
    apply Rp.Pkt.parameter_periodicOperator_zero C J hrp hα.le h0 u
    intro x
    rw [hh,hH x,hCF 0 h0,D.at_zero]
    exact heq x x.property
  have hshift := fderiv_periodicMooreDirichletOperator_shift hΩ hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le Rp.Quat.fourSlots
    B (B+u.val) hBp hgp u rfl
  have hder := C.partial_fderiv_base_isInvertible J hrp hα.le hI 0 h0 hj hk hΩ hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) (B+u.val) hgp u hbase
    (by rw [hshift]; exact hinv)
  have hpositive : C.PositiveAt J hα.le (0,u) := by
    intro x z hz
    rw [hh,hH x]
    exact (complexify_posDef_iff_unit_sphere _
      (quaternionHessian_isHermitian Rp.Quat.fourSlots hψ.contDiffAt)).mp (hpos x x.property) z hz
  obtain ⟨v,hv,hv0,hvalue⟩ := ParameterDeformation.exists_smooth_geometric_solution_family hn C J hK
    (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hrp hbounded hrpos (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hB₀p
    ψ hψ.contDiffOn hψ.continuous.continuousOn hψp (fun x hx ↦ hpos x hx.le) hψbd
    (fun x hx ↦ heq x hx.le) D.bijective D.inverse_smooth
    (fun t ht l x ↦ D.equivariant t l x) D.open_domain D.closed_domain
    hCJ hCT hCB hCF hα.le hI h0 u hzero hder hpositive
  let inc : (Rp.Hld.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) →L[ℝ] (Rp.Hld.C2Holder (F := ℝ) hΩK α) := (Rp.Hld.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL
  refine ⟨fun t ↦ inc (v t),?_,hvalue⟩
  exact inc.contDiff.contDiffAt.comp 0 hv
end Rp.Dir.ParameterDeformation
end
end
section
noncomputable section
open Set Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace Rp.Dir
open Rp.Hld Rp.Quat Rp.Moore
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
omit [FiniteDimensional ℝ P] in
theorem exists_smooth_periodic_moore_representative [hLinear : Fact HypLinear] [Nontrivial (CoordinateSpace n 4)]
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : (CoordinateSpace n 4) → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef)
    (B₀ f ψ : (CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ ∞ B₀) (hf : ContDiff ℝ ∞ f)
    (hψ : ContDiff ℝ 3 ψ)
    (hB₀p : LatticePeriodic e b B₀) (hfp : LatticePeriodic e b f)
    (hψp : LatticePeriodic e b ψ) (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    (hpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef)
    (heq : ∀ x, r x ≤ 0 → Rp.Moore.mooreDet n (quaternionHessian Rp.Quat.fourSlots ψ x) = f x) :
    ∃ g : (CoordinateSpace n 4) → ℝ, ContDiff ℝ ∞ g ∧ LatticePeriodic e b g ∧
      (∀ x, r x ≤ 0 → g x = ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ g x = fderiv ℝ ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ ψ) x) := by
  classical
  by_cases hne : Nonempty {x | r x ≤ 0}
  · let := hne
    let hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0} :=
      fun x (hx : r x < 0) ↦ (show r x ≤ 0 from hx.le)
    have hα : (0 : ℝ) < 1/2 := by norm_num
    have hα1 : (1/2 : ℝ) < 1 := by norm_num
    have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
      rw [Rp.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hreg]
    obtain ⟨B,u,hBp,hB₂,hψ₂⟩ := exists_smooth_moore_jet_data (hΩK := hΩD)
      hK hr hrp hbounded hα hα1 B₀ ψ (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hψ hB₀p hψp hψbd
    have hinv := smooth_moore_data_invertible hn hK hr hrp hbounded hreg hrpos
      hα hα1 ψ hψ hψp hpos hclosure B u hBp hψ₂
    have hfamily (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] :
        Rp.Dir.ParameterDeformation.HasGeometricSolutionFamilies (Z := Z) e b r ψ B₀ hΩD (1/2) := by
      exact Rp.Dir.ParameterDeformation.hasGeometricSolutionFamilies_of_invertible
        hn hK hr hrp hbounded hreg (fun x hx ↦ hrpos x hx.le) hα hα1.le
        B₀ f hB₀ hf hB₀p hfp B hBp hB₂ u ψ (hψ.of_le (by norm_num)) hψp hψbd
        hψ₂ hpos heq (isOpen_lt hr.continuous continuous_const) hclosure hinv
    exact Rp.Dir.ParameterDeformation.exists_smooth_periodic_representative_of_parameter_families
      hn hK (hfamily (CoordinateSpace n 4)) (fun k ↦ hfamily (EuclideanSpace.proj k).ker)
      hr hrp hbounded hreg (hψ.of_le (by norm_num)) hψp hB₀ f hf hpos heq
  · refine ⟨fun _ ↦ 0,contDiff_const,(fun _ _ ↦ rfl),?_,?_,?_⟩ <;>
      intro x hx <;> exact False.elim (hne ⟨⟨x,hx⟩⟩)
end Rp.Dir
end
end

open Rp.Dir
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5500 in
theorem OMA.solution : OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1.H2 := by
  intro p0
  letI : Fact HypLinear := ⟨p0⟩
  intro n P V ι _ _ _ _ _ _ _
  dsimp only
  intro e b K r B f ψ hd
  obtain ⟨hn,hK,hr,hrp,hbounded,hreg,hrpos,hB,hf,hψ,hBp,hfp,hψp,hbd,hpos,heq⟩ :=
    ((regularityData e b).exists.choose_spec _).mp hd
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨g,hg⟩ := exists_smooth_periodic_moore_representative hn e b hK hr hrp hbounded hreg hrpos
    B f ψ hB hf hψ hBp hfp hψp hbd hpos heq
  exact ⟨g, ((representatives e b r ψ).exists.choose_spec g).mpr hg⟩
