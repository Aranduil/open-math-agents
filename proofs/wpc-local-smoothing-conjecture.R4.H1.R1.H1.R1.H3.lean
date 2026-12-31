import OMAReductions.R_wpc_local_smoothing_conjecture_R4_H1_R1_H1_R1
/-
改编自 OpenAI 的 Local smoothing for the Euclidean wave equation
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI
及 @laurilehtinen 的 Lean 4.33.1 移植 https://github.com/lefttosolve2/open-math-agents/pull/383245
Apache-2.0。按内核依赖重组，改写方程与估计之间的接口。
-/
open OMA.R_wpc_local_smoothing_conjecture_R4 OMA.R_wpc_local_smoothing_conjecture_R4_H1_R1 OMA.R_wpc_local_smoothing_conjecture_R4_H1_R1_H1_R1
section
open Module Set
open scoped ContDiff Topology
def HypSmooth : Prop :=
  ∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [FiniteDimensional ℝ V] [Nontrivial V],
    let E := EuclideanSpace ℝ (Fin n × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r ψ g : E → ℝ),
    (K,r,ψ,g) ∈ (smoothData e b).exists.choose →
    ∀ q : ℕ, 2 ≤ q → (smoothSolutions e b r ψ g q).exists.choose.Nonempty
def HypSchauder : Prop :=
  ∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι],
    let E := EuclideanSpace ℝ (Fin n)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r : E → ℝ),
    (K,r) ∈ (schauderData e b).exists.choose →
    ∀ α l L N : ℝ, 0 < α → α < 1 → 0 < l → 0 ≤ L → 0 ≤ N →
    (schauderBounds e b r α l L N).exists.choose.Nonempty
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
private theorem re_sum {ι : Type*} (t : Finset ι) (f : ι → Q) :
    (∑ i ∈ t, f i).re = ∑ i ∈ t, (f i).re := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]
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
public def realCoefficients {m s : Type*} (e : s → Q) (A : Matrix m m Q) :
    Matrix (m × s) (m × s) ℝ :=
  fun a b => (star (e a.2) * A a.1 b.1 * e b.2).re
public def strongDivergence {m s : Type*} [Fintype m] [Fintype s] (e : s → Q)
    (dA : m × s → Matrix m m Q) (b : m) : Q :=
  ∑ a, ∑ α, star (e α) * dA (a, α) a b
theorem realCoefficients_divergence_zero {m s : Type*} [Fintype m] [Fintype s]
    (e : s → Q) (dA : m × s → Matrix m m Q)
    (h : ∀ b, strongDivergence e dA b = 0) (b : m × s) :
    ∑ a : m × s, realCoefficients e (dA a) a b = 0 := by
  simp only [realCoefficients, Fintype.sum_prod_type]
  simp only [← re_sum, ← Finset.sum_mul]
  change (strongDivergence e dA b.1 * e b.2).re = 0
  rw [h, zero_mul]
  rfl
end
end Rp.Quat
end
section
namespace Rp.Quat
noncomputable section
section Trilinear
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
theorem trilinear_six_term (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W)
    (hB : ∀ x, B x x x = 0) (x y z : V) :
    B x y z + B x z y + B y x z + B y z x + B z x y + B z y x = 0 := by
  have hpoly :
      B x y z + B x z y + B y x z + B y z x + B z x y + B z y x =
      B (x + y + z) (x + y + z) (x + y + z) - B (x + y) (x + y) (x + y) -
        B (x + z) (x + z) (x + z) - B (y + z) (y + z) (y + z) +
        B x x x + B y y y + B z z z := by
    simp only [map_add, LinearMap.add_apply]
    abel
  simpa only [hB, sub_zero, add_zero] using hpoly
end Trilinear
section Contraction
variable {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]
public def cubicContraction (T : ι → ι → ι → ℝ) (C : ι → ι → ι → W) : W :=
  ∑ i, ∑ j, ∑ k, T i j k • C i j k
theorem cubicContraction_swap12 (T : ι → ι → ι → ℝ)
    (hT : ∀ i j k, T i j k = T j i k) (C : ι → ι → ι → W) :
    cubicContraction T (fun i j k => C j i k) = cubicContraction T C := by
  unfold cubicContraction
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [hT j i k]
theorem cubicContraction_swap23 (T : ι → ι → ι → ℝ)
    (hT : ∀ i j k, T i j k = T i k j) (C : ι → ι → ι → W) :
    cubicContraction T (fun i j k => C i k j) = cubicContraction T C := by
  unfold cubicContraction
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [hT i k j]
theorem trilinear_symmetric_contraction_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W) (hB : ∀ x, B x x x = 0)
    (e : ι → V) (T : ι → ι → ι → ℝ)
    (h12 : ∀ i j k, T i j k = T j i k) (h23 : ∀ i j k, T i j k = T i k j) :
    cubicContraction T (fun i j k => B (e i) (e j) (e k)) = 0 := by
  let C := fun i j k => B (e i) (e j) (e k)
  have hz : cubicContraction T (fun i j k =>
      C i j k + C i k j + C j i k + C j k i + C k i j + C k j i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    dsimp only
    rw [show C i j k + C i k j + C j i k + C j k i + C k i j + C k j i = 0 from
      trilinear_six_term B hB (e i) (e j) (e k), smul_zero]
  have hcycle : cubicContraction T (fun i j k => C j k i) = cubicContraction T C := by
    calc
      _ = cubicContraction T (fun i j k => C i k j) := cubicContraction_swap12 T h12 _
      _ = _ := cubicContraction_swap23 T h23 C
  have hcycle' : cubicContraction T (fun i j k => C k i j) = cubicContraction T C := by
    calc
      _ = cubicContraction T (fun i j k => C j i k) := cubicContraction_swap23 T h23 _
      _ = _ := cubicContraction_swap12 T h12 C
  have hreverse : cubicContraction T (fun i j k => C k j i) = cubicContraction T C := by
    calc
      _ = cubicContraction T (fun i j k => C j k i) := cubicContraction_swap23 T h23 _
      _ = _ := hcycle
  simp only [cubicContraction, smul_add, Finset.sum_add_distrib] at hz
  change cubicContraction T C + cubicContraction T (fun i j k => C i k j) +
    cubicContraction T (fun i j k => C j i k) + cubicContraction T (fun i j k => C j k i) +
    cubicContraction T (fun i j k => C k i j) + cubicContraction T (fun i j k => C k j i) = 0 at hz
  rw [cubicContraction_swap23 T h23 C, cubicContraction_swap12 T h12 C,
    hcycle, hcycle', hreverse] at hz
  have h6 : (6 : ℝ) • cubicContraction T C = 0 := by
    calc
      _ = cubicContraction T C + cubicContraction T C + cubicContraction T C +
          cubicContraction T C + cubicContraction T C + cubicContraction T C := by module
      _ = 0 := hz
  exact (smul_eq_zero_iff_right (by norm_num : (6 : ℝ) ≠ 0)).mp h6
end Contraction
end
end Rp.Quat
end
section
noncomputable section
namespace Rp.Quat
variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module ℝ W]
public def coefficientTrilinear (C : ι → ι → ι → W) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] W :=
  ∑ i, ∑ j, ∑ k, (LinearMap.proj i).smulRight
    ((LinearMap.proj j).smulRight ((LinearMap.proj k).smulRight (C i j k)))
omit [DecidableEq ι] in
theorem coefficientTrilinear_apply (C : ι → ι → ι → W) (x y z : ι → ℝ) :
    coefficientTrilinear C x y z = ∑ i, ∑ j, ∑ k, (x i * y j * z k) • C i j k := by
  simp [coefficientTrilinear, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, smul_smul, mul_assoc]
theorem coefficientTrilinear_single (C : ι → ι → ι → W) (i j k : ι) :
    coefficientTrilinear C (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) = C i j k := by
  simp [coefficientTrilinear_apply, Pi.single_apply]
theorem linearMap_matrix_expansion (L : Matrix ι ι ℝ →ₗ[ℝ] W) (A : Matrix ι ι ℝ) :
    L A = ∑ i, ∑ j, A i j • L (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum]
  congr 1
  ext i
  congr 1
  ext j
  rw [← map_smul]
  congr 1
  simp
theorem coefficientTrilinear_diagonal (L : ι → Matrix ι ι ℝ →ₗ[ℝ] W)
    (x : ι → ℝ) :
    coefficientTrilinear (fun i j k => L i (Matrix.single j k 1)) x x x =
      ∑ i, x i • L i (fun j k => x j * x k) := by
  rw [coefficientTrilinear_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [linearMap_matrix_expansion (L i) (fun j k => x j * x k)]
  simp only [Finset.smul_sum, smul_smul, mul_assoc]
theorem symmetric_third_tensor_cancellation
    (L : ι → Matrix ι ι ℝ →ₗ[ℝ] W)
    (hL : ∀ x : ι → ℝ, ∑ i, x i • L i (fun j k => x j * x k) = 0)
    (T : ι → ι → ι → ℝ)
    (h12 : ∀ i j k, T i j k = T j i k)
    (h23 : ∀ i j k, T i j k = T i k j) :
    ∑ i, L i (T i) = 0 := by
  have hB (x : ι → ℝ) :
      coefficientTrilinear (fun i j k => L i (Matrix.single j k 1)) x x x = 0 := by
    rw [coefficientTrilinear_diagonal, hL]
  have h := trilinear_symmetric_contraction_zero
    (coefficientTrilinear (fun i j k => L i (Matrix.single j k 1))) hB
    (fun i => Pi.single i 1) T h12 h23
  simp only [coefficientTrilinear_single, cubicContraction] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  exact linearMap_matrix_expansion (L i) (T i)
end Rp.Quat
end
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
public def hessianSymbolComponent (e : s → Q) (D : Matrix m m Q →ₗ[ℝ] Matrix m m Q)
    (p : m × s) (b : m) : Matrix (m × s) (m × s) ℝ →ₗ[ℝ] Q where
  toFun H := star (e p.2) * D (hessianMap e H) p.1 b
  map_add' H K := by simp [hessianMap_add, map_add, mul_add]
  map_smul' c H := by simp [hessianMap_smul, map_smul]
omit [DecidableEq m] [DecidableEq s] in
theorem hessianSymbol_rankOne (e : s → Q) (D : Matrix m m Q →ₗ[ℝ] Matrix m m Q)
    (ξ : m × s → ℝ) (b : m) :
    (∑ p, ξ p • hessianSymbolComponent e D p b (fun q r => ξ q * ξ r)) =
      (star (gradientMap e ξ) ᵥ* D (outer (gradientMap e ξ))) b := by
  simp only [hessianSymbolComponent, LinearMap.coe_mk, AddHom.coe_mk,
    hessianMap_rankOne, Fintype.sum_prod_type, Matrix.vecMul, dotProduct,
    Pi.star_apply, gradientMap, star_sum, Quaternion.star_smul, Finset.sum_mul,
    smul_mul_assoc]
theorem hessian_cofactor_symbol_zero (e : s → Q)
    (D : Matrix m m Q →ₗ[ℝ] Matrix m m Q)
    (hD : ∀ g : m → Q, star g ᵥ* D (outer g) = 0)
    (T : (m × s) → (m × s) → (m × s) → ℝ)
    (h12 : ∀ p q r, T p q r = T q p r)
    (h23 : ∀ p q r, T p q r = T p r q) (b : m) :
    strongDivergence e (fun p => D (hessianMap e (T p))) b = 0 := by
  have hL (ξ : m × s → ℝ) :
      ∑ p, ξ p • hessianSymbolComponent e D p b (fun q r => ξ q * ξ r) = 0 := by
    rw [hessianSymbol_rankOne, hD]
    rfl
  have h := symmetric_third_tensor_cancellation
    (fun p => hessianSymbolComponent e D p b) hL T h12 h23
  simpa only [strongDivergence, Fintype.sum_prod_type, hessianSymbolComponent,
    LinearMap.coe_mk, AddHom.coe_mk] using h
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
noncomputable section
namespace Rp.Quat
open Rp.Dir
open scoped Matrix Matrix.Norms.Elementwise
section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
theorem thirdDerivative_swap12 (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v u w := by
  have h := ((hf.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt
    (by norm_num)).eq u v
  exact congrArg (fun L => L w) h
theorem fderiv_second_apply (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) y v w) x u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply (hH.clm_apply (differentiableAt_const v))
    (differentiableAt_const w), fderiv_clm_apply hH (differentiableAt_const v)]
  simp
theorem thirdDerivative_swap23 (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u w v := by
  have heq : (fun y => fderiv ℝ (fderiv ℝ f) y v w) =ᶠ[nhds x]
      (fun y => fderiv ℝ (fderiv ℝ f) y w v) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact (hy.isSymmSndFDerivAt (by norm_num)).eq v w
  have h := congrArg (fun L : E →L[ℝ] F => L u) (heq.fderiv_eq (𝕜 := ℝ))
  simpa only [fderiv_second_apply hf] using h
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
public def directionalRealHessian (d : m × s → E) (f : E → ℝ) (x : E) :
    Matrix (m × s) (m × s) ℝ :=
  fun p q => fderiv ℝ (fderiv ℝ f) x (d p) (d q)
public def directionalHessian (e : s → Q) (d : m × s → E) (f : E → ℝ) (x : E) :
    Matrix m m Q := hessianMap e (directionalRealHessian d f x)
public def directionalThirdTensor (d : m × s → E) (f : E → ℝ) (x : E)
    (p : m × s) : Matrix (m × s) (m × s) ℝ :=
  fun q r => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (d p) (d q) (d r)
omit [DecidableEq m] [DecidableEq s] in
theorem hasFDerivAt_directionalRealHessian (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    HasFDerivAt (directionalRealHessian d f)
      (ContinuousLinearMap.pi fun q => ContinuousLinearMap.pi fun r =>
        ((fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x).flip (d q)).flip (d r)) x := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  apply hasFDerivAt_pi.mpr
  intro q
  apply hasFDerivAt_pi.mpr
  intro r
  simpa [directionalRealHessian] using!
    (hH.hasFDerivAt.clm_apply (hasFDerivAt_const (d q) x)).clm_apply
      (hasFDerivAt_const (d r) x)
omit [DecidableEq m] [DecidableEq s] in
theorem fderiv_directionalRealHessian (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) (p : m × s) :
    fderiv ℝ (directionalRealHessian d f) x (d p) = directionalThirdTensor d f x p := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he (q r : m × s) :=
    (hH.clm_apply (differentiableAt_const (d q))).clm_apply (differentiableAt_const (d r))
  change (fderiv ℝ (fun y q r => fderiv ℝ (fderiv ℝ f) y (d q) (d r)) x (d p) :
      (m × s) → (m × s) → ℝ) =
    fun q r => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (d p) (d q) (d r)
  rw [fderiv_pi (fun q => differentiableAt_pi.mpr (he q))]
  ext q r
  simp only [ContinuousLinearMap.pi_apply]
  rw [fderiv_pi (he q)]
  exact fderiv_second_apply hf _ _ _
public def hessianCLM (e : s → Q) :
    Matrix (m × s) (m × s) ℝ →L[ℝ] Matrix m m Q :=
  (hessianLinearMap e).toContinuousLinearMap
omit [DecidableEq m] [DecidableEq s] in
theorem hasFDerivAt_directionalHessian (e : s → Q) (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    HasFDerivAt (directionalHessian e d f)
      ((hessianCLM e).comp (fderiv ℝ (directionalRealHessian d f) x)) x := by
  simpa only using! (hessianCLM e).hasFDerivAt.comp x
    (hasFDerivAt_directionalRealHessian d hf).differentiableAt.hasFDerivAt
omit [DecidableEq m] [DecidableEq s] in
theorem fderiv_directionalHessian (e : s → Q) (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) (p : m × s) :
    fderiv ℝ (directionalHessian e d f) x (d p) =
      hessianMap e (directionalThirdTensor d f x p) := by
  have hF : fderiv ℝ (directionalHessian e d f) x =
      (hessianCLM e).comp (fderiv ℝ (directionalRealHessian d f) x) := by
    simpa only using! (hasFDerivAt_directionalHessian e d hf).fderiv
  rw [hF]
  change hessianMap e (fderiv ℝ (directionalRealHessian d f) x (d p)) = _
  rw [fderiv_directionalRealHessian d hf]
theorem directionalHessian_conservation (e : s → Q) (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x)
    (C : Matrix m m Q → Matrix m m Q)
    (hC : DifferentiableAt ℝ C (directionalHessian e d f x))
    (hnull : ∀ g : m → Q,
      star g ᵥ* (fderiv ℝ C (directionalHessian e d f x) (outer g)) = 0) (b : m) :
    strongDivergence e
      (fun p => fderiv ℝ (fun y => C (directionalHessian e d f y)) x (d p)) b = 0 := by
  have hd (p : m × s) :
      fderiv ℝ (fun y => C (directionalHessian e d f y)) x (d p) =
        fderiv ℝ C (directionalHessian e d f x)
          (hessianMap e (directionalThirdTensor d f x p)) := by
    have hF : fderiv ℝ (fun y => C (directionalHessian e d f y)) x =
        (fderiv ℝ C (directionalHessian e d f x)).comp
          (fderiv ℝ (directionalHessian e d f) x) := by
      simpa only [Function.comp_def] using!
        fderiv_comp x hC (hasFDerivAt_directionalHessian e d hf).differentiableAt
    rw [hF]
    simp only [ContinuousLinearMap.comp_apply, fderiv_directionalHessian e d hf]
  simp only [hd]
  apply hessian_cofactor_symbol_zero e (fderiv ℝ C (directionalHessian e d f x)).toLinearMap
    hnull (directionalThirdTensor d f x)
  · intro p q r
    exact thirdDerivative_swap12 hf _ _ _
  · intro p q r
    exact thirdDerivative_swap23 hf _ _ _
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
theorem mooreCofactor_isHermitian (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : (mooreCofactor n A).IsHermitian := by
  rw [Matrix.IsHermitian, mooreCofactor, quaternionMatrix_conjTranspose_real_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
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
theorem quaternion_re_mul_comm (p q : Quaternion ℝ) : (p * q).re = (q * p).re := by
  simp only [Quaternion.re_mul]
  ring
end Rp.Moore
end
end
section
noncomputable section
namespace Rp.Moore
open Matrix
theorem realTrace_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (A - B) = realTrace A - realTrace B := by simp [realTrace]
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
theorem quaternionDualVector_eq (L : Quaternion ℝ →ₗ[ℝ] ℝ) :
    quaternionDualVector L = L 1 • (1 : Quaternion ℝ) +
      L (OAI.QCompat.mkQ 0 1 0 0) • OAI.QCompat.mkQ 0 1 0 0 +
      L (OAI.QCompat.mkQ 0 0 1 0) • OAI.QCompat.mkQ 0 0 1 0 +
      L (OAI.QCompat.mkQ 0 0 0 1) • OAI.QCompat.mkQ 0 0 0 1 := by
  ext <;> simp [quaternionDualVector]
theorem contDiff_rawCofactor (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (rawCofactor n) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [rawCofactor, quaternionDualVector_eq]
  apply quaternionStarCLM.contDiff.comp
  change ContDiff ℝ k (fun A ↦
    mooreDifferential n A (single j i 1) • (1 : Quaternion ℝ) +
      mooreDifferential n A (single j i (OAI.QCompat.mkQ 0 1 0 0)) • OAI.QCompat.mkQ 0 1 0 0 +
      mooreDifferential n A (single j i (OAI.QCompat.mkQ 0 0 1 0)) • OAI.QCompat.mkQ 0 0 1 0 +
      mooreDifferential n A (single j i (OAI.QCompat.mkQ 0 0 0 1)) • OAI.QCompat.mkQ 0 0 0 1)
  exact (((contDiff_mooreDifferential_left n k _).smul contDiff_const).add
    ((contDiff_mooreDifferential_left n k _).smul contDiff_const) |>.add
    ((contDiff_mooreDifferential_left n k _).smul contDiff_const)).add
    ((contDiff_mooreDifferential_left n k _).smul contDiff_const)
theorem contDiff_mooreCofactor (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (mooreCofactor n) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ k (fun A ↦ (1 / 2 : ℝ) •
    (rawCofactor n A i j + star (rawCofactor n A j i)))
  have h₁ := (contDiff_pi.mp (contDiff_pi.mp (contDiff_rawCofactor n k) i)) j
  have h₂ := quaternionStarCLM.contDiff.comp
    ((contDiff_pi.mp (contDiff_pi.mp (contDiff_rawCofactor n k) j)) i)
  exact (contDiff_const : ContDiff ℝ k (fun _ : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    (1 / 2 : ℝ))).smul (h₁.add h₂)
end Rp.Moore
end
end
section
noncomputable section
namespace Rp.Moore
open Matrix Rp.Quat Rp.Dir
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
public def outerVariation {n : ℕ} (v w : Fin n → Quaternion ℝ) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  vecMulVec w (star v) + vecMulVec v (star w)
theorem outerVariation_isHermitian {n : ℕ} (v w : Fin n → Quaternion ℝ) :
    (outerVariation v w).IsHermitian := by
  change (outerVariation v w)ᴴ = outerVariation v w
  simp only [outerVariation, Matrix.conjTranspose_add, Matrix.conjTranspose_vecMulVec,
    star_star, add_comm]
theorem hasDerivAt_outer {n : ℕ} (v w : Fin n → Quaternion ℝ) :
    HasDerivAt (fun s : ℝ ↦ Rp.Quat.outer (v + s • w)) (outerVariation v w) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hi : HasDerivAt (fun s : ℝ ↦ v i + s • w i) (w i) 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (w i)).const_add (v i) using 1
    simp
  have hj : HasDerivAt (fun s : ℝ ↦ v j + s • w j) (w j) 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (w j)).const_add (v j) using 1
    simp
  have hstar := quaternionStarCLM.hasFDerivAt.comp_hasDerivAt 0 hj
  change HasDerivAt (fun s : ℝ ↦ star (v j + s • w j)) (star (w j)) 0 at hstar
  have hprod := hi.mul hstar
  change HasDerivAt (fun s : ℝ ↦ (v i + s • w i) * star (v j + s • w j))
    (w i * star (v j + 0 • w j) + (v i + 0 • w i) * star (w j)) 0 at hprod
  simpa only [Rp.Quat.outer, outerVariation, Matrix.add_apply, vecMulVec_apply, Pi.star_apply,
    zero_smul, add_zero, Pi.add_apply, Pi.smul_apply] using hprod
public def mooreDifferentialCLM (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] ℝ :=
  (mooreDifferentialLinear n A).toContinuousLinearMap
theorem mooreDifferential_outerVariation_update {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v w : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreDifferential n (A + t • Rp.Quat.outer v) (outerVariation v w) =
      mooreDifferential n A (outerVariation v w) := by
  by_cases ht : t = 0
  · simp [ht]
  have hL : HasDerivAt (fun s : ℝ ↦ mooreDet n (A + t • Rp.Quat.outer (v + s • w)))
      (mooreDifferential n (A + t • Rp.Quat.outer v) (t • outerVariation v w)) 0 := by
    let F : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun s ↦ A + t • Rp.Quat.outer (v + s • w)
    have hentry (i j : Fin n) : HasDerivAt (fun s ↦ F s i j) ((t • outerVariation v w) i j) 0 := by
      have ho := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_outer v w) i) j
      change HasDerivAt (fun s ↦ A i j + t • Rp.Quat.outer (v + s • w) i j)
        (t • outerVariation v w i j) 0
      exact (ho.const_smul t).const_add (A i j)
    simpa only [F, zero_smul, add_zero] using
      hasDerivAt_mooreDet_path n F (t • outerVariation v w) 0 hentry
  have hR := (((mooreDifferentialCLM n A).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_outer v w)).const_mul t).const_add (mooreDet n A)
  change HasDerivAt (fun s : ℝ ↦ mooreDet n A + t * mooreDifferential n A (Rp.Quat.outer (v + s • w)))
    (t * mooreDifferential n A (outerVariation v w)) 0 at hR
  have heq : (fun s : ℝ ↦ mooreDet n (A + t • Rp.Quat.outer (v + s • w))) =
      (fun s : ℝ ↦ mooreDet n A + t * mooreDifferential n A (Rp.Quat.outer (v + s • w))) := by
    funext s
    exact mooreDet_add_outer_differential A (v + s • w) t
  rw [heq] at hL
  have he := hL.unique hR
  rw [mooreDifferential_smul] at he
  exact mul_left_cancel₀ ht he
theorem realTrace_mul_vecMulVec {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v w : Fin n → Quaternion ℝ) :
    realTrace (C * vecMulVec v (star w)) = (star w ⬝ᵥ C *ᵥ v).re := by
  rw [Matrix.mul_vecMulVec]
  change (∑ i, (C *ᵥ v) i * star (w i)).re = (∑ i, star (w i) * (C *ᵥ v) i).re
  simp only [quaternion_re_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ quaternion_re_mul_comm _ _)
theorem hermitian_dotProduct_real_swap {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : C.IsHermitian)
    (v w : Fin n → Quaternion ℝ) :
    (star v ⬝ᵥ C *ᵥ w).re = (star w ⬝ᵥ C *ᵥ v).re := by
  have hCe : Cᴴ = C := hC
  have hs : star (star w ⬝ᵥ C *ᵥ v) = star v ⬝ᵥ C *ᵥ w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_dotProduct_star, Matrix.star_vecMul,
      star_star, hCe]
  rw [← hs]
  simp
theorem realTrace_mul_outerVariation {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : C.IsHermitian)
    (v w : Fin n → Quaternion ℝ) :
    realTrace (C * outerVariation v w) = 2 * (star w ⬝ᵥ C *ᵥ v).re := by
  rw [outerVariation, Matrix.mul_add, realTrace_add, realTrace_mul_vecMulVec,
    realTrace_mul_vecMulVec, hermitian_dotProduct_real_swap C hC v w]
  ring
theorem mooreCofactor_outer_mulVec {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreCofactor n (A + t • Rp.Quat.outer v) *ᵥ v = mooreCofactor n A *ᵥ v := by
  let C := mooreCofactor n (A + t • Rp.Quat.outer v) - mooreCofactor n A
  have hC : C.IsHermitian :=
    (mooreCofactor_isHermitian n _).sub (mooreCofactor_isHermitian n _)
  have hzero (w : Fin n → Quaternion ℝ) : 2 * (star w ⬝ᵥ C *ᵥ v).re = 0 := by
    rw [← realTrace_mul_outerVariation C hC v w]
    dsimp only [C]
    rw [Matrix.sub_mul, realTrace_sub,
      mooreCofactor_pairing n _ _ (outerVariation_isHermitian v w),
      mooreCofactor_pairing n _ _ (outerVariation_isHermitian v w),
      mooreDifferential_outerVariation_update, sub_self]
  have hz : C *ᵥ v = 0 := by
    by_contra hn
    have hI : (complexify (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ))).PosDef := by
      rw [complexify_one]
      exact Matrix.PosDef.one
    have hp := (complexify_posDef_iff isHermitian_one).mp hI (C *ᵥ v) hn
    rw [quaternionForm_eq_dotProduct, Matrix.one_mulVec] at hp
    linarith [hzero (C *ᵥ v)]
  exact sub_eq_zero.mp (by simpa only [C, Matrix.sub_mulVec] using hz)
theorem mooreCofactor_outer_vecMul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    star v ᵥ* mooreCofactor n (A + t • Rp.Quat.outer v) = star v ᵥ* mooreCofactor n A := by
  have h := congrArg star (mooreCofactor_outer_mulVec A v t)
  have hC₀ : (mooreCofactor n A)ᴴ = mooreCofactor n A := mooreCofactor_isHermitian n A
  have hC₁ : (mooreCofactor n (A + t • Rp.Quat.outer v))ᴴ = mooreCofactor n (A + t • Rp.Quat.outer v) :=
    mooreCofactor_isHermitian n _
  simpa only [Matrix.star_mulVec, hC₀, hC₁] using h
public def fixedVecMulLinear {n : ℕ} (v : Fin n → Quaternion ℝ) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] (Fin n → Quaternion ℝ) where
  toFun A := v ᵥ* A
  map_add' A B := by
    funext j
    simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    funext j
    simp [Matrix.vecMul, dotProduct, Finset.smul_sum]
public def fixedVecMulCLM {n : ℕ} (v : Fin n → Quaternion ℝ) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] (Fin n → Quaternion ℝ) :=
  (fixedVecMulLinear v).toContinuousLinearMap
theorem mooreCofactor_fderiv_outer_vecMul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) :
    star v ᵥ* (fderiv ℝ (mooreCofactor n) A (Rp.Quat.outer v)) = 0 := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ A + s • Rp.Quat.outer v) (Rp.Quat.outer v) 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (Rp.Quat.outer v)).const_add A using 1
    simp
  have hC := ((contDiff_mooreCofactor n 1).differentiable (by simp)) A
  have hC' : HasFDerivAt (mooreCofactor n) (fderiv ℝ (mooreCofactor n) A)
      (A + (0 : ℝ) • Rp.Quat.outer v) := by
    simpa only [zero_smul, add_zero] using! hC.hasFDerivAt
  have hd : HasDerivAt (fun s : ℝ ↦ mooreCofactor n (A + s • Rp.Quat.outer v))
      (fderiv ℝ (mooreCofactor n) A (Rp.Quat.outer v)) 0 := by
    simpa only [zero_smul, add_zero, Function.comp_def] using!
      hC'.comp_hasDerivAt 0 hcurve
  have hl := (fixedVecMulCLM (star v)).hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt (fun s : ℝ ↦ star v ᵥ* mooreCofactor n (A + s • Rp.Quat.outer v))
    (star v ᵥ* (fderiv ℝ (mooreCofactor n) A (Rp.Quat.outer v))) 0 at hl
  have hc : HasDerivAt (fun s : ℝ ↦ star v ᵥ* mooreCofactor n (A + s • Rp.Quat.outer v)) 0 0 := by
    simpa only [mooreCofactor_outer_vecMul] using
      hasDerivAt_const (0 : ℝ) (star v ᵥ* mooreCofactor n A)
  exact hl.unique hc
end Rp.Moore
end
end
section
noncomputable section
namespace Rp.Quat
open Rp.Dir Rp.Moore
open scoped Matrix Matrix.Norms.Elementwise
theorem mooreCofactor_directionalHessian_divergence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]
    (e : s → Q) (d : Fin n × s → E) {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 3 f x) (b : Fin n) :
    strongDivergence e
      (fun p => fderiv ℝ (fun y => Rp.Moore.mooreCofactor n (directionalHessian e d f y)) x (d p))
      b = 0 := by
  apply directionalHessian_conservation e d hf (Rp.Moore.mooreCofactor n)
  · exact (Rp.Moore.contDiff_mooreCofactor n 1).differentiable (by norm_num) _
  · intro g
    exact Rp.Moore.mooreCofactor_fderiv_outer_vecMul _ g
theorem mooreCofactor_quaternionHessian_divergence
    {n s : ℕ} (e : Fin s → Q) {f : Rp.Dir.CoordinateSpace n s → ℝ}
    {x : Rp.Dir.CoordinateSpace n s} (hf : ContDiffAt ℝ 3 f x) (b : Fin n) :
    strongDivergence e
      (fun p => fderiv ℝ (fun y => Rp.Moore.mooreCofactor n (Rp.Dir.quaternionHessian e f y)) x
        (Rp.Dir.coordinateVector p)) b = 0 :=
  mooreCofactor_directionalHessian_divergence e Rp.Dir.coordinateVector hf b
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
noncomputable section
namespace Rp.Green
open Matrix Rp.Quat Rp.Dir Rp.Moore
open scoped Matrix.Norms.Elementwise
theorem quaternion_re_triple_cycle (p q r : Quaternion ℝ) :
    (p * (q * r)).re = (r * p * q).re := by
  rw [← mul_assoc, Rp.Moore.quaternion_re_mul_comm]
  rw [mul_assoc]
theorem realTrace_hessianMap_transpose {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    Rp.Moore.realTrace (A * Rp.Quat.hessianMap e H) =
      ∑ p, ∑ q, Rp.Quat.realCoefficients e A p q * H q p := by
  simp only [Rp.Moore.realTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply, Rp.Quat.hessianMap,
    Finset.mul_sum, mul_smul_comm, Rp.Moore.quaternion_re_sum, Quaternion.re_smul,
    Rp.Quat.realCoefficients, Fintype.sum_prod_type, quaternion_re_triple_cycle]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j, ∑ α, ∑ β, H (j, α) (i, β) * (star (e β) * A i j * e α).re) =
        ∑ j, ∑ β, ∑ α, H (j, α) (i, β) * (star (e β) * A i j * e α).re := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ β, ∑ j, ∑ α, H (j, α) (i, β) * (star (e β) * A i j * e α).re :=
      Finset.sum_comm
    _ = _ := by simp_rw [mul_comm]
theorem realTrace_hessianMap {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) (hH : H.IsSymm) :
    Rp.Moore.realTrace (A * Rp.Quat.hessianMap e H) =
      ∑ p, ∑ q, Rp.Quat.realCoefficients e A p q * H p q := by
  rw [realTrace_hessianMap_transpose]
  have he (p q : Fin n × Fin s) : H q p = H p q := congrFun (congrFun hH p) q
  simp_rw [he]
public def realCoefficientLinear {n s : ℕ} (e : Fin s → Quaternion ℝ) (p q : Fin n × Fin s) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] ℝ where
  toFun := fun A ↦ Rp.Quat.realCoefficients e A p q
  map_add' A B := by simp [Rp.Quat.realCoefficients, mul_add, add_mul]
  map_smul' c A := by simp [Rp.Quat.realCoefficients]
public def realCoefficientCLM {n s : ℕ} (e : Fin s → Quaternion ℝ) (p q : Fin n × Fin s) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] ℝ :=
  (realCoefficientLinear e p q).toContinuousLinearMap
end Rp.Green
end
end
section
noncomputable section
namespace Rp.Green
open Matrix _root_.MeasureTheory Rp.Quat Rp.Dir Rp.Moore
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
theorem fderiv_realCoefficient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n s : ℕ} (e : Fin s → Quaternion ℝ) (p q : Fin n × Fin s)
    {A : E → Matrix (Fin n) (Fin n) (Quaternion ℝ)} {x : E}
    (hA : DifferentiableAt ℝ A x) (v : E) :
    fderiv ℝ (fun y ↦ Rp.Quat.realCoefficients e (A y) p q) x v =
      Rp.Quat.realCoefficients e (fderiv ℝ A x v) p q := by
  have h := ((realCoefficientCLM e p q).hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  exact congrArg (fun L => L v) h
theorem contDiff_quaternionHessian_one {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : Rp.Dir.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ) :
    ContDiff ℝ 1 (Rp.Dir.quaternionHessian e ψ) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hH : ContDiff ℝ 1 (Rp.Dir.realHessian ψ) := by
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
theorem quaternionForm_smul_vector {n : ℕ} (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (r : ℝ) (g : Fin n → Quaternion ℝ) :
    quaternionForm C (r • g) = r ^ 2 • quaternionForm C g := by
  simp [quaternionForm, Pi.smul_apply, smul_smul, Finset.smul_sum, pow_two]
theorem fourSlot_unitSphere_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (sphere (0 : CoordinateSpace n 4) 1).Nonempty := by
  let i : Fin n × Fin 4 := (⟨0, by omega⟩, 0)
  refine ⟨coordinateVector i, ?_⟩
  simp [coordinateVector]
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
noncomputable section
namespace Rp.Ell
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
public def closedHalfBall (v : E) : Set E := {x | ‖x‖ ≤ 1 ∧ 0 ≤ inner ℝ v x}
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
end Rp.Ell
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
open Set Metric
open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
public def logPrincipalSymbol {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) : ℝ :=
  Rp.Moore.mooreDifferential n A (Rp.Quat.outer (Rp.Quat.gradientMap Rp.Quat.fourSlots v)) / Rp.Moore.mooreDet n A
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
open scoped Topology
noncomputable section
namespace Rp.Dir
theorem equicontinuous_of_uniform_holder
    {E Y ι : Type*} [PseudoMetricSpace E] [NormedAddCommGroup Y]
    {u : ι → E → Y} {α C : ℝ} (hα : 0 < α)
    (hu : ∀ i x y, ‖u i x - u i y‖ ≤ C * (dist x y) ^ α) : Equicontinuous u := by
  intro x₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  have ht : Tendsto (fun d : ℝ ↦ C * d ^ α) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using
      (show Continuous (fun d : ℝ ↦ C * d ^ α) from
        continuous_const.mul (Real.continuous_rpow_const hα.le)).tendsto 0
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp (ht (Iio_mem_nhds hε))
  refine ⟨δ, hδ, ?_⟩
  intro x hx i
  have hd : dist x₀ x ∈ ball (0 : ℝ) δ := by
    simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg,
      dist_comm x₀ x] using hx
  have hb : dist (u i x₀) (u i x) ≤ C * (dist x₀ x) ^ α := by
    simpa only [dist_eq_norm] using hu i x₀ x
  exact hb.trans_lt (hsmall hd)
theorem exists_uniform_limit_of_equicontinuous
    {E Y : Type*} [MetricSpace E] [CompactSpace E]
    [NormedAddCommGroup Y] [ProperSpace Y]
    (u : ℕ → E → Y) (hu : ∀ k, Continuous (u k))
    {M : ℝ}
    (hbound : ∀ k x, ‖u k x‖ ≤ M)
    (heq : Equicontinuous u) :
    ∃ v : E → Y, Continuous v ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun k ↦ u (φ k)) v atTop := by
  classical
  let f : ℕ → BoundedContinuousFunction E Y :=
    fun k ↦ BoundedContinuousFunction.mkOfCompact ⟨u k, hu k⟩
  have hrange : ∀ g : Set.range f, ∃ k, g.val = f k := fun g ↦
    let ⟨k, hk⟩ := g.property
    ⟨k, hk.symm⟩
  choose j hj using hrange
  have heq' : Equicontinuous ((↑) : Set.range f → E → Y) := by
    convert heq.comp j using 1
    funext g x
    change g.val x = u (j g) x
    rw [hj g]
    rfl
  have hc : IsCompact (closure (range f)) := BoundedContinuousFunction.arzela_ascoli
    (closedBall (0 : Y) M) (isCompact_closedBall _ _) (range f)
    (by
      intro g x hg
      obtain ⟨k, rfl⟩ := hg
      rw [mem_closedBall, dist_zero_right]
      exact hbound k x) heq'
  obtain ⟨v, _, φ, hφ, hlim⟩ := hc.tendsto_subseq (fun k ↦ subset_closure (mem_range_self k))
  refine ⟨v, v.continuous, φ, hφ, ?_⟩
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
end Rp.Dir
end
end
section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace Rp.Dir
theorem equicontinuous_pair {E Y Z ι : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] {f : ι → E → Y} {g : ι → E → Z}
    (hf : Equicontinuous f) (hg : Equicontinuous g) :
    Equicontinuous (fun i x ↦ (f i x, g i x)) := by
  intro x₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.equicontinuousAt_iff.mp (hf x₀) ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.equicontinuousAt_iff.mp (hg x₀) ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro x hx i
  exact max_lt (h₁ x (hx.trans_le (min_le_left _ _)) i)
    (h₂ x (hx.trans_le (min_le_right _ _)) i)
theorem exists_three_uniform_limits
    {E Y Z W : Type*} [MetricSpace E] [CompactSpace E]
    [NormedAddCommGroup Y] [ProperSpace Y] [NormedAddCommGroup Z] [ProperSpace Z]
    [NormedAddCommGroup W] [ProperSpace W]
    (f : ℕ → E → Y) (g : ℕ → E → Z) (h : ℕ → E → W)
    (hf : ∀ k, Continuous (f k)) (hg : ∀ k, Continuous (g k)) (hh : ∀ k, Continuous (h k))
    {A B C : ℝ} (hfB : ∀ k x, ‖f k x‖ ≤ A) (hgB : ∀ k x, ‖g k x‖ ≤ B)
    (hhB : ∀ k x, ‖h k x‖ ≤ C)
    (hfe : Equicontinuous f) (hge : Equicontinuous g) (hhe : Equicontinuous h) :
    ∃ (v : E → Y) (G : E → Z) (H : E → W),
      Continuous v ∧ Continuous G ∧ Continuous H ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun k ↦ f (φ k)) v atTop ∧
      TendstoUniformly (fun k ↦ g (φ k)) G atTop ∧
      TendstoUniformly (fun k ↦ h (φ k)) H atTop := by
  let jet : ℕ → E → Y × Z × W := fun k x ↦ (f k x, g k x, h k x)
  have hc (k) : Continuous (jet k) := (hf k).prodMk ((hg k).prodMk (hh k))
  have hb (k x) : ‖jet k x‖ ≤ max A (max B C) :=
    max_le_max (hfB k x) (max_le_max (hgB k x) (hhB k x))
  have he : Equicontinuous jet := equicontinuous_pair hfe (equicontinuous_pair hge hhe)
  obtain ⟨w, hw, φ, hφ, hlim⟩ := exists_uniform_limit_of_equicontinuous jet hc hb he
  refine ⟨fun x ↦ (w x).1, fun x ↦ (w x).2.1, fun x ↦ (w x).2.2,
    hw.fst, hw.snd.fst, hw.snd.snd, φ, hφ, ?_, ?_, ?_⟩
  · exact uniformContinuous_fst.comp_tendstoUniformly hlim
  · exact (uniformContinuous_fst.comp uniformContinuous_snd).comp_tendstoUniformly hlim
  · exact (uniformContinuous_snd.comp uniformContinuous_snd).comp_tendstoUniformly hlim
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
theorem isClosed_secondJetGraph {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (α : ℝ) :
    IsClosed (secondJetGraph (F := F) hΩK α : Set (SecondJetAmbient (F := F) K α)) := by
  exact ((isClosed_derivativeGraph (F := F) hΩ hΩK).preimage
    (valueGradientMap K α).continuous).inter
    ((isClosed_derivativeGraph (F := E →L[ℝ] F) hΩ hΩK).preimage
      (gradientHessianMap K α).continuous)
namespace C2Holder
variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
public def value (f : C2Holder (F := F) hΩK α) : K →ᵇ F := f.val.1
public def firstDerivative (f : C2Holder (F := F) hΩK α) : K →ᵇ (E →L[ℝ] F) := f.val.2.1
public def secondDerivative (f : C2Holder (F := F) hΩK α) : K →ᵇ (E →L[ℝ] E →L[ℝ] F) :=
  Rp.Hld.HolderMap.value f.val.2.2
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
public def firstDerivativeCLM : C2Holder (F := F) hΩK α →L[ℝ] (K →ᵇ (E →L[ℝ] F)) where
  toFun := C2Holder.firstDerivative
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_snd.fst.comp continuous_subtype_val
public def secondDerivativeCLM : C2Holder (F := F) hΩK α →L[ℝ] (K →ᵇ (E →L[ℝ] E →L[ℝ] F)) where
  toFun := C2Holder.secondDerivative
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := Rp.Hld.HolderMap.valueCLM.continuous.comp
    (continuous_snd.snd.comp continuous_subtype_val)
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
public abbrev LatticeHolderSpace (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Type _ :=
  ↥(latticeHolder (K := K) (α := α) e b)
namespace C2Holder
public def latticeDirichlet (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Submodule ℝ (C2Holder (F := ℝ) hΩK α) :=
  C2Holder.zeroTrace ⊓ (latticeBCF e b).comap C2Holder.valueCLM.toLinearMap
omit [Fintype ι] in
theorem isClosed_latticeDirichlet (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b : Set (C2Holder (F := ℝ) hΩK α)) :=
  C2Holder.isClosed_zeroTrace.inter ((isClosed_latticeBCF e b).preimage C2Holder.valueCLM.continuous)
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
open Set
noncomputable section
namespace Rp.Hld
variable {X : Type*} [MetricSpace X] {K : Set X}
public def holderInfExtension (f : K → ℝ) (H α : ℝ) (x : X) : ℝ :=
  ⨅ y : K, f y + H * dist x y ^ α
theorem holderInfExtension_bddBelow (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (x : X) :
    BddBelow (range fun y : K ↦ f y + H * dist x y ^ α) := by
  refine ⟨-B, ?_⟩
  rintro z ⟨y, rfl⟩
  exact (abs_le.mp (hf y)).1.trans (le_add_of_nonneg_right (by positivity))
theorem dist_rpow_triangle {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (x y z : X) :
    dist x z ^ α ≤ dist x y ^ α + dist y z ^ α := by
  exact (Real.rpow_le_rpow dist_nonneg (dist_triangle x y z) hα).trans
    (Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg hα hα1)
theorem holderInfExtension_eq [Nonempty K] (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (hα : 0 < α)
    (hh : ∀ y z : K, |f y - f z| ≤ H * dist (y : X) z ^ α) (y : K) :
    holderInfExtension f H α y = f y := by
  apply le_antisymm
  · have h := ciInf_le (holderInfExtension_bddBelow f (α := α) hf hH y) y
    simpa [holderInfExtension, Real.zero_rpow hα.ne'] using h
  · apply le_ciInf
    intro z
    have h := (le_abs_self (f y - f z)).trans (hh y z)
    linarith
theorem holderInfExtension_lower [Nonempty K] (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (x : X) :
    -B ≤ holderInfExtension f H α x := by
  apply le_ciInf
  intro y
  exact (abs_le.mp (hf y)).1.trans (le_add_of_nonneg_right (by positivity))
theorem holderInfExtension_one_sided [Nonempty K] (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (x y : X) : holderInfExtension f H α x ≤ holderInfExtension f H α y + H * dist x y ^ α := by
  have hb : holderInfExtension f H α x - H * dist x y ^ α ≤ holderInfExtension f H α y := by
    apply le_ciInf
    intro z
    have hbase := ciInf_le (holderInfExtension_bddBelow f (α := α) hf hH x) z
    have htri := mul_le_mul_of_nonneg_left (dist_rpow_triangle hα hα1 x y z) hH
    change holderInfExtension f H α x ≤ f z + H * dist x z ^ α at hbase
    nlinarith
  linarith
theorem holderInfExtension_holder [Nonempty K] (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (hα : 0 ≤ α) (hα1 : α ≤ 1) (x y : X) :
    |holderInfExtension f H α x - holderInfExtension f H α y| ≤ H * dist x y ^ α := by
  have hxy := holderInfExtension_one_sided f hf hH hα hα1 x y
  have hyx := holderInfExtension_one_sided f hf hH hα hα1 y x
  rw [dist_comm y x] at hyx
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem abs_min_const_sub_le (B a b : ℝ) : |min B a - min B b| ≤ |a - b| := by
  rcases le_total a B with ha | ha <;> rcases le_total b B with hb | hb
  · simp only [min_eq_right ha, min_eq_right hb, le_refl]
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (sub_nonpos.mpr ha),
      abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]
    linarith
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (sub_nonneg.mpr hb),
      abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]
    linarith
  · simp only [min_eq_left ha, min_eq_left hb, sub_self, abs_zero, abs_nonneg]
public def boundedHolderExtension (f : K → ℝ) (B H α : ℝ) (x : X) : ℝ :=
  min B (holderInfExtension f H α x)
theorem boundedHolderExtension_bound [Nonempty K] (f : K → ℝ) {B H α : ℝ}
    (hB : 0 ≤ B) (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (x : X) :
    |boundedHolderExtension f B H α x| ≤ B := by
  apply abs_le.mpr
  exact ⟨le_min (by linarith) (holderInfExtension_lower f hf hH x), min_le_left _ _⟩
theorem boundedHolderExtension_eq [Nonempty K] (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (hα : 0 < α)
    (hh : ∀ y z : K, |f y - f z| ≤ H * dist (y : X) z ^ α) (y : K) :
    boundedHolderExtension f B H α y = f y := by
  rw [boundedHolderExtension, holderInfExtension_eq f hf hH hα hh]
  exact min_eq_right (abs_le.mp (hf y)).2
theorem boundedHolderExtension_holder [Nonempty K] (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (hα : 0 ≤ α) (hα1 : α ≤ 1) (x y : X) :
    |boundedHolderExtension f B H α x - boundedHolderExtension f B H α y| ≤ H * dist x y ^ α :=
  (abs_min_const_sub_le B _ _).trans (holderInfExtension_holder f hf hH hα hα1 x y)
end Rp.Hld
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Rp.Hld
variable {X : Type*} [MetricSpace X] {K : Set X} [Nonempty K]
theorem continuous_boundedHolderExtension (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (hα : 0 < α) (hα1 : α ≤ 1) :
    Continuous (boundedHolderExtension f B H α) := by
  have he := Rp.Dir.equicontinuous_of_uniform_holder
    (u := fun _ : Unit ↦ boundedHolderExtension f B H α) (C := H) hα (fun _ x y ↦ ?_)
  · exact he.continuous ()
  · simpa only [Real.norm_eq_abs] using boundedHolderExtension_holder f hf hH hα.le hα1 x y
theorem exists_scalar_holder_extension {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (f : HolderMap K ℝ α) :
    ∃ g : HolderMap X ℝ α, ‖g‖ ≤ ‖f‖ ∧
      (∀ x : X, Rp.Hld.HolderMap.value g x =
        boundedHolderExtension (Rp.Hld.HolderMap.value f) ‖f‖ ‖f‖ α x) ∧
      (∀ y : K, Rp.Hld.HolderMap.value g y = Rp.Hld.HolderMap.value f y) := by
  have hf (y : K) : |Rp.Hld.HolderMap.value f y| ≤ ‖f‖ := by
    simpa only [Real.norm_eq_abs] using Rp.Hld.HolderMap.norm_value_le f y
  let u : X → ℝ := boundedHolderExtension (Rp.Hld.HolderMap.value f) ‖f‖ ‖f‖ α
  have hu : Continuous u := continuous_boundedHolderExtension _ hf (norm_nonneg f) hα hα1
  have hb (x : X) : ‖u x‖ ≤ ‖f‖ := by
    simpa only [Real.norm_eq_abs] using
      boundedHolderExtension_bound _ (norm_nonneg f) hf (norm_nonneg f) x
  let v : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup u hu ‖f‖ hb
  have hh (x y : X) : ‖v x - v y‖ ≤ ‖f‖ * dist x y ^ α := by
    simpa only [v, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Real.norm_eq_abs] using
      boundedHolderExtension_holder (Rp.Hld.HolderMap.value f) hf (norm_nonneg f) hα.le hα1 x y
  refine ⟨Rp.Hld.HolderMap.ofBounded hα.le v hh, ?_, fun _ ↦ rfl, ?_⟩
  · apply (Rp.Hld.HolderMap.norm_ofBounded_le hα.le v (norm_nonneg f) hh).trans
    apply max_le _ le_rfl
    exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hu (norm_nonneg f) hb
  · intro y
    apply boundedHolderExtension_eq (Rp.Hld.HolderMap.value f) hf (norm_nonneg f) hα
    intro a b
    simpa only [Real.norm_eq_abs, Subtype.dist_eq] using Rp.Hld.HolderMap.norm_sub_le f a b
end Rp.Hld
end
end
section
open Set
noncomputable section
namespace Rp.Hld
variable {X : Type*} [MetricSpace X] {K : Set X}
theorem holderInfExtension_isometry (f : K → ℝ) (H α : ℝ)
    (e : X ≃ᵢ X) (σ : K ≃ K) (hσ : ∀ y : K, (σ y : X) = e y)
    (hf : ∀ y : K, f (σ y) = f y) (x : X) :
    holderInfExtension f H α (e x) = holderInfExtension f H α x := by
  have ht (y : K) : f (σ y) + H * dist (e x) (σ y) ^ α = f y + H * dist x y ^ α := by
    rw [hf y, hσ y, e.dist_eq]
  change sInf (range (fun y : K ↦ f y + H * dist (e x) y ^ α)) =
    sInf (range (fun y : K ↦ f y + H * dist x y ^ α))
  congr 1
  ext z
  constructor
  · rintro ⟨y, hy⟩
    have ht' := ht (σ.symm y)
    rw [σ.apply_symm_apply] at ht'
    exact ⟨σ.symm y, ht'.symm.trans hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨σ y, (ht y).trans hy⟩
theorem boundedHolderExtension_isometry (f : K → ℝ) (B H α : ℝ)
    (e : X ≃ᵢ X) (σ : K ≃ K) (hσ : ∀ y : K, (σ y : X) = e y)
    (hf : ∀ y : K, f (σ y) = f y) (x : X) :
    boundedHolderExtension f B H α (e x) = boundedHolderExtension f B H α x := by
  unfold boundedHolderExtension
  rw [holderInfExtension_isometry f H α e σ hσ hf x]
end Rp.Hld
end
end
section
open Set Module
open scoped BoundedContinuousFunction
noncomputable section
namespace Rp.Hld
open Rp.Dir
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
omit [Fintype ι] in
theorem exists_periodic_scalar_holder_extension
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set E} [Nonempty K]
    (hK : Rp.Dir.LatticePeriodic e b (fun x ↦ x ∈ K))
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (f : HolderMap K ℝ α)
    (hf : Rp.Dir.LatticePeriodic e b (boundedZeroExtension (Rp.Hld.HolderMap.value f))) :
    ∃ g : HolderMap E ℝ α, ‖g‖ ≤ ‖f‖ ∧
      Rp.Dir.LatticePeriodic e b (Rp.Hld.HolderMap.value g) ∧
      (∀ y : K, Rp.Hld.HolderMap.value g y = Rp.Hld.HolderMap.value f y) := by
  obtain ⟨g, hgn, hg, hgf⟩ := exists_scalar_holder_extension hα hα1 f
  refine ⟨g, hgn, ?_, hgf⟩
  intro x l
  rw [Rp.Dir.lattice_translate_eq, hg, hg]
  let t : E := e.symm ((l : P), 0)
  have hmem (y : E) : t + y ∈ K ↔ y ∈ K := by
    apply Iff.of_eq
    simpa only [t, Rp.Dir.lattice_translate_eq] using hK y l
  let σ : K ≃ K :=
    { toFun := fun y ↦ ⟨t + y, (hmem y).mpr y.property⟩
      invFun := fun y ↦ ⟨-t + y, (hmem (-t + y)).mp (by simp)⟩
      left_inv := fun y ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by simp) }
  have hσ (y : K) : (σ y : E) = (IsometryEquiv.addLeft t) y := rfl
  have hfv (y : K) : Rp.Hld.HolderMap.value f (σ y) = Rp.Hld.HolderMap.value f y := by
    have hy := hf y l
    rw [Rp.Dir.lattice_translate_eq] at hy
    change boundedZeroExtension (Rp.Hld.HolderMap.value f) (t + y) =
      boundedZeroExtension (Rp.Hld.HolderMap.value f) y at hy
    rw [boundedZeroExtension_apply _ ((hmem y).mpr y.property),
      boundedZeroExtension_apply _ y.property] at hy
    exact hy
  exact boundedHolderExtension_isometry (Rp.Hld.HolderMap.value f) ‖f‖ ‖f‖ α
    (IsometryEquiv.addLeft t) σ hσ hfv x
end Rp.Hld
end
end
section
noncomputable section
open _root_.MeasureTheory
open scoped Convolution
namespace Rp.Sch
theorem fderiv_apply_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → E →L[ℝ] F) (x v w : E) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => g y v) x w = fderiv ℝ g x w v := by
  rw [fderiv_clm_apply hg (differentiableAt_const v)]
  simp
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
theorem smoothData_error {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) {H α : ℝ}
    (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) (x : EuclideanSpace ℝ (Fin m)) :
    |smoothData φ f x - f x| ≤ H * φ.rOut ^ α := by
  have h := φ.dist_normed_convolution_le (μ := volume) hf.aestronglyMeasurable
    (x₀ := x) (ε := H * φ.rOut ^ α) (fun y hy => ?_)
  · simpa only [smoothData, scalarConvolution, convolution_def, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, dist_eq_norm, Real.norm_eq_abs] using h
  · rw [dist_eq_norm, Real.norm_eq_abs]
    exact (hh y x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (by simpa only [mem_ball, dist_eq_norm] using hy.le) hα) hH)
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
end Rp.Sch
end
end
section
open Set Filter _root_.MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace Rp.Dir
open Rp.Sch Rp.Hld
theorem smoothData_uniform_bound {m : ℕ}
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) {B : ℝ} (hf : ∀ x, |f x| ≤ B)
    (x : EuclideanSpace ℝ (Fin m)) : |Rp.Sch.smoothData φ f x| ≤ B := by
  rw [← Real.norm_eq_abs]
  change ‖∫ y, φ.normed volume y * f (x - y)‖ ≤ B
  have h := norm_integral_le_of_norm_le (φ.integrable_normed.mul_const B)
    (Eventually.of_forall fun y ↦ show ‖φ.normed volume y * f (x - y)‖ ≤ φ.normed volume y * B from by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed y), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hf _) (φ.nonneg_normed y))
  simpa only [integral_mul_const, φ.integral_normed, one_mul] using h
theorem smoothData_tendstoUniformly {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) {H α : ℝ}
    (hH : 0 ≤ H) (hα : 0 < α)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    TendstoUniformly (fun j ↦ Rp.Sch.smoothData (Rp.Sch.standardMollifier m j) f) f atTop := by
  have ht : Tendsto (fun j ↦ H * (Rp.Sch.standardMollifier m j).rOut ^ α) atTop (𝓝 0) := by
    simpa using ((Rp.Sch.standardMollifier_radius_tendsto m).rpow_const_nhds_zero hα).const_mul H
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [ht (Iio_mem_nhds hε)] with j hj
  intro x
  have hlt := (Rp.Sch.smoothData_error (Rp.Sch.standardMollifier m j) f hf hH hα.le hh x).trans_lt hj
  simpa only [Real.dist_eq, abs_sub_comm] using hlt
variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
omit [Fintype ι] in
theorem smoothData_latticePeriodic
    (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : LatticePeriodic e b f) :
    LatticePeriodic e b (Rp.Sch.smoothData φ f) := by
  intro x l
  rw [lattice_translate_eq]
  change (∫ y, φ.normed volume y * f (e.symm ((l : P), 0) + x - y)) =
    ∫ y, φ.normed volume y * f (x - y)
  apply integral_congr_ae
  filter_upwards with y
  have h := hf (x - y) l
  rw [lattice_translate_eq] at h
  rw [add_sub_assoc, h]
end Rp.Dir
end
end
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff Convolution
noncomputable section
namespace Rp.Coef
open Rp.Sch Rp.Hld
variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
public def smoothField (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) : EuclideanSpace ℝ (Fin m) → F :=
  (φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
omit [CompleteSpace F] in
theorem smoothField_eq_integral (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (x : EuclideanSpace ℝ (Fin m)) :
    smoothField φ f x = ∫ y, φ.normed volume y • f (x-y) := rfl
omit [CompleteSpace F] in
theorem integrable_smoothField (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : Continuous f) (x : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun y ↦ φ.normed volume y • f (x-y)) :=
  φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.continuous_normed hf.locallyIntegrable x
omit [CompleteSpace F] in
theorem contDiff_smoothField (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : Continuous f) :
    ContDiff ℝ ∞ (smoothField φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.contDiff_normed hf.locallyIntegrable
end Rp.Coef
end
end
section
open Set Filter _root_.MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace Rp.Coef
open Rp.Sch Rp.Hld Rp.Dir
variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
omit [CompleteSpace F] in
theorem smoothField_periodic
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (v : EuclideanSpace ℝ (Fin m))
    (hf : ∀ x, f (x+v)=f x) : ∀ x, smoothField φ f (x+v)=smoothField φ f x := by
  intro x
  simp only [smoothField_eq_integral]
  apply integral_congr_ae
  filter_upwards with y
  rw [show x+v-y=(x-y)+v by abel,hf]
omit [CompleteSpace F] in
theorem smoothField_latticePeriodic
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : Rp.Dir.LatticePeriodic e b f) :
    Rp.Dir.LatticePeriodic e b (smoothField φ f) := by
  intro x l
  rw [Rp.Dir.lattice_translate_eq]
  rw [add_comm]
  apply smoothField_periodic φ f
  intro y
  have h := hf y l
  rw [Rp.Dir.lattice_translate_eq] at h
  simpa only [add_comm] using h
end Rp.Coef
end
end
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Rp.Coef
variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
omit [CompleteSpace F] in
theorem hasFDerivAt_smoothField
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : ContDiff ℝ 1 f)
    (x₀ : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (smoothField φ f) (smoothField φ (fderiv ℝ f) x₀) x₀ := by
  have hDf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨C,hC⟩ := (isCompact_closedBall x₀ (φ.rOut+1)).exists_bound_of_continuousOn hDf.continuousOn
  change HasFDerivAt (fun x ↦ ∫ y, φ.normed volume y • f (x-y))
    (∫ y, φ.normed volume y • fderiv ℝ f (x₀-y)) x₀
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds x₀ zero_lt_one)
  · exact Eventually.of_forall fun x ↦
      (φ.continuous_normed.smul (hf.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · exact integrable_smoothField φ f hf.continuous x₀
  · exact (φ.continuous_normed.smul (hDf.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro y x hx
    change ‖φ.normed volume y • fderiv ℝ f (x-y)‖ ≤ φ.normed volume y*C
    by_cases hy : φ.normed volume y = 0
    · simp [hy]
    · have hyball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) φ.rOut := by
        rw [←φ.support_normed_eq (μ := volume)]
        exact hy
      have hyNorm : ‖y‖ < φ.rOut := by simpa only [Metric.mem_ball,dist_zero_right] using hyball
      have hxDist : dist x x₀ < 1 := hx
      have hxy : x-y ∈ Metric.closedBall x₀ (φ.rOut+1) := by
        rw [Metric.mem_closedBall,dist_eq_norm]
        calc
          ‖x-y-x₀‖ = ‖(x-x₀)-y‖ := by congr 1; abel
          _ ≤ ‖x-x₀‖+‖y‖ := norm_sub_le _ _
          _ ≤ φ.rOut+1 := by rw [←dist_eq_norm]; linarith
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed y)]
      exact mul_le_mul_of_nonneg_left (hC (x-y) hxy) (φ.nonneg_normed y)
  · exact φ.integrable_normed.mul_const C
  · apply Eventually.of_forall
    intro y x _
    have hd : HasFDerivAt (fun x ↦ f (x-y)) (fderiv ℝ f (x-y)) x := by
      simpa using! (hf.differentiable one_ne_zero (x-y)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const y)
    exact hd.const_smul (φ.normed volume y)
omit [CompleteSpace F] in
theorem fderiv_smoothField
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : ContDiff ℝ 1 f) :
    fderiv ℝ (smoothField φ f) = smoothField φ (fderiv ℝ f) := by
  funext x
  exact (hasFDerivAt_smoothField φ f hf x).fderiv
omit [CompleteSpace F] in
theorem second_fderiv_smoothField
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : ContDiff ℝ 2 f) :
    fderiv ℝ (fderiv ℝ (smoothField φ f)) = smoothField φ (fderiv ℝ (fderiv ℝ f)) := by
  rw [fderiv_smoothField φ f (hf.of_le (by norm_num))]
  exact fderiv_smoothField φ _ (hf.fderiv_right (by norm_num))
end Rp.Coef
end
end
section
open Set Filter _root_.MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace Rp.Coef
open Rp.Sch
variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
theorem smoothField_tendstoLocallyUniformly
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : Continuous f) :
    TendstoLocallyUniformly (fun j ↦ smoothField (Rp.Sch.standardMollifier m j) f) f atTop := by
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε hε x
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) (ε/4) (by positivity)
  refine ⟨ball x (δ/2),ball_mem_nhds x (half_pos hδ),?_⟩
  filter_upwards [(Rp.Sch.standardMollifier_radius_tendsto m) (Iio_mem_nhds (half_pos hδ))] with j hj
  change (Rp.Sch.standardMollifier m j).rOut < δ/2 at hj
  intro z hz
  have hz' : dist z x < δ/2 := hz
  have hzx : dist z x < δ := lt_trans hz' (half_lt_self hδ)
  have hc := (Rp.Sch.standardMollifier m j).dist_normed_convolution_le (μ := volume)
    hf.aestronglyMeasurable (x₀ := z) (ε := ε/2) (fun y hy ↦ ?_)
  · change dist (f z) (smoothField (Rp.Sch.standardMollifier m j) f z) < ε
    have hc' : dist (f z) (smoothField (Rp.Sch.standardMollifier m j) f z) ≤ ε/2 := by
      simpa only [smoothField,dist_comm] using hc
    exact hc'.trans_lt (half_lt_self hε)
  · have hy' : dist y z < (Rp.Sch.standardMollifier m j).rOut := hy
    have hyx : dist y x < δ := by
      calc
        dist y x ≤ dist y z+dist z x := dist_triangle _ _ _
        _ < δ := by linarith
    calc
      dist (f y) (f z) ≤ dist (f y) (f x)+dist (f x) (f z) := dist_triangle _ _ _
      _ ≤ ε/2 := by
        have h1 := hclose hyx
        have h2 := hclose hzx
        rw [dist_comm (f x) (f z)]
        linarith
theorem smoothField_tendstoUniformlyOn_compact
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : Continuous f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) :
    TendstoUniformlyOn (fun j ↦ smoothField (Rp.Sch.standardMollifier m j) f) f atTop K :=
  (tendstoLocallyUniformly_iff_forall_isCompact.mp (smoothField_tendstoLocallyUniformly f hf)) K hK
theorem smoothField_two_jet_tendstoUniformlyOn_compact
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : ContDiff ℝ 2 f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) :
    TendstoUniformlyOn (fun j ↦ smoothField (Rp.Sch.standardMollifier m j) f) f atTop K ∧
    TendstoUniformlyOn (fun j ↦ fderiv ℝ (smoothField (Rp.Sch.standardMollifier m j) f))
      (fderiv ℝ f) atTop K ∧
    TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (smoothField (Rp.Sch.standardMollifier m j) f)))
      (fderiv ℝ (fderiv ℝ f)) atTop K := by
  let : CompleteSpace (EuclideanSpace ℝ (Fin m) →L[ℝ] F) := inferInstance
  let : CompleteSpace (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] F) := inferInstance
  refine ⟨smoothField_tendstoUniformlyOn_compact f hf.continuous hK,?_,?_⟩
  · simp_rw [fderiv_smoothField _ f (hf.of_le (by norm_num))]
    exact smoothField_tendstoUniformlyOn_compact _ (hf.continuous_fderiv (by norm_num)) hK
  · simp_rw [second_fderiv_smoothField _ f hf]
    exact smoothField_tendstoUniformlyOn_compact _
      ((hf.fderiv_right (by norm_num : (1 : ℕ∞ω)+1 ≤ 2)).continuous_fderiv one_ne_zero) hK
end Rp.Coef
end
end
section
open Set Filter _root_.MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace Rp.Coef
open Rp.Sch
variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
theorem standardMollifier_radius_le_one (j : ℕ) :
    (Rp.Sch.standardMollifier m j).rOut ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)
omit [CompleteSpace F] in
theorem smoothField_bound_on_ball
    (f : EuclideanSpace ℝ (Fin m) → F) {R B : ℝ}
    (hf : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) (R+1), ‖f x‖ ≤ B)
    (j : ℕ) {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ closedBall 0 R) :
    ‖smoothField (Rp.Sch.standardMollifier m j) f x‖ ≤ B := by
  let φ := Rp.Sch.standardMollifier m j
  rw [smoothField_eq_integral]
  have h := norm_integral_le_of_norm_le (φ.integrable_normed.mul_const B)
    (Eventually.of_forall fun y ↦ show ‖φ.normed volume y • f (x-y)‖ ≤ φ.normed volume y*B from by
      by_cases hy : φ.normed volume y=0
      · simp [hy]
      · have hys : y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) φ.rOut := by
          rw [←φ.support_normed_eq (μ := volume)]; exact hy
        have hyN : ‖y‖ ≤ 1 := by
          have hy' : ‖y‖ < φ.rOut := by simpa only [mem_ball,dist_zero_right] using hys
          exact hy'.le.trans (standardMollifier_radius_le_one j)
        have hxN : ‖x‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using hx
        have hxy : x-y ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) (R+1) := by
          simpa only [mem_closedBall,dist_zero_right] using
            (norm_sub_le x y).trans (add_le_add hxN hyN)
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed y)]
        exact mul_le_mul_of_nonneg_left (hf (x-y) hxy) (φ.nonneg_normed y))
  simpa only [integral_mul_const,φ.integral_normed,one_mul] using h
omit [CompleteSpace F] in
theorem smoothField_uniform_bound_on_compact
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : Continuous f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, x ∈ K → ‖smoothField (Rp.Sch.standardMollifier m j) f x‖ ≤ B := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) (R+1)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro j x hx
  apply (smoothField_bound_on_ball f hB j ?_).trans (le_max_left _ _)
  simpa only [mem_closedBall,dist_zero_right,id_eq] using hR x hx
omit [CompleteSpace F] in
theorem smoothField_uniform_derivative_bound_on_compact
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : ContDiff ℝ 1 f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, x ∈ K → ‖fderiv ℝ (smoothField (Rp.Sch.standardMollifier m j) f) x‖ ≤ B := by
  simp_rw [fderiv_smoothField _ f hf]
  exact smoothField_uniform_bound_on_compact _ (hf.continuous_fderiv one_ne_zero) hK
omit [CompleteSpace F] in
theorem smoothField_uniform_lipschitz_on_compact
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : ContDiff ℝ 1 f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, x ∈ K → ∀ y, y ∈ K →
      ‖smoothField (Rp.Sch.standardMollifier m j) f x-smoothField (Rp.Sch.standardMollifier m j) f y‖ ≤ B*‖x-y‖ := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  have hsub : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin m)) R := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right,id_eq] using hR x hx
  obtain ⟨B,hB,hDf⟩ := smoothField_uniform_derivative_bound_on_compact f hf
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R)
  refine ⟨B,hB,?_⟩
  intro j x hx y hy
  exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (contDiff_smoothField _ f hf.continuous).differentiable (by simp) z)
    (fun z hz ↦ hDf j z hz) (hsub hy) (hsub hx)
omit [CompleteSpace F] in
theorem smoothField_uniform_holder_on_compact
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : ContDiff ℝ 1 f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, x ∈ K → ∀ y, y ∈ K →
      ‖smoothField (Rp.Sch.standardMollifier m j) f x-smoothField (Rp.Sch.standardMollifier m j) f y‖ ≤ B*‖x-y‖^α := by
  obtain ⟨U,hU,hu⟩ := smoothField_uniform_bound_on_compact f hf.continuous hK
  obtain ⟨L,hL,hl⟩ := smoothField_uniform_lipschitz_on_compact f hf hK
  refine ⟨L+2*U,by positivity,?_⟩
  intro j x hx y hy
  by_cases hd : ‖x-y‖ ≤ 1
  · have hp := Real.self_le_rpow_of_le_one (norm_nonneg (x-y)) hd hα1
    exact (hl j x hx y hy).trans ((mul_le_mul_of_nonneg_left hp hL).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)))
  · have hp : 1 ≤ ‖x-y‖^α := Real.one_le_rpow (le_of_not_ge hd) hα
    have hb : ‖smoothField (Rp.Sch.standardMollifier m j) f x-smoothField (Rp.Sch.standardMollifier m j) f y‖ ≤ 2*U :=
      (norm_sub_le _ _).trans (by linarith [hu j x hx,hu j y hy])
    calc
      _ ≤ 2*U := hb
      _ ≤ 2*U*‖x-y‖^α := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
end Rp.Coef
end
end
section
open Set Filter _root_.MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace Rp.Coef
open Rp.Sch Rp.Dir
variable {m : ℕ}
theorem smoothField_uniform_two_jet_bounds
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 3 f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ B : ℝ, 0 < B ∧
      (∀ j x, x ∈ K → ‖smoothField (Rp.Sch.standardMollifier m j) f x‖ ≤ B) ∧
      (∀ j x, x ∈ K → ‖fderiv ℝ (smoothField (Rp.Sch.standardMollifier m j) f) x‖ ≤ B) ∧
      (∀ j x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (smoothField (Rp.Sch.standardMollifier m j) f)) x‖ ≤ B) ∧
      (∀ j x, x ∈ K → ∀ y, y ∈ K →
        ‖fderiv ℝ (fderiv ℝ (smoothField (Rp.Sch.standardMollifier m j) f)) x-
          fderiv ℝ (fderiv ℝ (smoothField (Rp.Sch.standardMollifier m j) f)) y‖ ≤ B*dist x y^α) := by
  let : CompleteSpace (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
  let : CompleteSpace (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hd1 : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) := hd1.fderiv_right (by norm_num)
  obtain ⟨B₀,hB₀,h₀⟩ := smoothField_uniform_bound_on_compact f hf.continuous hK
  obtain ⟨B₁,hB₁,h₁⟩ := smoothField_uniform_derivative_bound_on_compact f hf1 hK
  obtain ⟨B₂,hB₂,h₂⟩ := smoothField_uniform_bound_on_compact _ hd2.continuous hK
  obtain ⟨H,hH,hholder⟩ := smoothField_uniform_holder_on_compact _ hd2 hK hα hα1
  let B := B₀+B₁+B₂+H+1
  have h₀B : B₀ ≤ B := by dsimp [B]; linarith
  have h₁B : B₁ ≤ B := by dsimp [B]; linarith
  have h₂B : B₂ ≤ B := by dsimp [B]; linarith
  have hHB : H ≤ B := by dsimp [B]; linarith
  refine ⟨B,by dsimp [B]; positivity,
    fun j x hx ↦ (h₀ j x hx).trans h₀B,fun j x hx ↦ (h₁ j x hx).trans h₁B,?_,?_⟩
  · intro j x hx
    rw [second_fderiv_smoothField _ f hf2]
    exact (h₂ j x hx).trans h₂B
  · intro j x hx y hy
    rw [second_fderiv_smoothField _ f hf2]
    simpa only [dist_eq_norm] using (hholder j x hx y hy).trans
      (mul_le_mul_of_nonneg_right hHB (Real.rpow_nonneg (norm_nonneg _) _))
theorem exists_periodic_smooth_potential_approximation
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 3 f)
    (hfp : Rp.Dir.LatticePeriodic e b f) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ u : ℕ → EuclideanSpace ℝ (Fin m) → ℝ,
      (∀ j, ContDiff ℝ ∞ (u j)) ∧ (∀ j, Rp.Dir.LatticePeriodic e b (u j)) ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin m)), IsCompact K →
        TendstoUniformlyOn u f atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (u j)) (fderiv ℝ f) atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (u j))) (fderiv ℝ (fderiv ℝ f)) atTop K ∧
        ∃ B : ℝ, 0 < B ∧
          (∀ j x, x ∈ K → ‖u j x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (u j) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (u j)) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖fderiv ℝ (fderiv ℝ (u j)) x-fderiv ℝ (fderiv ℝ (u j)) y‖ ≤ B*dist x y^α) := by
  refine ⟨fun j ↦ smoothField (Rp.Sch.standardMollifier m j) f,
    fun j ↦ contDiff_smoothField _ f hf.continuous,
    fun j ↦ smoothField_latticePeriodic e b _ f hfp,?_⟩
  intro K hK
  obtain ⟨h₀,h₁,h₂⟩ := smoothField_two_jet_tendstoUniformlyOn_compact f (hf.of_le (by norm_num)) hK
  exact ⟨h₀,h₁,h₂,smoothField_uniform_two_jet_bounds f hf hK hα hα1⟩
end Rp.Coef
end
end
section
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Rp.Coef
variable {X F G : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
theorem smooth_composition_uniform_holder
    (Φ : F → G) (hΦ : ContDiff ℝ 1 Φ)
    (u : ℕ → X → F) (f : X → F) {K : Set X}
    (hc : TendstoUniformlyOn u f atTop K)
    {R H α : ℝ} (_ : 0 ≤ R) (hH : 0 ≤ H)
    (hu : ∀ j x, x ∈ K → ‖u j x‖ ≤ R)
    (hf : ∀ x, x ∈ K → ‖f x‖ ≤ R)
    (hh : ∀ j x, x ∈ K → ∀ y, y ∈ K →
      ‖u j x-u j y‖ ≤ H*dist x y^α) :
    TendstoUniformlyOn (fun j x ↦ Φ (u j x)) (fun x ↦ Φ (f x)) atTop K ∧
    ∃ C : ℝ, 0 < C ∧
      (∀ j x, x ∈ K → ‖Φ (u j x)‖ ≤ C) ∧
      (∀ j x, x ∈ K → ∀ y, y ∈ K →
        ‖Φ (u j x)-Φ (u j y)‖ ≤ C*dist x y^α) := by
  obtain ⟨L,hL⟩ := hΦ.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : F) R) (isCompact_closedBall (0 : F) R)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : F) R).exists_bound_of_continuousOn
    hΦ.continuous.continuousOn
  have hu' j x (hx : x ∈ K) : u j x ∈ closedBall (0 : F) R := by
    simpa only [mem_closedBall,dist_zero_right] using hu j x hx
  have hf' x (hx : x ∈ K) : f x ∈ closedBall (0 : F) R := by
    simpa only [mem_closedBall,dist_zero_right] using hf x hx
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hLp : 0 < (L : ℝ)+1 := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc
      (ε/((L : ℝ)+1)) (div_pos hε hLp)] with j hj
    intro x hx
    have h := hL.dist_le_mul _ (hf' x hx) _ (hu' j x hx)
    have hbound : (L : ℝ)*dist (f x) (u j x) < ε := by
      calc
        (L : ℝ)*dist (f x) (u j x) ≤ ((L : ℝ)+1)*dist (f x) (u j x) :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < ((L : ℝ)+1)*(ε/((L : ℝ)+1)) :=
          mul_lt_mul_of_pos_left (hj x hx) hLp
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hLp)
    exact h.trans_lt hbound
  · refine ⟨max M 0+(L : ℝ)*H+1,by positivity,?_,?_⟩
    · intro j x hx
      exact (hM _ (hu' j x hx)).trans (by nlinarith [le_max_left M 0,L.coe_nonneg])
    · intro j x hx y hy
      have h := hL.dist_le_mul _ (hu' j x hx) _ (hu' j y hy)
      rw [dist_eq_norm,dist_eq_norm] at h
      refine h.trans ((mul_le_mul_of_nonneg_left (hh j x hx y hy) L.coe_nonneg).trans ?_)
      have hLH : (L : ℝ)*H ≤ max M 0+(L : ℝ)*H+1 := by nlinarith [le_max_right M 0]
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right hLH (Real.rpow_nonneg dist_nonneg α)
end Rp.Coef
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
open Set Filter Metric Module InnerProductSpace
open scoped Topology ContDiff
noncomputable section
namespace Rp.Coef
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
theorem elliptic_lower_bound_of_norm_sub_le
    (A B : H →L[ℝ] H) {lam ε : ℝ}
    (hA : ∀ v, lam*‖v‖^2 ≤ inner ℝ v (A v)) (hAB : ‖A-B‖ ≤ ε) (v : H) :
    (lam-ε)*‖v‖^2 ≤ inner ℝ v (B v) := by
  have hi : inner ℝ v (A v)-inner ℝ v (B v) ≤ ε*‖v‖^2 := by
    calc
      inner ℝ v (A v)-inner ℝ v (B v) = inner ℝ v ((A-B) v) := by
        simp only [sub_apply,inner_sub_right]
      _ ≤ |inner ℝ v ((A-B) v)| := le_abs_self _
      _ ≤ ‖v‖*‖(A-B) v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖*(‖A-B‖*‖v‖) := mul_le_mul_of_nonneg_left ((A-B).le_opNorm v) (norm_nonneg _)
      _ ≤ ‖v‖*(ε*‖v‖) := by gcongr
      _ = ε*‖v‖^2 := by ring
  nlinarith [hA v]
omit [NormedSpace ℝ E] [ProperSpace E] in
theorem compact_elliptic_neighborhood
    (A : E → H →L[ℝ] H) (hA : Continuous A)
    (a : ℕ → E → H →L[ℝ] H) {K : Set E} (_ : IsCompact K)
    (hc : TendstoUniformlyOn a A atTop (cthickening 1 K))
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ K, ∀ v, lam*‖v‖^2 ≤ inner ℝ v (A x v)) :
    ∃ O : Set E, IsOpen O ∧ K ⊆ O ∧ O ⊆ cthickening 1 K ∧
      ∃ N : ℕ, ∀ j, N ≤ j → ∀ x ∈ O, ∀ v,
        (lam/2)*‖v‖^2 ≤ inner ℝ v (a j x v) := by
  let O : Set E := ⋃ x : K, ball (x : E) 1 ∩ A ⁻¹' ball (A x) (lam/4)
  have ho : IsOpen O := isOpen_iUnion (fun x ↦ isOpen_ball.inter (hA.isOpen_preimage _ isOpen_ball))
  have hKO : K ⊆ O := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,⟨by simp,by simpa using (by linarith : (0 : ℝ) < lam/4)⟩⟩
  have hOT : O ⊆ cthickening 1 K := by
    intro x hx
    obtain ⟨y,hy,_⟩ := mem_iUnion.mp hx
    exact ((closedBall_subset_cthickening_singleton _ _).trans
      (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr y.property))) (ball_subset_closedBall hy)
  have hc' := Metric.tendstoUniformlyOn_iff.mp hc (lam/4) (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hc'
  refine ⟨O,ho,hKO,hOT,N,?_⟩
  intro j hj x hx v
  obtain ⟨y,hy,hyA⟩ := mem_iUnion.mp hx
  have hxy : ‖A y-a j x‖ ≤ lam/2 := by
    have h₁ : ‖A y-A x‖ < lam/4 := by
      simpa only [mem_preimage,mem_ball,dist_eq_norm,norm_sub_rev] using hyA
    have h₂ : ‖A x-a j x‖ < lam/4 := by
      simpa only [dist_eq_norm] using hN j hj x (hOT hx)
    exact (norm_sub_le_norm_sub_add_norm_sub (A y) (A x) (a j x)).trans (by linarith)
  have h := elliptic_lower_bound_of_norm_sub_le (A y) (a j x) (hell y y.property) hxy v
  convert h using 1 ; ring
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
open Rp.Dir
omit [ProperSpace E] in
theorem periodic_elliptic_neighborhood
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (A : E → H →L[ℝ] H) (hA : Continuous A)
    (a : ℕ → E → H →L[ℝ] H) (hap : ∀ j, Rp.Dir.LatticePeriodic e b (a j))
    {K D : Set E} (hK : IsCompact K)
    (hrep : ∀ x ∈ D, Rp.Dir.latticeRepresentative e b x ∈ K)
    (hc : TendstoUniformlyOn a A atTop (cthickening 1 K))
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ K, ∀ v, lam*‖v‖^2 ≤ inner ℝ v (A x v)) :
    ∃ O : Set E, IsOpen O ∧ D ⊆ O ∧
      ∃ N : ℕ, ∀ j, N ≤ j → ∀ x ∈ O, ∀ v,
        (lam/2)*‖v‖^2 ≤ inner ℝ v (a j x v) := by
  obtain ⟨W,hW,hKW,_,N,hN⟩ := compact_elliptic_neighborhood A hA a hK hc hlam hell
  let O : Set E := ⋃ l : Submodule.span ℤ (range b), (fun x ↦ e.symm ((l : P),0)+x) ⁻¹' W
  have ho : IsOpen O := isOpen_iUnion (fun l ↦ hW.preimage (continuous_const.add continuous_id))
  refine ⟨O,ho,?_,N,?_⟩
  · intro x hx
    let l : Submodule.span ℤ (range b) := -ZSpan.floor b (e x).1
    apply mem_iUnion.mpr
    refine ⟨l,?_⟩
    change e.symm ((l : P),0)+x ∈ W
    have heq : e.symm ((l : P),0)+x = Rp.Dir.latticeRepresentative e b x := by
      rw [← Rp.Dir.lattice_translate_eq]
      simp only [l,Rp.Dir.latticeRepresentative,ZSpan.fract_apply,Submodule.coe_neg,sub_eq_add_neg]
    rw [heq]
    exact hKW (hrep x hx)
  · intro j hj x hx v
    obtain ⟨l,hl⟩ := mem_iUnion.mp hx
    have h := hN j hj (e.symm ((l : P),0)+x) hl v
    have hp := hap j x l
    rw [Rp.Dir.lattice_translate_eq] at hp
    rwa [hp] at h
end Rp.Coef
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
theorem tendstoUniformlyOn_nat_add {X Y : Type*} [PseudoMetricSpace Y]
    {u : ℕ → X → Y} {f : X → Y} {S : Set X}
    (h : TendstoUniformlyOn u f atTop S) (N : ℕ) :
    TendstoUniformlyOn (fun j ↦ u (N+j)) f atTop S := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp h ε hε)
  exact eventually_atTop.2 ⟨M,fun j hj ↦ hM (N+j) (by omega)⟩
omit [ProperSpace E] in
theorem periodic_tendstoUniformlyOn_sublevel
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : Rp.Dir.LatticePeriodic e b r) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : ℕ → E → F) (f : E → F)
    (hu : ∀ j, Rp.Dir.LatticePeriodic e b (u j)) (hf : Rp.Dir.LatticePeriodic e b f)
    (hc : TendstoUniformlyOn u f atTop (Rp.Dir.latticeSublevelCell e b K r)) :
    TendstoUniformlyOn u f atTop {x | r x ≤ 0} := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc ε hε] with j hj
  intro x hx
  have h := hj (Rp.Dir.latticeRepresentative e b x)
    (Rp.Dir.latticeRepresentative_mem_sublevelCell e b hr hbounded hx)
  rwa [hf.representative,(hu j).representative] at h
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
theorem exists_periodic_dirichlet_C2Holder_jet
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (u : E → ℝ) (hu : ContDiff ℝ 3 u) (hup : LatticePeriodic e b u)
    (hu0 : ∀ x, r x = 0 → u x = 0)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : Rp.Hld.C2Holder (F := ℝ) hΩD α, ∃ C : ℝ, 0 < C ∧ ‖v‖ ≤ C ∧
      (∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.value v x = u x) ∧
      (∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.firstDerivative v x = fderiv ℝ u x) ∧
      (∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x) ∧
      v ∈ Rp.Hld.C2Holder.latticeDirichlet e b := by
  obtain ⟨v,C,hC,hv,hv₀,hv₁,hv₂,hvp⟩ := exists_periodic_C2Holder_jet e b hK hr hrp hbounded
    (hΩD := hΩD) u hu hup hα hα1
  refine ⟨v,C,hC,hv,hv₀,hv₁,hv₂,?_,hvp⟩
  intro x hx
  rw [hv₀]
  exact hu0 x (le_antisymm x.property (not_lt.mp hx))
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
open Set Module
open scoped Topology ContDiff
noncomputable section
namespace Rp.Dir
variable {E F P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
omit [Fintype ι] in
theorem LatticePeriodic.comp_domain_equiv {W : Type*}
    {e : F ≃L[ℝ] P × V} {b : Basis ι ℝ P} {f : F → W}
    (hf : LatticePeriodic e b f) (L : E ≃L[ℝ] F) :
    LatticePeriodic (L.trans e) b (f ∘ L) := by
  intro x l
  simpa [Function.comp_def] using hf (L x) l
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
theorem sublevel_transverse_bound_comp_equiv
    (L : E ≃L[ℝ] F) (e : F ≃L[ℝ] P × V)
    {K : Set V} {r : F → ℝ}
    (hbound : ∀ x, r x ≤ 0 → (e x).2 ∈ K) :
    ∀ x, (r ∘ L) x ≤ 0 → ((L.trans e) x).2 ∈ K := by
  intro x hx
  exact hbound (L x) hx
omit [Fintype ι] in
theorem fourSlot_schauder_geometry {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hbound : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    ContDiff ℝ 3 (r ∘ (flattenFourSlots n).symm) ∧
    LatticePeriodic ((flattenFourSlots n).symm.toContinuousLinearEquiv.trans e) b
      (r ∘ (flattenFourSlots n).symm) ∧
    (∀ x, (r ∘ (flattenFourSlots n).symm) x ≤ 0 →
      (((flattenFourSlots n).symm.toContinuousLinearEquiv.trans e) x).2 ∈ K) ∧
    (∀ x, (r ∘ (flattenFourSlots n).symm) x = 0 →
      fderiv ℝ (r ∘ (flattenFourSlots n).symm) x ≠ 0) := by
  refine ⟨hr.comp (flattenFourSlots n).symm.contDiff,
    hrp.comp_domain_equiv (flattenFourSlots n).symm.toContinuousLinearEquiv,
    sublevel_transverse_bound_comp_equiv (flattenFourSlots n).symm.toContinuousLinearEquiv e hbound, ?_⟩
  exact regular_level_comp_equiv (flattenFourSlots n).symm.toContinuousLinearEquiv
    (hr.differentiable (by norm_num)) hreg
end Rp.Dir
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Rp.Hld
theorem half_holder_bound {X F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] (f : X → F) {α A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₀ : ∀ x y, ‖f x - f y‖ ≤ A)
    (hα : ∀ x y, ‖f x - f y‖ ≤ B * (dist x y) ^ α) :
    ∀ x y, ‖f x - f y‖ ≤ Real.sqrt (A * B) * (dist x y) ^ (α / 2) := by
  intro x y
  have hd : ((dist x y) ^ (α / 2)) ^ 2 = (dist x y) ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul dist_nonneg]
    congr 1
    ring
  have hs : (Real.sqrt (A * B)) ^ 2 = A * B := Real.sq_sqrt (mul_nonneg hA hB)
  have hsq : ‖f x - f y‖ ^ 2 ≤ A * (B * (dist x y) ^ α) := by
    simpa only [pow_two] using mul_le_mul (h₀ x y) (hα x y) (norm_nonneg _) hA
  have ht : 0 ≤ Real.sqrt (A * B) * (dist x y) ^ (α / 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg dist_nonneg _)
  have ht2 : (Real.sqrt (A * B) * (dist x y) ^ (α / 2)) ^ 2 =
      A * (B * (dist x y) ^ α) := by rw [mul_pow, hs, hd]; ring
  nlinarith
namespace HolderMap
variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ}
theorem value_half_holder (f : HolderMap X F α) :
    ∀ x y, ‖HolderMap.value f x - HolderMap.value f y‖ ≤
      Real.sqrt (2 * ‖HolderMap.value f‖ * ‖f‖) * (dist x y) ^ (α / 2) := by
  apply half_holder_bound (HolderMap.value f) (by positivity) (norm_nonneg f)
  · intro x y
    have hx := (HolderMap.value f).norm_coe_le_norm x
    have hy := (HolderMap.value f).norm_coe_le_norm y
    exact (_root_.norm_sub_le _ _).trans (by linarith)
  · exact HolderMap.norm_sub_le f
public def lowerHalf (hα : 0 ≤ α) (f : HolderMap X F α) : HolderMap X F (α / 2) :=
  HolderMap.ofBounded (by positivity) (HolderMap.value f) (HolderMap.value_half_holder f)
@[simp] theorem value_lowerHalf (hα : 0 ≤ α) (f : HolderMap X F α) :
    HolderMap.value (HolderMap.lowerHalf hα f) = HolderMap.value f := rfl
theorem norm_lowerHalf_le (hα : 0 ≤ α) (f : HolderMap X F α) :
    ‖HolderMap.lowerHalf hα f‖ ≤ max ‖HolderMap.value f‖ (Real.sqrt (2 * ‖HolderMap.value f‖ * ‖f‖)) :=
  HolderMap.norm_ofBounded_le (by positivity) _ (Real.sqrt_nonneg _) (HolderMap.value_half_holder f)
theorem norm_lowerHalf_le_twice (hα : 0 ≤ α) (f : HolderMap X F α) :
    ‖HolderMap.lowerHalf hα f‖ ≤ 2 * ‖f‖ := by
  apply (HolderMap.norm_lowerHalf_le hα f).trans
  apply max_le
  · linarith [HolderMap.value_norm_le f, norm_nonneg f]
  · apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [HolderMap.value_norm_le f, norm_nonneg f]
public def lowerHalfLinear (hα : 0 ≤ α) : HolderMap X F α →ₗ[ℝ] HolderMap X F (α / 2) where
  toFun := HolderMap.lowerHalf hα
  map_add' _ _ := HolderMap.value_injective rfl
  map_smul' _ _ := HolderMap.value_injective rfl
public def lowerHalfCLM (hα : 0 ≤ α) : HolderMap X F α →L[ℝ] HolderMap X F (α / 2) :=
  (HolderMap.lowerHalfLinear hα).mkContinuous 2 (HolderMap.norm_lowerHalf_le_twice hα)
end HolderMap
end Rp.Hld
end
end
section
open Set Filter Metric
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Rp.Hld.HolderMap
variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ}
theorem cauchySeq_lowerHalf (hα : 0 ≤ α) (f : ℕ → HolderMap X F α)
    {M : ℝ} (_ : 0 ≤ M) (hf : ∀ n, ‖f n‖ ≤ M)
    (hv : CauchySeq (fun n ↦ HolderMap.value (f n))) :
    CauchySeq (fun n ↦ HolderMap.lowerHalf hα (f n)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hc : Continuous (fun t : ℝ ↦ max t (Real.sqrt (2 * t * (2 * M)))) := by fun_prop
  have ht : Tendsto (fun t : ℝ ↦ max t (Real.sqrt (2 * t * (2 * M)))) (𝓝 0) (𝓝 0) := by
    simpa using hc.tendsto 0
  have hs : ∀ᶠ t : ℝ in 𝓝 0, max t (Real.sqrt (2 * t * (2 * M))) < ε := by
    exact ht.eventually (Iio_mem_nhds hε)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv δ hδ
  refine ⟨N, ?_⟩
  intro m hm n hn
  let g := f m - f n
  have hg : ‖g‖ ≤ 2 * M := (_root_.norm_sub_le _ _).trans (by linarith [hf m, hf n])
  have hvg : ‖HolderMap.value g‖ < δ := by
    change ‖HolderMap.value (f m) - HolderMap.value (f n)‖ < δ
    simpa only [dist_eq_norm] using hN m hm n hn
  have hnear : ‖HolderMap.value g‖ ∈ ball (0 : ℝ) δ := by
    simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_norm] using hvg
  have hbound : ‖HolderMap.lowerHalf hα g‖ ≤ max ‖HolderMap.value g‖ (Real.sqrt (2 * ‖HolderMap.value g‖ * (2 * M))) := by
    apply (HolderMap.norm_lowerHalf_le hα g).trans
    apply max_le_max le_rfl
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg (by positivity))
  have heq : HolderMap.lowerHalf hα g = HolderMap.lowerHalf hα (f m) - HolderMap.lowerHalf hα (f n) :=
    (HolderMap.lowerHalfCLM hα).map_sub (f m) (f n)
  rw [dist_eq_norm, ← heq]
  exact hbound.trans_lt (hsmall hnear)
end Rp.Hld.HolderMap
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
public def lowerHalf (hα : 0 ≤ α) (u : C2Holder (F := F) hΩK α) :
    C2Holder (F := F) hΩK (α / 2) :=
  ⟨(u.val.1, u.val.2.1, Rp.Hld.HolderMap.lowerHalf hα u.val.2.2), u.property⟩
@[simp] theorem value_lowerHalf (hα : 0 ≤ α) (u : C2Holder (F := F) hΩK α) :
    C2Holder.value (C2Holder.lowerHalf hα u) = C2Holder.value u := rfl
@[simp] theorem firstDerivative_lowerHalf (hα : 0 ≤ α) (u : C2Holder (F := F) hΩK α) :
    C2Holder.firstDerivative (C2Holder.lowerHalf hα u) = C2Holder.firstDerivative u := rfl
@[simp] theorem secondDerivative_lowerHalf (hα : 0 ≤ α) (u : C2Holder (F := F) hΩK α) :
    C2Holder.secondDerivative (C2Holder.lowerHalf hα u) = C2Holder.secondDerivative u := rfl
theorem exists_lowerHalf_limit [CompleteSpace F]
    (hΩ : IsOpen Ω) (hα : 0 ≤ α) (f : ℕ → C2Holder (F := F) hΩK α)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ n, ‖f n‖ ≤ M)
    (hv : CauchySeq (fun n ↦ C2Holder.value (f n)))
    (hG : CauchySeq (fun n ↦ C2Holder.firstDerivative (f n)))
    (hH : CauchySeq (fun n ↦ C2Holder.secondDerivative (f n))) :
    ∃ g : C2Holder (F := F) hΩK (α / 2),
      Tendsto (fun n ↦ C2Holder.lowerHalf hα (f n)) atTop (𝓝 g) := by
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hv
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hG
  have hH' : CauchySeq (fun n ↦ Rp.Hld.HolderMap.lowerHalf hα (f n).val.2.2) :=
    Rp.Hld.HolderMap.cauchySeq_lowerHalf hα (fun n ↦ (f n).val.2.2) hM
      (fun n ↦ (C2Holder.norm_hessianCLM_apply_le (f n)).trans (hf n)) hH
  obtain ⟨H, hH⟩ := cauchySeq_tendsto_of_complete hH'
  have ht : Tendsto (fun n ↦ (C2Holder.lowerHalf hα (f n)).val) atTop
      (𝓝 (v, G, H)) := hv.prodMk_nhds (hG.prodMk_nhds hH)
  have hg : (v, G, H) ∈ secondJetGraph (F := F) hΩK (α / 2) :=
    (isClosed_secondJetGraph hΩ hΩK (α / 2)).mem_of_tendsto ht
      (Eventually.of_forall (fun n ↦ (C2Holder.lowerHalf hα (f n)).property))
  refine ⟨⟨(v, G, H), hg⟩, ?_⟩
  exact tendsto_subtype_rng.mpr ht
end Rp.Hld.C2Holder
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
theorem quaternionHessianField_tendsto {n s : ℕ} {Ω K : Set (Rp.Dir.CoordinateSpace n s)}
    {hΩK : Ω ⊆ K} {α : ℝ} (slots : Fin s → Rp.Dir.Q)
    {f : ℕ → C2Holder (F := ℝ) hΩK α} {g : C2Holder (F := ℝ) hΩK α}
    (h : Tendsto f atTop (𝓝 g)) (x : K) :
    Tendsto (fun k ↦ Rp.Hld.HolderMap.value (Rp.Dir.quaternionHessianField hΩK α slots (f k)) x)
      atTop (𝓝 (Rp.Hld.HolderMap.value (Rp.Dir.quaternionHessianField hΩK α slots g) x)) := by
  have hc : Continuous (fun u : C2Holder (F := ℝ) hΩK α ↦
      Rp.Hld.HolderMap.value (Rp.Dir.quaternionHessianField hΩK α slots u) x) :=
    (BoundedContinuousFunction.evalCLM ℝ x).continuous.comp
      (Rp.Hld.HolderMap.valueCLM.continuous.comp (Rp.Dir.quaternionHessianField hΩK α slots).continuous)
  exact (hc.tendsto g).comp h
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
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Rp.Weak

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
end Rp.Ell
end
end
section
open Set Metric
noncomputable section
namespace Rp.Dir
open Rp.Ell
theorem lipschitz_near_regular_sublevel {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (x : E)
    (hrx : r x = 0) (hreg : fderiv ℝ r x ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 < L ∧ ∀ f : E → F, ContDiff ℝ 1 f →
      (∀ z, r z ≤ 0 → ‖fderiv ℝ f z‖ ≤ M) →
      ∀ y ∈ closedBall x ρ, r y ≤ 0 → ∀ z ∈ closedBall x ρ, r z ≤ 0 →
        ‖f y - f z‖ ≤ L * ‖y - z‖ := by
  obtain ⟨v, c, C, G, P, hv, hc, hC, hG, hP, hG0, hchart⟩ :=
    Rp.Ell.exists_bounded_normalized_chart hr x hreg isOpen_univ (mem_univ x)
  obtain ⟨ρ, Cp, hρ, hCp, hcover, hLip⟩ := Rp.Ell.exists_chart_coverage hP hG hG0
    (hchart 0 (by simp)).2.1
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hlarge (q : E) (hq : q ∈ Rp.Ell.closedHalfBall v) : q ∈ closedBall (0 : E) 2 := by
    simp only [mem_closedBall, dist_zero_right]
    linarith [hq.1]
  have hlevel (q : E) (hq : q ∈ Rp.Ell.closedHalfBall v) : r (G q) ≤ 0 := by
    have hh := (hchart q (hlarge q hq)).2.2.1
    rw [hrx, sub_zero] at hh
    rw [hh]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hq.2
  have hcoord (y : E) (hy : y ∈ closedBall x ρ) (hry : r y ≤ 0) : P y ∈ Rp.Ell.closedHalfBall v := by
    have hpy := (hcover y hy).2
    have hpy2 : P y ∈ closedBall (0 : E) 2 := by
      simp only [mem_closedBall, dist_zero_right]
      linarith
    have hh := (hchart (P y) hpy2).2.2.1
    rw [(hcover y hy).1, hrx, sub_zero] at hh
    exact ⟨by linarith, by nlinarith⟩
  refine ⟨ρ, (M + 1) * C * Cp, hρ, by positivity, ?_⟩
  intro f hf hDf y hy hry z hz hrz
  have hdiff (q : E) (_ : q ∈ Rp.Ell.closedHalfBall v) : DifferentiableAt ℝ (f ∘ G) q :=
    (hf.differentiable (by norm_num) (G q)).comp q (hG.differentiable (by norm_num) q)
  have hbound (q : E) (hq : q ∈ Rp.Ell.closedHalfBall v) : ‖fderiv ℝ (f ∘ G) q‖ ≤ M * C := by
    rw [fderiv_comp q (hf.differentiable (by norm_num) (G q)) (hG.differentiable (by norm_num) q)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hDf (G q) (hlevel q hq)) (hchart q (hlarge q hq)).2.2.2.1
        (norm_nonneg _) hM)
  have hraw := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound (Rp.Ell.convex_closedHalfBall v)
    (hcoord z hz hrz) (hcoord y hy hry)
  change ‖f (G (P y)) - f (G (P z))‖ ≤ M * C * ‖P y - P z‖ at hraw
  rw [(hcover y hy).1, (hcover z hz).1] at hraw
  calc
    ‖f y - f z‖ ≤ M * C * ‖P y - P z‖ := hraw
    _ ≤ M * C * (Cp * ‖y - z‖) := mul_le_mul_of_nonneg_left (hLip y hy z hz) (mul_nonneg hM hC0)
    _ ≤ (M + 1) * C * Cp * ‖y - z‖ := by nlinarith [mul_nonneg (mul_nonneg hC0 hCp.le) (norm_nonneg (y - z))]
end Rp.Dir
end
end
section
open Set Metric
open scoped Topology
noncomputable section
namespace Rp.Dir
theorem lipschitz_near_closed_sublevel {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (x : E) (hx : r x ≤ 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 < L ∧ ∀ f : E → F, ContDiff ℝ 1 f →
      (∀ z, r z ≤ 0 → ‖fderiv ℝ f z‖ ≤ M) →
      ∀ y ∈ closedBall x ρ, r y ≤ 0 → ∀ z ∈ closedBall x ρ, r z ≤ 0 →
        ‖f y - f z‖ ≤ L * ‖y - z‖ := by
  by_cases hzero : r x = 0
  · exact lipschitz_near_regular_sublevel hr x hzero (hreg x hzero) hM
  have hneg : r x < 0 := lt_of_le_of_ne hx hzero
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt hr.continuous continuous_const).mem_nhds hneg)
  have hclosed : ∀ y ∈ closedBall x (ε / 2), r y ≤ 0 := by
    intro y hy
    exact (hball (closedBall_subset_ball (by linarith : ε / 2 < ε) hy)).le
  refine ⟨ε / 2, M + 1, by positivity, by positivity, ?_⟩
  intro f hf hDf y hy _ z hz _
  have hh := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun q (_ : q ∈ closedBall x (ε / 2)) ↦ hf.differentiable (by norm_num) q)
    (fun q hq ↦ hDf q (hclosed q hq)) (convex_closedBall x (ε / 2)) hz hy
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
theorem equicontinuous_regular_sublevel {E F J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : J → E → F) (hf : ∀ j, ContDiff ℝ 1 (f j)) {M : ℝ} (hM : 0 ≤ M)
    (hDf : ∀ j z, r z ≤ 0 → ‖fderiv ℝ (f j) z‖ ≤ M) :
    Equicontinuous (fun j (x : {x | r x ≤ 0}) ↦ f j x) := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨ρ, L, hρ, hL, hb⟩ := lipschitz_near_closed_sublevel (F := F) hr hreg x x.property hM
  refine ⟨min ρ (ε / L), lt_min hρ (div_pos hε hL), ?_⟩
  intro y hy j
  have hyρ : y.val ∈ closedBall x.val ρ := by
    have hh := hy.trans_le (min_le_left ρ (ε / L))
    simpa only [mem_closedBall, Subtype.dist_eq, dist_comm] using hh.le
  have hh := hb (f j) (hf j) (hDf j) x (by simpa using hρ.le) x.property y hyρ y.property
  have hnear : dist x.val y.val < ε / L := by
    simpa only [Subtype.dist_eq, dist_comm] using hy.trans_le (min_le_right ρ (ε / L))
  have hsmall : L * dist x.val y.val < ε := by
    have h := (lt_div_iff₀ hL).mp hnear
    simpa only [mul_comm] using h
  exact (show dist (f j x) (f j y) ≤ L * dist x.val y.val by
    simpa only [dist_eq_norm] using hh).trans_lt hsmall
end Rp.Dir
end
end
section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace Rp.Dir
theorem equicontinuous_restrict_subset {E F J : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {S K : Set E} (hKS : K ⊆ S) (f : J → E → F)
    (hf : Equicontinuous (fun j (x : S) ↦ f j x)) :
    Equicontinuous (fun j (x : K) ↦ f j x) := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.equicontinuousAt_iff.mp (hf ⟨x, hKS x.property⟩) ε hε
  exact ⟨δ, hδ, fun y hy j ↦ hd ⟨y, hKS y.property⟩ hy j⟩
theorem exists_jet_uniform_limit_on_regular_closed_domain {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {K : Set E} (hK : IsCompact K) (hKr : K ⊆ {x | r x ≤ 0})
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 2 (u k))
    {α C M₀ M₁ M₂ : ℝ} (hα : 0 < α) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (h₀ : ∀ k x, r x ≤ 0 → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (hholder : ∀ k x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (u k)) x - fderiv ℝ (fderiv ℝ (u k)) y‖ ≤ C * (dist x y) ^ α) :
    ∃ (v : K → ℝ) (G : K → E →L[ℝ] ℝ) (H : K → E →L[ℝ] E →L[ℝ] ℝ),
      Continuous v ∧ Continuous G ∧ Continuous H ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun k (x : K) ↦ u (φ k) x) v atTop ∧
      TendstoUniformly (fun k (x : K) ↦ fderiv ℝ (u (φ k)) x) G atTop ∧
      TendstoUniformly (fun k (x : K) ↦ fderiv ℝ (fderiv ℝ (u (φ k))) x) H atTop := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hD (k) : ContDiff ℝ 1 (fderiv ℝ (u k)) := (hu k).fderiv_right (by norm_num)
  have hDD (k) : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ (u k))) := (hD k).fderiv_right (by norm_num)
  have he₀ := equicontinuous_regular_sublevel hr hreg u
    (fun k ↦ (hu k).of_le (by norm_num)) hM₁ h₁
  have he₁ := equicontinuous_regular_sublevel hr hreg (fun k ↦ fderiv ℝ (u k)) hD hM₂ h₂
  have he₂ : Equicontinuous (fun k (x : K) ↦ fderiv ℝ (fderiv ℝ (u k)) x) :=
    equicontinuous_of_uniform_holder
      (u := fun k (x : K) ↦ fderiv ℝ (fderiv ℝ (u k)) x) hα
      (fun k (x : K) (y : K) ↦ hholder k x (hKr x.property) y (hKr y.property))
  exact exists_three_uniform_limits
    (fun k (x : K) ↦ u k x) (fun k (x : K) ↦ fderiv ℝ (u k) x)
    (fun k (x : K) ↦ fderiv ℝ (fderiv ℝ (u k)) x)
    (fun k ↦ (hu k).continuous.comp continuous_subtype_val)
    (fun k ↦ (hD k).continuous.comp continuous_subtype_val)
    (fun k ↦ (hDD k).continuous.comp continuous_subtype_val)
    (fun k x ↦ h₀ k x (hKr x.property)) (fun k x ↦ h₁ k x (hKr x.property))
    (fun k x ↦ h₂ k x (hKr x.property))
    (equicontinuous_restrict_subset hKr u he₀)
    (equicontinuous_restrict_subset hKr (fun k ↦ fderiv ℝ (u k)) he₁) he₂
end Rp.Dir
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
theorem detRealOperator_isSymmetric {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (detRealOperator A).toLinearMap.IsSymmetric := Rp.Ell.symmetricTraceDual_isSymmetric _ _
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
theorem detRealOperator_symbol_eq_log {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (hA : (Rp.Moore.complexify A).PosDef) (v : CoordinateSpace n 4) :
    inner ℝ v (detRealOperator A v) = Rp.Moore.mooreDet n A * logPrincipalSymbol A v := by
  rw [detRealOperator_symbol, logPrincipalSymbol]
  exact (mul_div_cancel₀ _ (Rp.Moore.mooreDet_pos_of_complexify_posDef A hA).ne').symm
theorem detRealOperator_linearization {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    {f : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 2 f) (x : CoordinateSpace n 4) :
    Rp.Ell.ellipticTrace (fun y ↦ detRealOperator (A y)) f x = mooreLinearization A f x := by
  change Rp.Ell.traceRight (fderiv ℝ (gradient f) x)
    (Rp.Ell.symmetricTraceDual _ (detOperatorFunctional (A x))) = _
  rw [Rp.Ell.symmetricTraceDual_represents _ _ _ (Rp.Ell.fderiv_gradient_isSymmetric hf x)]
  change Rp.Moore.mooreDifferential n (A x)
    (Rp.Quat.hessianMap Rp.Quat.fourSlots (operatorCoordinateMatrix (fderiv ℝ (gradient f) x))) = _
  rw [operatorCoordinateMatrix_fderiv_gradient hf]
  rfl
end Rp.Dir
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Rp.Hld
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
theorem norm_second_isometry_comp_le (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x‖ ≤ ‖fderiv ℝ (fderiv ℝ u) (e x)‖ := by
  apply Rp.Hld.bilinear_norm_le_isometric_pullback e
  intro v w
  exact second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w
theorem norm_second_sub_isometry_comp_le (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x - fderiv ℝ (fderiv ℝ (u ∘ e)) y‖ ≤
      ‖fderiv ℝ (fderiv ℝ u) (e x) - fderiv ℝ (fderiv ℝ u) (e y)‖ := by
  apply Rp.Hld.bilinear_norm_le_isometric_pullback e
  intro v w
  simp only [sub_apply]
  exact congrArg₂ (· - ·)
    (second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w)
    (second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap y v w)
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
theorem norm_second_sub_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x - fderiv ℝ (fderiv ℝ (u ∘ e)) y‖ =
      ‖fderiv ℝ (fderiv ℝ u) (e x) - fderiv ℝ (fderiv ℝ u) (e y)‖ := by
  apply bilinear_norm_eq_isometric_pullback e
  intro v w
  simp only [sub_apply]
  exact congrArg₂ (· - ·)
    (second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w)
    (second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap y v w)
theorem C2Holder_norm_le_isometry_pullback
    {Ω K : Set F} (hΩK : Ω ⊆ K) {α : ℝ} (hα : 0 ≤ α)
    (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ) (hu : ContDiff ℝ 2 u)
    (U : Rp.Hld.C2Holder (F := ℝ) hΩK α)
    (V : Rp.Hld.C2Holder (F := ℝ) (preimage_mono hΩK : e ⁻¹' Ω ⊆ e ⁻¹' K) α)
    (h0 : ∀ x : K, Rp.Hld.C2Holder.value U x = u x)
    (h1 : ∀ x : K, Rp.Hld.C2Holder.firstDerivative U x = fderiv ℝ u x)
    (h2 : ∀ x : K, Rp.Hld.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x)
    (hv0 : ∀ x : e ⁻¹' K, Rp.Hld.C2Holder.value V x = u (e x))
    (hv1 : ∀ x : e ⁻¹' K, Rp.Hld.C2Holder.firstDerivative V x = fderiv ℝ (u ∘ e) x)
    (hv2 : ∀ x : e ⁻¹' K, Rp.Hld.C2Holder.secondDerivative V x = fderiv ℝ (fderiv ℝ (u ∘ e)) x) :
    ‖U‖ ≤ ‖V‖ := by
  let lift (x : K) : e ⁻¹' K := ⟨e.symm x, by simpa only [mem_preimage,
    LinearIsometryEquiv.apply_symm_apply] using x.property⟩
  have he (x : K) : e (lift x) = (x : F) := e.apply_symm_apply x
  apply Rp.Hld.C2Holder.norm_le_of_bounds hα (norm_nonneg V)
  · intro x
    rw [h0, ← he x, ← hv0]
    exact ((Rp.Hld.C2Holder.value V).norm_coe_le_norm _).trans (Rp.Hld.C2Holder.norm_value_le V)
  · intro x
    rw [h1, ← he x, ← norm_fderiv_isometry_comp e u (hu.differentiable (by norm_num)), ← hv1]
    exact ((Rp.Hld.C2Holder.firstDerivative V).norm_coe_le_norm _).trans
      (Rp.Hld.C2Holder.norm_firstDerivative_le V)
  · intro x
    rw [h2, ← he x, ← norm_second_isometry_comp e u hu, ← hv2]
    exact (Rp.Hld.HolderMap.norm_value_le V.val.2.2 _).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · intro x y
    rw [h2, h2, ← he x, ← he y, ← norm_second_sub_isometry_comp e u hu, ← hv2, ← hv2]
    have h := Rp.Hld.C2Holder.secondDerivative_holder V (lift x) (lift y)
    have hd : dist (lift x) (lift y) = dist x y := by
      exact e.symm.isometry.dist_eq x y
    simpa only [hd, Subtype.dist_eq, e.isometry.dist_eq] using h
theorem exists_C2Holder_isometry_pullback
    {Ω K : Set F} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) {α : ℝ} (hα : 0 ≤ α)
    (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ) (hu : ContDiff ℝ 3 u)
    (U : Rp.Hld.C2Holder (F := ℝ) hΩK α)
    (h0 : ∀ x : K, Rp.Hld.C2Holder.value U x = u x)
    (h1 : ∀ x : K, Rp.Hld.C2Holder.firstDerivative U x = fderiv ℝ u x)
    (h2 : ∀ x : K, Rp.Hld.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) :
    ∃ V : Rp.Hld.C2Holder (F := ℝ) (preimage_mono hΩK : e ⁻¹' Ω ⊆ e ⁻¹' K) α,
      ContDiff ℝ 3 (u ∘ e) ∧ ‖V‖ = ‖U‖ ∧
      (∀ x : e ⁻¹' K, Rp.Hld.C2Holder.value V x = u (e x)) ∧
      (∀ x : e ⁻¹' K, Rp.Hld.C2Holder.firstDerivative V x = fderiv ℝ (u ∘ e) x) ∧
      (∀ x : e ⁻¹' K, Rp.Hld.C2Holder.secondDerivative V x = fderiv ℝ (fderiv ℝ (u ∘ e)) x) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have huv : ContDiff ℝ 3 (u ∘ e) := hu.comp e.contDiff
  have hval (x : E) (hx : x ∈ e ⁻¹' K) : ‖u (e x)‖ ≤ ‖U‖ := by
    rw [← h0 ⟨e x, hx⟩]
    exact ((Rp.Hld.C2Holder.value U).norm_coe_le_norm _).trans (Rp.Hld.C2Holder.norm_value_le U)
  have hfirst (x : E) (hx : x ∈ e ⁻¹' K) : ‖fderiv ℝ (u ∘ e) x‖ ≤ ‖U‖ := by
    apply (norm_fderiv_isometry_comp_le e u (hu2.differentiable (by norm_num)) x).trans
    rw [← h1 ⟨e x, hx⟩]
    exact ((Rp.Hld.C2Holder.firstDerivative U).norm_coe_le_norm _).trans
      (Rp.Hld.C2Holder.norm_firstDerivative_le U)
  have hsecond (x : E) (hx : x ∈ e ⁻¹' K) : ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x‖ ≤ ‖U‖ := by
    apply (norm_second_isometry_comp_le e u hu2 x).trans
    rw [← h2 ⟨e x, hx⟩]
    exact (Rp.Hld.HolderMap.norm_value_le U.val.2.2 _).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hholder (x : E) (hx : x ∈ e ⁻¹' K) (y : E) (hy : y ∈ e ⁻¹' K) :
      ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x - fderiv ℝ (fderiv ℝ (u ∘ e)) y‖ ≤
        ‖U‖ * dist x y ^ α := by
    apply (norm_second_sub_isometry_comp_le e u hu2 x y).trans
    rw [← h2 ⟨e x, hx⟩, ← h2 ⟨e y, hy⟩]
    simpa only [Subtype.dist_eq, e.isometry.dist_eq] using
      Rp.Hld.C2Holder.secondDerivative_holder U ⟨e x, hx⟩ ⟨e y, hy⟩
  let V := Rp.Hld.C2Holder.ofContDiff (hΩ.preimage e.continuous) (preimage_mono hΩK)
    hα (u ∘ e) (huv.of_le (by norm_num)) hval hfirst hsecond hholder
  refine ⟨V, huv, ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  apply le_antisymm ?_ (C2Holder_norm_le_isometry_pullback hΩK hα e u hu2 U V
    h0 h1 h2 (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))
  apply Rp.Hld.C2Holder.norm_le_of_bounds hα (norm_nonneg U)
  · intro x
    exact hval x x.property
  · intro x
    exact hfirst x x.property
  · intro x
    exact hsecond x x.property
  · intro x y
    exact hholder x x.property y y.property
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
theorem continuous_isometryConjugate_field (e : E ≃ₗᵢ[ℝ] F)
    (A : F → F →L[ℝ] F) (hA : Continuous A) :
    Continuous (fun x ↦ isometryConjugate e (A (e x))) := by
  exact continuous_const.clm_comp ((hA.comp e.continuous).clm_comp continuous_const)
theorem isometryConjugate_holder (e : E ≃ₗᵢ[ℝ] F) (A : F → F →L[ℝ] F)
    {K : Set F} {M α : ℝ}
    (hA : ∀ x ∈ K, ∀ y ∈ K, ‖A x - A y‖ ≤ M * dist x y ^ α)
    {x y : E} (hx : x ∈ e ⁻¹' K) (hy : y ∈ e ⁻¹' K) :
    ‖isometryConjugate e (A (e x)) - isometryConjugate e (A (e y))‖ ≤
      M * dist x y ^ α := by
  rw [← isometryConjugate_sub, norm_isometryConjugate]
  simpa only [e.isometry.dist_eq] using hA (e x) hx (e y) hy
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
open Set InnerProductSpace _root_.MeasureTheory
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore Rp.Green Rp.Ell
public def mooreRealMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  Rp.Quat.realCoefficients Rp.Quat.fourSlots (Rp.Moore.mooreCofactor n A)
theorem mooreRealMatrix_linearization_at {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    {w : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hw : ContDiffAt ℝ 2 w x) :
    indexedNondivergenceOperator (fun y ↦ mooreRealMatrix (A y)) w x =
      mooreLinearization A w x := by
  change (∑ p, ∑ q, Rp.Quat.realCoefficients Rp.Quat.fourSlots (Rp.Moore.mooreCofactor n (A x)) p q *
    realHessian w x p q) = _
  rw [← Rp.Green.realTrace_hessianMap _ Rp.Quat.fourSlots _ (realHessian_isSymm hw)]
  exact Rp.Moore.mooreCofactor_pairing n (A x) _ (quaternionHessian_isHermitian Rp.Quat.fourSlots hw)
theorem mooreRealMatrix_divergence {n : ℕ} {ψ : CoordinateSpace n 4 → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (x : CoordinateSpace n 4) (q : Fin n × Fin 4) :
    (∑ p, fderiv ℝ (fun y ↦ mooreRealMatrix (quaternionHessian Rp.Quat.fourSlots ψ y) p q)
      x (coordinateVector p)) = 0 := by
  have hA : ContDiff ℝ 1 (fun y ↦ Rp.Moore.mooreCofactor n (quaternionHessian Rp.Quat.fourSlots ψ y)) :=
    (Rp.Moore.contDiff_mooreCofactor n 1).comp (Rp.Green.contDiff_quaternionHessian_one Rp.Quat.fourSlots hψ)
  change (∑ p, fderiv ℝ (fun y ↦ Rp.Quat.realCoefficients Rp.Quat.fourSlots
    (Rp.Moore.mooreCofactor n (quaternionHessian Rp.Quat.fourSlots ψ y)) p q) x (coordinateVector p)) = 0
  simp_rw [Rp.Green.fderiv_realCoefficient Rp.Quat.fourSlots _ _ (hA.differentiable one_ne_zero x)]
  exact Rp.Quat.realCoefficients_divergence_zero Rp.Quat.fourSlots _
    (fun b ↦ Rp.Quat.mooreCofactor_quaternionHessian_divergence Rp.Quat.fourSlots hψ.contDiffAt b) q
end Rp.Dir
end
end
section
open Set Filter InnerProductSpace
open scoped Topology Matrix Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore Rp.Green Rp.Hld
theorem contDiff_mooreRealMatrix (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (mooreRealMatrix (n := n)) := by
  apply contDiff_pi.mpr
  intro p
  apply contDiff_pi.mpr
  intro q
  exact (Rp.Green.realCoefficientCLM Rp.Quat.fourSlots p q).contDiff.comp (Rp.Moore.contDiff_mooreCofactor n k)
end Rp.Dir
end
end
section
open Set Module Filter Metric
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Rp.Dir
open Rp.Hld
theorem cauchySeq_bcf_of_lattice_cell {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : ℕ → ({x | r x ≤ 0} →ᵇ F))
    (huper : ∀ n, LatticePeriodic e lat (Rp.Hld.boundedZeroExtension (u n)))
    (hu : UniformCauchySeqOn (fun n ↦ Rp.Hld.boundedZeroExtension (u n)) atTop
      (latticeSublevelCell e lat K r)) : CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, ?_⟩
  intro m hm n hn
  apply lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [dist_eq_norm]
  apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
  intro x
  let y := latticeRepresentative e lat x
  have hy : y ∈ latticeSublevelCell e lat K r :=
    latticeRepresentative_mem_sublevelCell e lat hr hbounded x.property
  have hmrep := (huper m).representative x
  have hnrep := (huper n).representative x
  rw [Rp.Hld.boundedZeroExtension_apply _ x.property] at hmrep hnrep
  have hsmall := hN m hm n hn y hy
  change dist (Rp.Hld.boundedZeroExtension (u m) (latticeRepresentative e lat x))
    (Rp.Hld.boundedZeroExtension (u n) (latticeRepresentative e lat x)) < ε / 2 at hsmall
  rw [hmrep, hnrep, dist_eq_norm] at hsmall
  exact hsmall.le
end Rp.Dir
end
end
section
open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Rp.Dir
open Rp.Hld
theorem latticePeriodic_bcf_of_eq {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {S : Set E}
    (hS : LatticePeriodic e lat (fun x ↦ x ∈ S)) (u : S →ᵇ F) (f : E → F)
    (hf : LatticePeriodic e lat f) (hu : ∀ x : S, u x = f x) :
    LatticePeriodic e lat (Rp.Hld.boundedZeroExtension u) := by
  intro x l
  let y := e.symm ((e x).1 + (l : P), (e x).2)
  have hy : y ∈ S ↔ x ∈ S := Iff.of_eq (hS x l)
  by_cases hx : x ∈ S
  · change Rp.Hld.boundedZeroExtension u y = Rp.Hld.boundedZeroExtension u x
    rw [Rp.Hld.boundedZeroExtension_apply _ (hy.mpr hx), Rp.Hld.boundedZeroExtension_apply _ hx, hu, hu]
    exact hf x l
  · have hy' : y ∉ S := fun h ↦ hx (hy.mp h)
    change Rp.Hld.boundedZeroExtension u y = Rp.Hld.boundedZeroExtension u x
    simp only [Rp.Hld.boundedZeroExtension, zeroExtend, dif_neg hx, dif_neg hy']
theorem cauchySeq_bcf_of_lattice_uniform_limit {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : ℕ → ({x | r x ≤ 0} →ᵇ F)) (f : ℕ → E → F)
    (hf : ∀ n, LatticePeriodic e lat (f n))
    (hu : ∀ n (x : {x | r x ≤ 0}), u n x = f n x)
    (v : latticeSublevelCell e lat K r → F)
    (hlim : TendstoUniformly (fun n (x : latticeSublevelCell e lat K r) ↦ f n x) v atTop) :
    CauchySeq u := by
  apply cauchySeq_bcf_of_lattice_cell e lat hr hbounded u
    (fun n ↦ latticePeriodic_bcf_of_eq (hr.comp (fun t ↦ t ≤ 0)) (u n) (f n) (hf n) (hu n))
  have hl : TendstoUniformly
      (fun n (x : latticeSublevelCell e lat K r) ↦ Rp.Hld.boundedZeroExtension (u n) x) v atTop := by
    convert hlim using 1
    funext n x
    rw [Rp.Hld.boundedZeroExtension_apply _ x.property.2, hu]
  exact (uniform_limit_zeroExtend hl).uniformCauchySeqOn
end Rp.Dir
end
end
section
open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Rp.Dir
open Rp.Hld
theorem exists_closed_banach_subsequence {E P V ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M)
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 2 (u k))
    (huper : ∀ k, LatticePeriodic e lat (u k))
    (Φ : ℕ → Rp.Hld.C2Holder (F := ℝ) hΩK α) (hΦ : ∀ k, ‖Φ k‖ ≤ M)
    (hv : ∀ k (x : {x | r x ≤ 0}), Rp.Hld.C2Holder.value (Φ k) x = u k x)
    (hG : ∀ k (x : {x | r x ≤ 0}), Rp.Hld.C2Holder.firstDerivative (Φ k) x = fderiv ℝ (u k) x)
    (hH : ∀ k (x : {x | r x ≤ 0}), Rp.Hld.C2Holder.secondDerivative (Φ k) x =
      fderiv ℝ (fderiv ℝ (u k)) x) :
    ∃ (g : Rp.Hld.C2Holder (F := ℝ) hΩK (α / 2)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ Rp.Hld.C2Holder.lowerHalf hα.le (Φ (φ k))) atTop (𝓝 g) := by
  have hb₀ (k x) (hx : r x ≤ 0) : ‖u k x‖ ≤ M := by
    rw [← hv k ⟨x, hx⟩]
    exact ((Rp.Hld.C2Holder.value (Φ k)).norm_coe_le_norm _).trans
      ((Rp.Hld.C2Holder.norm_value_le (Φ k)).trans (hΦ k))
  have hb₁ (k x) (hx : r x ≤ 0) : ‖fderiv ℝ (u k) x‖ ≤ M := by
    rw [← hG k ⟨x, hx⟩]
    exact ((Rp.Hld.C2Holder.firstDerivative (Φ k)).norm_coe_le_norm _).trans
      ((Rp.Hld.C2Holder.norm_firstDerivative_le (Φ k)).trans (hΦ k))
  have hb₂ (k x) (hx : r x ≤ 0) : ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M := by
    rw [← hH k ⟨x, hx⟩]
    exact (Rp.Hld.HolderMap.norm_value_le (Rp.Hld.C2Holder.hessianCLM (Φ k)) ⟨x, hx⟩).trans
      ((Rp.Hld.C2Holder.norm_hessianCLM_apply_le (Φ k)).trans (hΦ k))
  have hholder (k x) (hx : r x ≤ 0) (y) (hy : r y ≤ 0) :
      ‖fderiv ℝ (fderiv ℝ (u k)) x - fderiv ℝ (fderiv ℝ (u k)) y‖ ≤
        M * (dist x y) ^ α := by
    rw [← hH k ⟨x, hx⟩, ← hH k ⟨y, hy⟩]
    exact (Rp.Hld.C2Holder.secondDerivative_holder (Φ k) ⟨x, hx⟩ ⟨y, hy⟩).trans
      (mul_le_mul_of_nonneg_right (hΦ k) (Real.rpow_nonneg dist_nonneg _))
  obtain ⟨v, G, H, _, _, _, φ, hφ, hlv, hlG, hlH⟩ :=
    exists_jet_uniform_limit_on_regular_closed_domain hr hreg
      (isCompact_latticeSublevelCell e lat hK hr.continuous) inter_subset_right
      u hu hα hM hM hb₀ hb₁ hb₂ hholder
  have cv : CauchySeq (fun k ↦ Rp.Hld.C2Holder.value (Φ (φ k))) :=
    cauchySeq_bcf_of_lattice_uniform_limit e lat hrper hbounded _
      (fun k ↦ u (φ k)) (fun k ↦ huper (φ k)) (fun k ↦ hv (φ k)) v hlv
  have cG : CauchySeq (fun k ↦ Rp.Hld.C2Holder.firstDerivative (Φ (φ k))) :=
    cauchySeq_bcf_of_lattice_uniform_limit e lat hrper hbounded _
      (fun k ↦ fderiv ℝ (u (φ k))) (fun k ↦ (huper (φ k)).fderiv)
      (fun k ↦ hG (φ k)) G hlG
  have cH : CauchySeq (fun k ↦ Rp.Hld.C2Holder.secondDerivative (Φ (φ k))) :=
    cauchySeq_bcf_of_lattice_uniform_limit e lat hrper hbounded _
      (fun k ↦ fderiv ℝ (fderiv ℝ (u (φ k)))) (fun k ↦ (huper (φ k)).fderiv.fderiv)
      (fun k ↦ hH (φ k)) H hlH
  obtain ⟨g, hg⟩ := Rp.Hld.C2Holder.exists_lowerHalf_limit
    (isOpen_lt hr.continuous continuous_const) hα.le (fun k ↦ Φ (φ k)) hM
    (fun k ↦ hΦ (φ k)) cv cG cH
  exact ⟨g, φ, hφ, hg⟩
end Rp.Dir
end
end
section
open Set Filter _root_.MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace Rp.Dir
open Rp.Sch Rp.Hld
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
omit [Fintype ι] in
theorem exists_isometric_periodic_smooth_holder_approximation {m : ℕ}
    (L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set E} [Nonempty K] (hK : LatticePeriodic e b (fun x ↦ x ∈ K))
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (f : Rp.Hld.HolderMap K ℝ α)
    (hf : LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value f))) :
    ∃ F : ℕ → E → ℝ,
      (∀ j, ContDiff ℝ ∞ (F j)) ∧ (∀ j, LatticePeriodic e b (F j)) ∧
      (∀ j x, |F j x| ≤ ‖f‖) ∧
      (∀ j x y, |F j x - F j y| ≤ ‖f‖ * dist x y ^ α) ∧
      TendstoUniformly (fun j (y : K) ↦ F j y) (Rp.Hld.HolderMap.value f) atTop := by
  obtain ⟨g, hgn, hgp, hgf⟩ := Rp.Hld.exists_periodic_scalar_holder_extension e b hK hα hα1 f hf
  let g' : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ Rp.Hld.HolderMap.value g (L.symm y)
  let e' : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P × V :=
    L.symm.toContinuousLinearEquiv.trans e
  have hgc : Continuous g' := (Rp.Hld.HolderMap.value g).continuous.comp L.symm.continuous
  have hgB (x) : |g' x| ≤ ‖f‖ := by
    have h : |g' x| ≤ ‖g‖ := by
      simpa only [g', Real.norm_eq_abs] using Rp.Hld.HolderMap.norm_value_le g (L.symm x)
    exact h.trans hgn
  have hgH (x y) : |g' x - g' y| ≤ ‖f‖ * ‖x - y‖ ^ α := by
    have h := Rp.Hld.HolderMap.norm_sub_le g (L.symm x) (L.symm y)
    rw [Real.norm_eq_abs, L.symm.isometry.dist_eq, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right hgn (Real.rpow_nonneg (norm_nonneg _) _))
  have hgp' : LatticePeriodic e' b g' := by
    intro x l
    simpa [e', g'] using hgp (L.symm x) l
  let G : ℕ → EuclideanSpace ℝ (Fin m) → ℝ := fun j ↦ Rp.Sch.smoothData (Rp.Sch.standardMollifier m j) g'
  let F : ℕ → E → ℝ := fun j x ↦ G j (L x)
  have hFp (j) : LatticePeriodic e b (F j) := by
    intro x l
    have h := smoothData_latticePeriodic e' b (Rp.Sch.standardMollifier m j) g' hgp' (L x) l
    simpa [e', F, G] using h
  refine ⟨F, fun j ↦ (Rp.Sch.contDiff_smoothData _ _ hgc).comp L.contDiff, hFp,
    fun j x ↦ smoothData_uniform_bound _ _ hgB (L x), ?_, ?_⟩
  · intro j x y
    have h := Rp.Sch.smoothData_holder (Rp.Sch.standardMollifier m j) g' hgc hgH (L x) (L y)
    simpa only [F, G, ← dist_eq_norm, L.isometry.dist_eq] using h
  · have ht := smoothData_tendstoUniformly g' hgc (norm_nonneg f) hα hgH
    have hs := ht.comp (fun y : K ↦ L y)
    simpa only [F, G, g', Function.comp_def, L.symm_apply_apply, hgf] using hs
omit [Fintype ι] in
theorem exists_fourSlot_periodic_smooth_holder_approximation {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set (CoordinateSpace n 4)} [Nonempty K]
    (hK : LatticePeriodic e b (fun x ↦ x ∈ K))
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (f : Rp.Hld.HolderMap K ℝ α)
    (hf : LatticePeriodic e b (Rp.Hld.boundedZeroExtension (Rp.Hld.HolderMap.value f))) :
    ∃ F : ℕ → CoordinateSpace n 4 → ℝ,
      (∀ j, ContDiff ℝ ∞ (F j)) ∧ (∀ j, LatticePeriodic e b (F j)) ∧
      (∀ j x, |F j x| ≤ ‖f‖) ∧
      (∀ j x y, |F j x - F j y| ≤ ‖f‖ * dist x y ^ α) ∧
      TendstoUniformly (fun j (y : K) ↦ F j y) (Rp.Hld.HolderMap.value f) atTop :=
  exists_isometric_periodic_smooth_holder_approximation (flattenFourSlots n) e b hK hα hα1 f hf
end Rp.Dir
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
open Set Filter _root_.MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace Rp.Coef
open Rp.Dir Rp.Hld
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance firstENormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance firstENormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance secondENormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance firstFNormedGroup : NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
local instance firstFNormedSpace : NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance
local instance secondFNormedGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
theorem first_fderiv_isometric_norm_le
    (L : E ≃ₗᵢ[ℝ] F) (f : F → ℝ) (hf : Differentiable ℝ f) (x : E) :
    ‖fderiv ℝ (f ∘ L) x‖ ≤ ‖fderiv ℝ f (L x)‖ := by
  have he : fderiv ℝ (f ∘ L) x = (fderiv ℝ f (L x)).comp L.toContinuousLinearEquiv.toContinuousLinearMap :=
    ((hf (L x)).hasFDerivAt.comp x L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [he]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  simpa only [ContinuousLinearMap.comp_apply,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe,L.norm_map] using (fderiv ℝ f (L x)).le_opNorm (L v)
theorem first_fderiv_isometric_sub_norm_le
    (L : E ≃ₗᵢ[ℝ] F) (f g : F → ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x y : E) :
    ‖fderiv ℝ (f ∘ L) x-fderiv ℝ (g ∘ L) y‖ ≤
      ‖fderiv ℝ f (L x)-fderiv ℝ g (L y)‖ := by
  have hf' := ((hf (L x)).hasFDerivAt.comp x L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  have hg' := ((hg (L y)).hasFDerivAt.comp y L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ L) x = _ at hf'
  change fderiv ℝ (g ∘ L) y = _ at hg'
  rw [hf',hg']
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖fderiv ℝ f (L x) (L v)-fderiv ℝ g (L y) (L v)‖ ≤ _
  simpa only [sub_apply,L.norm_map] using
    (fderiv ℝ f (L x)-fderiv ℝ g (L y)).le_opNorm (L v)
theorem second_fderiv_isometric_norm_le
    (L : E ≃ₗᵢ[ℝ] F) (f : F → ℝ) (hf : ContDiff ℝ 2 f) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (f ∘ L)) x‖ ≤ ‖fderiv ℝ (fderiv ℝ f) (L x)‖ := by
  apply Rp.Hld.bilinear_norm_le_isometric_pullback L
  intro v w
  exact Rp.Dir.second_fderiv_comp_between f hf L.toContinuousLinearEquiv.toContinuousLinearMap x v w
theorem second_fderiv_isometric_sub_norm_le
    (L : E ≃ₗᵢ[ℝ] F) (f g : F → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (f ∘ L)) x-fderiv ℝ (fderiv ℝ (g ∘ L)) y‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) (L x)-fderiv ℝ (fderiv ℝ g) (L y)‖ := by
  apply Rp.Hld.bilinear_norm_le_isometric_pullback L
  intro v w
  simp only [sub_apply]
  exact congrArg₂ (· - ·)
    (Rp.Dir.second_fderiv_comp_between f hf L.toContinuousLinearEquiv.toContinuousLinearMap x v w)
    (Rp.Dir.second_fderiv_comp_between g hg L.toContinuousLinearEquiv.toContinuousLinearMap y v w)
theorem first_jet_uniform_isometric_pullback
    (L : E ≃ₗᵢ[ℝ] F) (u : ℕ → F → ℝ) (f : F → ℝ)
    (hu : ∀ j, Differentiable ℝ (u j)) (hf : Differentiable ℝ f) {K : Set E}
    (h : TendstoUniformlyOn (fun j ↦ fderiv ℝ (u j)) (fderiv ℝ f) atTop (L '' K)) :
    TendstoUniformlyOn (fun j ↦ fderiv ℝ (u j ∘ L)) (fderiv ℝ (f ∘ L)) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff (α := F →L[ℝ] ℝ)).mp h ε hε] with j hj
  intro x hx
  have hn := first_fderiv_isometric_sub_norm_le L f (u j) hf (hu j) x x
  simpa only [dist_eq_norm] using
    hn.trans_lt (by simpa only [dist_eq_norm] using hj (L x) ⟨x,hx,rfl⟩)
theorem second_jet_uniform_isometric_pullback
    (L : E ≃ₗᵢ[ℝ] F) (u : ℕ → F → ℝ) (f : F → ℝ)
    (hu : ∀ j, ContDiff ℝ 2 (u j)) (hf : ContDiff ℝ 2 f) {K : Set E}
    (h : TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (u j)))
      (fderiv ℝ (fderiv ℝ f)) atTop (L '' K)) :
    TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (u j ∘ L)))
      (fderiv ℝ (fderiv ℝ (f ∘ L))) atTop K := by
  refine (Metric.tendstoUniformlyOn_iff (α := E →L[ℝ] E →L[ℝ] ℝ)).mpr ?_
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff (α := F →L[ℝ] F →L[ℝ] ℝ)).mp h ε hε] with j hj
  intro x hx
  have hn := second_fderiv_isometric_sub_norm_le L f (u j) hf (hu j) x x
  have hjx := hj (L x) ⟨x,hx,rfl⟩
  rw [dist_eq_norm] at hjx ⊢
  exact hn.trans_lt hjx
end Rp.Coef
end
end
section
open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace Rp.Coef
open Rp.Dir
variable {E P V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_isometric_periodic_smooth_potential_approximation {m : ℕ}
    (L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (f : E → ℝ) (hf : ContDiff ℝ 3 f) (hfp : Rp.Dir.LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : ℕ → E → ℝ,
      (∀ j, ContDiff ℝ ∞ (v j)) ∧ (∀ j, Rp.Dir.LatticePeriodic e b (v j)) ∧
      ∀ K : Set E, IsCompact K →
        TendstoUniformlyOn v f atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (v j)) (fderiv ℝ f) atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (v j))) (fderiv ℝ (fderiv ℝ f)) atTop K ∧
        ∃ B : ℝ, 0 < B ∧
          (∀ j x, x ∈ K → ‖v j x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (v j) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (v j)) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖fderiv ℝ (fderiv ℝ (v j)) x-fderiv ℝ (fderiv ℝ (v j)) y‖ ≤ B*dist x y^α) := by
  let f' := f ∘ L.symm
  let e' := L.symm.toContinuousLinearEquiv.trans e
  have hf' : ContDiff ℝ 3 f' := hf.comp L.symm.contDiff
  have hp' : Rp.Dir.LatticePeriodic e' b f' := by
    intro x l
    simpa [e',f'] using hfp (L.symm x) l
  have heq : f' ∘ L = f := by funext x; simp [f']
  obtain ⟨u,hu,hup,hudata⟩ := exists_periodic_smooth_potential_approximation e' b f' hf' hp' hα hα1
  refine ⟨fun j ↦ u j ∘ L,fun j ↦ (hu j).comp L.contDiff,?_,?_⟩
  · intro j x l
    have h := hup j (L x) l
    simpa [e'] using h
  · intro K hK
    obtain ⟨h₀,h₁,h₂,B,hB,hB₀,hB₁,hB₂,hBH⟩ := hudata (L '' K) (hK.image L.continuous)
    refine ⟨?_,?_,?_,B,hB,?_,?_,?_,?_⟩
    · apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp h₀ ε hε] with j hj
      intro x hx
      simpa [f'] using hj (L x) ⟨x,hx,rfl⟩
    · have h := first_jet_uniform_isometric_pullback L u f'
        (fun j ↦ (hu j).differentiable (by simp)) (hf'.differentiable (by norm_num)) h₁
      rwa [heq] at h
    · have h := second_jet_uniform_isometric_pullback L u f'
        (fun j ↦ (hu j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hf'.of_le (by norm_num)) h₂
      rwa [heq] at h
    · intro j x hx
      exact hB₀ j (L x) ⟨x,hx,rfl⟩
    · intro j x hx
      exact (first_fderiv_isometric_norm_le L (u j) ((hu j).differentiable (by simp)) x).trans
        (hB₁ j (L x) ⟨x,hx,rfl⟩)
    · intro j x hx
      exact (second_fderiv_isometric_norm_le L (u j) ((hu j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) x).trans
        (hB₂ j (L x) ⟨x,hx,rfl⟩)
    · intro j x hx y hy
      apply (second_fderiv_isometric_sub_norm_le L (u j) (u j)
        ((hu j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) ((hu j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) x y).trans
      simpa only [L.isometry.dist_eq] using hBH j (L x) ⟨x,hx,rfl⟩ (L y) ⟨y,hy,rfl⟩
theorem exists_fourSlot_periodic_smooth_potential_approximation {n : ℕ}
    (e : Rp.Dir.CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (f : Rp.Dir.CoordinateSpace n 4 → ℝ) (hf : ContDiff ℝ 3 f) (hfp : Rp.Dir.LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : ℕ → Rp.Dir.CoordinateSpace n 4 → ℝ,
      (∀ j, ContDiff ℝ ∞ (v j)) ∧ (∀ j, Rp.Dir.LatticePeriodic e b (v j)) ∧
      ∀ K : Set (Rp.Dir.CoordinateSpace n 4), IsCompact K →
        TendstoUniformlyOn v f atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (v j)) (fderiv ℝ f) atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (v j))) (fderiv ℝ (fderiv ℝ f)) atTop K ∧
        ∃ B : ℝ, 0 < B ∧
          (∀ j x, x ∈ K → ‖v j x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (v j) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (v j)) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖fderiv ℝ (fderiv ℝ (v j)) x-fderiv ℝ (fderiv ℝ (v j)) y‖ ≤ B*dist x y^α) :=
  exists_isometric_periodic_smooth_potential_approximation (Rp.Dir.flattenFourSlots n) e b f hf hfp hα hα1
end Rp.Coef
end
end
section
open Set Filter Module Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Coef
open Rp.Dir Rp.Quat Rp.Moore
variable {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
local instance coefficientFirstNormedGroup : NormedAddCommGroup (Rp.Dir.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance coefficientFirstNormedSpace : NormedSpace ℝ (Rp.Dir.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance coefficientSecondNormedGroup : NormedAddCommGroup
    (Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance coefficientSecondNormedSpace : NormedSpace ℝ
    (Rp.Dir.CoordinateSpace n 4 →L[ℝ] Rp.Dir.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
theorem quaternionHessian_composition_approximation
    (Φ : Matrix (Fin n) (Fin n) (Quaternion ℝ) → G) (hΦ : ContDiff ℝ 1 Φ)
    (u : ℕ → Rp.Dir.CoordinateSpace n 4 → ℝ) (f : Rp.Dir.CoordinateSpace n 4 → ℝ)
    (hf : ContDiff ℝ 2 f) {K : Set (Rp.Dir.CoordinateSpace n 4)} (hK : IsCompact K)
    (hc : TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (u j)))
      (fderiv ℝ (fderiv ℝ f)) atTop K)
    {B α : ℝ} (hB : 0 ≤ B)
    (hu : ∀ j x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (u j)) x‖ ≤ B)
    (hh : ∀ j x, x ∈ K → ∀ y, y ∈ K →
      ‖fderiv ℝ (fderiv ℝ (u j)) x-fderiv ℝ (fderiv ℝ (u j)) y‖ ≤ B*dist x y^α) :
    TendstoUniformlyOn (fun j x ↦ Φ (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x))
      (fun x ↦ Φ (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x)) atTop K ∧
    ∃ C : ℝ, 0 < C ∧
      (∀ j x, x ∈ K → ‖Φ (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x)‖ ≤ C) ∧
      (∀ j x, x ∈ K → ∀ y, y ∈ K →
        ‖Φ (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x)-Φ (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) y)‖
          ≤ C*dist x y^α) := by
  let J := Rp.Dir.secondJetToQuaternionCLM (m := n) Rp.Quat.fourSlots
  have hfD : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (by norm_num : (1 : ℕ∞ω)+1 ≤ 2)).continuous_fderiv one_ne_zero
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hfD.continuousOn
  have huR j x (hx : x ∈ K) : ‖fderiv ℝ (fderiv ℝ (u j)) x‖ ≤ max B M :=
    (hu j x hx).trans (le_max_left _ _)
  have hfR x (hx : x ∈ K) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ max B M :=
    (hM x hx).trans (le_max_right _ _)
  exact smooth_composition_uniform_holder (Φ ∘ J) (hΦ.comp J.contDiff)
    (fun j ↦ fderiv ℝ (fderiv ℝ (u j))) (fderiv ℝ (fderiv ℝ f)) hc
    (hB.trans (le_max_left _ _)) hB huR hfR hh
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end Rp.Coef
end
end
section
open Set Filter Module Metric InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace Rp.Coef
open Rp.Dir Rp.Quat Rp.Moore Rp.Green
theorem compact_positive_cofactor_lower {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Rp.Dir.CoordinateSpace n 4)} (hK : IsCompact K)
    (f : Rp.Dir.CoordinateSpace n 4 → ℝ) (hf : ContDiff ℝ 3 f)
    (hpos : ∀ x ∈ K, (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x)).PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ K, ∀ v : Rp.Dir.CoordinateSpace n 4,
      lam*‖v‖^2 ≤ inner ℝ v (Rp.Dir.detRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x) v) := by
  by_cases hne : K.Nonempty
  · have hA : Continuous (fun x ↦ Rp.Dir.detRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x)) :=
      (Rp.Dir.contDiff_detRealOperator n 1).continuous.comp (Rp.Green.contDiff_quaternionHessian_one Rp.Quat.fourSlots hf).continuous
    apply Rp.Dir.uniform_positive_quadratic_lower hK hne (Rp.Dir.fourSlot_unitSphere_nonempty hn)
      (fun x v ↦ inner ℝ v (Rp.Dir.detRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x) v))
    · exact (continuous_snd.inner ((hA.comp continuous_fst).clm_apply continuous_snd)).continuousOn
    · intro x hx v hv
      rw [Rp.Dir.detRealOperator_symbol_eq_log _ (hpos x hx)]
      exact mul_pos (Rp.Moore.mooreDet_pos_of_complexify_posDef _ (hpos x hx))
        (Rp.Dir.logPrincipalSymbol_pos _ (hpos x hx) v hv)
    · intro x hx t v
      simp only [map_smul,inner_smul_left,inner_smul_right,starRingEnd_apply,star_trivial]
      ring
  · exact ⟨1,zero_lt_one,fun x hx ↦ (hne ⟨x,hx⟩).elim⟩
end Rp.Coef
end
end
section
open Set Module InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Ell Rp.Moore Rp.Hld
theorem inner_operator_upper_of_norm_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) {M : ℝ} (hA : ‖A‖ ≤ M) (v : E) :
    inner ℝ v (A v) ≤ M * ‖v‖ ^ 2 := by
  calc
    inner ℝ v (A v) ≤ |inner ℝ v (A v)| := le_abs_self _
    _ ≤ ‖v‖ * ‖A v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (M * ‖v‖) := mul_le_mul_of_nonneg_left
      ((A.le_opNorm v).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v)))
      (norm_nonneg v)
    _ = M * ‖v‖ ^ 2 := by ring
theorem continuous_moore_schauder_coefficient {n : ℕ}
    {ψ : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    Continuous (fun x => detRealOperator (quaternionHessian Rp.Quat.fourSlots ψ x)) :=
  (contDiff_detRealOperator n 0).continuous.comp
    (continuous_quaternionHessian Rp.Quat.fourSlots hψ)
theorem ellipticTrace_eq_of_moore_jet_equation {n : ℕ}
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α : ℝ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    (u : CoordinateSpace n 4 → ℝ) (hu : ContDiff ℝ 2 u)
    (U : Rp.Hld.C2Holder (F := ℝ) hΩD α)
    (hU2 : ∀ x : D, Rp.Hld.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x)
    (F : CoordinateSpace n 4 → ℝ)
    (heq : ∀ x : D, Rp.Moore.mooreDifferential n (A x)
      (Rp.Hld.HolderMap.value (quaternionHessianField hΩD α Rp.Quat.fourSlots U) x) = F x) :
    ∀ x ∈ D, Rp.Ell.ellipticTrace (fun y => detRealOperator (A y)) u x = F x := by
  intro x hx
  rw [detRealOperator_linearization A hu x]
  have h := heq ⟨x, hx⟩
  rw [quaternionHessianField_eq_of_secondDerivative_eq Rp.Quat.fourSlots U u ⟨x, hx⟩
    (hU2 ⟨x, hx⟩)] at h
  exact h
end Rp.Dir
end
end
section
open Set Filter Module Metric
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace Rp.Coef
open Rp.Dir Rp.Quat Rp.Moore
theorem eventually_positive_of_compact_uniform_limit
    {X : Type*} [TopologicalSpace X] {n : ℕ} {K : Set X} (hK : IsCompact K)
    (A : ℕ → X → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (B : X → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : ∀ j, ContinuousOn (A j) K) (hB : ContinuousOn B K)
    (hHerm : ∀ j x, x ∈ K → (A j x).IsHermitian)
    (hpos : ∀ x, x ∈ K → (Rp.Moore.complexify (B x)).PosDef)
    (hc : TendstoUniformlyOn A B atTop K) :
    ∀ᶠ j in atTop, ∀ x, x ∈ K → (Rp.Moore.complexify (A j x)).PosDef := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : CompactSpace (sphere (0 : Fin n → Quaternion ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let a : ℕ → K →ᵇ Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
    fun j ↦ BoundedContinuousFunction.mkOfCompact ⟨_, (hA j).domRestrict⟩
  let b : K →ᵇ Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
    BoundedContinuousFunction.mkOfCompact ⟨_, hB.domRestrict⟩
  have hab : Tendsto a atTop (𝓝 b) := by
    apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc ε hε] with j hj
    intro x
    exact hj x x.property
  let q : (K →ᵇ Matrix (Fin n) (Fin n) (Quaternion ℝ)) →
      (K × sphere (0 : Fin n → Quaternion ℝ) 1) → ℝ :=
    fun f p ↦ (Rp.Dir.quaternionForm (f p.1) p.2).re
  have hq : Continuous (fun p : (K →ᵇ Matrix (Fin n) (Fin n) (Quaternion ℝ)) ×
      (K × sphere (0 : Fin n → Quaternion ℝ) 1) ↦ q p.1 p.2) := by
    have heval : Continuous (fun p : (K →ᵇ Matrix (Fin n) (Fin n) (Quaternion ℝ)) ×
        (K × sphere (0 : Fin n → Quaternion ℝ) 1) ↦ p.1 p.2.1) :=
      continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact Rp.Dir.continuous_quaternionForm_re heval (by fun_prop)
  have hopen := Rp.Dir.isOpen_positive_compact_family q hq
  have hb : b ∈ {z | ∀ p, 0 < q z p} := by
    intro p
    exact (Rp.Dir.complexify_posDef_iff_unit_sphere _
      (Rp.Moore.isHermitian_of_complexify (hpos p.1 p.1.property).isHermitian)).mp
        (hpos p.1 p.1.property) p.2 p.2.property
  filter_upwards [hab (hopen.mem_nhds hb)] with j hj
  intro x hx
  apply (Rp.Dir.complexify_posDef_iff_unit_sphere _ (hHerm j x hx)).mpr
  intro z hz
  exact hj (⟨x, hx⟩, ⟨z, hz⟩)
end Rp.Coef
end
end
section
open Set Filter Module Metric InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace Rp.Coef
open Rp.Dir Rp.Quat Rp.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_periodic_smooth_hessian_cofactor_approximation
    (e : Rp.Dir.CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (f : Rp.Dir.CoordinateSpace n 4 → ℝ) (hf : ContDiff ℝ 3 f) (hfp : Rp.Dir.LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ u : ℕ → Rp.Dir.CoordinateSpace n 4 → ℝ,
      (∀ j, ContDiff ℝ ∞ (u j)) ∧ (∀ j, Rp.Dir.LatticePeriodic e b (u j)) ∧
      ∀ K : Set (Rp.Dir.CoordinateSpace n 4), IsCompact K →
        TendstoUniformlyOn (fun j x ↦ Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x)
          (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f) atTop K ∧
        TendstoUniformlyOn (fun j x ↦ Rp.Dir.mooreRealMatrix (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x))
          (fun x ↦ Rp.Dir.mooreRealMatrix (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x)) atTop K ∧
        TendstoUniformlyOn (fun j x ↦ Rp.Dir.detRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x))
          (fun x ↦ Rp.Dir.detRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x)) atTop K ∧
        ∃ C : ℝ, 0 < C ∧
          (∀ j x, x ∈ K → ‖Rp.Dir.mooreRealMatrix (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x)‖ ≤ C) ∧
          (∀ j x, x ∈ K → ‖Rp.Dir.detRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x)‖ ≤ C) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖Rp.Dir.mooreRealMatrix (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x)-
              Rp.Dir.mooreRealMatrix (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) y)‖ ≤ C*dist x y^α) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖Rp.Dir.detRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x)-
              Rp.Dir.detRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) y)‖ ≤ C*dist x y^α) := by
  obtain ⟨u,hu,hup,hdata⟩ := exists_fourSlot_periodic_smooth_potential_approximation
    e b f hf hfp hα hα1
  refine ⟨u,hu,hup,?_⟩
  intro K hK
  obtain ⟨_,_,hc,B,hB,_,_,hBD,hBH⟩ := hdata K hK
  have hH := (quaternionHessian_composition_approximation
    (fun H : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ H) contDiff_id u f
    (hf.of_le (by norm_num)) hK hc hB.le hBD hBH).1
  obtain ⟨hcM,M,hM,hMB,hMH⟩ := quaternionHessian_composition_approximation
    Rp.Dir.mooreRealMatrix (Rp.Dir.contDiff_mooreRealMatrix n 1) u f
    (hf.of_le (by norm_num)) hK hc hB.le hBD hBH
  obtain ⟨hcA,A,hA,hAB,hAH⟩ := quaternionHessian_composition_approximation
    Rp.Dir.detRealOperator (Rp.Dir.contDiff_detRealOperator n 1) u f
    (hf.of_le (by norm_num)) hK hc hB.le hBD hBH
  refine ⟨hH,hcM,hcA,M+A,by positivity,?_,?_,?_,?_⟩
  · exact fun j x hx ↦ (hMB j x hx).trans (by linarith)
  · exact fun j x hx ↦ (hAB j x hx).trans (by linarith)
  · intro j x hx y hy
    exact (hMH j x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))
  · intro j x hx y hy
    exact (hAH j x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))
end Rp.Coef
end
end
section
open Set Filter Module Metric InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace Rp.Coef
open Rp.Dir Rp.Quat Rp.Moore Rp.Green
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_periodic_admissible_cofactor_approximation
    (hn : 1 ≤ n) (e : Rp.Dir.CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : Rp.Dir.CoordinateSpace n 4 → ℝ}
    (hr : Continuous r) (hrp : Rp.Dir.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : Rp.Dir.CoordinateSpace n 4 → ℝ) (hf : ContDiff ℝ 3 f) (hfp : Rp.Dir.LatticePeriodic e b f)
    (hpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x)).PosDef)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ u : ℕ → Rp.Dir.CoordinateSpace n 4 → ℝ, ∃ O : Set (Rp.Dir.CoordinateSpace n 4), ∃ lam C : ℝ,
      IsOpen O ∧ {x | r x ≤ 0} ⊆ O ∧ 0 < lam ∧ 0 < C ∧
      (∀ j, ContDiff ℝ ∞ (u j)) ∧ (∀ j, Rp.Dir.LatticePeriodic e b (u j)) ∧
      (∀ j x, r x ≤ 0 → (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x)).PosDef) ∧
      (∀ j x q, (∑ p, fderiv ℝ (fun y ↦ Rp.Dir.mooreRealMatrix
        (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) y) p q) x (Rp.Dir.coordinateVector p)) = 0) ∧
      (∀ j x, x ∈ O → ∀ v : Rp.Dir.CoordinateSpace n 4,
        lam*‖v‖^2 ≤ inner ℝ v (Rp.Dir.detRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x) v)) ∧
      (∀ j x, r x ≤ 0 → ‖Rp.Dir.detRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x)‖ ≤ C) ∧
      (∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖Rp.Dir.detRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x)-
          Rp.Dir.detRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) y)‖ ≤ C*dist x y^α) ∧
      (∀ j x, r x ≤ 0 → ‖Rp.Dir.mooreRealMatrix (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x)‖ ≤ C) ∧
      (∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖Rp.Dir.mooreRealMatrix (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x)-
          Rp.Dir.mooreRealMatrix (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) y)‖ ≤ C*dist x y^α) ∧
      TendstoUniformlyOn (fun j x ↦ Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x)
        (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f) atTop {x | r x ≤ 0} ∧
      TendstoUniformlyOn (fun j x ↦ Rp.Dir.detRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x))
        (fun x ↦ Rp.Dir.detRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x)) atTop {x | r x ≤ 0} ∧
      TendstoUniformlyOn (fun j x ↦ Rp.Dir.mooreRealMatrix (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x))
        (fun x ↦ Rp.Dir.mooreRealMatrix (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x)) atTop {x | r x ≤ 0} := by
  obtain ⟨u,hu,hup,hdata⟩ := exists_periodic_smooth_hessian_cofactor_approximation
    e b f hf hfp hα hα1
  let a := fun j x ↦ Rp.Dir.detRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x)
  let A := fun x ↦ Rp.Dir.detRealOperator (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x)
  have hap j : Rp.Dir.LatticePeriodic e b (a j) := ((hup j).quaternionHessian Rp.Quat.fourSlots).comp Rp.Dir.detRealOperator
  have hAp : Rp.Dir.LatticePeriodic e b A := (hfp.quaternionHessian Rp.Quat.fourSlots).comp Rp.Dir.detRealOperator
  have hAc : Continuous A :=
    (Rp.Dir.contDiff_detRealOperator n 1).continuous.comp (Rp.Green.contDiff_quaternionHessian_one Rp.Quat.fourSlots hf).continuous
  let S := Rp.Dir.latticeSublevelCell e b K r
  have hS : IsCompact S := Rp.Dir.isCompact_latticeSublevelCell e b hK hr
  obtain ⟨Npos,hNpos⟩ := eventually_atTop.1
    (eventually_positive_of_compact_uniform_limit hS
      (fun j ↦ Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j)) (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f)
      (fun j ↦ (Rp.Dir.continuous_quaternionHessian Rp.Quat.fourSlots ((hu j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))).continuousOn)
      (Rp.Dir.continuous_quaternionHessian Rp.Quat.fourSlots (hf.of_le (by norm_num))).continuousOn
      (fun j x _ ↦ Rp.Dir.quaternionHessian_isHermitian Rp.Quat.fourSlots ((hu j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).contDiffAt)
      (fun x hx ↦ hpos x hx.2) (hdata S hS).1)
  have hpositive j (hj : Npos ≤ j) x (hx : r x ≤ 0) :
      (Rp.Moore.complexify (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x)).PosDef := by
    have h := hNpos j hj (Rp.Dir.latticeRepresentative e b x)
      (Rp.Dir.latticeRepresentative_mem_sublevelCell e b hrp hbounded hx)
    rwa [((hup j).quaternionHessian Rp.Quat.fourSlots).representative] at h
  obtain ⟨lam,hlam,hell⟩ := compact_positive_cofactor_lower hn hS f hf
    (fun x hx ↦ hpos x hx.2)
  obtain ⟨O,hO,hDO,Nell,hNell⟩ := periodic_elliptic_neighborhood e b A hAc a hap hS
    (fun x hx ↦ Rp.Dir.latticeRepresentative_mem_sublevelCell e b hrp hbounded hx)
    (hdata (cthickening 1 S) hS.cthickening).2.2.1 hlam hell
  obtain ⟨C,hC,hCB,hCH⟩ := periodic_global_bound_holder_of_compact_bounds e b hK hr hrp hbounded a hap hα (by
    intro T hT
    obtain ⟨_,_,_,B,hB,_,hB₀,_,hBH⟩ := hdata T hT
    exact ⟨B,hB,hB₀,hBH⟩)
  have hmp j : Rp.Dir.LatticePeriodic e b (fun x ↦ Rp.Dir.mooreRealMatrix (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x)) :=
    ((hup j).quaternionHessian Rp.Quat.fourSlots).comp Rp.Dir.mooreRealMatrix
  obtain ⟨M,hM,hMB,hMH⟩ := periodic_global_bound_holder_of_compact_bounds e b hK hr hrp hbounded
    (fun j x ↦ Rp.Dir.mooreRealMatrix (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x)) hmp hα (by
      intro T hT
      obtain ⟨_,_,_,B,hB,hB₀,_,hBH,_⟩ := hdata T hT
      exact ⟨B,hB,hB₀,hBH⟩)
  have hcH := periodic_tendstoUniformlyOn_sublevel e b hrp hbounded
    (fun j ↦ Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j)) (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f)
    (fun j ↦ (hup j).quaternionHessian Rp.Quat.fourSlots) (hfp.quaternionHessian Rp.Quat.fourSlots) (hdata S hS).1
  have hcA := periodic_tendstoUniformlyOn_sublevel e b hrp hbounded a A hap hAp (hdata S hS).2.2.1
  have hcM := periodic_tendstoUniformlyOn_sublevel e b hrp hbounded
    (fun j x ↦ Rp.Dir.mooreRealMatrix (Rp.Dir.quaternionHessian Rp.Quat.fourSlots (u j) x))
    (fun x ↦ Rp.Dir.mooreRealMatrix (Rp.Dir.quaternionHessian Rp.Quat.fourSlots f x)) hmp
    ((hfp.quaternionHessian Rp.Quat.fourSlots).comp Rp.Dir.mooreRealMatrix) (hdata S hS).2.1
  let N := max Npos Nell
  refine ⟨fun j ↦ u (N+j),O,lam/2,C+M,hO,hDO,by positivity,by positivity,
    fun j ↦ hu (N+j),fun j ↦ hup (N+j),?_,?_,?_,?_,?_,?_,?_,
    tendstoUniformlyOn_nat_add hcH N,tendstoUniformlyOn_nat_add hcA N,
    tendstoUniformlyOn_nat_add hcM N⟩
  · intro j x hx
    exact hpositive (N+j) (by dsimp [N]; omega) x hx
  · intro j x q
    exact Rp.Dir.mooreRealMatrix_divergence ((hu (N+j)).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) x q
  · intro j x hx v
    exact hNell (N+j) (by dsimp [N]; omega) x hx v
  · intro j x hx
    exact (hCB (N+j) x hx).trans (by linarith)
  · intro j x hx y hy
    exact (hCH (N+j) x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))
  · intro j x hx
    exact (hMB (N+j) x hx).trans (by linarith)
  · intro j x hx y hy
    exact (hMH (N+j) x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))
end Rp.Coef
end
end
section
open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
theorem abs_matrix_pairing_le {I : Type*} [Fintype I]
    (A R : Matrix I I ℝ) :
    |∑ i, ∑ j, A i j * R i j| ≤ (Fintype.card I : ℝ)^2 * ‖A‖ * ‖R‖ := by
  classical
  calc
    _ ≤ ∑ i, ∑ j, |A i j * R i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : I, ∑ _j : I, ‖A‖ * ‖R‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul
        ((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i))
        ((norm_le_pi_norm (R i) j).trans (norm_le_pi_norm R i))
        (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring
theorem abs_mooreLinearization_sub_le {n : ℕ}
    (A B : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 2 r) (x : CoordinateSpace n 4) :
    |mooreLinearization A r x - mooreLinearization B r x| ≤
      (Fintype.card (Fin n × Fin 4) : ℝ)^2 *
        ‖mooreRealMatrix (A x) - mooreRealMatrix (B x)‖ * ‖realHessian r x‖ := by
  rw [← mooreRealMatrix_linearization_at A hr.contDiffAt,
    ← mooreRealMatrix_linearization_at B hr.contDiffAt]
  change |(∑ p, ∑ q, mooreRealMatrix (A x) p q * realHessian r x p q) -
    (∑ p, ∑ q, mooreRealMatrix (B x) p q * realHessian r x p q)| ≤ _
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
  exact abs_matrix_pairing_le _ _
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem periodic_moore_defining_positive_lower
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r ψ : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hψ : ContDiff ℝ 2 ψ) (hψp : LatticePeriodic e lat ψ)
    (hrpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef)
    (hψpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, r x ≤ 0 →
      c ≤ mooreLinearization (quaternionHessian Rp.Quat.fourSlots ψ) r x := by
  by_cases hne : ({x | r x ≤ 0} : Set (CoordinateSpace n 4)).Nonempty
  · have hp : Continuous (fun x : CoordinateSpace n 4 ↦
        (quaternionHessian Rp.Quat.fourSlots ψ x, quaternionHessian Rp.Quat.fourSlots r x)) :=
      (continuous_quaternionHessian Rp.Quat.fourSlots hψ).prodMk
        (continuous_quaternionHessian Rp.Quat.fourSlots hr)
    have hc : Continuous (mooreLinearization (quaternionHessian Rp.Quat.fourSlots ψ) r) :=
      (Rp.Moore.continuous_mooreDifferential n).comp
        (f := fun x : CoordinateSpace n 4 ↦
          (quaternionHessian Rp.Quat.fourSlots ψ x, quaternionHessian Rp.Quat.fourSlots r x)) hp
    apply exists_lattice_positive_lower e lat hK hr.continuous hrp hbounded hne hc.continuousOn
    · intro x l
      unfold mooreLinearization
      rw [(hψp.quaternionHessian Rp.Quat.fourSlots) x l, (hrp.quaternionHessian Rp.Quat.fourSlots) x l]
    · intro x hx
      apply Rp.Moore.mooreDifferential_pos_of_posDef _ _ (hψpos x hx) (hrpos x hx).posSemidef
      intro hz
      let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have hh := (hrpos x hx).det_pos
      simp only [hz, Rp.Moore.complexify_zero, Matrix.det_zero, lt_self_iff_false] at hh
  · exact ⟨1, zero_lt_one, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
theorem eventually_periodic_moore_defining_lower
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r ψ : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hψ : ContDiff ℝ 2 ψ) (hψp : LatticePeriodic e lat ψ)
    (hrpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef)
    (hψpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef)
    (u : ℕ → CoordinateSpace n 4 → ℝ)
    (hc : TendstoUniformlyOn (fun j x ↦ mooreRealMatrix (quaternionHessian Rp.Quat.fourSlots (u j) x))
      (fun x ↦ mooreRealMatrix (quaternionHessian Rp.Quat.fourSlots ψ x)) atTop {x | r x ≤ 0}) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ j, N ≤ j → ∀ x, r x ≤ 0 →
      c ≤ mooreLinearization (quaternionHessian Rp.Quat.fourSlots (u j)) r x := by
  obtain ⟨c, hcpos, hcmin⟩ := periodic_moore_defining_positive_lower hn e lat hK
    hr hrp hbounded hψ hψp hrpos hψpos
  have hRp : LatticePeriodic e lat (realHessian r) := by
    intro x l
    unfold realHessian
    rw [hrp.fderiv.fderiv x l]
  obtain ⟨M, hM, hRM⟩ := exists_lattice_norm_bound e lat hK hr.continuous hrp hbounded
    (continuous_realHessian hr).continuousOn hRp
  let D : ℝ := (Fintype.card (Fin n × Fin 4) : ℝ)^2 * M + 1
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.mp hc (c / (2 * D)) (by positivity))
  refine ⟨c/2, by positivity, N, ?_⟩
  intro j hj x hx
  have he : ‖mooreRealMatrix (quaternionHessian Rp.Quat.fourSlots (u j) x) -
      mooreRealMatrix (quaternionHessian Rp.Quat.fourSlots ψ x)‖ < c / (2 * D) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hN j hj x hx
  have hb := abs_mooreLinearization_sub_le (quaternionHessian Rp.Quat.fourSlots (u j))
    (quaternionHessian Rp.Quat.fourSlots ψ) hr x
  have hbound : |mooreLinearization (quaternionHessian Rp.Quat.fourSlots (u j)) r x -
      mooreLinearization (quaternionHessian Rp.Quat.fourSlots ψ) r x| ≤ c/2 := by
    calc
      _ ≤ (Fintype.card (Fin n × Fin 4) : ℝ)^2 *
          ‖mooreRealMatrix (quaternionHessian Rp.Quat.fourSlots (u j) x) -
            mooreRealMatrix (quaternionHessian Rp.Quat.fourSlots ψ x)‖ * M :=
        hb.trans (mul_le_mul_of_nonneg_left (hRM x hx) (by positivity))
      _ ≤ D * ‖mooreRealMatrix (quaternionHessian Rp.Quat.fourSlots (u j) x) -
            mooreRealMatrix (quaternionHessian Rp.Quat.fourSlots ψ x)‖ := by
        dsimp [D]
        nlinarith [norm_nonneg (mooreRealMatrix (quaternionHessian Rp.Quat.fourSlots (u j) x) -
          mooreRealMatrix (quaternionHessian Rp.Quat.fourSlots ψ x))]
      _ ≤ D * (c / (2 * D)) := mul_le_mul_of_nonneg_left he.le hD.le
      _ = c/2 := by field_simp
  have hbase := hcmin x hx
  have habs := (abs_le.mp hbound).1
  linarith
end Rp.Dir
end
end
section
open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem periodic_moore_C0_bound_of_barrier
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧
      ∀ A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ),
      (∀ x, r x < 0 → (Rp.Moore.complexify (A x)).PosDef) →
      (∀ x, r x < 0 → c ≤ mooreLinearization A r x) →
      ∀ G : ℝ, 0 ≤ G → ∀ f : CoordinateSpace n 4 → ℝ,
      ContDiff ℝ 2 f → LatticePeriodic e lat f →
      (∀ x, r x = 0 → f x = 0) →
      (∀ x, r x < 0 → |mooreLinearization A f x| ≤ G) →
      ∀ x, r x ≤ 0 → |f x| ≤ B * G := by
  obtain ⟨R, hR, hRb⟩ := exists_lattice_norm_bound e lat hK hr.continuous hrp hbounded
    hr.continuous.continuousOn hrp
  refine ⟨R/c, div_pos hR hc, ?_⟩
  intro A hA hAr G hG f hf hfp hf0 hLf x hx
  have hbound := moore_linearized_barrier_estimate_lattice e lat hK hr hf hrp hfp
    hbounded hA (B := 0) (c := G/c) (fun y hy ↦ ?_)
    (fun y hy ↦ hc.trans_le (hAr y hy)) (fun y hy ↦ by simp [hf0 y hy]) x hx
  · calc
      |f x| ≤ 0 - (G/c) * r x := hbound
      _ = (G/c) * (-r x) := by ring
      _ ≤ (G/c) * R := mul_le_mul_of_nonneg_left
        ((neg_le_abs (r x)).trans (hRb x hx)) (div_nonneg hG hc.le)
      _ = (R/c)*G := by ring
  · calc
      |mooreLinearization A f y| ≤ G := hLf y hy
      _ = (G/c)*c := (div_mul_cancel₀ G hc.ne').symm
      _ ≤ (G/c)*mooreLinearization A r y :=
        mul_le_mul_of_nonneg_left (hAr y hy) (div_nonneg hG hc.le)
theorem eventually_periodic_moore_C0_bound
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r ψ : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hψ : ContDiff ℝ 2 ψ) (hψp : LatticePeriodic e lat ψ)
    (hrpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef)
    (hψpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef)
    (u : ℕ → CoordinateSpace n 4 → ℝ)
    (hc : TendstoUniformlyOn (fun j x ↦ mooreRealMatrix (quaternionHessian Rp.Quat.fourSlots (u j) x))
      (fun x ↦ mooreRealMatrix (quaternionHessian Rp.Quat.fourSlots ψ x)) atTop {x | r x ≤ 0}) :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ j, N ≤ j →
      (∀ x, r x < 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots (u j) x)).PosDef) →
      ∀ G : ℝ, 0 ≤ G → ∀ f : CoordinateSpace n 4 → ℝ,
      ContDiff ℝ 2 f → LatticePeriodic e lat f →
      (∀ x, r x = 0 → f x = 0) →
      (∀ x, r x < 0 → |mooreLinearization (quaternionHessian Rp.Quat.fourSlots (u j)) f x| ≤ G) →
      ∀ x, r x ≤ 0 → |f x| ≤ B * G := by
  obtain ⟨c, hcc, N, hN⟩ := eventually_periodic_moore_defining_lower hn e lat hK hr hrp
    hbounded hψ hψp hrpos hψpos u hc
  obtain ⟨B, hB, hBd⟩ := periodic_moore_C0_bound_of_barrier e lat hK hr hrp hbounded hcc
  exact ⟨B, hB, N, fun j hj hpos ↦ hBd _ hpos (fun x hx ↦ hN j hj x hx.le)⟩
end Rp.Dir
end
end
section
open Set Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore Rp.Hld
theorem continuous_equality_on_regular_closed_sublevel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r f g : E → ℝ} (hr : ContDiff ℝ 1 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ x, r x < 0 → f x = g x) :
    ∀ x, r x ≤ 0 → f x = g x := by
  have hcl := Rp.Weak.closure_strict_sublevel_of_regular r hr hreg
  intro x hx
  have hxcl : x ∈ closure ({x | r x < 0} : Set E) := by
    rw [hcl]
    exact hx
  exact closure_minimal (s := {x | r x < 0})
    (t := {x | f x = g x}) heq (isClosed_eq hf hg) hxcl
theorem mooreLinearization_on_closed_sublevel {n : ℕ}
    {r ψ u F : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hu : ContDiff ℝ 2 u) (hF : Continuous F)
    (heq : ∀ x, r x < 0 → mooreLinearization (quaternionHessian Rp.Quat.fourSlots ψ) u x = F x) :
    ∀ x, r x ≤ 0 → mooreLinearization (quaternionHessian Rp.Quat.fourSlots ψ) u x = F x := by
  have hp : Continuous (fun x : CoordinateSpace n 4 ↦
      (quaternionHessian Rp.Quat.fourSlots ψ x, quaternionHessian Rp.Quat.fourSlots u x)) :=
    (continuous_quaternionHessian Rp.Quat.fourSlots hψ).prodMk
      (continuous_quaternionHessian Rp.Quat.fourSlots hu)
  have hc : Continuous (mooreLinearization (quaternionHessian Rp.Quat.fourSlots ψ) u) :=
    (Rp.Moore.continuous_mooreDifferential n).comp
      (f := fun x : CoordinateSpace n 4 ↦
        (quaternionHessian Rp.Quat.fourSlots ψ x, quaternionHessian Rp.Quat.fourSlots u x)) hp
  exact continuous_equality_on_regular_closed_sublevel hr hreg hc hF heq
theorem mooreLinearization_C2Holder_on_closed_sublevel {n : ℕ}
    {r ψ u F : CoordinateSpace n 4 → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hu : ContDiff ℝ 2 u) (hF : Continuous F)
    (heq : ∀ x, r x < 0 → mooreLinearization (quaternionHessian Rp.Quat.fourSlots ψ) u x = F x)
    (v : Rp.Hld.C2Holder (F := ℝ) hΩD α)
    (hv : ∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x) :
    ∀ x : {x | r x ≤ 0}, Rp.Moore.mooreDifferential n (quaternionHessian Rp.Quat.fourSlots ψ x)
      (Rp.Hld.HolderMap.value (quaternionHessianField hΩD α Rp.Quat.fourSlots v) x) = F x := by
  intro x
  rw [quaternionHessianField_eq_of_secondDerivative_eq Rp.Quat.fourSlots v u x (hv x)]
  exact mooreLinearization_on_closed_sublevel hr hreg hψ hu hF heq x x.property
end Rp.Dir
end
end
section
open Set Module
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore Rp.Hld
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem periodic_moore_C2Holder_jet_of_solution
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r ψ u g : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 1 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hu : ContDiff ℝ 3 u)
    (hup : LatticePeriodic e lat u) (hu0 : ∀ x, r x = 0 → u x = 0)
    (hg : Continuous g)
    (hueq : ∀ x, r x < 0 → mooreLinearization (quaternionHessian Rp.Quat.fourSlots ψ) u x = g x)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : Rp.Hld.C2Holder (F := ℝ) hΩD α,
      v ∈ Rp.Hld.C2Holder.latticeDirichlet e lat ∧ ∃ C : ℝ, 0 < C ∧ ‖v‖ ≤ C ∧
        (∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.value v x = u x) ∧
        (∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.firstDerivative v x = fderiv ℝ u x) ∧
        (∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x) ∧
        (∀ x : {x | r x ≤ 0}, Rp.Moore.mooreDifferential n (quaternionHessian Rp.Quat.fourSlots ψ x)
          (Rp.Hld.HolderMap.value (quaternionHessianField hΩD α Rp.Quat.fourSlots v) x) = g x) := by
  obtain ⟨v, C, hC, hvnorm, hv0, hv1, hv2, hv⟩ :=
    exists_periodic_dirichlet_C2Holder_jet e lat hK hr.continuous hrp hbounded
      (hΩD := hΩD) u hu hup hu0 hα hα1
  refine ⟨v, hv, C, hC, hvnorm, hv0, hv1, hv2, ?_⟩
  exact mooreLinearization_C2Holder_on_closed_sublevel hr hreg hψ
    (hu.of_le (by norm_num)) hg hueq v hv2
end Rp.Dir
end
end
section
open Set Module InnerProductSpace
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  [Fintype ι]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5500 in
omit [FiniteDimensional ℝ P] in
theorem exists_smooth_moore_dirichlet_solution [hSmooth : Fact HypSmooth]
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {r ψ g : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ ∞ ψ) (hψp : LatticePeriodic e lat ψ)
    (hpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef)
    (hg : ContDiff ℝ ∞ g) (hgp : LatticePeriodic e lat g)
    (q : ℕ) (hq : 2 ≤ q) :
    ∃ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ q u ∧ LatticePeriodic e lat u ∧
      (∀ x, r x = 0 → u x = 0) ∧
      (∀ x, r x < 0 → mooreLinearization (quaternionHessian Rp.Quat.fourSlots ψ) u x = g x) := by
  obtain ⟨u,hu⟩ := hSmooth.out n P V ι e lat C r ψ g
    (((smoothData e lat).exists.choose_spec _).mpr
      ⟨hn,hC,hr,hrp,hbounded,hreg,hψ,hψp,hpos,hg,hgp⟩) q hq
  exact ⟨u, ((smoothSolutions e lat r ψ g q).exists.choose_spec u).mp hu⟩
end Rp.Dir
end
end
section
open Set Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Moore Rp.Hld
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  [Fintype ι]
omit [FiniteDimensional ℝ P] in
theorem exists_smooth_moore_dirichlet_C2Holder_solution [hSmooth : Fact HypSmooth]
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r ψ g : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ ∞ ψ) (hψp : LatticePeriodic e lat ψ)
    (hpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef)
    (hg : ContDiff ℝ ∞ g) (hgp : LatticePeriodic e lat g)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u ∧ LatticePeriodic e lat u ∧
      (∀ x, r x = 0 → u x = 0) ∧
      ∃ v : Rp.Hld.C2Holder (F := ℝ) hΩD α,
        v ∈ Rp.Hld.C2Holder.latticeDirichlet e lat ∧ ∃ C : ℝ, 0 < C ∧ ‖v‖ ≤ C ∧
          (∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.value v x = u x) ∧
          (∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.firstDerivative v x = fderiv ℝ u x) ∧
          (∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.secondDerivative v x =
            fderiv ℝ (fderiv ℝ u) x) ∧
          (∀ x : {x | r x ≤ 0}, Rp.Moore.mooreDifferential n (quaternionHessian Rp.Quat.fourSlots ψ x)
            (Rp.Hld.HolderMap.value (quaternionHessianField hΩD α Rp.Quat.fourSlots v) x) = g x) := by
  obtain ⟨u, hu, hup, hu0, hueq⟩ := exists_smooth_moore_dirichlet_solution
    hn e lat hK hr hrp hbounded hreg hψ hψp hpos hg hgp 3 (by norm_num)
  refine ⟨u, hu, hup, hu0, ?_⟩
  exact periodic_moore_C2Holder_jet_of_solution e lat hK (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | norm_num))
    hrp hbounded hreg (hψ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | norm_num)) hu hup hu0 hg.continuous hueq hα hα1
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
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α β M : ℝ}
local instance strongFirstNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance strongFirstNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance strongSecondNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance strongSecondNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
theorem exists_original_exponent_of_jet_limit (hα : 0 ≤ α) (hM : 0 ≤ M)
    (f : ℕ → C2Holder (F := F) hΩK α) (g : C2Holder (F := F) hΩK β)
    (hf : ∀ k, ‖f k‖ ≤ M)
    (hv : ∀ x : K, Tendsto (fun k ↦ C2Holder.value (f k) x) atTop (𝓝 (C2Holder.value g x)))
    (hG : ∀ x : K, Tendsto (fun k ↦ C2Holder.firstDerivative (f k) x) atTop
      (𝓝 (C2Holder.firstDerivative g x)))
    (hH : ∀ x : K, Tendsto (fun k ↦ C2Holder.secondDerivative (f k) x) atTop
      (𝓝 (C2Holder.secondDerivative g x))) :
    ∃ u : C2Holder (F := F) hΩK α, ‖u‖ ≤ M ∧
      C2Holder.value u = C2Holder.value g ∧ C2Holder.firstDerivative u = C2Holder.firstDerivative g ∧
      C2Holder.secondDerivative u = C2Holder.secondDerivative g := by
  have hb₀ (x : K) : ‖C2Holder.value g x‖ ≤ M := by
    apply le_of_tendsto (hv x).norm
    exact Eventually.of_forall fun k ↦ ((C2Holder.value (f k)).norm_coe_le_norm x).trans
      ((C2Holder.norm_value_le (f k)).trans (hf k))
  have hb₁ (x : K) : ‖C2Holder.firstDerivative g x‖ ≤ M := by
    apply le_of_tendsto (hG x).norm
    exact Eventually.of_forall fun k ↦ ((C2Holder.firstDerivative (f k)).norm_coe_le_norm x).trans
      ((C2Holder.norm_firstDerivative_le (f k)).trans (hf k))
  have hb₂ (x : K) : ‖C2Holder.secondDerivative g x‖ ≤ M := by
    apply le_of_tendsto (hH x).norm
    exact Eventually.of_forall fun k ↦ (Rp.Hld.HolderMap.norm_value_le (C2Holder.hessianCLM (f k)) x).trans
      ((C2Holder.norm_hessianCLM_apply_le (f k)).trans (hf k))
  have hh (x y : K) : ‖C2Holder.secondDerivative g x - C2Holder.secondDerivative g y‖ ≤
      M * dist x y ^ α := by
    apply le_of_tendsto ((hH x).sub (hH y)).norm
    exact Eventually.of_forall fun k ↦ (C2Holder.secondDerivative_holder (f k) x y).trans
      (mul_le_mul_of_nonneg_right (hf k) (Real.rpow_nonneg dist_nonneg _))
  let u : C2Holder (F := F) hΩK α :=
    ⟨(C2Holder.value g, C2Holder.firstDerivative g, Rp.Hld.HolderMap.ofBounded hα (C2Holder.secondDerivative g) hh), g.property⟩
  refine ⟨u, ?_, rfl, rfl, rfl⟩
  exact C2Holder.norm_le_of_bounds hα hM u hb₀ hb₁ hb₂ hh
theorem jet_value_tendsto {f : ℕ → C2Holder (F := F) hΩK β}
    {g : C2Holder (F := F) hΩK β} (h : Tendsto f atTop (𝓝 g)) (x : K) :
    Tendsto (fun k ↦ C2Holder.value (f k) x) atTop (𝓝 (C2Holder.value g x)) := by
  have ht := ((C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := β)).continuous.tendsto g).comp h
  exact ((BoundedContinuousFunction.evalCLM ℝ x : (K →ᵇ F) →L[ℝ] F).continuous.tendsto
    (C2Holder.value g)).comp ht
theorem jet_first_tendsto {f : ℕ → C2Holder (F := F) hΩK β}
    {g : C2Holder (F := F) hΩK β} (h : Tendsto f atTop (𝓝 g)) (x : K) :
    Tendsto (fun k ↦ C2Holder.firstDerivative (f k) x) atTop (𝓝 (C2Holder.firstDerivative g x)) := by
  have ht := ((C2Holder.firstDerivativeCLM (F := F) (hΩK := hΩK) (α := β)).continuous.tendsto g).comp h
  exact ((BoundedContinuousFunction.evalCLM ℝ x :
    (K →ᵇ (E →L[ℝ] F)) →L[ℝ] (E →L[ℝ] F)).continuous.tendsto
    (C2Holder.firstDerivative g)).comp ht
theorem jet_second_tendsto {f : ℕ → C2Holder (F := F) hΩK β}
    {g : C2Holder (F := F) hΩK β} (h : Tendsto f atTop (𝓝 g)) (x : K) :
    Tendsto (fun k ↦ C2Holder.secondDerivative (f k) x) atTop (𝓝 (C2Holder.secondDerivative g x)) := by
  have ht := ((C2Holder.secondDerivativeCLM (F := F) (hΩK := hΩK) (α := β)).continuous.tendsto g).comp h
  exact ((BoundedContinuousFunction.evalCLM ℝ x :
    (K →ᵇ (E →L[ℝ] E →L[ℝ] F)) →L[ℝ] (E →L[ℝ] E →L[ℝ] F)).continuous.tendsto
    (C2Holder.secondDerivative g)).comp ht
theorem exists_original_exponent_of_lowerHalf_limit (hα : 0 ≤ α) (hM : 0 ≤ M)
    (f : ℕ → C2Holder (F := F) hΩK α) (g : C2Holder (F := F) hΩK (α / 2))
    (hf : ∀ k, ‖f k‖ ≤ M)
    (hlim : Tendsto (fun k ↦ C2Holder.lowerHalf hα (f k)) atTop (𝓝 g)) :
    ∃ u : C2Holder (F := F) hΩK α, ‖u‖ ≤ M ∧ C2Holder.lowerHalf hα u = g := by
  have hv (x : K) : Tendsto (fun k ↦ C2Holder.value (f k) x) atTop (𝓝 (C2Holder.value g x)) := by
    simpa only [C2Holder.value_lowerHalf] using C2Holder.jet_value_tendsto hlim x
  have hG (x : K) : Tendsto (fun k ↦ C2Holder.firstDerivative (f k) x) atTop
      (𝓝 (C2Holder.firstDerivative g x)) := by
    simpa only [C2Holder.firstDerivative_lowerHalf] using C2Holder.jet_first_tendsto hlim x
  have hH (x : K) : Tendsto (fun k ↦ C2Holder.secondDerivative (f k) x) atTop
      (𝓝 (C2Holder.secondDerivative g x)) := by
    simpa only [C2Holder.secondDerivative_lowerHalf] using C2Holder.jet_second_tendsto hlim x
  obtain ⟨u, hu, huv, huG, huH⟩ :=
    C2Holder.exists_original_exponent_of_jet_limit hα hM f g hf hv hG hH
  refine ⟨u, hu, ?_⟩
  apply Subtype.ext
  exact Prod.ext huv (Prod.ext huG (Rp.Hld.HolderMap.value_injective huH))
end Rp.Hld.C2Holder
end
end
section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise BoundedContinuousFunction
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Hld Rp.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance roughFirstGroup : NormedAddCommGroup (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughFirstSpace : NormedSpace ℝ (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughSecondGroup : NormedAddCommGroup
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughSecondSpace : NormedSpace ℝ
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
theorem quaternionHessianField_lowerHalf {Ω D : Set (CoordinateSpace n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} (hα : 0 ≤ α)
    (u : Rp.Hld.C2Holder (F := ℝ) hΩD α) (x : D) :
    Rp.Hld.HolderMap.value (quaternionHessianField hΩD (α / 2) Rp.Quat.fourSlots (Rp.Hld.C2Holder.lowerHalf hα u)) x =
      Rp.Hld.HolderMap.value (quaternionHessianField hΩD α Rp.Quat.fourSlots u) x := rfl
omit [Fintype ι] in
theorem exists_moore_dirichlet_solution_of_lowerHalf_limit
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M)
    (A : ℕ → D → Matrix (Fin n) (Fin n) Q)
    (A₀ : D → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, Tendsto (fun j ↦ A j x) atTop (𝓝 (A₀ x)))
    (F : ℕ → D → ℝ) (F₀ : D → ℝ)
    (hF : ∀ x, Tendsto (fun j ↦ F j x) atTop (𝓝 (F₀ x)))
    (Φ : ℕ → Rp.Hld.C2Holder (F := ℝ) hΩD α) (hΦ : ∀ j, ‖Φ j‖ ≤ M)
    (hmem : ∀ j, Φ j ∈ Rp.Hld.C2Holder.latticeDirichlet e lat)
    (heq : ∀ j x, Rp.Moore.mooreDifferential n (A j x)
      (Rp.Hld.HolderMap.value (quaternionHessianField hΩD α Rp.Quat.fourSlots (Φ j)) x) = F j x)
    (g : Rp.Hld.C2Holder (F := ℝ) hΩD (α / 2))
    (hlim : Tendsto (fun j ↦ Rp.Hld.C2Holder.lowerHalf hα (Φ j)) atTop (𝓝 g)) :
    ∃ u : Rp.Hld.C2Holder (F := ℝ) hΩD α, ‖u‖ ≤ M ∧
      u ∈ Rp.Hld.C2Holder.latticeDirichlet e lat ∧
      (∀ x, Rp.Moore.mooreDifferential n (A₀ x)
        (Rp.Hld.HolderMap.value (quaternionHessianField hΩD α Rp.Quat.fourSlots u) x) = F₀ x) ∧
      Rp.Hld.C2Holder.lowerHalf hα u = g := by
  obtain ⟨u, hu, hug⟩ := Rp.Hld.C2Holder.exists_original_exponent_of_lowerHalf_limit hα hM Φ g hΦ hlim
  have hg : g ∈ Rp.Hld.C2Holder.latticeDirichlet e lat :=
    (Rp.Hld.C2Holder.isClosed_latticeDirichlet e lat).mem_of_tendsto hlim
      (Eventually.of_forall (fun j ↦ hmem j))
  have humem : u ∈ Rp.Hld.C2Holder.latticeDirichlet e lat := by
    rw [← hug] at hg
    exact hg
  refine ⟨u, hu, humem, ?_, hug⟩
  intro x
  have hH := quaternionHessianField_tendsto Rp.Quat.fourSlots hlim x
  have hprod := ((Rp.Moore.continuous_mooreDifferential n).tendsto
    (A₀ x, Rp.Hld.HolderMap.value (quaternionHessianField hΩD (α / 2) Rp.Quat.fourSlots g) x)).comp
    ((hA x).prodMk_nhds hH)
  have heqg : Rp.Moore.mooreDifferential n (A₀ x)
      (Rp.Hld.HolderMap.value (quaternionHessianField hΩD (α / 2) Rp.Quat.fourSlots g) x) = F₀ x := by
    apply tendsto_nhds_unique hprod
    simpa only [Function.comp_def, quaternionHessianField_lowerHalf, heq] using hF x
  simpa only [← hug, quaternionHessianField_lowerHalf] using heqg
omit [Fintype ι] in
theorem exists_moore_dirichlet_solution_of_subsequence
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M)
    (A : ℕ → D → Matrix (Fin n) (Fin n) Q)
    (A₀ : D → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, Tendsto (fun j ↦ A j x) atTop (𝓝 (A₀ x)))
    (F : ℕ → D → ℝ) (F₀ : D → ℝ)
    (hF : ∀ x, Tendsto (fun j ↦ F j x) atTop (𝓝 (F₀ x)))
    (Φ : ℕ → Rp.Hld.C2Holder (F := ℝ) hΩD α) (hΦ : ∀ j, ‖Φ j‖ ≤ M)
    (hmem : ∀ j, Φ j ∈ Rp.Hld.C2Holder.latticeDirichlet e lat)
    (heq : ∀ j x, Rp.Moore.mooreDifferential n (A j x)
      (Rp.Hld.HolderMap.value (quaternionHessianField hΩD α Rp.Quat.fourSlots (Φ j)) x) = F j x)
    (hcompact : ∃ g : Rp.Hld.C2Holder (F := ℝ) hΩD (α / 2), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun j ↦ Rp.Hld.C2Holder.lowerHalf hα (Φ (φ j))) atTop (𝓝 g)) :
    ∃ v : Rp.Hld.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ M ∧
      v ∈ Rp.Hld.C2Holder.latticeDirichlet e lat ∧
      ∀ x, Rp.Moore.mooreDifferential n (A₀ x)
        (Rp.Hld.HolderMap.value (quaternionHessianField hΩD α Rp.Quat.fourSlots v) x) = F₀ x := by
  obtain ⟨g, φ, hφ, hlim⟩ := hcompact
  obtain ⟨v, hvnorm, hvmem, hveq, _⟩ := exists_moore_dirichlet_solution_of_lowerHalf_limit
    e lat hα hM (fun j ↦ A (φ j)) A₀
    (fun x ↦ (hA x).comp hφ.tendsto_atTop)
    (fun j x ↦ F (φ j) x) F₀ (fun x ↦ (hF x).comp hφ.tendsto_atTop)
    (fun j ↦ Φ (φ j)) (fun j ↦ hΦ (φ j)) (fun j ↦ hmem (φ j))
    (fun j ↦ heq (φ j)) g hlim
  exact ⟨v, hvnorm, hvmem, hveq⟩
theorem exists_moore_dirichlet_solution_of_smooth_approximants [NeZero n]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α M : ℝ}
    (hα : 0 < α) (hM : 0 ≤ M)
    (A : ℕ → {x | r x ≤ 0} → Matrix (Fin n) (Fin n) Q)
    (A₀ : {x | r x ≤ 0} → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, Tendsto (fun j ↦ A j x) atTop (𝓝 (A₀ x)))
    (F : ℕ → CoordinateSpace n 4 → ℝ) (F₀ : {x | r x ≤ 0} → ℝ)
    (hF : ∀ x : {x | r x ≤ 0}, Tendsto (fun j ↦ F j x) atTop (𝓝 (F₀ x)))
    (u : ℕ → CoordinateSpace n 4 → ℝ) (hu : ∀ j, ContDiff ℝ 2 (u j))
    (hup : ∀ j, LatticePeriodic e lat (u j))
    (Φ : ℕ → Rp.Hld.C2Holder (F := ℝ) hΩD α) (hΦ : ∀ j, ‖Φ j‖ ≤ M)
    (hmem : ∀ j, Φ j ∈ Rp.Hld.C2Holder.latticeDirichlet e lat)
    (hv : ∀ j (x : {x | r x ≤ 0}), Rp.Hld.C2Holder.value (Φ j) x = u j x)
    (hD : ∀ j (x : {x | r x ≤ 0}), Rp.Hld.C2Holder.firstDerivative (Φ j) x = fderiv ℝ (u j) x)
    (hDD : ∀ j (x : {x | r x ≤ 0}), Rp.Hld.C2Holder.secondDerivative (Φ j) x = fderiv ℝ (fderiv ℝ (u j)) x)
    (heq : ∀ j x, Rp.Moore.mooreDifferential n (A j x)
      (Rp.Hld.HolderMap.value (quaternionHessianField hΩD α Rp.Quat.fourSlots (Φ j)) x) = F j x) :
    ∃ v : Rp.Hld.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ M ∧
      v ∈ Rp.Hld.C2Holder.latticeDirichlet e lat ∧
      ∀ x, Rp.Moore.mooreDifferential n (A₀ x)
        (Rp.Hld.HolderMap.value (quaternionHessianField hΩD α Rp.Quat.fourSlots v) x) = F₀ x := by
  apply exists_moore_dirichlet_solution_of_subsequence e lat hα.le hM A A₀ hA
    (fun j x ↦ F j x) F₀ hF Φ hΦ hmem heq
  exact exists_closed_banach_subsequence e lat hK hr hrp hbounded hreg
    hα hM u hu hup Φ hΦ hv hD hDD
end Rp.Dir
end
end
section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder BoundedContinuousFunction
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Hld Rp.Moore
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance roughSupFirstGroup : NormedAddCommGroup (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughSupFirstSpace : NormedSpace ℝ (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughSupSecondGroup : NormedAddCommGroup
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughSupSecondSpace : NormedSpace ℝ
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
public def MooreDirichletSchauderSupEstimate
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ)
    (A : D → Matrix (Fin n) (Fin n) Q) (C : ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∀ F : CoordinateSpace n 4 → ℝ,
    (∀ x : D, |F x| ≤ B) →
    (∀ x y : D, |F x - F y| ≤ B * dist x y ^ α) →
    ∀ v : Rp.Hld.C2Holder (F := ℝ) hΩD α,
      v ∈ Rp.Hld.C2Holder.latticeDirichlet e lat →
      ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u → LatticePeriodic e lat u →
      (∀ x, x ∈ D → x ∉ Ω → u x = 0) →
      (∀ x : D, Rp.Hld.C2Holder.value v x = u x) →
      (∀ x : D, Rp.Hld.C2Holder.firstDerivative v x = fderiv ℝ u x) →
      (∀ x : D, Rp.Hld.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x : D, Rp.Moore.mooreDifferential n (A x)
        (Rp.Hld.HolderMap.value (quaternionHessianField hΩD α Rp.Quat.fourSlots v) x) = F x) →
      ‖v‖ ≤ C * (B + ‖Rp.Hld.C2Holder.value v‖)
omit [Fintype ι] in
theorem moore_schauder_bound_of_C0
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r : CoordinateSpace n 4 → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α C B G : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    (hest : MooreDirichletSchauderSupEstimate e lat hΩD α (fun x ↦ A x) C)
    (hbound : ∀ u : CoordinateSpace n 4 → ℝ,
      ContDiff ℝ 2 u → LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 → |mooreLinearization A u x| ≤ G) →
      ∀ x, r x ≤ 0 → |u x| ≤ B * G)
    (F : CoordinateSpace n 4 → ℝ)
    (hF : ∀ x : {x | r x ≤ 0}, |F x| ≤ G)
    (hFH : ∀ x y : {x | r x ≤ 0}, |F x - F y| ≤ G * dist x y ^ α)
    (u : CoordinateSpace n 4 → ℝ) (hu : ContDiff ℝ 3 u)
    (hup : LatticePeriodic e lat u) (hu0 : ∀ x, r x = 0 → u x = 0)
    (v : Rp.Hld.C2Holder (F := ℝ) hΩD α) (hv : v ∈ Rp.Hld.C2Holder.latticeDirichlet e lat)
    (hv0 : ∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.value v x = u x)
    (hv1 : ∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.firstDerivative v x = fderiv ℝ u x)
    (hv2 : ∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x)
    (heq : ∀ x : {x | r x ≤ 0}, Rp.Moore.mooreDifferential n (A x)
      (Rp.Hld.HolderMap.value (quaternionHessianField hΩD α Rp.Quat.fourSlots v) x) = F x) :
    ‖v‖ ≤ (C * (1 + B)) * G := by
  have hLu (x : CoordinateSpace n 4) (hx : r x < 0) :
      |mooreLinearization A u x| ≤ G := by
    have hx' := heq ⟨x, hx.le⟩
    rw [quaternionHessianField_eq_of_secondDerivative_eq Rp.Quat.fourSlots v u ⟨x, hx.le⟩
      (hv2 ⟨x, hx.le⟩)] at hx'
    change |Rp.Moore.mooreDifferential n (A x) (quaternionHessian Rp.Quat.fourSlots u x)| ≤ G
    rw [hx']
    exact hF ⟨x, hx.le⟩
  have hvB : ‖Rp.Hld.C2Holder.value v‖ ≤ B * G :=
    (BoundedContinuousFunction.norm_le (mul_nonneg hB hG)).2 (fun x ↦ by
      simpa only [Real.norm_eq_abs, hv0] using
        hbound u (hu.of_le (by norm_num)) hup hu0 hLu x x.property)
  calc
    ‖v‖ ≤ C * (G + ‖Rp.Hld.C2Holder.value v‖) := hest G hG F hF hFH v hv u hu hup
      (fun x hx hx' ↦ hu0 x (le_antisymm hx (not_lt.mp hx'))) hv0 hv1 hv2 heq
    _ ≤ C * (G + B * G) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hvB) hC
    _ = (C * (1 + B)) * G := by ring
variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
omit [FiniteDimensional ℝ P] in
theorem exists_rough_moore_solution_of_schauder_and_C0 [hSmooth : Fact HypSmooth]
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α C B : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (ψ : ℕ → CoordinateSpace n 4 → ℝ)
    (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) (hψp : ∀ j, LatticePeriodic e lat (ψ j))
    (hpos : ∀ j x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots (ψ j) x)).PosDef)
    (A₀ : {x | r x ≤ 0} → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x : {x | r x ≤ 0}, Tendsto
      (fun j ↦ quaternionHessian Rp.Quat.fourSlots (ψ j) x) atTop (𝓝 (A₀ x)))
    (hestimate : ∀ j, MooreDirichletSchauderSupEstimate e lat hΩD α
      (fun x ↦ quaternionHessian Rp.Quat.fourSlots (ψ j) x) C)
    (hbound : ∀ j G, 0 ≤ G → ∀ u : CoordinateSpace n 4 → ℝ,
      ContDiff ℝ 2 u → LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 → |mooreLinearization (quaternionHessian Rp.Quat.fourSlots (ψ j)) u x| ≤ G) →
      ∀ x, r x ≤ 0 → |u x| ≤ B * G)
    (f : Rp.Hld.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat) :
    ∃ v : Rp.Hld.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ (C * (1 + B)) * ‖f‖ ∧
      v ∈ Rp.Hld.C2Holder.latticeDirichlet e lat ∧
      ∀ x, Rp.Moore.mooreDifferential n (A₀ x)
        (Rp.Hld.HolderMap.value (quaternionHessianField hΩD α Rp.Quat.fourSlots v) x) = Rp.Hld.HolderMap.value f.val x := by
  let : NeZero n := ⟨by omega⟩
  have hD : LatticePeriodic e lat (fun x ↦ x ∈ ({x | r x ≤ 0} : Set (CoordinateSpace n 4))) :=
    hrp.comp (fun t ↦ t ≤ 0)
  obtain ⟨F, hFs, hFp, hFB, hFH, hFlim⟩ :=
    exists_fourSlot_periodic_smooth_holder_approximation e lat hD hα hα1 f.val f.property
  have hsol (j : ℕ) := exists_smooth_moore_dirichlet_C2Holder_solution hn e lat hK
    hr hrp hbounded hreg (hψ j) (hψp j) (hpos j) (hFs j) (hFp j) (hΩD := hΩD) hα.le hα1
  choose u hu hup hu0 v hv D hDp hvD hv0 hv1 hv2 heq using hsol
  have hvnorm (j : ℕ) : ‖v j‖ ≤ (C * (1 + B)) * ‖f‖ :=
    moore_schauder_bound_of_C0 e lat hC hB (norm_nonneg f) _ (hestimate j)
      (hbound j ‖f‖ (norm_nonneg f)) (F j) (fun x ↦ hFB j x) (fun x y ↦ hFH j x y)
      (u j) (hu j) (hup j) (hu0 j) (v j) (hv j) (hv0 j) (hv1 j) (hv2 j) (heq j)
  exact exists_moore_dirichlet_solution_of_smooth_approximants e lat hK
    (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | norm_num)) hrp hbounded hreg hα
    (mul_nonneg (mul_nonneg hC (by linarith)) (norm_nonneg f))
    (fun j x ↦ quaternionHessian Rp.Quat.fourSlots (ψ j) x) A₀ hA F (Rp.Hld.HolderMap.value f.val)
    (fun x ↦ hFlim.tendsto_at x) u (fun j ↦ (hu j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | norm_num)) hup v hvnorm hv
    hv0 hv1 hv2 heq
end Rp.Dir
end
end
section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Hld Rp.Moore Rp.Green
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def UniformPeriodicMooreSchauderEstimate
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) : Prop :=
  ∀ lam M : ℝ, 0 < lam → 0 < M → ∃ C : ℝ, 0 < C ∧
    ∀ ψ : CoordinateSpace n 4 → ℝ, ContDiff ℝ ∞ ψ → LatticePeriodic e lat ψ →
    (∀ x ∈ D, (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef) →
    (∀ x ∈ D, ∀ v : CoordinateSpace n 4,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v (detRealOperator (quaternionHessian Rp.Quat.fourSlots ψ x) v)) →
    (∀ x ∈ D, ‖detRealOperator (quaternionHessian Rp.Quat.fourSlots ψ x)‖ ≤ M) →
    (∀ x ∈ D, ∀ y ∈ D,
      ‖detRealOperator (quaternionHessian Rp.Quat.fourSlots ψ x) -
        detRealOperator (quaternionHessian Rp.Quat.fourSlots ψ y)‖ ≤ M * dist x y ^ α) →
    MooreDirichletSchauderSupEstimate e lat hΩD α
      (fun x ↦ quaternionHessian Rp.Quat.fourSlots ψ x) C
variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V] in
theorem exists_positive_schauder_approximation
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hschauder : UniformPeriodicMooreSchauderEstimate e lat hΩD α)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef) :
    ∃ u : ℕ → CoordinateSpace n 4 → ℝ, ∃ S : ℝ, 0 < S ∧
      (∀ j, ContDiff ℝ ∞ (u j)) ∧ (∀ j, LatticePeriodic e lat (u j)) ∧
      (∀ j x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots (u j) x)).PosDef) ∧
      TendstoUniformlyOn (fun j x ↦ quaternionHessian Rp.Quat.fourSlots (u j) x)
        (quaternionHessian Rp.Quat.fourSlots ψ) atTop {x | r x ≤ 0} ∧
      TendstoUniformlyOn (fun j x ↦ mooreRealMatrix (quaternionHessian Rp.Quat.fourSlots (u j) x))
        (fun x ↦ mooreRealMatrix (quaternionHessian Rp.Quat.fourSlots ψ x)) atTop {x | r x ≤ 0} ∧
      (∀ j, MooreDirichletSchauderSupEstimate e lat hΩD α
        (fun x ↦ quaternionHessian Rp.Quat.fourSlots (u j) x) S) := by
  obtain ⟨u, O, lam, M, hO, hDO, hlam, hM, hu, hup, hupos, hdiv,
    hell, hnorm, hholder, hmatnorm, hmatholder, hHlim, hOlim, hMlim⟩ :=
    Rp.Coef.exists_periodic_admissible_cofactor_approximation hn e lat hK
      hr hrp hbounded ψ hψ hψp hψpos hα hα1
  obtain ⟨S, hS, hSb⟩ := hschauder lam M hlam hM
  refine ⟨u, S, hS, hu, hup, hupos, hHlim, hMlim, ?_⟩
  intro j
  exact hSb (u j) (hu j) (hup j) (hupos j)
    (fun x hx ↦ hell j x (hDO hx)) (hnorm j) (hholder j)
omit [FiniteDimensional ℝ P] in
theorem exists_rough_moore_solution_of_convergent_cofactor_family [hSmooth : Fact HypSmooth]
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α S : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hS : 0 < S)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef)
    (u : ℕ → CoordinateSpace n 4 → ℝ)
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (hup : ∀ j, LatticePeriodic e lat (u j))
    (hupos : ∀ j x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots (u j) x)).PosDef)
    (hHlim : TendstoUniformlyOn (fun j x ↦ quaternionHessian Rp.Quat.fourSlots (u j) x)
      (quaternionHessian Rp.Quat.fourSlots ψ) atTop {x | r x ≤ 0})
    (hMlim : TendstoUniformlyOn (fun j x ↦ mooreRealMatrix (quaternionHessian Rp.Quat.fourSlots (u j) x))
      (fun x ↦ mooreRealMatrix (quaternionHessian Rp.Quat.fourSlots ψ x)) atTop {x | r x ≤ 0})
    (hSest : ∀ j, MooreDirichletSchauderSupEstimate e lat hΩD α
      (fun x ↦ quaternionHessian Rp.Quat.fourSlots (u j) x) S) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : Rp.Hld.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat,
      ∃ v : Rp.Hld.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ C * ‖f‖ ∧
        v ∈ Rp.Hld.C2Holder.latticeDirichlet e lat ∧
        ∀ x : {x | r x ≤ 0}, Rp.Moore.mooreDifferential n (quaternionHessian Rp.Quat.fourSlots ψ x)
          (Rp.Hld.HolderMap.value (quaternionHessianField hΩD α Rp.Quat.fourSlots v) x) =
            Rp.Hld.HolderMap.value f.val x := by
  obtain ⟨B, hB, N, hNb⟩ := eventually_periodic_moore_C0_bound hn e lat hK
    (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hrp hbounded (hψ.of_le (by norm_num)) hψp hrpos hψpos u hMlim
  refine ⟨S * (1 + B), mul_pos hS (by linarith), ?_⟩
  intro f
  apply exists_rough_moore_solution_of_schauder_and_C0 hn e lat hK hr hrp hbounded hreg
    hα hα1 hS.le hB.le (fun j ↦ u (N + j)) (fun j ↦ hu (N + j))
    (fun j ↦ hup (N + j)) (fun j ↦ hupos (N + j))
    (fun x ↦ quaternionHessian Rp.Quat.fourSlots ψ x) ?_ (fun j ↦ hSest (N + j)) ?_ f
  · intro x
    exact ((Rp.Coef.tendstoUniformlyOn_nat_add hHlim N).tendsto_at x.property)
  · intro j G hG
    exact hNb (N + j) (by omega) (fun x hx ↦ hupos (N + j) x hx.le) G hG
omit [FiniteDimensional ℝ P] in
theorem exists_C3_moore_dirichlet_solution_of_uniform_schauder [hSmooth : Fact HypSmooth]
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hschauder : UniformPeriodicMooreSchauderEstimate e lat hΩD α)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (Rp.Moore.complexify (quaternionHessian Rp.Quat.fourSlots ψ x)).PosDef) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : Rp.Hld.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat,
      ∃ v : Rp.Hld.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ C * ‖f‖ ∧
        v ∈ Rp.Hld.C2Holder.latticeDirichlet e lat ∧
        ∀ x : {x | r x ≤ 0}, Rp.Moore.mooreDifferential n (quaternionHessian Rp.Quat.fourSlots ψ x)
          (Rp.Hld.HolderMap.value (quaternionHessianField hΩD α Rp.Quat.fourSlots v) x) =
            Rp.Hld.HolderMap.value f.val x := by
  obtain ⟨u, S, hS, hu, hup, hupos, hHlim, hMlim, hSest⟩ :=
    exists_positive_schauder_approximation hn e lat hK hr.continuous hrp hbounded
      hα.le hα1 hschauder ψ hψ hψp hψpos
  exact exists_rough_moore_solution_of_convergent_cofactor_family hn e lat hK hr hrp hbounded
    hreg hrpos hα hα1 hS ψ hψ hψp hψpos u hu hup hupos hHlim hMlim hSest
end Rp.Dir
end
end
section
open Set Module InnerProductSpace
noncomputable section
namespace Rp.Dir
open Rp.Hld
variable {m : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5500 in
theorem uniform_periodic_schauder [hSchauder : Fact HypSchauder] (hm : 3 ≤ m)
    (e : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    (r : (EuclideanSpace ℝ (Fin m)) → ℝ) (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {α ell Λ N : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ A : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)), Continuous A →
      (∀ x, r x ≤ 0 → (A x).toLinearMap.IsSymmetric) →
      (∀ x, r x ≤ 0 → ∀ v : (EuclideanSpace ℝ (Fin m)), ell*‖v‖^2 ≤ inner ℝ v (A x v)) →
      (∀ x, r x ≤ 0 → ∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v (A x v) ≤ Λ*‖v‖^2) →
      (∀ x, r x ≤ 0 → ‖A x‖ ≤ N) →
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖A x-A y‖ ≤ N*dist x y^α) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u → LatticePeriodic e b u →
      (∀ x, r x = 0 → u x = 0) →
      ∀ (F : (EuclideanSpace ℝ (Fin m)) → ℝ) (B : ℝ), 0 ≤ B →
      (∀ x, r x ≤ 0 → |F x| ≤ B) →
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → |F x-F y| ≤ B*dist x y^α) →
      (∀ x, r x ≤ 0 → Rp.Ell.ellipticTrace A u x = F x) →
      ∀ U : Rp.Hld.C2Holder (F := ℝ) hΩD α,
      (∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.value U x = u x) →
      (∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : {x | r x ≤ 0}, Rp.Hld.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      ‖U‖ ≤ C*(B+‖Rp.Hld.C2Holder.value U‖) := by
  obtain ⟨C,hC⟩ := hSchauder.out m P V ι e b K r
    (((schauderData e b).exists.choose_spec _).mpr ⟨hm,hK,hr,hrp,hbounded,hreg⟩)
    α ell Λ N hα hα1 hell hΛ hN
  exact ⟨C, ((schauderBounds e b r α ell Λ N).exists.choose_spec C).mp hC⟩
end Rp.Dir
end
end
section
open Set Module InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Rp.Dir
open Rp.Quat Rp.Ell Rp.Hld
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance mooreGlobalFirstGroup : NormedAddCommGroup (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance mooreGlobalFirstSpace : NormedSpace ℝ (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance mooreGlobalSecondGroup : NormedAddCommGroup
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance mooreGlobalSecondSpace : NormedSpace ℝ
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
theorem uniform_periodic_moore_schauder [hSchauder : Fact HypSchauder]
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    (r : CoordinateSpace n 4 → ℝ) (hr : ContDiff ℝ 3 r)
    (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    UniformPeriodicMooreSchauderEstimate e b hΩD α := by
  intro lam M hlam hM
  let L := (flattenFourSlots n).symm
  let e' := L.toContinuousLinearEquiv.trans e
  let r' := r ∘ L
  have hgeometry := fourSlot_schauder_geometry e b hr hrp hbounded hreg
  have hΩD' : L ⁻¹' {x | r x < 0} ⊆ L ⁻¹' {x | r x ≤ 0} := preimage_mono hΩD
  obtain ⟨C, hC, hest⟩ := uniform_periodic_schauder (m := n * 4) (by omega)
    e' b hK r' hgeometry.1 hgeometry.2.1 hgeometry.2.2.1 hgeometry.2.2.2
    (hΩD := hΩD') hα hα1 hlam hM.le hM.le
  refine ⟨C, hC, ?_⟩
  intro ψ hψ _hψp _hpos hlower hnorm hholder B hB F hFn hFh U _hUD u hu hup hu0 hU0 hU1 hU2 heq
  let A := fun x => detRealOperator (quaternionHessian Rp.Quat.fourSlots ψ x)
  let A' := fun x => isometryConjugate L (A (L x))
  have hAc : Continuous A := continuous_moore_schauder_coefficient (hψ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
  have hA'c : Continuous A' := continuous_isometryConjugate_field L A hAc
  have hA's : ∀ x, r' x ≤ 0 → (A' x).toLinearMap.IsSymmetric := by
    intro x _
    exact isometryConjugate_isSymmetric L _ (detRealOperator_isSymmetric _)
  have hA'l : ∀ x, r' x ≤ 0 → ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A' x v) := by
    intro x hx v
    calc
      lam * ‖v‖ ^ 2 = lam * ‖L v‖ ^ 2 := by rw [L.norm_map]
      _ ≤ inner ℝ (L v) (A (L x) (L v)) := hlower (L x) hx (L v)
      _ = inner ℝ (A (L x) (L v)) (L v) := real_inner_comm _ _
      _ = inner ℝ (A' x v) v := (inner_isometryConjugate L (A (L x)) v v).symm
      _ = inner ℝ v (A' x v) := real_inner_comm _ _
  have hA'n : ∀ x, r' x ≤ 0 → ‖A' x‖ ≤ M := by
    intro x hx
    simpa only [A', norm_isometryConjugate] using hnorm (L x) hx
  have hA'u : ∀ x, r' x ≤ 0 → ∀ v, inner ℝ v (A' x v) ≤ M * ‖v‖ ^ 2 := by
    intro x hx v
    exact inner_operator_upper_of_norm_le _ (hA'n x hx) v
  have hA'h : ∀ x, r' x ≤ 0 → ∀ y, r' y ≤ 0 →
      ‖A' x - A' y‖ ≤ M * dist x y ^ α := by
    intro x hx y hy
    exact isometryConjugate_holder L A hholder hx hy
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  obtain ⟨W, hwu, hWnorm, hW0, hW1, hW2⟩ :=
    exists_C2Holder_isometry_pullback hΩ hΩD hα.le L u hu U hU0 hU1 hU2
  have hwperiodic : LatticePeriodic e' b (u ∘ L) := hup.comp_domain_equiv L.toContinuousLinearEquiv
  have hwzero : ∀ x, r' x = 0 → (u ∘ L) x = 0 := by
    intro x hx
    change r (L x) = 0 at hx
    exact hu0 (L x) hx.le (not_lt.mpr hx.ge)
  have hF'n : ∀ x, r' x ≤ 0 → |(F ∘ L) x| ≤ B := by
    intro x hx
    exact hFn ⟨L x, hx⟩
  have hF'h : ∀ x, r' x ≤ 0 → ∀ y, r' y ≤ 0 →
      |(F ∘ L) x - (F ∘ L) y| ≤ B * dist x y ^ α := by
    intro x hx y hy
    simpa only [Function.comp_apply, Subtype.dist_eq, L.isometry.dist_eq] using
      hFh ⟨L x, hx⟩ ⟨L y, hy⟩
  have heq' : ∀ x, r' x ≤ 0 → Rp.Ell.ellipticTrace A' (u ∘ L) x = (F ∘ L) x := by
    intro x hx
    rw [ellipticTrace_isometry_pullback L A u (hu.of_le (by norm_num))]
    exact ellipticTrace_eq_of_moore_jet_equation
      (quaternionHessian Rp.Quat.fourSlots ψ) u (hu.of_le (by norm_num)) U hU2 F heq (L x) hx
  have hWvalue : ‖Rp.Hld.C2Holder.value W‖ ≤ ‖Rp.Hld.C2Holder.value U‖ := by
    apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro x
    rw [hW0, ← hU0 ⟨L x, x.property⟩]
    exact (Rp.Hld.C2Holder.value U).norm_coe_le_norm _
  calc
    ‖U‖ = ‖W‖ := hWnorm.symm
    _ ≤ C * (B + ‖Rp.Hld.C2Holder.value W‖) :=
      hest A' hA'c hA's hA'l hA'u hA'n hA'h (u ∘ L) hwu hwperiodic hwzero
        (F ∘ L) B hB hF'n hF'h heq' W hW0 hW1 hW2
    _ ≤ C * (B + ‖Rp.Hld.C2Holder.value U‖) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hWvalue) hC.le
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
omit [FiniteDimensional ℝ P] in
theorem exists_C3_moore_dirichlet_solution_unconditional [hSmooth : Fact HypSmooth] [hSchauder : Fact HypSchauder]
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
  exact exists_C3_moore_dirichlet_solution_of_uniform_schauder
    hn e lat hK hr hrp hbounded hreg hrpos hα hα1.le
    (uniform_periodic_moore_schauder hn e lat hK r (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      hrp hbounded hreg hα hα1) ψ hψ hψp hψpos
end Rp.Dir
end
end

open Rp.Dir
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5500 in
theorem OMA.solution : OMA.R_wpc_local_smoothing_conjecture_R4_H1_R1_H1_R1.H3 := by
  intro p0 p1
  letI : Fact HypSmooth := ⟨p0⟩
  letI : Fact HypSchauder := ⟨p1⟩
  intro n P V ι _ _ _ _ _ _ _
  dsimp only
  intro e b K r ψ α hd
  obtain ⟨hn,hK,hr,hrp,hbounded,hreg,hrpos,hne,hα,hα1,hψ,hψp,hpos⟩ := ((linearData e b).exists.choose_spec _).mp hd
  letI : Nonempty {x | r x ≤ 0} := hne
  obtain ⟨C,hC⟩ := exists_C3_moore_dirichlet_solution_unconditional hn e b hK hr hrp hbounded hreg hrpos
    (hΩD := fun _ hx => (show r _ < 0 from hx).le) hα hα1 ψ hψ hψp hpos
  exact ⟨C, ((linearBounds e b r ψ α).exists.choose_spec C).mpr hC⟩
