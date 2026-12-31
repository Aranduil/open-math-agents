import OMAStatements.S_mo_13394
import Mathlib

/-!
Credits: statement @Dugongue (#11642); R2 #397169 & H1 #397975 & H2 #397976 & H3 #397978 @kent234535;
adapted from Antonio Acuaviva (`ahacua/scalar-plus-nuclear`, Apache-2.0); R1 framing @UlteriorAI.
-/

/-!
本归约采用 Acuaviva 的实空间构造（https://hexagonmath.org/2612.04062v1）。
H1 是可逐步选取的有限维分解及延拓估计。H2 从这些分解构造实 Banach 空间，
在其上每个算子减去适当的标量算子后都绝对 2-可和。H3 给出所需的 Pietsch 分解。
迹计算及分解的表述改编自上游 reductions/mo-13394.R1.lean（UlteriorAI）。

For the real Dosev–Johnson conjecture, subtract scalars from the two factors
and apply Pietsch factorization to their product-valued map. The trace comparison takes
place on the actual finite-dimensional range of the commutator.

Bill Johnson suggested scalar-plus-nuclear operators in the original question
(https://mathoverflow.net/questions/13394). The factorization route uses
A. Pietsch, Absolut p-summierende Abbildungen in normierten Räumen (1967),
https://doi.org/10.4064/sm-28-3-333-353. For the trace ideal formed by products
of two 2-summing operators see Pietsch, Traces of operators and their history,
section 11, https://doi.org/10.12697/ACUTM.2014.18.06.
-/

namespace OMA.R_mo_13394_R2

open scoped InnerProductSpace
open OMA.S_mo_13394

section Diagonal

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem hasSum_coordinates (b : HilbertBasis ι ℝ H) (f : H →L[ℝ] ℝ) (x : H) :
    HasSum (fun i => ⟪b i, x⟫_ℝ * f (b i)) (f x) := by
  simpa only [map_smul, smul_eq_mul, HilbertBasis.repr_apply_apply] using
    f.hasSum (b.hasSum_repr x)

/-- The diagonal sum of a map factored through a finite-dimensional space
is the ordinary trace after reversing the factors. -/
theorem hasSum_finite_trace {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [FiniteDimensional ℝ R] (b : HilbertBasis ι ℝ H) (v : R →L[ℝ] H) (s : H →L[ℝ] R) :
    HasSum (fun i => ⟪b i, v (s (b i))⟫_ℝ)
      (LinearMap.trace ℝ R (s.toLinearMap ∘ₗ v.toLinearMap)) := by
  classical
  let c := Module.finBasis ℝ R
  let f (j : Fin (Module.finrank ℝ R)) := (LinearMap.toContinuousLinearMap (c.coord j)).comp s
  have hsum := hasSum_sum (s := Finset.univ) (fun j _ => hasSum_coordinates b (f j) (v (c j)))
  convert hsum using 1
  · funext i
    have hexp := congrArg (fun x : R => ⟪b i, v x⟫_ℝ) (c.sum_repr (s (b i)))
    change ⟪b i, v (s (b i))⟫_ℝ = ∑ j, ⟪b i, v (c j)⟫_ℝ * (c.repr (s (b i))) j
    simpa only [map_sum, map_smul, inner_sum, real_inner_smul_right, mul_comm] using hexp.symm
  · simp [LinearMap.trace_eq_matrix_trace ℝ c, Matrix.trace, LinearMap.toMatrix_apply, f]

/-- Parseval turns square summability of the columns into square summability
of all matrix entries. -/
private theorem summable_matrix_sq (b : HilbertBasis ι ℝ H) (D : H →L[ℝ] H)
    (hD : Summable fun i => ‖D (b i)‖ ^ 2) :
    Summable fun ij : ι × ι => ⟪b ij.2, D (b ij.1)⟫_ℝ ^ 2 := by
  have col (i : ι) : HasSum (fun j => ⟪b j, D (b i)⟫_ℝ ^ 2) (‖D (b i)‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq, pow_two, real_inner_comm (b _) (D (b i))]
      using b.hasSum_inner_mul_inner (D (b i)) (D (b i))
  refine (summable_prod_of_nonneg (fun ij => sq_nonneg _)).2 ⟨fun i => (col i).summable, ?_⟩
  simpa only [fun i => (col i).tsum_eq] using hD

/-- The diagonal of a Hilbert–Schmidt commutator sums to zero. -/
theorem hasSum_commutator_zero (b : HilbertBasis ι ℝ H) (D E : H →L[ℝ] H)
    (hD : Summable fun i => ‖D (b i)‖ ^ 2) (hE : Summable fun i => ‖E (b i)‖ ^ 2) :
    HasSum (fun i => ⟪b i, D (E (b i)) - E (D (b i))⟫_ℝ) 0 := by
  let m (ij : ι × ι) := ⟪b ij.2, E (b ij.1)⟫_ℝ * ⟪b ij.1, D (b ij.2)⟫_ℝ
  have hm : Summable m := by
    apply Summable.of_norm_bounded ((summable_matrix_sq b E hE).add (summable_matrix_sq b D hD).prod_symm)
    intro ij
    dsimp [m, Function.comp_def]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (⟪b ij.2, E (b ij.1)⟫_ℝ + ⟪b ij.1, D (b ij.2)⟫_ℝ),
      sq_nonneg (⟪b ij.2, E (b ij.1)⟫_ℝ - ⟪b ij.1, D (b ij.2)⟫_ℝ)]
  have row (i : ι) : HasSum (fun j => m (i, j)) ⟪b i, D (E (b i))⟫_ℝ :=
    hasSum_coordinates b ((innerSL ℝ (b i)).comp D) (E (b i))
  have col (i : ι) : HasSum (fun j => m (j, i)) ⟪b i, E (D (b i))⟫_ℝ := by
    simpa only [m, mul_comm, ContinuousLinearMap.comp_apply, innerSL_apply_apply] using
      hasSum_coordinates b ((innerSL ℝ (b i)).comp E) (D (b i))
  have hrow := hm.hasSum.prod_fiberwise row
  have hcol := ((Equiv.prodComm ι ι).hasSum_iff.mpr hm.hasSum).prod_fiberwise col
  simpa only [inner_sub_right, sub_self] using hrow.sub hcol

end Diagonal

/-- Density extends the range containment for the reversed factorization
from the image of the Banach space to the whole Hilbert space. -/
theorem rangeTrace_zero_of_factorization
    {X H ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H)
    (T : X →L[ℝ] X) [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)]
    (q : X →L[ℝ] H) (hq : DenseRange q) (v w : H →L[ℝ] X)
    (hv : Summable fun i => ‖q (v (b i))‖ ^ 2) (hw : Summable fun i => ‖q (w (b i))‖ ^ 2)
    (hT : ∀ x, T x = v (q (w (q x))) - w (q (v (q x)))) : rangeTrace T = 0 := by
  let R := LinearMap.range T.toLinearMap
  let c : H →L[ℝ] X := v.comp (q.comp w) - w.comp (q.comp v)
  have hc (x : X) : c (q x) = T x := (hT x).symm
  have hmem (y : H) : c y ∈ R := by
    refine hq.induction_on (p := fun z => c z ∈ R) y
      (R.closed_of_finiteDimensional.preimage c.continuous) ?_
    intro x
    rw [hc]
    exact LinearMap.mem_range_self T.toLinearMap x
  let s : H →L[ℝ] R := c.codRestrict R hmem
  let t : R →L[ℝ] H := q.comp R.subtypeL
  have htrace : LinearMap.trace ℝ R (s.toLinearMap ∘ₗ t.toLinearMap) = rangeTrace T := by
    unfold rangeTrace
    congr 1
    apply LinearMap.ext
    intro x
    exact Subtype.ext (hc x)
  have diag := hasSum_finite_trace b t s
  have heq (y : H) : t (s y) = (q.comp v) ((q.comp w) y) - (q.comp w) ((q.comp v) y) :=
    map_sub q _ _
  rw [htrace] at diag
  simp_rw [heq] at diag
  exact diag.unique (hasSum_commutator_zero b (q.comp v) (q.comp w) hv hw)

/-- A bounded operator carries an orthonormal family to a weakly 2-summable
family. Bessel's inequality gives a bound uniform in the finite subset. -/
private theorem weak_sq_bound {X H ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ι ℝ H) (z : H →L[ℝ] X) (s : Finset ι)
    (f : X →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) : ∑ i ∈ s, (f (z (b i))) ^ 2 ≤ ‖z‖ ^ 2 := by
  let g := f.comp z
  have h := b.orthonormal.sum_inner_products_le (s := s) ((InnerProductSpace.toDual ℝ H).symm g)
  have hg : ‖g‖ ≤ ‖z‖ :=
    (f.opNorm_comp_le z).trans (by simpa using mul_le_mul_of_nonneg_right hf (norm_nonneg z))
  apply le_trans _ (pow_le_pow_left₀ (norm_nonneg g) hg 2)
  simpa only [real_inner_comm ((InnerProductSpace.toDual ℝ H).symm g) (b _),
    InnerProductSpace.toDual_symm_apply,
    LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs, g,
    ContinuousLinearMap.comp_apply] using h

/-- Aznay–Chabbabi 的有限维分解。选择只依赖当前和先前的维数。 -/
def H1 : Prop :=
  let E := fun n => Fin n → ℝ
  let P := fun n => Submodule ℝ (E n)
  let l {n} (x : E n) := (∑ t, |x t|) / (n : ℝ)
  let p {n} (x y : E n) := (∑ t, x t * y t) / (n : ℝ)
  let o {n} (U V : P n) := ∀ x ∈ U, ∀ y ∈ V, p x y = 0
  ∃ κ M : ℝ, 0 < κ ∧ 1 ≤ M ∧
    ∃ f : List ℕ → (d : ℕ) → Σ n : {n : ℕ // 0 < n},
        P n × P n × (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E n),
    ∀ d : ℕ → ℕ, (∀ i, 0 < d i) →
      let b := fun i => f ((List.range i).map d) (d i)
      let W := fun i => (b i).2.1
      let R := fun i => (b i).2.2.1
      let I := fun i => (b i).2.2.2
      let H := fun i => LinearMap.range (I i)
      let V := fun i => W i ⊔ H i
      let S := fun i => H i ⊔ R i
      let ext {n m} (U : P n) (Z : P m) :=
        ∀ (T : U →ₗ[ℝ] Z) (c : ℝ), 0 ≤ c →
          (∀ u : U, ‖T u‖ ≤ c * l u.val) →
          ∃ L : E n →ₗ[ℝ] Z, (∀ u : U, L u.val = T u) ∧ ∀ z, ‖L z‖ ≤ M * c * l z
      (∀ i, (∀ h, p (I i h) (I i h) = ‖h‖ ^ 2) ∧
        V i ⊔ R i = ⊤ ∧ o (W i) (H i) ∧ o (H i) (R i) ∧ o (W i) (R i) ∧
        ∀ z, z ∈ V i ∨ z ∈ S i → κ * Real.sqrt (p z z) ≤ l z) ∧
      (∀ i j, i < j → ext (S j) (R i) ∧ ext (V j) (V i))

/-- 利用逐次商空间和图子空间上的迹估计，得到统一的绝对 2-可和界。 -/
def H2 : Prop :=
 (let E := fun n => Fin n → ℝ
  let P := fun n => Submodule ℝ (E n)
  let l {n} (x : E n) := (∑ t, |x t|) / (n : ℝ)
  let p {n} (x y : E n) := (∑ t, x t * y t) / (n : ℝ)
  let o {n} (U V : P n) := ∀ x ∈ U, ∀ y ∈ V, p x y = 0
  ∃ κ M : ℝ, 0 < κ ∧ 1 ≤ M ∧
    ∃ f : List ℕ → (d : ℕ) → Σ n : {n : ℕ // 0 < n},
        P n × P n × (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E n),
    ∀ d : ℕ → ℕ, (∀ i, 0 < d i) →
      let b := fun i => f ((List.range i).map d) (d i)
      let W := fun i => (b i).2.1
      let R := fun i => (b i).2.2.1
      let I := fun i => (b i).2.2.2
      let H := fun i => LinearMap.range (I i)
      let V := fun i => W i ⊔ H i
      let S := fun i => H i ⊔ R i
      let ext {n m} (U : P n) (Z : P m) :=
        ∀ (T : U →ₗ[ℝ] Z) (c : ℝ), 0 ≤ c →
          (∀ u : U, ‖T u‖ ≤ c * l u.val) →
          ∃ L : E n →ₗ[ℝ] Z, (∀ u : U, L u.val = T u) ∧ ∀ z, ‖L z‖ ≤ M * c * l z
      (∀ i, (∀ h, p (I i h) (I i h) = ‖h‖ ^ 2) ∧
        V i ⊔ R i = ⊤ ∧ o (W i) (H i) ∧ o (H i) (R i) ∧ o (W i) (R i) ∧
        ∀ z, z ∈ V i ∨ z ∈ S i → κ * Real.sqrt (p z z) ≤ l z) ∧
      (∀ i j, i < j → ext (S j) (R i) ∧ ext (V j) (V i))) →
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
    ¬ FiniteDimensional ℝ X ∧ ∀ A : X →L[ℝ] X, ∃ (a C : ℝ), 0 ≤ C ∧
      ∀ (ι : Type) (s : Finset ι) (x : ι → X) (M : ℝ), 0 ≤ M →
        (∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∑ i ∈ s, (f (x i)) ^ 2 ≤ M) →
          ∑ i ∈ s, ‖A (x i) - a • x i‖ ^ 2 ≤ C * M

/-- Pietsch factorization at p = 2. The first factor is 2-summing and has
dense range in a real Hilbert space. -/
def H3 : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (L : X →L[ℝ] Y),
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) (s : Finset ι) (x : ι → X) (M : ℝ), 0 ≤ M →
      (∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∑ i ∈ s, (f (x i)) ^ 2 ≤ M) →
        ∑ i ∈ s, ‖L (x i)‖ ^ 2 ≤ C * M) →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (q : X →L[ℝ] H) (p : H →L[ℝ] Y), DenseRange q ∧ L = p.comp q ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type) (s : Finset ι) (x : ι → X) (M : ℝ), 0 ≤ M →
        (∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∑ i ∈ s, (f (x i)) ^ 2 ≤ M) →
          ∑ i ∈ s, ‖q (x i)‖ ^ 2 ≤ K * M

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_13394.main := by
  intro blocks build hfactor
  obtain ⟨X, hgroup, hspace, hcomplete, hinf, hscalar⟩ := build blocks
  refine ⟨X, hgroup, hspace, hcomplete, hinf, ?_⟩
  intro T A B hfin hcomm
  let := hfin
  obtain ⟨a, C, hC, hA⟩ := hscalar A
  obtain ⟨b, K, hK, hB⟩ := hscalar B
  let D := A - a • ContinuousLinearMap.id ℝ X
  let E := B - b • ContinuousLinearMap.id ℝ X
  obtain ⟨H, hgH, hiH, hcH, q, p, hdense, hpair, J, _, hq⟩ := hfactor X (X × X) (D.prod E)
    ⟨C + K, add_nonneg hC hK, fun ι s x M hM hx => by
      calc
        ∑ i ∈ s, ‖(D.prod E) (x i)‖ ^ 2 ≤ ∑ i ∈ s, (‖D (x i)‖ ^ 2 + ‖E (x i)‖ ^ 2) := by
          apply Finset.sum_le_sum
          intro i _
          change (max ‖D (x i)‖ ‖E (x i)‖) ^ 2 ≤ _
          rcases le_total ‖D (x i)‖ ‖E (x i)‖ with h | h
          · rw [max_eq_right h]
            exact le_add_of_nonneg_left (sq_nonneg _)
          · rw [max_eq_left h]
            exact le_add_of_nonneg_right (sq_nonneg _)
        _ ≤ (C + K) * M := by
          rw [Finset.sum_add_distrib, add_mul]
          exact add_le_add (hA ι s x M hM hx) (hB ι s x M hM hx)⟩
  let v := (ContinuousLinearMap.fst ℝ X X).comp p
  let w := (ContinuousLinearMap.snd ℝ X X).comp p
  have hD : D = v.comp q := by
    ext x
    exact congrArg (fun L : X →L[ℝ] X × X => (L x).1) hpair
  have hE : E = w.comp q := by
    ext x
    exact congrArg (fun L : X →L[ℝ] X × X => (L x).2) hpair
  obtain ⟨ι, basis, _⟩ := exists_hilbertBasis ℝ H
  have hHS (z : H →L[ℝ] X) : Summable fun i => ‖q (z (basis i))‖ ^ 2 :=
    summable_of_sum_le (fun i => sq_nonneg _) (fun s =>
      hq ι s (fun i => z (basis i)) (‖z‖ ^ 2) (sq_nonneg _) (weak_sq_bound basis z s))
  have hshift : D * E - E * D = A * B - B * A := by
    ext x
    simp [D, E, smul_sub, smul_smul, mul_comm a b]
    abel
  apply rangeTrace_zero_of_factorization basis T q hdense v w (hHS v) (hHS w)
  intro x
  rw [hcomm, ← hshift, hD, hE]
  rfl

end OMA.R_mo_13394_R2

namespace OMAWrapH1

/-!
改编自 Antonio Acuaviva 的 Banach spaces with the scalar-plus-nuclear property
及其 Lean 形式化 https://github.com/ahacua/scalar-plus-nuclear
版本 76600a70d9c64a40e5b4b7b76e7a1e3a2155dd78，Apache License 2.0。
原项目由 AI 辅助形式化。本文件为实空间情形裁剪、合并并移植到 Lean 4.33.1，
省去只用于余型与核性的高斯行收敛条件。
由稀疏投影估计和 Kashin 不等式选出同时满足两个方向延拓条件的有限维块。
-/

-- Basic
/-! Definitions for the scalar-plus-nuclear problem. All spaces are in Type 0. -/

noncomputable section
open Filter Topology
namespace ScalarPlusNuclear

abbrev Hilb (𝕜 : Type) [RCLike 𝕜] (d : ℕ) := EuclideanSpace 𝕜 (Fin d)

def unitVec (𝕜 : Type) [RCLike 𝕜] {d : ℕ} (i : Fin d) : Hilb 𝕜 d :=
  EuclideanSpace.single i 1

abbrev Dual (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] := E →L[𝕜] 𝕜

section Operators
variable {𝕜 : Type} [RCLike 𝕜] {E F : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- An absolutely convergent series of rank-one maps in operator norm. -/
def Represents (T : E →L[𝕜] F) (f : ℕ → Dual 𝕜 E) (y : ℕ → F) : Prop :=
  Summable (fun i => ‖f i‖ * ‖y i‖) ∧
  HasSum (fun i => (f i).smulRight (y i)) T

def IsNuclear (T : E →L[𝕜] F) : Prop :=
  ∃ (f : ℕ → Dual 𝕜 E) (y : ℕ → F), Represents T f y

/-- The nuclear norm is at most C. The infimum need not be attained. -/
def NuclearBound (T : E →L[𝕜] F) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ (f : ℕ → Dual 𝕜 E) (y : ℕ → F),
    Represents T f y ∧ (∑' i, ‖f i‖ * ‖y i‖) < C + ε

/-- The closed ball of the absolutely 2-summing norm, using Section 2's test maps. -/
def PiTwoBound (T : E →L[𝕜] F) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (d : ℕ) (L : Hilb 𝕜 d →L[𝕜] E), ‖L‖ ≤ 1 →
    Real.sqrt (∑ i : Fin d, ‖T (L (unitVec 𝕜 i))‖ ^ 2) ≤ C

def IsTwoSumming (T : E →L[𝕜] F) : Prop := ∃ C : ℝ, PiTwoBound T C

/-- The extended nuclear norm is infinite if there is no nuclear representation. -/
def nuclearNorm (T : E →L[𝕜] F) : ENNReal :=
  ⨅ (f : ℕ → Dual 𝕜 E) (y : ℕ → F) (_ : Represents T f y),
    ENNReal.ofReal (∑' i, ‖f i‖ * ‖y i‖)

/-- The extended 2-summing norm is infinite if no finite bound works. -/
def piTwoNorm (T : E →L[𝕜] F) : ENNReal :=
  ⨅ (C : ℝ) (_ : PiTwoBound T C), ENNReal.ofReal C

def IsStrictlySingular (T : E →L[𝕜] F) : Prop :=
  ∀ U : Submodule 𝕜 E, ¬ FiniteDimensional 𝕜 U →
    ∀ c : ℝ, 0 < c → ∃ x ∈ U, ‖T x‖ < c * ‖x‖

def IsFiniteRank (T : E →L[𝕜] F) : Prop :=
  FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap)

def IsApproximable (T : E →L[𝕜] F) : Prop :=
  T ∈ closure {S : E →L[𝕜] F | IsFiniteRank S}

end Operators

section Spaces
variable (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E]

def HasSchurProperty : Prop :=
  ∀ (x : ℕ → E) (y : E), (∀ f : Dual 𝕜 E, Tendsto (fun n => f (x n)) atTop (𝓝 (f y))) →
    Tendsto x atTop (𝓝 y)

/-- Cotype two with the uniform average over all Rademacher sign vectors. -/
def HasCotypeTwo : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (x : Fin d → E),
    Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ C *
      ((∑ s : Fin d → Bool, ‖∑ i, (if s i then (1 : 𝕜) else -1) • x i‖) / (2 : ℝ) ^ d)

def HasScalarPlusStrictlySingularProperty : Prop :=
  ∀ T : E →L[𝕜] E, ∃ a : 𝕜, IsStrictlySingular (T - a • ContinuousLinearMap.id 𝕜 E)

def HasScalarPlusCompactProperty : Prop :=
  ∀ T : E →L[𝕜] E, ∃ a : 𝕜, IsCompactOperator ⇑(T - a • ContinuousLinearMap.id 𝕜 E)

def HasScalarPlusNuclearProperty : Prop :=
  ∀ T : E →L[𝕜] E, ∃ a : 𝕜, IsNuclear (T - a • ContinuousLinearMap.id 𝕜 E)

def HasCompactApproximationProperty : Prop :=
  ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ T : E →L[𝕜] E, IsCompactOperator T ∧ ∀ x ∈ K, ‖T x - x‖ < ε

end Spaces
end ScalarPlusNuclear

end

-- Construction
/-!
# The finite-dimensional input and the real construction

This file states the numbered results of Sections 2–7. The section numbers refer
to the manuscript. The definitions use the images of the intermediate spaces
inside the completed space, so the inclusions need no choices of representatives.
Indices of the finite-dimensional data and of list entries start at zero.
Stages and their origins start at one.
-/

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory

namespace ScalarPlusNuclear

/-! ## Section 2. Finite-dimensional data -/

/-- The inherited norm on a coordinate space is the supremum norm. -/
abbrev Coordinates (N : ℕ) := Fin N → ℝ

def meanL1 {N : ℕ} (x : Coordinates N) : ℝ :=
  (∑ t, |x t|) / (N : ℝ)

def meanPair {N : ℕ} (x y : Coordinates N) : ℝ :=
  (∑ t, x t * y t) / (N : ℝ)

/-- The middle summand is the range of the specified isometry. -/
structure ACBlock (d : ℕ) where
  N : ℕ
  positive : 0 < N
  W : Submodule ℝ (Coordinates N)
  R : Submodule ℝ (Coordinates N)
  I : Hilb ℝ d →ₗ[ℝ] Coordinates N

namespace ACBlock

variable {d : ℕ} (b : ACBlock d)

def H := LinearMap.range b.I
def V := b.W ⊔ b.H
def S := b.H ⊔ b.R

def row (t : Fin b.N) : Hilb ℝ d :=
  ∑ a : Fin d, b.I (unitVec ℝ a) t • unitVec ℝ a

/-- The adjoint for the probability normalisation of the scalar product. -/
def adjoint (z : Coordinates b.N) : Hilb ℝ d :=
  (b.N : ℝ)⁻¹ • ∑ t, z t • b.row t

def orthogonal {N : ℕ} (U V : Submodule ℝ (Coordinates N)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V, meanPair u v = 0

def admissible (κ : ℝ) : Prop :=
  (∀ h, meanPair (b.I h) (b.I h) = ‖h‖ ^ 2) ∧
  b.V ⊔ b.R = ⊤ ∧
  orthogonal b.W b.H ∧ orthogonal b.H b.R ∧ orthogonal b.W b.R ∧
  ∀ z, z ∈ b.V ∨ z ∈ b.S → κ * Real.sqrt (meanPair z z) ≤ meanL1 z

/-- Quantifying over all bounds avoids putting two different norms on the
same subtype. The source carries its mean ℓ₁ norm and the target its sup norm. -/
def extension {N N' : ℕ} (U : Submodule ℝ (Coordinates N))
    (V : Submodule ℝ (Coordinates N')) (M : ℝ) : Prop :=
  ∀ (T : U →ₗ[ℝ] V) (c : ℝ), 0 ≤ c →
    (∀ u : U, ‖T u‖ ≤ c * meanL1 u.val) →
    ∃ L : Coordinates N →ₗ[ℝ] V,
      (∀ u : U, L u.val = T u) ∧ ∀ z, ‖L z‖ ≤ M * c * meanL1 z

def rowAverage (φ : Hilb ℝ d → ℝ) : ℝ :=
  (∑ t, φ (b.row t)) / (b.N : ℝ)

end ACBlock

def ACConditions (κ M : ℝ) (dim : ℕ → ℕ) (b : ∀ j, ACBlock (dim j)) : Prop :=
  (∀ j, (b j).admissible κ) ∧
  (∀ i j, i < j →
    ACBlock.extension (b j).S (b i).R M ∧ ACBlock.extension (b j).V (b i).V M)

/-- Lemma 2.1 (Aznay and Chabbabi). The choice at j may use the previous
requests and the present one, but cannot see any future request. -/
def Lemma21 : Prop :=
  ∃ κ M : ℝ, 0 < κ ∧ 1 ≤ M ∧
    ∃ chooseBlock : List ℕ → (d : ℕ) → ACBlock d,
      ∀ dim : ℕ → ℕ, (∀ j, 0 < dim j) →
        ACConditions κ M dim (fun j => chooseBlock ((List.range j).map dim) (dim j))

/-- Different branches may use different subsets of this same sequence. -/
structure ACRun where
  κ : ℝ
  M : ℝ
  κ_pos : 0 < κ
  M_ge : 1 ≤ M
  dim : ℕ → ℕ
  dim_pos : ∀ j, 0 < dim j
  block : ∀ j, ACBlock (dim j)
  valid : ACConditions κ M dim block

def ACRun.B (r : ACRun) : ℝ := (2 * r.M + 2) / r.κ

/-! ## Section 3. Operators on the lists and the quotient steps -/

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A graph retains the original pair. An extra contraction has no second map. -/
structure Entry (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) where
  d : ℕ
  L : Hilb ℝ d →L[ℝ] X
  U : Option (Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n))

def Entry.operator {n : ℕ} (e : Entry X n) (J : Hilb ℝ (2 * n) →L[ℝ] X) :
    Hilb ℝ e.d →L[ℝ] X :=
  match e.U with
  | none => e.L
  | some U => e.L + J.comp U

def IsContractionInto {d : ℕ} (E : Submodule ℝ X) (L : Hilb ℝ d →L[ℝ] X) : Prop :=
  ‖L‖ ≤ 1 ∧ ∀ h, L h ∈ E

def GraphPair {n d : ℕ} (E : Submodule ℝ X) (L : Hilb ℝ d →L[ℝ] X)
    (U : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)) : Prop :=
  0 < d ∧ d ≤ 2 * n ∧ IsContractionInto E L ∧ ∀ h, ‖U h‖ = ‖h‖

def Entry.allowed {n : ℕ} (e : Entry X n) (E : Submodule ℝ X) : Prop :=
  match e.U with
  | none => 0 < e.d ∧ e.d ≤ n ∧ IsContractionInto E e.L
  | some U => GraphPair E e.L U

/-- Density for pairs is in both operator norms, with a separate density
condition for the additional contractions. -/
def StageList {n : ℕ} (E : Submodule ℝ X) (l : ℕ → Entry X n) : Prop :=
  (∀ k, (l k).allowed E) ∧
  (∀ (d : ℕ) (L : Hilb ℝ d →L[ℝ] X) (U : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)),
    GraphPair E L U → ∀ ε : ℝ, 0 < ε →
    ∃ (k : ℕ) (L' : Hilb ℝ d →L[ℝ] X) (U' : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)),
      l k = ⟨d, L', some U'⟩ ∧ ‖L - L'‖ < ε ∧ ‖U - U'‖ < ε) ∧
  ∀ (d : ℕ) (L : Hilb ℝ d →L[ℝ] X), 0 < d → d ≤ n → IsContractionInto E L →
    ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (L' : Hilb ℝ d →L[ℝ] X),
      l k = ⟨d, L', none⟩ ∧ ‖L - L'‖ < ε

/-- Intrinsic description of (3.1). The sum is the whole next subspace and
its norm is exactly the quotient norm. The map C realises y ↦ [0,y]. -/
def QuotientStep {d : ℕ} (η : ℝ) (b : ACBlock d) (D : Hilb ℝ d →L[ℝ] X)
    (P Q : Submodule ℝ X) : Prop :=
  ‖D‖ ≤ 2 ∧ (∀ h, D h ∈ P) ∧
  ∃ C : Coordinates b.N →ₗ[ℝ] X, Q = P ⊔ LinearMap.range C ∧
    (∀ v ∈ b.V, C v = η • D (b.adjoint v)) ∧
    ∀ x ∈ P, ∀ y : Coordinates b.N, ‖x + C y‖ =
      ⨅ v : b.V, ‖x - η • D (b.adjoint v.val)‖ + meanL1 (y + v.val)

/-- At stage n, use the k-th entry on the list originating at i. -/
def Scheduled (n i k : ℕ) : Prop := 0 < i ∧ i ≤ n ∧ k < n

def NextSpace (E : ℕ → Submodule ℝ X) (P : ℕ → ℕ → ℕ → Submodule ℝ X)
    (n i k : ℕ) : Submodule ℝ X :=
  if k + 1 < n then P n i (k + 1)
  else if i < n then P n (i + 1) 0
  else E (n + 1)

/-- A realisation inside X of the increasing chain of Section 3. The index
function is strictly increasing in the prescribed order, allowing gaps. -/
structure Construction (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  η : ℝ
  η_pos : 0 < η
  small : (1 + r.M) * (2 * η / r.κ) ≤ 1 / 2
  E : ℕ → Submodule ℝ X
  J : ∀ n, Hilb ℝ (2 * n) →L[ℝ] X
  entries : ∀ n, ℕ → Entry X n
  P : ℕ → ℕ → ℕ → Submodule ℝ X
  idx : ℕ → ℕ → ℕ → ℕ
  initial : E 1 = ⊥
  finiteStage : ∀ n, 0 < n → FiniteDimensional ℝ (E n)
  dense : Dense {x : X | ∃ n, 0 < n ∧ x ∈ E n}
  hilbertSum : ∀ n, 0 < n → ∀ x ∈ E n, ∀ h, ‖x + J n h‖ = ‖x‖ + ‖h‖
  first : ∀ n, 0 < n → P n 1 0 = E n ⊔ LinearMap.range (J n).toLinearMap
  lists : ∀ n, 0 < n → StageList (E n) (entries n)
  ordered : ∀ n i k m p q, Scheduled n i k → Scheduled m p q →
    (n < m ∨ (n = m ∧ (i < p ∨ (i = p ∧ k < q)))) → idx n i k < idx m p q
  agreement : ∀ n i k, Scheduled n i k → r.dim (idx n i k) = (entries i k).d
  quotient : ∀ n i k (h : Scheduled n i k),
    QuotientStep η (cast (congrArg ACBlock (agreement n i k h)) (r.block (idx n i k)))
      ((entries i k).operator (J i)) (P n i k) (NextSpace E P n i k)

variable {r : ACRun}

def Construction.K (c : Construction r X) : ℝ := r.B / c.η

/-- Lemma 3.1. -/
def Lemma31 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    Construction r X → HasSchurProperty ℝ X

/-! ## Section 4. The two lifting assertions -/

/-- The coordinate functionals have squared norms summing to at most one. -/
def CoordinateBound {d : ℕ} (F : X →L[ℝ] Hilb ℝ d) : Prop :=
  (∑ a : Fin d, ‖(EuclideanSpace.proj a).comp F‖ ^ 2) ≤ 1

/-- For a skipped index j, the space immediately before the next used
index is the domain in the lifting assertion. -/
def Construction.firstFrom (c : Construction r X) (j n i k : ℕ) : Prop :=
  Scheduled n i k ∧ j ≤ c.idx n i k ∧
    ∀ m p q, Scheduled m p q → j ≤ c.idx m p q → c.idx n i k ≤ c.idx m p q

/-- Express annihilation on the original graph in the ambient space X. -/
def KillsRange {d : ℕ} {P : Submodule ℝ X} (D : Hilb ℝ d →L[ℝ] X)
    (A : P →L[ℝ] Y) : Prop :=
  ∀ x : P, x.val ∈ Set.range D → A x = 0

/-- Lemma 4.1. The same lift can preserve the vanishing on a graph when
the index j is used for that graph. -/
def Lemma41 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : Construction r X) (j n i k : ℕ), c.firstFrom j n i k →
    ∀ F : c.P n i k →L[ℝ] Hilb ℝ (r.dim j), CoordinateBound F →
      ∃ A : c.P n i k →L[ℝ] (r.block j).V,
        (∀ x, (r.block j).adjoint (A x).val = F x) ∧ ‖A‖ ≤ r.B ∧
        (c.idx n i k = j → (c.entries i k).U.isSome = true →
          KillsRange ((c.entries i k).operator (c.J i)) F →
          KillsRange ((c.entries i k).operator (c.J i)) A)

/-! ## Section 5. The trace estimate and graph distances -/

def Construction.skips (c : Construction r X) (j : ℕ) : Prop :=
  ∀ n i k, Scheduled n i k → c.idx n i k ≠ j

def TraceBound {d : ℕ} (D : Hilb ℝ d →L[ℝ] X) (T : X →L[ℝ] Y)
    (F : Y →L[ℝ] Hilb ℝ d) (K : ℝ) : Prop :=
  |LinearMap.trace ℝ (Hilb ℝ d) (F.comp (T.comp D)).toLinearMap| ≤ K * ‖T‖

/-- Lemma 5.1. Stating the two cases separately keeps the endomorphism
case on one space and uses exactly the same finite-dimensional run in both. -/
def Lemma51 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : Construction r X) (i k : ℕ), 0 < i →
    let e := c.entries i k
    let D := e.operator (c.J i)
    (e.U.isSome = true → ∀ (T : X →L[ℝ] X) (F : X →L[ℝ] Hilb ℝ e.d),
      CoordinateBound F → F.comp D = 0 → TraceBound D T F c.K) ∧
    (∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        (c' : Construction r Y),
      Set.Infinite {j | c'.skips j ∧ ∃ n, Scheduled n i k ∧ c.idx n i k = j} →
      ∀ (T : X →L[ℝ] Y) (F : Y →L[ℝ] Hilb ℝ e.d),
        CoordinateBound F → TraceBound D T F c.K)

/-- Corollary 5.2, for all graph pairs, including pairs outside the lists. -/
def Corollary52 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : Construction r X) (n d : ℕ) (L : Hilb ℝ d →L[ℝ] X)
    (U : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)), 0 < n → GraphPair (c.E n) L U →
    ∀ T : X →L[ℝ] X,
      let D := L + (c.J n).comp U
      Real.sqrt (∑ a : Fin d, Metric.infDist (T (D (unitVec ℝ a))) (Set.range D) ^ 2)
        ≤ c.K * ‖T‖

/-! ## Section 6. Scalar approximation -/

/-- Lemma 6.1. The scalar here may depend on the Euclidean summand. -/
def Lemma61 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : Construction r X) (T : X →L[ℝ] X) (n : ℕ), 0 < n →
    ∃ a : ℝ, |a| ≤ 2 * ‖T‖ ∧
      Real.sqrt (∑ i : Fin (2 * n), ‖(T - a • ContinuousLinearMap.id ℝ X)
        (c.J n (unitVec ℝ i))‖ ^ 2) ≤ 17 * c.K * ‖T‖

/-- Proposition 6.2. One scalar works simultaneously for all test maps. -/
def Proposition62 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : Construction r X) (T : X →L[ℝ] X),
    ∃ a : ℝ, PiTwoBound (T - a • ContinuousLinearMap.id ℝ X) (90 * c.K * ‖T‖)

end ScalarPlusNuclear

end

-- Blocks
noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

theorem meanPair_nonneg {N : ℕ} (z : Coordinates N) : 0 ≤ meanPair z z := by
  exact div_nonneg (Finset.sum_nonneg fun t _ => mul_self_nonneg (z t)) (Nat.cast_nonneg N)

theorem meanPair_sq_le {N : ℕ} (x y : Coordinates N) :
    meanPair x y ^ 2 ≤ meanPair x x * meanPair y y := by
  unfold meanPair
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simp only [sq] at h
  simpa only [div_pow, div_mul_div_comm, ← sq] using
    (div_le_div_of_nonneg_right h (sq_nonneg (N : ℝ)))

theorem euclidean_sum_unitVec {d : ℕ} (h : Hilb ℝ d) :
    (∑ a : Fin d, h a • unitVec ℝ a) = h := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, unitVec]
    using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr h

theorem inner_row {d : ℕ} (b : ACBlock d) (h : Hilb ℝ d) (t : Fin b.N) :
    ⟪h, b.row t⟫_ℝ = b.I h t := by
  rw [ACBlock.row, inner_sum]
  simp_rw [real_inner_smul_right, unitVec, EuclideanSpace.inner_single_right, one_mul]
  have heq := congrArg (fun x => b.I x t) (euclidean_sum_unitVec h)
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at heq
  nth_rw 1 [← heq]
  apply Finset.sum_congr rfl
  intro a _
  simp [unitVec, mul_comm]

theorem inner_adjoint {d : ℕ} (b : ACBlock d) (h : Hilb ℝ d) (z : Coordinates b.N) :
    ⟪h, b.adjoint z⟫_ℝ = meanPair (b.I h) z := by
  rw [ACBlock.adjoint, real_inner_smul_right, inner_sum, meanPair, div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [real_inner_smul_right, inner_row, mul_comm]

theorem adjoint_le_sqrt_meanPair {d : ℕ} (b : ACBlock d)
    {κ : ℝ} (hb : b.admissible κ) (z : Coordinates b.N) :
    ‖b.adjoint z‖ ≤ Real.sqrt (meanPair z z) := by
  by_cases hz : b.adjoint z = 0
  · simp [hz, Real.sqrt_nonneg]
  · have hn := norm_pos_iff.mpr hz
    have h := meanPair_sq_le (b.I (b.adjoint z)) z
    rw [← inner_adjoint, real_inner_self_eq_norm_sq, hb.1] at h
    have hs : ‖b.adjoint z‖ ^ 2 ≤ meanPair z z := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
      calc
        ‖b.adjoint z‖ ^ 2 * ‖b.adjoint z‖ ^ 2 = (‖b.adjoint z‖ ^ 2) ^ 2 := by ring
        _ ≤ _ := h
    exact Real.le_sqrt_of_sq_le hs

theorem adjoint_le_meanL1_div {d : ℕ} (b : ACBlock d)
    {κ : ℝ} (hb : b.admissible κ) (hκ : 0 < κ) {z : Coordinates b.N} (hz : z ∈ b.V) :
    ‖b.adjoint z‖ ≤ meanL1 z / κ := by
  apply (adjoint_le_sqrt_meanPair b hb z).trans
  apply (le_div_iff₀ hκ).2
  rw [mul_comm]
  exact hb.2.2.2.2.2 z (Or.inl hz)

theorem adjoint_le_supNorm {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (z : Coordinates b.N) : ‖b.adjoint z‖ ≤ ‖z‖ := by
  apply (adjoint_le_sqrt_meanPair b hb z).trans
  rw [← Real.sqrt_sq (norm_nonneg z)]
  apply Real.sqrt_le_sqrt
  rw [meanPair, div_le_iff₀ (Nat.cast_pos.mpr b.positive), mul_comm]
  calc
    (∑ t, z t * z t) ≤ ∑ _ : Fin b.N, ‖z‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro t _
      calc
        z t * z t = |z t| ^ 2 := by rw [sq_abs, sq]
        _ ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm z t) 2
    _ = _ := by simp

def blockAdjointLinear {d : ℕ} (b : ACBlock d) : Coordinates b.N →ₗ[ℝ] Hilb ℝ d where
  toFun := b.adjoint
  map_add' x y := by
    simp only [ACBlock.adjoint, Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' a x := by
    simp only [ACBlock.adjoint, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      mul_smul, Finset.smul_sum]
    simp only [← mul_smul, mul_left_comm]

theorem block_adjoint_is_leftInverse {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (x : Hilb ℝ d) : b.adjoint (b.I x) = x := by
  have hnorm := adjoint_le_sqrt_meanPair b hb (b.I x)
  rw [hb.1, Real.sqrt_sq (norm_nonneg _)] at hnorm
  have hinner := inner_adjoint b x (b.I x)
  rw [hb.1] at hinner
  have hsub := norm_sub_sq_real x (b.adjoint (b.I x))
  rw [hinner] at hsub
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have : x - b.adjoint (b.I x) = 0 := norm_eq_zero.mp (by
    nlinarith [norm_nonneg (x - b.adjoint (b.I x))])
  exact (sub_eq_zero.mp this).symm

theorem block_adjoint_zero_on_W {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) {w : Coordinates b.N} (hw : w ∈ b.W) : b.adjoint w = 0 := by
  have h := inner_adjoint b (b.adjoint w) w
  rw [real_inner_self_eq_norm_sq] at h
  have horth := hb.2.2.1 w hw (b.I (b.adjoint w)) (LinearMap.mem_range_self _ _)
  have hsym : meanPair (b.I (b.adjoint w)) w = meanPair w (b.I (b.adjoint w)) := by
    simp only [meanPair, mul_comm]
  rw [hsym, horth] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

theorem block_sub_I_adjoint_mem_W {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) {x : Coordinates b.N} (hx : x ∈ b.V) :
    x - b.I (b.adjoint x) ∈ b.W := by
  obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨h, rfl⟩ := hu
  have hadj : b.adjoint (w + b.I h) = h := by
    change blockAdjointLinear b (w + b.I h) = h
    rw [map_add]
    change b.adjoint w + b.adjoint (b.I h) = h
    rw [block_adjoint_zero_on_W b hb hw, block_adjoint_is_leftInverse b hb, zero_add]
  simpa only [hadj, add_sub_cancel_right] using hw

theorem meanL1_nonneg {N : ℕ} (y : Coordinates N) : 0 ≤ meanL1 y := by
  unfold meanL1
  positivity

def meanL1Seminorm (N : ℕ) : Seminorm ℝ (Coordinates N) :=
  Seminorm.of meanL1 (by
    intro x y
    unfold meanL1
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_add_le (x i) (y i)) (by
    intro a x
    unfold meanL1
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum, Real.norm_eq_abs]
    ring)

end ScalarPlusNuclear.Proofs

end

-- MatrixEuclideanOperators
noncomputable section

namespace ScalarPlusNuclear.Proofs

abbrev EuclideanMatrix (n m : ℕ) := EuclideanSpace ℝ (Fin n × Fin m)

def euclideanColumn {n m : ℕ} (A : EuclideanMatrix n m) (j : Fin m) : Hilb ℝ n :=
  WithLp.toLp 2 (fun i => A (i, j))

def euclideanRow {n m : ℕ} (A : EuclideanMatrix n m) (i : Fin n) : Hilb ℝ m :=
  WithLp.toLp 2 (fun j => A (i, j))

theorem euclideanMatrix_norm_sq_columns {n m : ℕ} (A : EuclideanMatrix n m) :
    ‖A‖ ^ 2 = ∑ j, ‖euclideanColumn A j‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, euclideanColumn, WithLp.ofLp_toLp]
  exact Finset.sum_comm

private def columnLinearMap {n m : ℕ} (T : Hilb ℝ n →L[ℝ] Hilb ℝ n) :
    EuclideanMatrix n m →ₗ[ℝ] EuclideanMatrix n m where
  toFun A := WithLp.toLp 2 (fun p => T (euclideanColumn A p.2) p.1)
  map_add' A B := by
    ext p
    have h : euclideanColumn (A + B) p.2 = euclideanColumn A p.2 + euclideanColumn B p.2 := rfl
    change T (euclideanColumn (A + B) p.2) p.1 = _
    rw [h, map_add]
    rfl
  map_smul' c A := by
    ext p
    have h : euclideanColumn (c • A) p.2 = c • euclideanColumn A p.2 := rfl
    change T (euclideanColumn (c • A) p.2) p.1 = _
    rw [h, map_smul]
    rfl

private theorem columnLinearMap_norm {n m : ℕ} (T : Hilb ℝ n →L[ℝ] Hilb ℝ n)
    (A : EuclideanMatrix n m) : ‖columnLinearMap T A‖ ≤ ‖T‖ * ‖A‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [euclideanMatrix_norm_sq_columns, mul_pow, euclideanMatrix_norm_sq_columns A]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  change ‖T (euclideanColumn A j)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖euclideanColumn A j‖ ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2

def matrixOnColumns {n m : ℕ} (T : Hilb ℝ n →L[ℝ] Hilb ℝ n) :
    EuclideanMatrix n m →L[ℝ] EuclideanMatrix n m :=
  (columnLinearMap T).mkContinuous ‖T‖ (columnLinearMap_norm T)

@[simp] theorem euclideanColumn_matrixOnColumns {n m : ℕ}
    (T : Hilb ℝ n →L[ℝ] Hilb ℝ n) (A : EuclideanMatrix n m) (j : Fin m) :
    euclideanColumn (matrixOnColumns T A) j = T (euclideanColumn A j) := rfl

theorem matrixOnColumns_norm_le {n m : ℕ} (T : Hilb ℝ n →L[ℝ] Hilb ℝ n) :
    ‖matrixOnColumns (m := m) T‖ ≤ ‖T‖ :=
  (matrixOnColumns T).opNorm_le_bound (norm_nonneg _) (columnLinearMap_norm T)

def euclideanTranspose (n m : ℕ) : EuclideanMatrix n m ≃ₗᵢ[ℝ] EuclideanMatrix m n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodComm _ _)

def matrixOnRows {n m : ℕ} (T : Hilb ℝ m →L[ℝ] Hilb ℝ m) :
    EuclideanMatrix n m →L[ℝ] EuclideanMatrix n m :=
  (euclideanTranspose n m).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((matrixOnColumns T).comp (euclideanTranspose n m).toLinearIsometry.toContinuousLinearMap)

theorem matrixOnRows_norm_le {n m : ℕ} (T : Hilb ℝ m →L[ℝ] Hilb ℝ m) :
    ‖matrixOnRows (n := n) T‖ ≤ ‖T‖ := by
  refine (matrixOnRows T).opNorm_le_bound (norm_nonneg _) fun A => ?_
  change ‖(euclideanTranspose n m).symm (matrixOnColumns T ((euclideanTranspose n m) A))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ((matrixOnColumns T).le_of_opNorm_le (matrixOnColumns_norm_le T) _).trans_eq
    (congrArg (‖T‖ * ·) ((euclideanTranspose n m).norm_map A))

end ScalarPlusNuclear.Proofs

end

-- KashinRestriction
noncomputable section

open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

def restrictCoordinates {N : ℕ} (s : Finset (Fin N)) (x : Coordinates N) : Coordinates N :=
  fun t => if t ∈ s then x t else 0

/-- A coordinate mask contributes at most the square root of its density to the mean. -/
theorem meanL1_restrictCoordinates_le {N : ℕ} (s : Finset (Fin N)) (x : Coordinates N) :
    meanL1 (restrictCoordinates s x) ≤
      Real.sqrt ((s.card : ℝ) / N) * Real.sqrt (meanPair x x) := by
  let u : Coordinates N := fun t => |x t|
  let m : Coordinates N := fun t => if t ∈ s then 1 else 0
  have hL : meanPair u m = meanL1 (restrictCoordinates s x) := by
    unfold meanPair meanL1
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t ∈ s <;> simp [u, m, restrictCoordinates, ht]
  have hu : meanPair u u = meanPair x x := by
    unfold meanPair
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    dsimp [u]
    rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
  have hm : meanPair m m = (s.card : ℝ) / N := by
    unfold meanPair
    congr 1
    have hm' (t : Fin N) : m t * m t = if t ∈ s then (1 : ℝ) else 0 := by
      by_cases ht : t ∈ s <;> simp [m, ht]
    simp only [hm', ← Finset.sum_filter]
    simp
  apply (sq_le_sq₀ (meanL1_nonneg _) (by positivity)).1
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (meanPair_nonneg x), mul_comm]
  rw [← hL, ← hu, ← hm]
  exact meanPair_sq_le u m

theorem meanL1_restrictCoordinates_compl {N : ℕ} (s : Finset (Fin N)) (x : Coordinates N) :
    meanL1 (restrictCoordinates s x) + meanL1 (restrictCoordinates sᶜ x) = meanL1 x := by
  unfold meanL1
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t ∈ s <;> simp [restrictCoordinates, ht]

/-- A Kashin lower bound survives deletion of sufficiently few coordinates.
The left side still uses the normalization of the original coordinates. -/
theorem kashin_restrictCoordinates {N : ℕ} (s : Finset (Fin N)) (x : Coordinates N)
    {c : ℝ} (hx : c * Real.sqrt (meanPair x x) ≤ meanL1 x)
    (hs : Real.sqrt (((sᶜ).card : ℝ) / N) ≤ c / 2) :
    (c / 2) * Real.sqrt (meanPair x x) ≤ meanL1 (restrictCoordinates s x) := by
  have hdeleted := (meanL1_restrictCoordinates_le sᶜ x).trans
    (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _))
  have hsum := meanL1_restrictCoordinates_compl s x
  linarith

theorem meanL1_le_sqrt_meanPair {N : ℕ} (x : Coordinates N) :
    meanL1 x ≤ Real.sqrt (meanPair x x) := by
  have hd : ((Finset.univ : Finset (Fin N)).card : ℝ) / N ≤ 1 := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact div_self_le_one _
  have hb := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hd) (Real.sqrt_nonneg (meanPair x x))
  have hmask : restrictCoordinates Finset.univ x = x := by
    ext t
    simp [restrictCoordinates]
  have h := meanL1_restrictCoordinates_le Finset.univ x
  rw [hmask] at h
  exact h.trans (by simpa only [Real.sqrt_one, one_mul] using hb)

theorem sqrt_meanPair_add_le {N : ℕ} (x y : Coordinates N) :
    Real.sqrt (meanPair (x + y) (x + y)) ≤
      Real.sqrt (meanPair x x) + Real.sqrt (meanPair y y) := by
  have hxy : |meanPair x y| ≤ Real.sqrt (meanPair x x) * Real.sqrt (meanPair y y) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).1
    rw [sq_abs, mul_pow, Real.sq_sqrt (meanPair_nonneg x), Real.sq_sqrt (meanPair_nonneg y)]
    exact meanPair_sq_le x y
  have hadd : meanPair (x + y) (x + y) = meanPair x x + meanPair y y + 2 * meanPair x y := by
    unfold meanPair
    simp only [Pi.add_apply]
    have h (t : Fin N) : (x t + y t) * (x t + y t) = x t * x t + y t * y t + 2 * (x t * y t) := by
      ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
  rw [Real.sq_sqrt (meanPair_nonneg _), hadd]
  nlinarith [Real.sq_sqrt (meanPair_nonneg x), Real.sq_sqrt (meanPair_nonneg y),
    (le_abs_self (meanPair x y)).trans hxy]

/-- A sparse vector stays a definite distance from a subspace satisfying a Kashin bound. -/
theorem kashin_sparse_residual {N : ℕ} (s : Finset (Fin N)) (z w : Coordinates N)
    {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) (hz : restrictCoordinates s z = z)
    (hw : (c / 2) * Real.sqrt (meanPair w w) ≤ meanL1 w)
    (hs : Real.sqrt ((s.card : ℝ) / N) ≤ c / 4) :
    (c / 8) * Real.sqrt (meanPair z z) ≤ Real.sqrt (meanPair (z - w) (z - w)) := by
  let r := z - w
  have hsum : w + r = z := by
    dsimp [r]
    abel
  have htri := sqrt_meanPair_add_le w r
  rw [hsum] at htri
  have hL₁ : meanL1 w ≤ meanL1 z + meanL1 r := by
    have hadd : z + -r = w := by dsimp [r]; abel
    have h := map_add_le_add (meanL1Seminorm N) z (-r)
    change meanL1 (z + -r) ≤ meanL1 z + meanL1 (-r) at h
    rw [hadd] at h
    have hr : meanL1 (-r) = meanL1 r := by simp [meanL1]
    simpa only [hr] using h
  have hsparse := (meanL1_restrictCoordinates_le s z).trans
    (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _))
  rw [hz] at hsparse
  change (c / 8) * Real.sqrt (meanPair z z) ≤ Real.sqrt (meanPair r r)
  have hleft := mul_le_mul_of_nonneg_left htri (div_nonneg hc (by norm_num : 0 ≤ (2 : ℝ)))
  have hright := mul_le_mul_of_nonneg_right
    (show c / 2 + 1 ≤ 2 by linarith) (Real.sqrt_nonneg (meanPair r r))
  linarith [meanL1_le_sqrt_meanPair r]

end ScalarPlusNuclear.Proofs

end

-- MatrixMasks
noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

private def euclideanMaskLinear {n : ℕ} (s : Finset (Fin n)) : Hilb ℝ n →ₗ[ℝ] Hilb ℝ n where
  toFun x := WithLp.toLp 2 (restrictCoordinates s x.ofLp)
  map_add' x y := by ext i; by_cases hi : i ∈ s <;> simp [restrictCoordinates, hi]
  map_smul' t x := by ext i; by_cases hi : i ∈ s <;> simp [restrictCoordinates, hi]

private theorem euclideanMaskLinear_norm_le {n : ℕ} (s : Finset (Fin n)) (x : Hilb ℝ n) :
    ‖euclideanMaskLinear s x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  change (if i ∈ s then x i else 0) ^ 2 ≤ (x i) ^ 2
  by_cases hi : i ∈ s <;> simp [hi, sq_nonneg]

def euclideanMask {n : ℕ} (s : Finset (Fin n)) : Hilb ℝ n →L[ℝ] Hilb ℝ n :=
  (euclideanMaskLinear s).mkContinuous 1 fun x => by simpa using euclideanMaskLinear_norm_le s x

@[simp] theorem euclideanMask_apply {n : ℕ} (s : Finset (Fin n)) (x : Hilb ℝ n) (i : Fin n) :
    euclideanMask s x i = if i ∈ s then x i else 0 := rfl

theorem euclideanMask_norm_le {n : ℕ} (s : Finset (Fin n)) :
    ‖euclideanMask s‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact euclideanMaskLinear_norm_le s x

@[simp] theorem euclideanMask_idem {n : ℕ} (s : Finset (Fin n)) (x : Hilb ℝ n) :
    euclideanMask s (euclideanMask s x) = euclideanMask s x := by
  ext i
  by_cases hi : i ∈ s <;> simp [hi]

def maskedSubmodule {n : ℕ} (s : Finset (Fin n)) (V : Submodule ℝ (Hilb ℝ n)) :
    Submodule ℝ (Hilb ℝ n) := V.map (euclideanMask s).toLinearMap

theorem maskedSubmodule_fixed {n : ℕ} (s : Finset (Fin n)) (V : Submodule ℝ (Hilb ℝ n))
    {x : Hilb ℝ n} (hx : x ∈ maskedSubmodule s V) : euclideanMask s x = x := by
  rcases Submodule.mem_map.mp hx with ⟨y, _, rfl⟩
  exact euclideanMask_idem s y

theorem sqrt_meanPair_euclidean {n : ℕ} (x : Hilb ℝ n) :
    Real.sqrt (meanPair x.ofLp x.ofLp) = ‖x‖ / Real.sqrt n := by
  rw [meanPair, Real.sqrt_div (Finset.sum_nonneg fun i _ => mul_self_nonneg (x.ofLp i))]
  congr 1
  simp_rw [← sq, ← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg x)]

def EuclideanKashin {n : ℕ} (c : ℝ) (V : Submodule ℝ (Hilb ℝ n)) : Prop :=
  ∀ x ∈ V, c * Real.sqrt (meanPair x.ofLp x.ofLp) ≤ meanL1 x.ofLp

theorem euclideanMask_lower {n : ℕ} (hn : 0 < n) (s : Finset (Fin n))
    (V : Submodule ℝ (Hilb ℝ n)) {c : ℝ} (hV : EuclideanKashin c V)
    (hs : Real.sqrt (((sᶜ).card : ℝ) / n) ≤ c / 2) {x : Hilb ℝ n} (hx : x ∈ V) :
    (c / 2) * ‖x‖ ≤ ‖euclideanMask s x‖ := by
  have h := (kashin_restrictCoordinates s x.ofLp (hV x hx) hs).trans
    (meanL1_le_sqrt_meanPair (restrictCoordinates s x.ofLp))
  change (c / 2) * Real.sqrt (meanPair x.ofLp x.ofLp) ≤
    Real.sqrt (meanPair (euclideanMask s x).ofLp (euclideanMask s x).ofLp) at h
  rw [sqrt_meanPair_euclidean, sqrt_meanPair_euclidean, ← mul_div_assoc] at h
  exact (div_le_div_iff_of_pos_right (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn))).mp h

/-- Inverse of restriction on its image, preceded by orthogonal projection. -/
theorem exists_maskedLift {n : ℕ} (hn : 0 < n) (s : Finset (Fin n))
    (V : Submodule ℝ (Hilb ℝ n)) {c : ℝ} (hc : 0 < c)
    (hV : EuclideanKashin c V) (hs : Real.sqrt (((sᶜ).card : ℝ) / n) ≤ c / 2) :
    ∃ L : Hilb ℝ n →L[ℝ] Hilb ℝ n, ‖L‖ ≤ 2 / c ∧
      (∀ x, L x ∈ V) ∧ (∀ x ∈ maskedSubmodule s V, euclideanMask s (L x) = x) := by
  let f := (euclideanMask s).toLinearMap.comp V.subtype
  have hfnorm (x : V) : (c / 2) * ‖(x : Hilb ℝ n)‖ ≤ ‖f x‖ :=
    euclideanMask_lower hn s V hV hs x.property
  have hfinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply le_bot_iff.mp
    intro x hx
    have hx' : f x = 0 := hx
    have h := hfnorm x
    rw [hx', norm_zero] at h
    have hzero : ‖(x : Hilb ℝ n)‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h (by positivity)) (norm_nonneg _)
    rw [Submodule.mem_bot]
    exact Subtype.ext (norm_eq_zero.mp hzero)
  let R := maskedSubmodule s V
  have hrange : LinearMap.range f = R := by
    dsimp only [f, R, maskedSubmodule]
    rw [LinearMap.range_comp, Submodule.range_subtype]
  let e : V ≃ₗ[ℝ] R := (LinearEquiv.ofInjective f hfinj).trans (LinearEquiv.ofEq _ _ hrange)
  have he (x : V) : (e x : Hilb ℝ n) = f x := rfl
  let L : Hilb ℝ n →ₗ[ℝ] Hilb ℝ n :=
    V.subtype.comp (e.symm.toLinearMap.comp (R.orthogonalProjectionOnto.toLinearMap))
  have hnorm (x : Hilb ℝ n) : ‖L x‖ ≤ (2 / c) * ‖x‖ := by
    let y := R.orthogonalProjectionOnto x
    have h := hfnorm (e.symm y)
    rw [← he, LinearEquiv.apply_symm_apply] at h
    have hy : ‖(e.symm y : Hilb ℝ n)‖ ≤ (2 / c) * ‖(y : Hilb ℝ n)‖ := by
      rw [← inv_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < c / 2), mul_comm]
      exact h
    exact hy.trans (mul_le_mul_of_nonneg_left (R.norm_starProjection_apply_le x) (by positivity))
  refine ⟨L.mkContinuous _ hnorm, ContinuousLinearMap.opNorm_le_bound _ (by positivity) hnorm,
    fun x => (e.symm (R.orthogonalProjectionOnto x)).property, ?_⟩
  intro x hx
  change f (e.symm (R.orthogonalProjectionOnto x)) = x
  rw [← he, LinearEquiv.apply_symm_apply]
  exact R.starProjection_eq_self_iff.mpr hx

end ScalarPlusNuclear.Proofs

end

-- SparseMatrixTruncation
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {ι κ Z : Type} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem count_large_entries_mul_le_sum {ι : Type} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (ζ : ℝ) (s : Finset ι) :
    ((s.filter fun i => ζ < f i).card : ℝ) * ζ ≤ ∑ i, f i := by
  classical
  calc
    _ = ∑ _ ∈ s.filter (fun i => ζ < f i), ζ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s.filter (fun i => ζ < f i), f i :=
      Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2.le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hf i

theorem sparse_matrix_retained_row {m n : ℕ} (E : Fin m → Fin n → ℝ)
    (ζ τ : ℝ) (s : Finset (Fin n)) (i : Fin m)
    (hrow : (∑ j, |E i j|) ≤ (n : ℝ) * τ) :
    ((s.filter fun j => ζ < |E i j|).card : ℝ) * ζ ≤ (n : ℝ) * τ :=
  (count_large_entries_mul_le_sum (fun j => |E i j|) (fun _ => abs_nonneg _) ζ s).trans hrow

theorem sparse_matrix_retained_column {m n : ℕ} (E : Fin m → Fin n → ℝ)
    (ζ τ : ℝ) (s : Finset (Fin m)) (j : Fin n)
    (hcol : (∑ i, |E i j|) ≤ (m : ℝ) * τ) :
    ((s.filter fun i => ζ < |E i j|).card : ℝ) * ζ ≤ (m : ℝ) * τ :=
  (count_large_entries_mul_le_sum (fun i => |E i j|) (fun _ => abs_nonneg _) ζ s).trans hcol

def largeMatrixPart (E : EuclideanSpace ℝ (ι × κ)) (ζ : ℝ) : EuclideanSpace ℝ (ι × κ) :=
  WithLp.toLp 2 (fun p => if ζ < |E p| then E p else 0)

def boundedMatrixPart (E : EuclideanSpace ℝ (ι × κ)) (ζ : ℝ) : EuclideanSpace ℝ (ι × κ) :=
  WithLp.toLp 2 (fun p => if ζ < |E p| then 0 else E p)

omit [Fintype ι] [Fintype κ] in
theorem largeMatrixPart_add_boundedMatrixPart (E : EuclideanSpace ℝ (ι × κ)) (ζ : ℝ) :
    largeMatrixPart E ζ + boundedMatrixPart E ζ = E := by
  ext p
  change (if ζ < |E p| then E p else 0) + (if ζ < |E p| then 0 else E p) = E p
  split <;> simp_all

theorem boundedMatrixPart_norm_le (E : EuclideanSpace ℝ (ι × κ)) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    ‖boundedMatrixPart E ζ‖ ≤ Real.sqrt (Fintype.card (ι × κ) : ℝ) * ζ := by
  rw [EuclideanSpace.norm_eq]
  calc
    _ ≤ Real.sqrt (∑ _ : ι × κ, ζ ^ 2) := by
      apply Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ => ?_)
      apply pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      change ‖(if ζ < |E p| then 0 else E p)‖ ≤ ζ
      by_cases hp : ζ < |E p|
      · simpa [hp] using hζ
      · simpa [hp, Real.norm_eq_abs] using (not_lt.mp hp)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hζ]

/-- A matrix in the kernel of a contraction is small if the contraction
is bounded below on its sparse large-entry part. -/
theorem norm_le_of_sparse_matrix_kernel (T : EuclideanSpace ℝ (ι × κ) →L[ℝ] Z)
    (hT : ‖T‖ ≤ 1) (E : EuclideanSpace ℝ (ι × κ)) (hE : T E = 0)
    {γ ζ : ℝ} (hγ : 0 < γ) (hζ : 0 ≤ ζ)
    (hlower : γ * ‖largeMatrixPart E ζ‖ ≤ ‖T (largeMatrixPart E ζ)‖) :
    ‖E‖ ≤ (1 + γ⁻¹) * (Real.sqrt (Fintype.card (ι × κ) : ℝ) * ζ) := by
  let L := largeMatrixPart E ζ
  let B := boundedMatrixPart E ζ
  have he : L + B = E := largeMatrixPart_add_boundedMatrixPart E ζ
  have hz : T L + T B = 0 := by rw [← map_add, he, hE]
  have hs : T L = -T B := eq_neg_of_add_eq_zero_left hz
  have hl : ‖L‖ ≤ γ⁻¹ * ‖B‖ := by
    rw [← div_eq_inv_mul, le_div_iff₀ hγ, mul_comm]
    exact hlower.trans (by rw [hs, norm_neg]; simpa only [one_mul] using T.le_of_opNorm_le hT B)
  calc
    ‖E‖ = ‖L + B‖ := congrArg norm he.symm
    _ ≤ ‖L‖ + ‖B‖ := norm_add_le _ _
    _ ≤ γ⁻¹ * ‖B‖ + ‖B‖ := add_le_add hl le_rfl
    _ = (1 + γ⁻¹) * ‖B‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (boundedMatrixPart_norm_le E hζ) (by positivity)

end ScalarPlusNuclear.Proofs

end

-- MatrixDeletion
noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {n m : ℕ}

@[simp] theorem matrixOnColumns_apply (P : Hilb ℝ n →L[ℝ] Hilb ℝ n)
    (A : EuclideanMatrix n m) (i : Fin n) (j : Fin m) :
    matrixOnColumns P A (i, j) = P (euclideanColumn A j) i := rfl

@[simp] theorem matrixOnRows_apply (Q : Hilb ℝ m →L[ℝ] Hilb ℝ m)
    (A : EuclideanMatrix n m) (i : Fin n) (j : Fin m) :
    matrixOnRows Q A (i, j) = Q (euclideanRow A i) j := rfl

@[simp] theorem euclideanRow_matrixOnRows (Q : Hilb ℝ m →L[ℝ] Hilb ℝ m)
    (A : EuclideanMatrix n m) (i : Fin n) :
    euclideanRow (matrixOnRows Q A) i = Q (euclideanRow A i) := rfl

theorem linearOperator_sum_coords {n : ℕ} (P : Hilb ℝ n →L[ℝ] Hilb ℝ n)
    (x : Hilb ℝ n) (i : Fin n) : P x i = ∑ j, x j * P (unitVec ℝ j) i := by
  nth_rw 1 [← euclidean_sum_unitVec x]
  simp [map_sum, Finset.sum_apply]

theorem euclideanColumn_matrixOnRows (Q : Hilb ℝ m →L[ℝ] Hilb ℝ m)
    (A : EuclideanMatrix n m) (j : Fin m) :
    euclideanColumn (matrixOnRows Q A) j =
      ∑ k, Q (unitVec ℝ k) j • euclideanColumn A k := by
  ext i
  change Q (euclideanRow A i) j = _
  rw [linearOperator_sum_coords]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, euclideanColumn, euclideanRow, WithLp.ofLp_toLp]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem euclideanRow_matrixOnColumns (P : Hilb ℝ n →L[ℝ] Hilb ℝ n)
    (A : EuclideanMatrix n m) (i : Fin n) :
    euclideanRow (matrixOnColumns P A) i =
      ∑ k, P (unitVec ℝ k) i • euclideanRow A k := by
  ext j
  change P (euclideanColumn A j) i = _
  rw [linearOperator_sum_coords]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, euclideanColumn, euclideanRow, WithLp.ofLp_toLp]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem matrixOnColumns_matrixOnRows (P : Hilb ℝ n →L[ℝ] Hilb ℝ n) (Q : Hilb ℝ m →L[ℝ] Hilb ℝ m)
    (A : EuclideanMatrix n m) :
    matrixOnColumns P (matrixOnRows Q A) = matrixOnRows Q (matrixOnColumns P A) := by
  ext p
  obtain ⟨i, j⟩ := p
  simp only [matrixOnColumns_apply, matrixOnRows_apply, euclideanColumn_matrixOnRows, map_sum,
    map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [linearOperator_sum_coords Q]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

def maskMatrix (s : Finset (Fin n)) (t : Finset (Fin m))
    (A : EuclideanMatrix n m) : EuclideanMatrix n m :=
  matrixOnRows (euclideanMask t) (matrixOnColumns (euclideanMask s) A)

@[simp] theorem maskMatrix_apply (s : Finset (Fin n)) (t : Finset (Fin m))
    (A : EuclideanMatrix n m) (i : Fin n) (j : Fin m) :
    maskMatrix s t A (i, j) = if i ∈ s ∧ j ∈ t then A (i, j) else 0 := by
  change (if j ∈ t then euclideanMask s (euclideanColumn A j) i else 0) = _
  rw [euclideanMask_apply]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ t <;> simp [hi, hj, euclideanColumn]

theorem maskMatrix_norm_le (s : Finset (Fin n)) (t : Finset (Fin m)) (A : EuclideanMatrix n m) :
    ‖maskMatrix s t A‖ ≤ ‖A‖ := by
  have hs : ‖matrixOnColumns (m := m) (euclideanMask s)‖ ≤ 1 :=
    (matrixOnColumns_norm_le _).trans (euclideanMask_norm_le _)
  have ht : ‖matrixOnRows (n := n) (euclideanMask t)‖ ≤ 1 :=
    (matrixOnRows_norm_le _).trans (euclideanMask_norm_le _)
  exact ((matrixOnRows _).le_of_opNorm_le ht _).trans
    (by simpa using (matrixOnColumns _).le_of_opNorm_le hs A)

theorem maskMatrix_columns_mem (s : Finset (Fin n)) (t : Finset (Fin m))
    (A : EuclideanMatrix n m) (V : Submodule ℝ (Hilb ℝ n))
    (h : ∀ j, euclideanColumn A j ∈ V) (j : Fin m) :
    euclideanColumn (maskMatrix s t A) j ∈ maskedSubmodule s V := by
  by_cases hj : j ∈ t
  · have he : euclideanColumn (maskMatrix s t A) j = euclideanMask s (euclideanColumn A j) := by
      ext i
      simp [hj, euclideanColumn]
    rw [he]
    exact Submodule.mem_map_of_mem (h j)
  · have he : euclideanColumn (maskMatrix s t A) j = 0 := by
      ext i
      simp [hj, euclideanColumn]
    rw [he]
    exact (maskedSubmodule s V).zero_mem

theorem maskMatrix_rows_mem (s : Finset (Fin n)) (t : Finset (Fin m))
    (A : EuclideanMatrix n m) (W : Submodule ℝ (Hilb ℝ m))
    (h : ∀ i, euclideanRow A i ∈ W) (i : Fin n) :
    euclideanRow (maskMatrix s t A) i ∈ maskedSubmodule t W := by
  by_cases hi : i ∈ s
  · have he : euclideanRow (maskMatrix s t A) i = euclideanMask t (euclideanRow A i) := by
      ext j
      simp [hi, euclideanRow]
    rw [he]
    exact Submodule.mem_map_of_mem (h i)
  · have he : euclideanRow (maskMatrix s t A) i = 0 := by
      ext j
      simp [hi, euclideanRow]
    rw [he]
    exact (maskedSubmodule t W).zero_mem

def doubleOrthogonalResidual (s : Finset (Fin n)) (t : Finset (Fin m))
    (V : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m)) :
    EuclideanMatrix n m →L[ℝ] EuclideanMatrix n m :=
  (matrixOnColumns (maskedSubmodule s V)ᗮ.starProjection).comp
    (matrixOnRows (maskedSubmodule t W)ᗮ.starProjection)

/-- A sparse lower bound uniform over retained coordinates, represented by
matrices padded by zero in the deleted coordinates. -/
def DeletionSparseLower (V : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m))
    (β δ γ : ℝ) : Prop :=
  ∀ (s : Finset (Fin n)) (t : Finset (Fin m)),
    (1 - β) * (n : ℝ) ≤ (s.card : ℝ) → (1 - β) * (m : ℝ) ≤ (t.card : ℝ) →
    ∀ A : EuclideanMatrix n m,
      (∀ i j, A (i, j) ≠ 0 → i ∈ s ∧ j ∈ t) →
      (∀ i, (((t.filter fun j => A (i, j) ≠ 0).card : ℕ) : ℝ) ≤ δ * t.card) →
      (∀ j, (((s.filter fun i => A (i, j) ≠ 0).card : ℕ) : ℝ) ≤ δ * s.card) →
      γ * ‖A‖ ≤ ‖doubleOrthogonalResidual s t V W A‖

theorem doubleOrthogonalResidual_norm_le (s : Finset (Fin n)) (t : Finset (Fin m))
    (V : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m)) :
    ‖doubleOrthogonalResidual s t V W‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hP := (matrixOnColumns_norm_le (m := m)
    ((maskedSubmodule s V)ᗮ.starProjection)).trans (Submodule.starProjection_norm_le _)
  have hQ := (matrixOnRows_norm_le (n := n)
    ((maskedSubmodule t W)ᗮ.starProjection)).trans (Submodule.starProjection_norm_le _)
  simpa only [one_mul] using mul_le_mul hP hQ (norm_nonneg _) zero_le_one

theorem doubleOrthogonalResidual_column_zero (s : Finset (Fin n)) (t : Finset (Fin m))
    (V : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m))
    (A : EuclideanMatrix n m) (hA : ∀ j, euclideanColumn A j ∈ maskedSubmodule s V) :
    doubleOrthogonalResidual s t V W A = 0 := by
  change matrixOnColumns (maskedSubmodule s V)ᗮ.starProjection
    (matrixOnRows (maskedSubmodule t W)ᗮ.starProjection A) = 0
  rw [matrixOnColumns_matrixOnRows]
  suffices matrixOnColumns (maskedSubmodule s V)ᗮ.starProjection A = 0 by rw [this, map_zero]
  ext ⟨i, j⟩
  have hz : (maskedSubmodule s V)ᗮ.starProjection (euclideanColumn A j) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact hA j
  rw [matrixOnColumns_apply, hz]
  rfl

theorem doubleOrthogonalResidual_row_zero (s : Finset (Fin n)) (t : Finset (Fin m))
    (V : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m))
    (A : EuclideanMatrix n m) (hA : ∀ i, euclideanRow A i ∈ maskedSubmodule t W) :
    doubleOrthogonalResidual s t V W A = 0 := by
  suffices matrixOnRows (maskedSubmodule t W)ᗮ.starProjection A = 0 by
    simp [doubleOrthogonalResidual, this]
  ext ⟨i, j⟩
  have hz : (maskedSubmodule t W)ᗮ.starProjection (euclideanRow A i) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact hA i
  rw [matrixOnRows_apply, hz]
  rfl

theorem maskMatrix_sub (s : Finset (Fin n)) (t : Finset (Fin m))
    (A B : EuclideanMatrix n m) :
    maskMatrix s t (A - B) = maskMatrix s t A - maskMatrix s t B := by
  simp only [maskMatrix, map_sub]

theorem doubleOrthogonalResidual_masked_sub_zero
    (s : Finset (Fin n)) (t : Finset (Fin m))
    (V : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m))
    (X Y : EuclideanMatrix n m) (hX : ∀ j, euclideanColumn X j ∈ V)
    (hY : ∀ i, euclideanRow Y i ∈ W) :
    doubleOrthogonalResidual s t V W (maskMatrix s t (X - Y)) = 0 := by
  rw [maskMatrix_sub, map_sub,
    doubleOrthogonalResidual_column_zero s t V W _ (maskMatrix_columns_mem s t X V hX),
    doubleOrthogonalResidual_row_zero s t V W _ (maskMatrix_rows_mem s t Y W hY), sub_zero]

end ScalarPlusNuclear.Proofs

end

-- MatrixTrimmedResidual
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {n m : ℕ}

def matrixAbsSum (A : EuclideanMatrix n m) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, |A (i, j)|

theorem matrixAbsSum_nonneg (A : EuclideanMatrix n m) : 0 ≤ matrixAbsSum A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Select the retained rows and columns by their absolute entry sums. -/
theorem exists_low_mean_row_column_sets (hn : 0 < n) (hm : 0 < m)
    (E : EuclideanMatrix n m) {β τ : ℝ} (hτ : 0 < τ)
    (habs : matrixAbsSum E ≤ (n : ℝ) * m * (β * τ)) :
    ∃ (s : Finset (Fin n)) (t : Finset (Fin m)),
      (1 - β) * (n : ℝ) ≤ (s.card : ℝ) ∧ (1 - β) * (m : ℝ) ≤ (t.card : ℝ) ∧
      (∀ i ∈ s, (∑ j, |E (i, j)|) ≤ (m : ℝ) * τ) ∧
      (∀ j ∈ t, (∑ i, |E (i, j)|) ≤ (n : ℝ) * τ) := by
  classical
  let f (i : Fin n) : ℝ := ∑ j : Fin m, |E (i, j)|
  let g (j : Fin m) : ℝ := ∑ i : Fin n, |E (i, j)|
  let s : Finset (Fin n) := Finset.univ.filter fun i => f i ≤ (m : ℝ) * τ
  let t : Finset (Fin m) := Finset.univ.filter fun j => g j ≤ (n : ℝ) * τ
  have hs : sᶜ = Finset.univ.filter fun i => (m : ℝ) * τ < f i := by
    ext i
    simp [s, not_le]
  have ht : tᶜ = Finset.univ.filter fun j => (n : ℝ) * τ < g j := by
    ext j
    simp [t, not_le]
  have hsc : ((sᶜ).card : ℝ) ≤ β * n := by
    apply (le_of_mul_le_mul_right _ (mul_pos (Nat.cast_pos.mpr hm) hτ))
    rw [hs]
    refine (count_large_entries_mul_le_sum f
      (fun i => Finset.sum_nonneg fun _ _ => abs_nonneg _) _ _).trans ?_
    exact habs.trans_eq (by ring)
  have htc : ((tᶜ).card : ℝ) ≤ β * m := by
    apply (le_of_mul_le_mul_right _ (mul_pos (Nat.cast_pos.mpr hn) hτ))
    rw [ht]
    refine (count_large_entries_mul_le_sum g
      (fun j => Finset.sum_nonneg fun _ _ => abs_nonneg _) _ _).trans ?_
    have he : (∑ j, g j) = matrixAbsSum E := Finset.sum_comm
    rw [he]
    exact habs.trans_eq (by ring)
  have hsc' : ((sᶜ).card : ℝ) + (s.card : ℝ) = n := by
    exact_mod_cast (by simpa [Finset.card_compl] using
      Nat.sub_add_cancel (Finset.card_le_univ s) : (sᶜ).card + s.card = n)
  have htc' : ((tᶜ).card : ℝ) + (t.card : ℝ) = m := by
    exact_mod_cast (by simpa [Finset.card_compl] using
      Nat.sub_add_cancel (Finset.card_le_univ t) : (tᶜ).card + t.card = m)
  exact ⟨s, t, by linarith [hsc], by linarith [htc],
    fun i hi => (Finset.mem_filter.mp hi).2, fun j hj => (Finset.mem_filter.mp hj).2⟩

/-- Sparse lower bounds after deletion control the part of the residual which
survives the row and column cutoffs. -/
theorem exists_trimmed_residual (hn : 0 < n) (hm : 0 < m)
    (V : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m))
    (X Y : EuclideanMatrix n m) (hX : ∀ j, euclideanColumn X j ∈ V)
    (hY : ∀ i, euclideanRow Y i ∈ W)
    {β δ γ ζ : ℝ} (hβ : β < 1) (hδ : 0 < δ) (hγ : 0 < γ) (hζ : 0 < ζ)
    (hsparse : DeletionSparseLower V W β δ γ)
    (habs : matrixAbsSum (X - Y) ≤ (n : ℝ) * m * (β * ((1 - β) * δ * ζ))) :
    ∃ (s : Finset (Fin n)) (t : Finset (Fin m)),
      (1 - β) * (n : ℝ) ≤ (s.card : ℝ) ∧ (1 - β) * (m : ℝ) ≤ (t.card : ℝ) ∧
      ‖maskMatrix s t (X - Y)‖ ≤
        (1 + γ⁻¹) * (Real.sqrt ((n : ℝ) * m) * ζ) := by
  classical
  let E := X - Y
  let τ := (1 - β) * δ * ζ
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨s, t, hs, ht, hsrow, htcol⟩ := exists_low_mean_row_column_sets hn hm E hτ habs
  let B := maskMatrix s t E
  let L := largeMatrixPart B ζ
  have hsupport (i : Fin n) (j : Fin m) (hne : L (i, j) ≠ 0) : i ∈ s ∧ j ∈ t := by
    by_contra h
    have hz : B (i, j) = 0 := by simp [B, h]
    change (if ζ < |B (i, j)| then B (i, j) else 0) ≠ 0 at hne
    exact hne (by simp [hz])
  have hrow (i : Fin n) : ((t.filter fun j => L (i, j) ≠ 0).card : ℝ) ≤ δ * t.card := by
    by_cases hi : i ∈ s
    · have hle := count_large_entries_mul_le_sum (fun j : Fin m => |E (i, j)|)
        (fun _ => abs_nonneg _) ζ t
      have hcases : t.filter (fun j => L (i, j) ≠ 0) ⊆ t.filter (fun j => ζ < |E (i, j)|) := by
        intro j hj
        obtain ⟨hjt, hL⟩ := Finset.mem_filter.mp hj
        apply Finset.mem_filter.mpr
        refine ⟨hjt, ?_⟩
        by_contra he
        apply hL
        change (if ζ < |B (i, j)| then B (i, j) else 0) = 0
        simp [B, hi, hjt, he]
      have hc := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hcases)) hζ.le
      apply le_of_mul_le_mul_right _ hζ
      refine (hc.trans hle).trans ((hsrow i hi).trans ?_)
      calc
        _ = δ * ((1 - β) * ↑m) * ζ := by dsimp [τ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hδ.le) hζ.le
    · have he : t.filter (fun j => L (i, j) ≠ 0) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact hi (hsupport i j (Finset.mem_filter.mp hj).2).1
      simpa [he] using (mul_nonneg hδ.le (Nat.cast_nonneg t.card))
  have hcol (j : Fin m) : ((s.filter fun i => L (i, j) ≠ 0).card : ℝ) ≤ δ * s.card := by
    by_cases hj : j ∈ t
    · have hle := count_large_entries_mul_le_sum (fun i : Fin n => |E (i, j)|)
        (fun _ => abs_nonneg _) ζ s
      have hcases : s.filter (fun i => L (i, j) ≠ 0) ⊆ s.filter (fun i => ζ < |E (i, j)|) := by
        intro i hi
        obtain ⟨his, hL⟩ := Finset.mem_filter.mp hi
        apply Finset.mem_filter.mpr
        refine ⟨his, ?_⟩
        by_contra he
        apply hL
        change (if ζ < |B (i, j)| then B (i, j) else 0) = 0
        simp [B, his, hj, he]
      have hc := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hcases)) hζ.le
      apply le_of_mul_le_mul_right _ hζ
      refine (hc.trans hle).trans ((htcol j hj).trans ?_)
      calc
        _ = δ * ((1 - β) * ↑n) * ζ := by dsimp [τ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hδ.le) hζ.le
    · have he : s.filter (fun i => L (i, j) ≠ 0) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact hj (hsupport i j (Finset.mem_filter.mp hi).2).2
      simpa [he] using (mul_nonneg hδ.le (Nat.cast_nonneg s.card))
  refine ⟨s, t, hs, ht, ?_⟩
  have h := norm_le_of_sparse_matrix_kernel (doubleOrthogonalResidual s t V W)
    (doubleOrthogonalResidual_norm_le s t V W) B
    (doubleOrthogonalResidual_masked_sub_zero s t V W X Y hX hY)
    hγ hζ.le (hsparse s t hs ht L hsupport hrow hcol)
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using h

end ScalarPlusNuclear.Proofs

end

-- MatrixMixedNorms
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {n m : ℕ}

def columnNormSum (A : EuclideanMatrix n m) : ℝ :=
  ∑ j, ‖euclideanColumn A j‖

theorem columnNormSum_nonneg (A : EuclideanMatrix n m) : 0 ≤ columnNormSum A :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem columnNormSum_smul (a : ℝ) (A : EuclideanMatrix n m) :
    columnNormSum (a • A) = |a| * columnNormSum A := by
  rw [columnNormSum, columnNormSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ‖a • euclideanColumn A j‖ = _
  rw [norm_smul, Real.norm_eq_abs]

theorem sum_column_norm_restrict_le (s : Finset (Fin m)) (A : EuclideanMatrix n m) :
    (∑ j ∈ s, ‖euclideanColumn A j‖) ≤ Real.sqrt (s.card : ℝ) * ‖A‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => (1 : ℝ)) (fun j => ‖euclideanColumn A j‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  conv_rhs => rw [← Real.sqrt_sq (norm_nonneg A), euclideanMatrix_norm_sq_columns]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  exact fun _ _ _ => sq_nonneg _

theorem sum_abs_column_restrict_le (s : Finset (Fin m)) (A : EuclideanMatrix n m) :
    (∑ j ∈ s, ∑ i : Fin n, |A (i,j)|) ≤
      Real.sqrt (n : ℝ) * (Real.sqrt (s.card : ℝ) * ‖A‖) := by
  have hb (j : Fin m) : (∑ i : Fin n, |A (i,j)|) ≤ Real.sqrt (n : ℝ) * ‖euclideanColumn A j‖ := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin n => (1 : ℝ))
      (fun i => |A (i,j)|)
    simpa [one_mul, one_pow, Finset.card_univ, Nat.cast_mul, sq_abs,
      EuclideanSpace.norm_eq, euclideanColumn, Real.norm_eq_abs] using h
  calc
    _ ≤ ∑ j ∈ s, Real.sqrt (n : ℝ) * ‖euclideanColumn A j‖ :=
      Finset.sum_le_sum fun j _ => hb j
    _ = _ * (∑ j ∈ s, ‖euclideanColumn A j‖) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_column_norm_restrict_le s A) (Real.sqrt_nonneg _)

theorem euclideanMatrix_norm_sq_rows (A : EuclideanMatrix n m) :
    ‖A‖ ^ 2 = ∑ i, ‖euclideanRow A i‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, euclideanRow]

private def euclideanAbsVec {n : ℕ} (x : Hilb ℝ n) : Hilb ℝ n :=
  WithLp.toLp 2 (fun i => |x i|)

private theorem euclideanAbsVec_norm {n : ℕ} (x : Hilb ℝ n) :
    ‖euclideanAbsVec x‖ = ‖x‖ := by
  simp [euclideanAbsVec, EuclideanSpace.norm_eq, Real.norm_eq_abs]

private theorem row_abs_sum_eq (A : EuclideanMatrix n m) (i : Fin n) :
    (∑ j : Fin m, |A (i,j)|) = (∑ j, euclideanAbsVec (euclideanColumn A j)) i := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rfl

theorem euclideanKashin_norm_le_abs_sum {d : ℕ} (hd : 0 < d)
    (V : Submodule ℝ (Hilb ℝ d)) {c : ℝ} (hc : 0 < c)
    (hV : EuclideanKashin c V) {x : Hilb ℝ d} (hx : x ∈ V) :
    ‖x‖ ≤ (c * Real.sqrt (d : ℝ))⁻¹ * ∑ i, |x i| := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrt : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd'
  have h := hV x hx
  rw [sqrt_meanPair_euclidean, meanL1, ← mul_div_assoc] at h
  have h' := (div_le_div_iff₀ hsqrt hd').mp h
  rw [← div_eq_inv_mul, le_div_iff₀ (mul_pos hc hsqrt)]
  apply le_of_mul_le_mul_right _ hsqrt
  have he : (‖x‖ * (c * Real.sqrt d)) * Real.sqrt d = (c * ‖x‖) * d := by
    calc
      _ = (c * ‖x‖) * (Real.sqrt d * Real.sqrt d) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hd'.le]
  rw [he]
  exact h'

theorem sum_deleted_column_norm_le (hn : 0 < n)
    (V : Submodule ℝ (Hilb ℝ n)) {κ : ℝ} (hκ : 0 < κ) (hV : EuclideanKashin κ V)
    (X Y : EuclideanMatrix n m) (hX : ∀ j, euclideanColumn X j ∈ V)
    (t : Finset (Fin m)) :
    (∑ j ∈ tᶜ, ‖euclideanColumn X j‖) ≤ (κ * Real.sqrt (n : ℝ))⁻¹ *
      (matrixAbsSum (X - Y) + Real.sqrt (n : ℝ) * (Real.sqrt ((tᶜ).card : ℝ) * ‖Y‖)) := by
  have hκn : 0 ≤ (κ * Real.sqrt (n : ℝ))⁻¹ :=
    inv_nonneg.mpr (mul_nonneg hκ.le (Real.sqrt_nonneg _))
  calc
    _ ≤ (κ * Real.sqrt (n : ℝ))⁻¹ * (∑ j ∈ tᶜ, ∑ i, |X (i,j)|) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => euclideanKashin_norm_le_abs_sum hn V hκ hV (hX j)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hκn
      have he : (∑ j ∈ tᶜ, ∑ i : Fin n, |(X - Y) (i,j)|) ≤ matrixAbsSum (X - Y) := by
        have hh : matrixAbsSum (X - Y) = (∑ j : Fin m, ∑ i : Fin n, |(X - Y) (i,j)|) :=
          Finset.sum_comm
        rw [hh]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
          Finset.sum_nonneg fun i _ => abs_nonneg _
      refine le_trans (?_ : _ ≤ (∑ j ∈ tᶜ, ∑ i : Fin n, |(X - Y) (i, j)|) +
        (∑ j ∈ tᶜ, ∑ i : Fin n, |Y (i, j)|)) (add_le_add he (sum_abs_column_restrict_le tᶜ Y))
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      change |X (i,j)| ≤ |X (i,j) - Y (i,j)| + |Y (i,j)|
      simpa only [sub_add_cancel] using abs_add_le (X (i,j) - Y (i,j)) (Y (i,j))

/-- A rowwise ℓ₁ comparison and the target Kashin bound control the
Frobenius norm of the row corrections by the original column cost. -/
theorem norm_le_columnNormSum_of_rows (hm : 0 < m)
    (W : Submodule ℝ (Hilb ℝ m)) {c : ℝ} (hc : 0 < c) (hW : EuclideanKashin c W)
    (X Y : EuclideanMatrix n m) (hY : ∀ i, euclideanRow Y i ∈ W)
    (hdiff : ∀ i : Fin n, (∑ j : Fin m, |X (i,j) - Y (i,j)|) ≤ ∑ j : Fin m, |X (i,j)|) :
    ‖Y‖ ≤ (2 / (c * Real.sqrt m)) * columnNormSum X := by
  let C := 2 / (c * Real.sqrt (m : ℝ))
  have hmpos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hrow (i : Fin n) : ‖euclideanRow Y i‖ ≤ C * (∑ j : Fin m, |X (i,j)|) := by
    have h := hW _ (hY i)
    rw [sqrt_meanPair_euclidean, meanL1] at h
    change c * (‖euclideanRow Y i‖ / Real.sqrt m) ≤ (∑ j : Fin m, |Y (i,j)|) / m at h
    have hsum : (∑ j : Fin m, |Y (i,j)|) ≤ 2 * ∑ j : Fin m, |X (i,j)| := by
      have ht (j : Fin m) : |Y (i,j)| ≤ |X (i,j)| + |X (i,j) - Y (i,j)| := by
        have hh := abs_sub (X (i,j)) (X (i,j) - Y (i,j))
        rwa [sub_sub_cancel] at hh
      have hh := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ht j)
      rw [Finset.sum_add_distrib] at hh
      linarith [hdiff i]
    have h' := h.trans (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg m))
    rw [← mul_div_assoc] at h'
    have h'' := (div_le_div_iff₀ hmpos (Nat.cast_pos.mpr hm)).mp h'
    have hm2 : (m : ℝ) = Real.sqrt m * Real.sqrt m :=
      (Real.mul_self_sqrt (Nat.cast_nonneg m)).symm
    conv_lhs at h'' => rw [hm2]
    have hv : c * Real.sqrt m * ‖euclideanRow Y i‖ ≤ 2 * (∑ j : Fin m, |X (i,j)|) := by
      exact le_of_mul_le_mul_right (by convert h'' using 1; ring) hmpos
    dsimp [C]
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc hmpos), mul_comm]
    exact hv
  let y : Hilb ℝ n := ∑ j, euclideanAbsVec (euclideanColumn X j)
  have hcost : ‖Y‖ ≤ C * ‖y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    rw [euclideanMatrix_norm_sq_rows, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_pow, ← row_abs_sum_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
  refine hcost.trans (mul_le_mul_of_nonneg_left ?_ hC)
  simpa only [y, columnNormSum, euclideanAbsVec_norm] using norm_sum_le Finset.univ
    (fun j => euclideanAbsVec (euclideanColumn X j))

end ScalarPlusNuclear.Proofs

end

-- MatrixCorrection
noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {n m : ℕ}

/-- Lift the rowwise projection of the retained matrix back to the original
row and column subspaces, with bounds on its size and retained error. -/
theorem exists_masked_matrix_correction
    (hn : 0 < n) (hm : 0 < m) (s : Finset (Fin n)) (t : Finset (Fin m))
    (V : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m))
    {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hV : EuclideanKashin κ V) (hW : EuclideanKashin c W)
    (hs : Real.sqrt (((sᶜ).card : ℝ) / n) ≤ κ / 2)
    (ht : Real.sqrt (((tᶜ).card : ℝ) / m) ≤ c / 2)
    (X Y : EuclideanMatrix n m) (hX : ∀ j, euclideanColumn X j ∈ V)
    (hY : ∀ i, euclideanRow Y i ∈ W) :
    ∃ A : EuclideanMatrix n m,
      (∀ j, euclideanColumn A j ∈ V) ∧ (∀ i, euclideanRow A i ∈ W) ∧
      ‖maskMatrix s t (X - A)‖ ≤ ‖maskMatrix s t (X - Y)‖ ∧
      ‖A‖ ≤ (2 / κ) * (2 / c) * (‖maskMatrix s t (X - Y)‖ + ‖Y‖) := by
  have hκ₀ : 0 ≤ 2 / κ := by positivity
  have hc₀ : 0 ≤ 2 / c := by positivity
  obtain ⟨L, hL, hLV, hLs⟩ := exists_maskedLift hn s V hκ hV hs
  obtain ⟨K, hK, hKW, hKt⟩ := exists_maskedLift hm t W hc hW ht
  let U := maskedSubmodule t W
  let M := maskMatrix s t X
  let B := matrixOnRows U.starProjection M
  let D := matrixOnColumns L B
  let A := matrixOnRows K D
  have hBrows (i : Fin n) : euclideanRow B i ∈ U := by
    change euclideanRow (matrixOnRows U.starProjection M) i ∈ U
    rw [euclideanRow_matrixOnRows]
    exact U.starProjection_apply_mem _
  have hBcols (j : Fin m) : euclideanColumn B j ∈ maskedSubmodule s V := by
    change euclideanColumn (matrixOnRows U.starProjection M) j ∈ _
    rw [euclideanColumn_matrixOnRows]
    exact Submodule.sum_mem _ (fun k _ =>
      Submodule.smul_mem _ _ (maskMatrix_columns_mem s t X V hX k))
  have hmaskD : matrixOnColumns (euclideanMask s) D = B := by
    ext ⟨i, j⟩
    change euclideanColumn (matrixOnColumns (euclideanMask s) (matrixOnColumns L B)) j i = _
    rw [euclideanColumn_matrixOnColumns, euclideanColumn_matrixOnColumns, hLs _ (hBcols j)]
    rfl
  have hmaskA : maskMatrix s t A = B := by
    change matrixOnRows (euclideanMask t) (matrixOnColumns (euclideanMask s) (matrixOnRows K D)) = _
    rw [matrixOnColumns_matrixOnRows, hmaskD]
    ext ⟨i, j⟩
    change euclideanRow (matrixOnRows (euclideanMask t) (matrixOnRows K B)) i j = _
    rw [euclideanRow_matrixOnRows, euclideanRow_matrixOnRows, hKt _ (hBrows i)]
    rfl
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro j
    change euclideanColumn (matrixOnRows K D) j ∈ V
    rw [euclideanColumn_matrixOnRows]
    exact Submodule.sum_mem _ (fun k _ =>
      Submodule.smul_mem _ _ (hLV (euclideanColumn B k)))
  · intro i
    change euclideanRow (matrixOnRows K D) i ∈ W
    rw [euclideanRow_matrixOnRows]
    exact hKW _
  · have hproj (i : Fin n) : Uᗮ.starProjection (euclideanRow (maskMatrix s t Y) i) = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact maskMatrix_rows_mem s t Y W hY i
    have hproj' : matrixOnRows Uᗮ.starProjection (maskMatrix s t Y) = 0 := by
      ext ⟨i, j⟩
      change Uᗮ.starProjection (euclideanRow (maskMatrix s t Y) i) j = _
      rw [hproj]
      rfl
    have herror : M - B = matrixOnRows Uᗮ.starProjection (maskMatrix s t (X - Y)) := by
      rw [maskMatrix_sub, map_sub, hproj', sub_zero]
      ext ⟨i, j⟩
      change M (i, j) - U.starProjection (euclideanRow M i) j =
        Uᗮ.starProjection (euclideanRow M i) j
      have he : euclideanRow M i - U.starProjection (euclideanRow M i) =
          Uᗮ.starProjection (euclideanRow M i) := by
        rw [sub_eq_iff_eq_add, add_comm, U.starProjection_add_starProjection_orthogonal]
      exact congrArg (fun x : Hilb ℝ m => x j) he
    rw [maskMatrix_sub, hmaskA]
    change ‖M - B‖ ≤ _
    rw [herror]
    simpa only [one_mul] using (matrixOnRows Uᗮ.starProjection).le_of_opNorm_le
      ((matrixOnRows_norm_le _).trans (Submodule.starProjection_norm_le _)) (maskMatrix s t (X - Y))
  · have hB : ‖B‖ ≤ ‖M‖ := by
      simpa only [one_mul] using (matrixOnRows U.starProjection).le_of_opNorm_le
        ((matrixOnRows_norm_le _).trans (Submodule.starProjection_norm_le _)) M
    have hD : ‖D‖ ≤ (2 / κ) * ‖B‖ :=
      (matrixOnColumns L).le_of_opNorm_le ((matrixOnColumns_norm_le _).trans hL) B
    have hA : ‖A‖ ≤ (2 / c) * ‖D‖ :=
      (matrixOnRows K).le_of_opNorm_le ((matrixOnRows_norm_le _).trans hK) D
    have hM : ‖M‖ ≤ ‖maskMatrix s t (X - Y)‖ + ‖Y‖ := by
      have he : M = maskMatrix s t (X - Y) + maskMatrix s t Y := by
        rw [maskMatrix_sub, sub_add_cancel]
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (maskMatrix_norm_le s t Y))
    calc
      ‖A‖ ≤ (2 / c) * ‖D‖ := hA
      _ ≤ (2 / c) * ((2 / κ) * ‖B‖) := mul_le_mul_of_nonneg_left hD hc₀
      _ ≤ (2 / c) * ((2 / κ) * ‖M‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hκ₀) hc₀
      _ ≤ (2 / c) * ((2 / κ) * (‖maskMatrix s t (X - Y)‖ + ‖Y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM hκ₀) hc₀
      _ = _ := by ring

end ScalarPlusNuclear.Proofs

end

-- MatrixNormalizedCorrection
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {n m : ℕ}

private theorem card_compl_cast {d : ℕ} (s : Finset (Fin d)) :
    ((sᶜ).card : ℝ) = d - (s.card : ℝ) := by
  rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub]
  simpa using Finset.card_le_univ s

private theorem matrix_columns_sub (X A : EuclideanMatrix n m) (j : Fin m) :
    euclideanColumn (X - A) j = euclideanColumn X j - euclideanColumn A j := rfl

theorem exists_normalized_matrix_correction
    (hn : 0 < n) (hm : 0 < m)
    (V : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m))
    {κ c β δ γ ζ η : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hV : EuclideanKashin κ V) (hW : EuclideanKashin c W)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hκβ : Real.sqrt β ≤ κ / 2) (hcβ : Real.sqrt β ≤ c / 2)
    (hδ : 0 < δ) (hγ : 0 < γ) (hζ : 0 < ζ)
    (hsparse : DeletionSparseLower V W β δ γ)
    (hη : η ≤ β * ((1 - β) * δ * ζ))
    (X Y : EuclideanMatrix n m) (hX : ∀ j, euclideanColumn X j ∈ V)
    (hY : ∀ i, euclideanRow Y i ∈ W)
    (hcolumn : columnNormSum X = (m : ℝ) * Real.sqrt n)
    (hrows : ∀ i : Fin n, (∑ j : Fin m, |X (i,j) - Y (i,j)|) ≤ ∑ j : Fin m, |X (i,j)|)
    (habs : matrixAbsSum (X - Y) ≤ (n : ℝ) * m * η) :
    ∃ A : EuclideanMatrix n m,
      (∀ j, euclideanColumn A j ∈ V) ∧ (∀ i, euclideanRow A i ∈ W) ∧
      columnNormSum (X - A) ≤
        (2 / κ * ((1 + γ⁻¹) * ζ) + η / κ +
          Real.sqrt β * (2 / (κ * c) + (2 / κ) * (2 / c) * ((1 + γ⁻¹) * ζ + 2 / c))) *
            ((m : ℝ) * Real.sqrt n) := by
  let S := Real.sqrt (n : ℝ)
  let T := Real.sqrt (m : ℝ)
  let q := (1 + γ⁻¹) * ζ
  let D := (2 / κ) * (2 / c)
  let P := (m : ℝ) * S
  have hS : 0 < S := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hT : 0 < T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hS2 : S ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hT2 : T ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have C := exists_trimmed_residual hn hm V W X Y hX hY hβ₁ hδ hγ hζ hsparse
    (habs.trans (mul_le_mul_of_nonneg_left hη (by positivity)))
  obtain ⟨s, t, hs, ht, htrim⟩ := C
  have hs₀ : ((sᶜ).card : ℝ) ≤ β * n := by rw [card_compl_cast]; linarith
  have ht₀ : ((tᶜ).card : ℝ) ≤ β * m := by rw [card_compl_cast]; linarith
  have hsr : Real.sqrt (((sᶜ).card : ℝ) / n) ≤ κ / 2 := by
    apply le_trans (Real.sqrt_le_sqrt ?_) hκβ
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr hs₀
  have htr : Real.sqrt (((tᶜ).card : ℝ) / m) ≤ c / 2 := by
    apply le_trans (Real.sqrt_le_sqrt ?_) hcβ
    exact (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr ht₀
  obtain ⟨A, hAcols, hArows, hAtrim, hA⟩ := exists_masked_matrix_correction
    hn hm s t V W hκ hc hV hW hsr htr X Y hX hY
  refine ⟨A, hAcols, hArows, ?_⟩
  have htrim' : ‖maskMatrix s t (X - Y)‖ ≤ q * (S * T) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg n)] at htrim
    exact htrim.trans_eq (by dsimp [q, S, T]; ring)
  have hYnorm : ‖Y‖ ≤ (2 / c) * (S * T) := by
    refine (norm_le_columnNormSum_of_rows hm W hc hW X Y hY hrows).trans_eq ?_
    rw [hcolumn]
    change (2 / (c * T)) * ((m : ℝ) * S) = _
    rw [← hT2]
    field_simp
    <;> ring
  have hAnorm : ‖A‖ ≤ D * ((q + 2 / c) * (S * T)) := by
    exact (hA.trans (mul_le_mul_of_nonneg_left (add_le_add htrim' hYnorm) hD)).trans_eq
      (by ring)
  have hdelT : Real.sqrt ((tᶜ).card : ℝ) ≤ Real.sqrt β * T := by
    rw [← Real.sqrt_mul hβ₀]
    exact Real.sqrt_le_sqrt ht₀
  have htT : Real.sqrt (t.card : ℝ) ≤ T := by
    apply Real.sqrt_le_sqrt
    have ht' : t.card ≤ m := by simpa using Finset.card_le_univ t
    exact_mod_cast ht'
  have hsmallcol (j : Fin m) (hj : j ∈ t) : ‖euclideanColumn (X - A) j‖ ≤
      (2 / κ) * ‖euclideanColumn (maskMatrix s t (X - A)) j‖ := by
    have he : euclideanColumn (maskMatrix s t (X - A)) j =
      euclideanMask s (euclideanColumn (X - A) j) := by
      ext i
      simp [euclideanColumn, hj]
    have hmem : euclideanColumn (X - A) j ∈ V := by
      rw [matrix_columns_sub]
      exact V.sub_mem (hX j) (hAcols j)
    rw [he, ← inv_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < κ / 2), mul_comm]
    exact euclideanMask_lower hn s V hV hsr hmem
  have hkept : (∑ j ∈ t, ‖euclideanColumn (X - A) j‖) ≤ (2 / κ) * q * P := by
    calc
      _ ≤ (2 / κ) * ∑ j ∈ t, ‖euclideanColumn (maskMatrix s t (X - A)) j‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hsmallcol
      _ ≤ (2 / κ) * (Real.sqrt (t.card : ℝ) * ‖maskMatrix s t (X - A)‖) :=
        mul_le_mul_of_nonneg_left (sum_column_norm_restrict_le _ _) (by positivity)
      _ ≤ (2 / κ) * (T * (q * (S * T))) := by
        gcongr
        exact hAtrim.trans htrim'
      _ = _ := by
        dsimp [P]
        rw [← hT2]
        ring
  have hdeletedX : (∑ j ∈ tᶜ, ‖euclideanColumn X j‖) ≤
      (η / κ + Real.sqrt β * (2 / (κ * c))) * P := by
    calc
      _ ≤ (κ * S)⁻¹ * (matrixAbsSum (X - Y) + S * (Real.sqrt ((tᶜ).card : ℝ) * ‖Y‖)) :=
        sum_deleted_column_norm_le hn V hκ hV X Y hX t
      _ ≤ (κ * S)⁻¹ * ((n : ℝ) * m * η + S * ((Real.sqrt β * T) * ((2 / c) * (S * T)))) := by
        gcongr
      _ = _ := by
        dsimp [P]
        rw [← hS2, ← hT2]
        field_simp
        <;> ring
  have hdeletedA : (∑ j ∈ tᶜ, ‖euclideanColumn A j‖) ≤
      Real.sqrt β * (D * (q + 2 / c)) * P := by
    calc
      _ ≤ Real.sqrt ((tᶜ).card : ℝ) * ‖A‖ := sum_column_norm_restrict_le _ _
      _ ≤ (Real.sqrt β * T) * (D * ((q + 2 / c) * (S * T))) := by gcongr
      _ = _ := by
        dsimp [P]
        rw [← hT2]
        ring
  have hdeleted : (∑ j ∈ tᶜ, ‖euclideanColumn (X - A) j‖) ≤
      (∑ j ∈ tᶜ, ‖euclideanColumn X j‖) + ∑ j ∈ tᶜ, ‖euclideanColumn A j‖ := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [matrix_columns_sub]
    exact norm_sub_le _ _
  change columnNormSum (X - A) ≤ (2 / κ * q + η / κ +
    Real.sqrt β * (2 / (κ * c) + D * (q + 2 / c))) * P
  rw [columnNormSum, ← Finset.sum_add_sum_compl t]
  exact (add_le_add hkept (hdeleted.trans (add_le_add hdeletedX hdeletedA))).trans_eq (by ring)

end ScalarPlusNuclear.Proofs

end

-- SparseProjectionDeletion
noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

private theorem projection_inter_lift {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (V S : Submodule ℝ H) (x : H) :
    ∃ b ∈ Sᗮ, Vᗮ.starProjection (x + b) = (Vᗮ ⊓ S).starProjection x := by
  let y := (Vᗮ ⊓ S).starProjection x
  have hy : y ∈ Vᗮ ⊓ S := Submodule.starProjection_apply_mem _ _
  have h : x - y ∈ (Vᗮ ⊓ S)ᗮ := Submodule.sub_starProjection_mem_orthogonal _
  rw [← S.orthogonal_orthogonal, Submodule.inf_orthogonal, Submodule.orthogonal_orthogonal] at h
  obtain ⟨v, hv, b, hb, he⟩ := Submodule.mem_sup.mp h
  refine ⟨-b, Sᗮ.neg_mem hb, ?_⟩
  have hxy : x + -b = y + v := by
    calc
      x + -b = (x - y) + y + -b := by abel
      _ = y + v := by rw [← he]; abel
  have hv0 : Vᗮ.starProjection v = 0 :=
    (Vᗮ.starProjection_apply_eq_zero_iff).mpr (by simpa using hv)
  rw [hxy, map_add, Submodule.starProjection_eq_self_iff.mpr hy.1,
    hv0, add_zero]

private theorem column_on_columns {n m : ℕ} (T : Hilb ℝ n →L[ℝ] Hilb ℝ n)
    (A : EuclideanMatrix n m) (j : Fin m) :
    euclideanColumn (matrixOnColumns T A) j = T (euclideanColumn A j) := by
  ext i
  rfl

private theorem row_on_rows {n m : ℕ} (T : Hilb ℝ m →L[ℝ] Hilb ℝ m)
    (A : EuclideanMatrix n m) (i : Fin n) :
    euclideanRow (matrixOnRows T A) i = T (euclideanRow A i) := by
  ext j
  rfl

private theorem column_on_rows {n m : ℕ} (T : Hilb ℝ m →L[ℝ] Hilb ℝ m)
    (A : EuclideanMatrix n m) (j : Fin m) :
    euclideanColumn (matrixOnRows T A) j =
      ∑ k : Fin m, (T (unitVec ℝ k) j) • euclideanColumn A k := by
  ext i
  change (matrixOnRows T A) (i,j) = _
  have h := congrArg (fun x : Hilb ℝ m => T x j) (euclidean_sum_unitVec (euclideanRow A i))
  rw [← show euclideanRow (matrixOnRows T A) i j = (matrixOnRows T A) (i,j) from rfl,
    row_on_rows, ← h]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem on_columns_rows_comm {n m : ℕ} (P : Hilb ℝ n →L[ℝ] Hilb ℝ n)
    (Q : Hilb ℝ m →L[ℝ] Hilb ℝ m) (A : EuclideanMatrix n m) :
    matrixOnColumns P (matrixOnRows Q A) = matrixOnRows Q (matrixOnColumns P A) := by
  ext ⟨i,j⟩
  change euclideanColumn (matrixOnColumns P (matrixOnRows Q A)) j i =
    euclideanColumn (matrixOnRows Q (matrixOnColumns P A)) j i
  rw [column_on_columns, column_on_rows, column_on_rows, map_sum]
  simp only [map_smul, column_on_columns]

private theorem on_rows_mem {n m : ℕ} (Q : Hilb ℝ m →L[ℝ] Hilb ℝ m)
    (S : Submodule ℝ (Hilb ℝ n)) (A : EuclideanMatrix n m)
    (h : ∀ j, euclideanColumn A j ∈ S) (j : Fin m) :
    euclideanColumn (matrixOnRows Q A) j ∈ S := by
  rw [column_on_rows]
  exact Submodule.sum_mem _ fun k _ => S.smul_mem _ (h k)

private theorem matrix_norm_sq_decomposition {n m : ℕ} (V : Submodule ℝ (Hilb ℝ n))
    (A : EuclideanMatrix n m) :
    ‖A‖ ^ 2 = ‖matrixOnColumns V.starProjection A‖ ^ 2 +
      ‖matrixOnColumns Vᗮ.starProjection A‖ ^ 2 := by
  simp only [euclideanMatrix_norm_sq_columns, column_on_columns, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => V.norm_sq_eq_add_norm_sq_starProjection _

private theorem matrix_norm_sq_add_of_columns {n m : ℕ} (S : Submodule ℝ (Hilb ℝ n))
    (A B : EuclideanMatrix n m) (hA : ∀ j, euclideanColumn A j ∈ S)
    (hB : ∀ j, euclideanColumn B j ∈ Sᗮ) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  simp only [euclideanMatrix_norm_sq_columns, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change ‖euclideanColumn A j + euclideanColumn B j‖ ^ 2 = _
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real
    ((Submodule.mem_orthogonal _ _).mp (hB j) _ (hA j))

/-- A sparse projection bound on the whole space yields a lower bound on the
orthogonal complement of the restricted subspace. The hypothesis applies to
perturbations supported on deleted rows. -/
theorem sparseProjection_deletion_sq_lower {n m : ℕ}
    (V S : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m))
    (E : EuclideanMatrix n m) (hE : ∀ j, euclideanColumn E j ∈ S)
    {α ξ : ℝ} (hξ : ξ ≤ 1 - α)
    (hgood : ∀ B : EuclideanMatrix n m, (∀ j, euclideanColumn B j ∈ Sᗮ) →
      ‖matrixOnColumns V.starProjection (matrixOnRows W.starProjection (E + B))‖ ^ 2 ≤
        α * ‖matrixOnRows W.starProjection (E + B)‖ ^ 2 + ξ * ‖E + B‖ ^ 2) :
    (1 - α) * ‖matrixOnRows W.starProjection E‖ ^ 2 - ξ * ‖E‖ ^ 2 ≤
      ‖matrixOnColumns (Vᗮ ⊓ S).starProjection (matrixOnRows W.starProjection E)‖ ^ 2 := by
  classical
  let Q := matrixOnRows (n := n) W.starProjection
  let A := Q E
  have hA : ∀ j, euclideanColumn A j ∈ S := on_rows_mem _ _ _ hE
  let L := matrixOnColumns (m := m) (Vᗮ ⊓ S).starProjection
  let T := matrixOnColumns (m := m) Vᗮ.starProjection
  choose b hb hproj using fun j : Fin m => projection_inter_lift V S (euclideanColumn A j)
  let B₀ : EuclideanMatrix n m := WithLp.toLp 2 fun p => b p.2 p.1
  have hb₀ (j : Fin m) : euclideanColumn B₀ j ∈ Sᗮ := hb j
  have hcorr₀ : T (A + B₀) = L A := by
    ext ⟨i,j⟩
    exact congrArg (fun x : Hilb ℝ n => x i) (hproj j)
  let B := Q B₀
  have hb' (j : Fin m) : euclideanColumn B j ∈ Sᗮ := on_rows_mem _ _ _ hb₀ j
  have hQA : Q A = A := by
    ext ⟨i,j⟩
    change euclideanRow (matrixOnRows W.starProjection (Q E)) i j = euclideanRow (Q E) i j
    rw [row_on_rows]
    exact congrArg (fun x : Hilb ℝ m => x j) (Submodule.starProjection_eq_self_iff.mpr (by
      change euclideanRow (matrixOnRows W.starProjection E) i ∈ W
      rw [row_on_rows]
      exact Submodule.starProjection_apply_mem _ _))
  have hQB : Q B = B := by
    ext ⟨i,j⟩
    change euclideanRow (matrixOnRows W.starProjection (Q B₀)) i j = euclideanRow (Q B₀) i j
    rw [row_on_rows]
    exact congrArg (fun x : Hilb ℝ m => x j) (Submodule.starProjection_eq_self_iff.mpr (by
      change euclideanRow (matrixOnRows W.starProjection B₀) i ∈ W
      rw [row_on_rows]
      exact Submodule.starProjection_apply_mem _ _))
  have hT : T (A + B) = L A := by
    have hcomm (D : EuclideanMatrix n m) : T (Q D) = Q (T D) := on_columns_rows_comm _ _ _
    have hcomm' (D : EuclideanMatrix n m) : L (Q D) = Q (L D) := on_columns_rows_comm _ _ _
    have h := hcomm (A + B₀)
    rw [hcorr₀, ← hcomm', hQA, map_add, hQA] at h
    exact h
  have h := hgood B hb'
  change ‖matrixOnColumns V.starProjection (Q (E + B))‖ ^ 2 ≤
    α * ‖Q (E + B)‖ ^ 2 + ξ * ‖E + B‖ ^ 2 at h
  rw [map_add, hQB] at h
  have hpy := matrix_norm_sq_decomposition V (A + B)
  change _ = _ + ‖T (A + B)‖ ^ 2 at hpy
  rw [hT] at hpy
  rw [matrix_norm_sq_add_of_columns S A B hA hb'] at hpy h
  rw [matrix_norm_sq_add_of_columns S E B hE hb'] at h
  change (1 - α) * ‖A‖ ^ 2 - ξ * ‖E‖ ^ 2 ≤ ‖L A‖ ^ 2
  nlinarith [mul_nonneg (show 0 ≤ 1 - α - ξ by linarith) (sq_nonneg ‖B‖)]

end ScalarPlusNuclear.Proofs

end

-- SparseProjectionMasks
noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {n m : ℕ}

private def coordinateSubmodule (s : Finset (Fin n)) : Submodule ℝ (Hilb ℝ n) where
  carrier := {x | ∀ i ∉ s, x i = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := fun i hi => by change x i + y i = 0; rw [hx i hi, hy i hi, add_zero]
  smul_mem' a x hx := fun i hi => by change a * x i = 0; rw [hx i hi, mul_zero]

private theorem maskedSubmodule_le_coordinateSubmodule (s : Finset (Fin n))
    (V : Submodule ℝ (Hilb ℝ n)) : maskedSubmodule s V ≤ coordinateSubmodule s := by
  rintro x ⟨y, _, rfl⟩ i hi
  simp [hi]

private theorem coordinateSubmodule_orthogonal_apply_eq_zero (s : Finset (Fin n))
    {x : Hilb ℝ n} (hx : x ∈ (coordinateSubmodule s)ᗮ) {i : Fin n} (hi : i ∈ s) : x i = 0 := by
  have hunit : unitVec ℝ i ∈ coordinateSubmodule s := by
    intro k hk
    have hki : k ≠ i := fun eq => hk (by simpa [eq] using hi)
    simp [unitVec, hki]
  have h := (Submodule.mem_orthogonal _ _).mp hx _ hunit
  simpa [unitVec, EuclideanSpace.inner_single_left] using h

private theorem euclideanMask_inner_of_supported (s : Finset (Fin n))
    (v x : Hilb ℝ n) (hx : x ∈ coordinateSubmodule s) :
    ⟪euclideanMask s v, x⟫_ℝ = ⟪v, x⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [hi, hx i]

private theorem maskedSubmodule_orthogonal_inf (s : Finset (Fin n))
    (V : Submodule ℝ (Hilb ℝ n)) :
    (maskedSubmodule s V)ᗮ ⊓ coordinateSubmodule s = Vᗮ ⊓ coordinateSubmodule s := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_orthogonal]
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨fun v hv => (euclideanMask_inner_of_supported s v x hx).symm.trans
      (h (euclideanMask s v) (Submodule.mem_map_of_mem hv)), hx⟩
  · rintro ⟨h, hx⟩
    refine ⟨?_, hx⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (euclideanMask_inner_of_supported s v x hx).trans (h v hv)

private theorem starProjection_maskedSubmodule_orthogonal (s : Finset (Fin n))
    (V : Submodule ℝ (Hilb ℝ n)) {x : Hilb ℝ n} (hx : x ∈ coordinateSubmodule s) :
    (maskedSubmodule s V)ᗮ.starProjection x = (Vᗮ ⊓ coordinateSubmodule s).starProjection x := by
  let U := maskedSubmodule s V
  have heq := maskedSubmodule_orthogonal_inf s V
  have hy : Uᗮ.starProjection x ∈ coordinateSubmodule s := by
    have he : Uᗮ.starProjection x = x - U.starProjection x := by
      rw [Submodule.starProjection_orthogonal_val]
    rw [he]
    exact (coordinateSubmodule s).sub_mem hx
      (maskedSubmodule_le_coordinateSubmodule s V (Submodule.starProjection_apply_mem _ _))
  have hmem : Uᗮ.starProjection x ∈ Uᗮ ⊓ coordinateSubmodule s :=
    ⟨Submodule.starProjection_apply_mem _ _, hy⟩
  have hle : Vᗮ ⊓ coordinateSubmodule s ≤ Uᗮ := by
    change Vᗮ ⊓ coordinateSubmodule s ≤ (maskedSubmodule s V)ᗮ
    rw [← heq]
    exact inf_le_left
  refine ((Vᗮ ⊓ coordinateSubmodule s).eq_starProjection_of_mem_orthogonal ?_ ?_).symm
  · change Uᗮ.starProjection x ∈ Vᗮ ⊓ coordinateSubmodule s
    rw [← heq]
    exact hmem
  · exact Submodule.orthogonal_le hle (Uᗮ.sub_starProjection_mem_orthogonal x)

private theorem card_compl_le_of_retained (s : Finset (Fin n)) {β : ℝ}
    (hs : (1 - β) * (n : ℝ) ≤ (s.card : ℝ)) : ((sᶜ).card : ℝ) ≤ β * n := by
  have h : ((sᶜ).card : ℝ) + (s.card : ℝ) = n := by
    exact_mod_cast (by simpa [Finset.card_compl] using
      Nat.sub_add_cancel (Finset.card_le_univ s) : (sᶜ).card + s.card = n)
  linarith

theorem euclideanKashin_maskedSubmodule (t : Finset (Fin m))
    (W : Submodule ℝ (Hilb ℝ m)) {c : ℝ} (hc : 0 ≤ c) (hW : EuclideanKashin c W)
    (ht : Real.sqrt (((tᶜ).card : ℝ) / m) ≤ c / 2) :
    EuclideanKashin (c / 2) (maskedSubmodule t W) := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ c / 2)).trans
    (kashin_restrictCoordinates t x.ofLp (hW x hx) ht)
  rw [sqrt_meanPair_euclidean, sqrt_meanPair_euclidean]
  exact div_le_div_of_nonneg_right
    (by simpa using (euclideanMask t).le_of_opNorm_le (euclideanMask_norm_le t) x)
      (Real.sqrt_nonneg _)

private theorem sparse_vector_starProjection_lower (s : Finset (Fin m)) (z : Hilb ℝ m)
    (W : Submodule ℝ (Hilb ℝ m)) {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (hW : EuclideanKashin (c / 2) W) (hz : ∀ i, z i ≠ 0 → i ∈ s)
    (hs : Real.sqrt ((s.card : ℝ) / m) ≤ c / 4) : (c / 8) * ‖z‖ ≤ ‖Wᗮ.starProjection z‖ := by
  let w := W.starProjection z
  have hz' : restrictCoordinates s z.ofLp = z.ofLp := by
    funext i
    by_cases hp : i ∈ s
    · simp [restrictCoordinates, hp]
    · simp [restrictCoordinates, hp, show z.ofLp i = 0 from not_not.mp (mt (hz i) hp)]
  have h := kashin_sparse_residual s z.ofLp w.ofLp hc hc₁ hz'
    (hW w (Submodule.starProjection_apply_mem _ _)) hs
  change (c / 8) * Real.sqrt (meanPair z.ofLp z.ofLp) ≤
    Real.sqrt (meanPair (z - w).ofLp (z - w).ofLp) at h
  rw [sqrt_meanPair_euclidean, sqrt_meanPair_euclidean, ← mul_div_assoc] at h
  rw [Submodule.starProjection_orthogonal_val]
  by_cases hm : m = 0
  · subst m
    have hz0 : z = 0 := Subsingleton.elim _ _
    simp [hz0]
  · exact (div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr (by positivity : 0 < (m : ℝ)))).mp h

theorem matrix_sparse_rows_projection_lower
    (t : Finset (Fin m)) (W : Submodule ℝ (Hilb ℝ m)) (A : EuclideanMatrix n m)
    {c δ : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) (hδ₀ : 0 ≤ δ) (hW : EuclideanKashin c W)
    (ht : Real.sqrt (((tᶜ).card : ℝ) / m) ≤ c / 2) (hδ : Real.sqrt δ ≤ c / 4)
    (hA : ∀ i j, A (i, j) ≠ 0 → j ∈ t)
    (hrow : ∀ i, ((t.filter fun j => A (i, j) ≠ 0).card : ℝ) ≤ δ * t.card) :
    (c / 8) * ‖A‖ ≤ ‖matrixOnRows (maskedSubmodule t W)ᗮ.starProjection A‖ := by
  classical
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow, euclideanMatrix_norm_sq_rows A, Finset.mul_sum, euclideanMatrix_norm_sq_rows]
  apply Finset.sum_le_sum
  intro i _
  rw [euclideanRow_matrixOnRows, ← mul_pow]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr
  let u := t.filter fun j => A (i, j) ≠ 0
  have htcard : (t.card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (show t.card ≤ m by simpa using Finset.card_le_univ t)
  have hu : (u.card : ℝ) ≤ δ * m :=
    (hrow i).trans (mul_le_mul_of_nonneg_left htcard hδ₀)
  have huδ : (u.card : ℝ) / m ≤ δ := by
    by_cases hm : m = 0
    · simpa [hm] using hδ₀
    · exact (div_le_iff₀ (by positivity : 0 < (m : ℝ))).mpr hu
  apply sparse_vector_starProjection_lower u _ _ hc hc₁
    (euclideanKashin_maskedSubmodule t W hc hW ht) _ ((Real.sqrt_le_sqrt huδ).trans hδ)
  intro j hj
  exact Finset.mem_filter.mpr ⟨hA i j hj, hj⟩

/-- The sparse upper projection estimate with a fixed right projection. -/
def SparseColumnProjectionUpper (V : Submodule ℝ (Hilb ℝ n))
    (Q : Submodule ℝ (Hilb ℝ m)) (δ α ξ : ℝ) : Prop :=
  ∀ A : EuclideanMatrix n m, (∀ j, ((Finset.univ.filter fun i => A (i, j) ≠ 0).card : ℝ) ≤ δ * n) →
    ‖matrixOnColumns V.starProjection (matrixOnRows Q.starProjection A)‖ ^ 2 ≤
      α * ‖matrixOnRows Q.starProjection A‖ ^ 2 + ξ * ‖A‖ ^ 2

/-- The full-space sparse upper estimate implies the deletion-uniform lower bound.
The added coordinates in the lifting argument increase each column support by
at most the number of deleted rows. -/
theorem deletionSparseLower_of_sparseColumnProjectionUpper
    (hm : 0 < m) (V : Submodule ℝ (Hilb ℝ n)) (W : Submodule ℝ (Hilb ℝ m))
    {c β δ γ α ξ σ : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hδ₀ : 0 ≤ δ)
    (hβ : Real.sqrt β ≤ c / 2) (hδ : Real.sqrt δ ≤ c / 4) (hσ : δ + β ≤ σ)
    (hα : α ≤ 1) (hξ : ξ ≤ 1 - α) (hγ₀ : 0 ≤ γ)
    (hγ : γ ^ 2 ≤ (1 - α) * (c / 8) ^ 2 - ξ) (hW : EuclideanKashin c W)
    (hupper : ∀ t : Finset (Fin m), (1 - β) * (m : ℝ) ≤ (t.card : ℝ) →
      SparseColumnProjectionUpper V (maskedSubmodule t W)ᗮ σ α ξ) :
    DeletionSparseLower V W β δ γ := by
  classical
  intro s t hs ht A hA hrow hcol
  let S := coordinateSubmodule s
  let Q := (maskedSubmodule t W)ᗮ
  have hAs (j : Fin m) : euclideanColumn A j ∈ S := by
    intro i hi
    exact not_not.mp fun hz => hi (hA i j hz).1
  have htβ : ((tᶜ).card : ℝ) / m ≤ β :=
    (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr (card_compl_le_of_retained t ht)
  have hrowLower := matrix_sparse_rows_projection_lower t W A hc.le hc₁ hδ₀ hW
    ((Real.sqrt_le_sqrt htβ).trans hβ) hδ (fun i j hij => (hA i j hij).2) hrow
  have hsupper (B : EuclideanMatrix n m) (hB : ∀ j, euclideanColumn B j ∈ Sᗮ) :
      ‖matrixOnColumns V.starProjection (matrixOnRows Q.starProjection (A + B))‖ ^ 2 ≤
        α * ‖matrixOnRows Q.starProjection (A + B)‖ ^ 2 + ξ * ‖A + B‖ ^ 2 := by
    apply hupper t ht
    intro j
    let R := s.filter fun i => A (i, j) ≠ 0
    have hsub : (Finset.univ.filter fun i => (A + B) (i, j) ≠ 0) ⊆ R ∪ sᶜ := by
      intro i hi
      rw [Finset.mem_union]
      by_cases his : i ∈ s
      · left
        have hb : B (i, j) = 0 := coordinateSubmodule_orthogonal_apply_eq_zero s (hB j) his
        have hne := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨his, by simpa [hb] using hne⟩
      · exact Or.inr (by simpa using his)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    calc
      _ ≤ (R.card : ℝ) + ((sᶜ).card : ℝ) := by exact_mod_cast hcard
      _ ≤ δ * (s.card : ℝ) + β * n := add_le_add (hcol j) (card_compl_le_of_retained s hs)
      _ ≤ (δ + β) * n := by
        rw [add_mul]
        have hsle : (s.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show s.card ≤ n by simpa using Finset.card_le_univ s)
        exact add_le_add (mul_le_mul_of_nonneg_left hsle hδ₀) le_rfl
      _ ≤ σ * n := mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg n)
  have hlower := sparseProjection_deletion_sq_lower V S Q A hAs hξ hsupper
  have hproj : matrixOnColumns (Vᗮ ⊓ S).starProjection (matrixOnRows Q.starProjection A) =
      doubleOrthogonalResidual s t V W A := by
    ext ⟨i,j⟩
    have hsup : euclideanColumn (matrixOnRows Q.starProjection A) j ∈ S := by
      rw [euclideanColumn_matrixOnRows]
      exact S.sum_mem fun k _ => S.smul_mem _ (hAs k)
    exact congrArg (fun x : Hilb ℝ n => x i)
      (starProjection_maskedSubmodule_orthogonal s V hsup).symm
  rw [hproj] at hlower
  apply (sq_le_sq₀ (mul_nonneg hγ₀ (norm_nonneg _)) (norm_nonneg _)).mp
  calc
    _ ≤ ((1 - α) * (c / 8) ^ 2 - ξ) * ‖A‖ ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hγ (sq_nonneg _)
    _ ≤ (1 - α) * ‖matrixOnRows Q.starProjection A‖ ^ 2 - ξ * ‖A‖ ^ 2 := by
      rw [sub_mul, mul_assoc, ← mul_pow]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hrowLower) (sub_nonneg.mpr hα)) _
    _ ≤ _ := hlower

end ScalarPlusNuclear.Proofs

end

-- SparseGramComparison
noncomputable section

open scoped Matrix

namespace ScalarPlusNuclear.Proofs

/-- View a matrix as a Euclidean vector with its Frobenius norm. -/
def frobeniusEncode {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : EuclideanMatrix n m :=
  WithLp.toLp 2 (fun p => A p.1 p.2)

theorem frobeniusEncode_sub {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusEncode (A - B) = frobeniusEncode A - frobeniusEncode B := rfl

theorem frobeniusEncode_add {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusEncode (A + B) = frobeniusEncode A + frobeniusEncode B := rfl

theorem frobeniusEncode_smul {n m : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusEncode (a • A) = a • frobeniusEncode A := rfl

@[simp] theorem frobeniusEncode_zero {n m : ℕ} :
    frobeniusEncode (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := rfl

theorem continuous_frobeniusEncode {n m : ℕ} :
    Continuous (frobeniusEncode (n := n) (m := m)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin m => ℝ)).comp ?_
  exact continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1)

theorem frobeniusEncode_norm_sq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    ‖frobeniusEncode A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [frobeniusEncode, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]

theorem frobeniusEncode_norm_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    ‖frobeniusEncode Aᵀ‖ = ‖frobeniusEncode A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  simp only [frobeniusEncode_norm_sq, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem frobeniusEncode_norm_mul_transpose_le {n m k : ℕ}
    (Z : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin m) ℝ)
    (hA : ∀ x : Fin m → ℝ, ∑ i, (A *ᵥ x) i ^ 2 ≤ ∑ i, (Q *ᵥ x) i ^ 2) :
    ‖frobeniusEncode (Z * Aᵀ)‖ ≤ ‖frobeniusEncode (Z * Qᵀ)‖ := by
  have happly {l : ℕ} (B : Matrix (Fin l) (Fin m) ℝ) (i : Fin n) (j : Fin l) :
      (Z * Bᵀ) i j = (B *ᵥ Z i) j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun a _ => mul_comm (Z i a) (B j a)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp_rw [frobeniusEncode_norm_sq, happly]
  exact Finset.sum_le_sum fun i _ => hA (Z i)

/-- On matrices with a common upper Gram bound, the map `E ↦ E P Eᵀ`
has its distance controlled by the Gaussian comparison map `E ↦ E P Qᵀ`. -/
theorem frobeniusEncode_gram_increment_le {n m k : ℕ}
    (E F : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin m) ℝ) (hP : Pᵀ = P)
    (hE : ∀ x : Fin m → ℝ, ∑ i, (E *ᵥ x) i ^ 2 ≤ ∑ i, (Q *ᵥ x) i ^ 2)
    (hF : ∀ x : Fin m → ℝ, ∑ i, (F *ᵥ x) i ^ 2 ≤ ∑ i, (Q *ᵥ x) i ^ 2) :
    ‖frobeniusEncode (E * P * Eᵀ) - frobeniusEncode (F * P * Fᵀ)‖ ≤
      2 * ‖frobeniusEncode ((E - F) * P * Qᵀ)‖ := by
  let Z := (E - F) * P
  have heq : E * P * Eᵀ - F * P * Fᵀ = Z * Eᵀ + F * P * (E - F)ᵀ := by
    simp only [Z, Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]
    abel
  have htail : ‖frobeniusEncode (F * P * (E - F)ᵀ)‖ ≤ ‖frobeniusEncode (Z * Qᵀ)‖ := by
    rw [← frobeniusEncode_norm_transpose (F * P * (E - F)ᵀ), Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hP, ← Matrix.mul_assoc]
    exact frobeniusEncode_norm_mul_transpose_le Z F Q hF
  rw [← frobeniusEncode_sub, heq, frobeniusEncode_add]
  exact (norm_add_le _ _).trans (by
    rw [two_mul]
    exact add_le_add (frobeniusEncode_norm_mul_transpose_le Z E Q hE) htail)

end ScalarPlusNuclear.Proofs

end

-- Lifting
noncomputable section

open scoped InnerProductSpace BigOperators

namespace ScalarPlusNuclear.Proofs

theorem meanPair_swap {N : ℕ} (x y : Coordinates N) :
    meanPair x y = meanPair y x := by
  simp only [meanPair, mul_comm]

theorem meanPair_add {N : ℕ} (x y z : Coordinates N) :
    meanPair (x + y) z = meanPair x z + meanPair y z := by
  simp only [meanPair, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]

theorem coord_eq_zero_of_meanPair_eq_zero {N : ℕ} (hN : 0 < N)
    {x : Coordinates N} (hx : meanPair x x = 0) : x = 0 := by
  have hd : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hs : ∑ t, x t * x t = 0 := (div_eq_zero_iff.mp hx).resolve_right hd
  ext t
  have ht := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (x i))
    (Finset.mem_univ t)
  rw [hs] at ht
  simp only [Pi.zero_apply]
  nlinarith [mul_self_nonneg (x t)]

theorem block_orthogonal_V_R {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) {v z : Coordinates b.N} (hv : v ∈ b.V) (hz : z ∈ b.R) :
    meanPair v z = 0 := by
  obtain ⟨w, hw, h, hh, rfl⟩ := Submodule.mem_sup.mp hv
  rw [meanPair_add, hb.2.2.2.2.1 w hw z hz, hb.2.2.2.1 h hh z hz, add_zero]

theorem block_mem_V_of_orthogonal_R {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (x : Coordinates b.N)
    (hx : ∀ z ∈ b.R, meanPair x z = 0) : x ∈ b.V := by
  have hx' : x ∈ b.V ⊔ b.R := by rw [hb.2.1]; exact Submodule.mem_top
  obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.mp hx'
  have h := hx z hz
  rw [meanPair_add, block_orthogonal_V_R b hb hv hz, zero_add] at h
  simpa only [coord_eq_zero_of_meanPair_eq_zero b.positive h, add_zero] using hv

theorem coord_sum_single {N : ℕ} (x : Coordinates N) :
    (∑ i : Fin N, x i • (Pi.single i 1 : Coordinates N)) = x := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem meanPair_representation {N : ℕ} (hN : 0 < N)
    (g : Coordinates N →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ y, |g y| ≤ C * meanL1 y) :
    ∃ z : Coordinates N, ‖z‖ ≤ C ∧ ∀ y, g y = meanPair y z := by
  let z : Coordinates N := fun i => (N : ℝ) * g (Pi.single i 1)
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨z, (pi_norm_le_iff_of_nonneg hC).2 fun i => ?_, fun y => ?_⟩
  · have h1 : meanL1 (Pi.single i (1 : ℝ) : Coordinates N) = 1 / N := by
      rw [meanL1, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    have h := hg (Pi.single i 1)
    rw [h1] at h
    change ‖(N : ℝ) * g (Pi.single i 1)‖ ≤ C
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hN']
    calc
      _ ≤ (N : ℝ) * (C * (1 / N)) := mul_le_mul_of_nonneg_left h hN'.le
      _ = C := by field_simp
  · have h := congrArg g (coord_sum_single y)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    rw [← h, meanPair]
    simp only [z, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    field_simp

theorem exists_block_adjoint_preimage {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (hκ : 0 < κ) (x : Hilb ℝ d) :
    ∃ z : b.V, b.adjoint z.val = x ∧ ‖z‖ ≤ ‖x‖ / κ := by
  let L : b.S →ₗ[ℝ] ℝ :=
    ((innerSL ℝ x).toLinearMap.comp (blockAdjointLinear b)).comp b.S.subtype
  let C := ‖x‖ / κ
  have hC : 0 ≤ C := div_nonneg (norm_nonneg _) hκ.le
  let μ := meanL1Seminorm b.N
  let p := Seminorm.of (fun y => C * μ y)
    (fun y z => (mul_le_mul_of_nonneg_left (map_add_le_add μ y z) hC).trans_eq (mul_add _ _ _))
    (fun a y => by rw [map_smul_eq_mul]; ring)
  have hL (y : b.S) : L y ≤ p y.val := by
    have hbound : ‖b.adjoint y.val‖ ≤ meanL1 y.val / κ := by
      have H := hb.2.2.2.2.2 y.val (Or.inr y.prop)
      exact (adjoint_le_sqrt_meanPair b hb _).trans
        ((le_div_iff₀ hκ).2 (by rwa [mul_comm]))
    change ⟪x, b.adjoint y.val⟫_ℝ ≤ C * meanL1 y.val
    calc
      _ ≤ ‖x‖ * ‖b.adjoint y.val‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (meanL1 y.val / κ) := mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
      _ = _ := by unfold C; ring
  obtain ⟨g, hg, hgn⟩ := Module.Dual.exists_extension_of_le_seminorm_real b.S L hL
  obtain ⟨z, hzn, hzrepr⟩ := meanPair_representation b.positive g hC hgn
  have hgS (y : Coordinates b.N) (hy : y ∈ b.S) :
      meanPair y z = ⟪x, b.adjoint y⟫_ℝ := (hzrepr y).symm.trans (hg ⟨y,hy⟩)
  have hzV : z ∈ b.V := by
    apply block_mem_V_of_orthogonal_R b hb
    intro u hu
    have huS : u ∈ b.S := (show b.R ≤ b.S from le_sup_right) hu
    have hOrth := hb.2.2.2.1 (b.I (b.adjoint u)) (LinearMap.mem_range_self _ _) u hu
    have hzero : b.adjoint u = 0 := by
      rw [← inner_adjoint, real_inner_self_eq_norm_sq] at hOrth
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hOrth)
    rw [meanPair_swap, hgS u huS, hzero, inner_zero_right]
  refine ⟨⟨z,hzV⟩, ?_, hzn⟩
  have hh (h : Hilb ℝ d) : ⟪h, b.adjoint z⟫_ℝ = ⟪h, x⟫_ℝ := by
    have hH : b.I h ∈ b.S := (show b.H ≤ b.S from le_sup_left)
      (LinearMap.mem_range_self _ _)
    rw [inner_adjoint, hgS (b.I h) hH, block_adjoint_is_leftInverse b hb, real_inner_comm]
  apply ext_inner_left ℝ
  exact hh

theorem hilbert_block_lift {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (hκ : 0 < κ) {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (F : H →L[ℝ] Hilb ℝ d) (hF : CoordinateBound F) :
    ∃ Z : H →L[ℝ] b.V, (∀ x, b.adjoint (Z x).val = F x) ∧ ‖Z‖ ≤ κ⁻¹ := by
  let e := stdOrthonormalBasis ℝ H
  choose z hzadj hzn using fun i => exists_block_adjoint_preimage b hb hκ (F (e i))
  let G := e.toBasis.constr ℝ z
  have hGe (i : Fin (Module.finrank ℝ H)) : G (e i) = z i :=
    e.toBasis.constr_basis ℝ z i
  have hformula (x : H) : G x = ∑ i, e.repr x i • z i := by
    have h := congrArg G (e.sum_repr x)
    simpa only [map_sum, map_smul, hGe] using h.symm
  have hFsum : (∑ i, ‖F (e i)‖ ^ 2) ≤ 1 := by
    have hnorm (x : Hilb ℝ d) : ‖x‖ ^ 2 = ∑ a, x a ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x
    simp only [hnorm]
    rw [Finset.sum_comm]
    have hn (a : Fin d) : (∑ i, F (e i) a ^ 2) = ‖(EuclideanSpace.proj a).comp F‖ ^ 2 :=
      (e.norm_dual ((EuclideanSpace.proj a).comp F)).symm
    simpa only [CoordinateBound, hn] using hF
  have hzsum : (∑ i, ‖z i‖ ^ 2) ≤ κ⁻¹ ^ 2 := by
    calc
      (∑ i, ‖z i‖ ^ 2) ≤ ∑ i, (‖F (e i)‖ / κ) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hzn i) 2
      _ ≤ κ⁻¹ ^ 2 := by
        simp only [div_pow, ← Finset.sum_div, inv_pow]
        exact (div_le_div_of_nonneg_right hFsum (sq_nonneg _)).trans_eq (one_div _)
  have hnorm (x : H) : ‖G x‖ ≤ κ⁻¹ * ‖x‖ := by
    rw [hformula]
    have hs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun i => |e.repr x i|) (fun i => ‖z i‖)
    have hfirst : Real.sqrt (∑ i, |e.repr x i| ^ 2) = ‖x‖ := by
      rw [← e.repr.norm_map x, EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs]
    have hsecond := Real.sqrt_le_sqrt hzsum
    rw [Real.sqrt_sq (inv_nonneg.mpr hκ.le)] at hsecond
    calc
      ‖∑ i, e.repr x i • z i‖ ≤ ∑ i, |e.repr x i| * ‖z i‖ := by
        simpa only [norm_smul, Real.norm_eq_abs] using
          norm_sum_le Finset.univ (fun i => e.repr x i • z i)
      _ ≤ ‖x‖ * κ⁻¹ := by
        rw [hfirst] at hs
        exact hs.trans (mul_le_mul_of_nonneg_left hsecond (norm_nonneg x))
      _ = _ := mul_comm _ _
  let Z := G.mkContinuous κ⁻¹ hnorm
  refine ⟨Z, ?_, G.mkContinuous_norm_le (inv_nonneg.mpr hκ.le) hnorm⟩
  have hcomp : (blockAdjointLinear b).comp (b.V.subtype.comp G) = F.toLinearMap := by
    apply e.toBasis.ext
    intro i
    change b.adjoint (G (e i)).val = _
    rw [hGe, hzadj]
    rfl
  exact fun x => LinearMap.congr_fun hcomp x

theorem coordinateBound_comp_contraction {d : ℕ} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : F →L[ℝ] Hilb ℝ d} (hG : CoordinateBound G) {J : E →L[ℝ] F} (hJ : ‖J‖ ≤ 1) :
    CoordinateBound (G.comp J) := by
  refine (Finset.sum_le_sum fun a _ => ?_).trans hG
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← ContinuousLinearMap.comp_assoc]
  exact (((EuclideanSpace.proj a).comp G).opNorm_comp_le J).trans
    (mul_le_of_le_one_right (norm_nonneg _) hJ)

section SplitSum

variable {P Q H V : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A bounded operator obtained by prescribing maps on the two summands of an ℓ₁ sum. -/
theorem assemble_hilbert_sum (i : P →L[ℝ] Q) (j : H →L[ℝ] Q)
    (hnorm : ∀ x h, ‖i x + j h‖ = ‖x‖ + ‖h‖)
    (hsurj : ∀ q, ∃ x h, i x + j h = q)
    (A : P →L[ℝ] V) (Z : H →L[ℝ] V) {B : ℝ} (hA : ‖A‖ ≤ B) (hZ : ‖Z‖ ≤ B) :
    ∃ W : Q →L[ℝ] V, ‖W‖ ≤ B ∧ ∀ x h, W (i x + j h) = A x + Z h := by
  let C := i.toLinearMap.coprod j.toLinearMap
  have hC (x : P) (h : H) : C (x,h) = i x + j h := rfl
  have hinj : Function.Injective C := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    rintro ⟨x,h⟩ hmem
    have hz : i x + j h = 0 := LinearMap.mem_ker.mp hmem
    have hsum := hnorm x h
    rw [hz, norm_zero] at hsum
    change (x,h) ∈ (⊥ : Submodule ℝ (P × H))
    have hx : x = 0 := norm_le_zero_iff.mp
      ((le_add_of_nonneg_right (norm_nonneg h)).trans_eq hsum.symm)
    have hh : h = 0 := norm_le_zero_iff.mp
      ((le_add_of_nonneg_left (norm_nonneg x)).trans_eq hsum.symm)
    simp [hx, hh]
  have hs : Function.Surjective C := by
    intro q
    obtain ⟨x,h,heq⟩ := hsurj q
    exact ⟨(x,h), heq⟩
  let e := LinearEquiv.ofBijective C ⟨hinj,hs⟩
  let W := (A.toLinearMap.coprod Z.toLinearMap).comp e.symm.toLinearMap
  have hW x h : W (i x + j h) = A x + Z h := by
    rw [← hC x h]
    change (A.toLinearMap.coprod Z.toLinearMap) (e.symm (e (x,h))) = _
    rw [e.symm_apply_apply]
    rfl
  have hB : 0 ≤ B := (norm_nonneg _).trans hA
  have hbound q : ‖W q‖ ≤ B * ‖q‖ := by
    obtain ⟨x,h,rfl⟩ := hsurj q
    rw [hW, hnorm, mul_add]
    exact (norm_add_le _ _).trans
      (add_le_add (A.le_of_opNorm_le hA x) (Z.le_of_opNorm_le hZ h))
  exact ⟨W.mkContinuous B hbound, W.mkContinuous_norm_le hB hbound, hW⟩

end SplitSum

section ChainLift

variable {d : ℕ} {b : ACBlock d} {κ : ℝ} {P Q H : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
private theorem lift_on_sum_of_components
    (i : P →L[ℝ] Q) (j : H →L[ℝ] Q) (hnorm : ∀ x h, ‖i x + j h‖ = ‖x‖ + ‖h‖)
    (hsurj : ∀ q, ∃ x h, i x + j h = q)
    (F : Q →L[ℝ] Hilb ℝ d) (A : P →L[ℝ] b.V) (Z : H →L[ℝ] b.V)
    (hA : ∀ x, b.adjoint (A x).val = F (i x))
    (hZ : ∀ h, b.adjoint (Z h).val = F (j h))
    {B : ℝ} (hAnorm : ‖A‖ ≤ B) (hZnorm : ‖Z‖ ≤ B) :
    ∃ W : Q →L[ℝ] b.V, ‖W‖ ≤ B ∧
      (∀ q, b.adjoint (W q).val = F q) ∧ ∀ x h, W (i x + j h) = A x + Z h := by
  obtain ⟨W, hWnorm, hW⟩ := assemble_hilbert_sum i j hnorm hsurj A Z hAnorm hZnorm
  refine ⟨W, hWnorm, ?_, hW⟩
  intro q
  obtain ⟨x,h,rfl⟩ := hsurj q
  rw [hW, map_add]
  change blockAdjointLinear b ((A x).val + (Z h).val) = _
  rw [map_add]
  exact congrArg₂ (· + ·) (hA x) (hZ h)

theorem extend_hilbert_sum_lift (hb : b.admissible κ) (hκ : 0 < κ)
    (i : P →L[ℝ] Q) (j : H →L[ℝ] Q) (hnorm : ∀ x h, ‖i x + j h‖ = ‖x‖ + ‖h‖)
    (hsurj : ∀ q, ∃ x h, i x + j h = q)
    (F : Q →L[ℝ] Hilb ℝ d) (hF : CoordinateBound F) (A : P →L[ℝ] b.V)
    (hA : ∀ x, b.adjoint (A x).val = F (i x))
    {B : ℝ} (hAnorm : ‖A‖ ≤ B) (hB : κ⁻¹ ≤ B) :
    ∃ W : Q →L[ℝ] b.V, ‖W‖ ≤ B ∧
      (∀ q, b.adjoint (W q).val = F q) ∧ ∀ x, W (i x) = A x := by
  have hJ : ‖j‖ ≤ 1 := j.opNorm_le_bound zero_le_one fun h => by
    simpa using (hnorm 0 h).le
  obtain ⟨Z, hZ, hZnorm⟩ := hilbert_block_lift b hb hκ (F.comp j)
    (coordinateBound_comp_contraction hF hJ)
  obtain ⟨W, hW, hWadj, heq⟩ := lift_on_sum_of_components i j hnorm hsurj F A Z hA hZ
    hAnorm (hZnorm.trans hB)
  exact ⟨W, hW, hWadj, fun x => by simpa using heq x 0⟩

/-- The lift on a Hilbert addition can be chosen to vanish on one prescribed graph. -/
theorem extend_graph_hilbert_sum_lift (hb : b.admissible κ) (hκ : 0 < κ)
    (i : P →L[ℝ] Q) (j : H →L[ℝ] Q) (hnorm : ∀ x h, ‖i x + j h‖ = ‖x‖ + ‖h‖)
    (hsurj : ∀ q, ∃ x h, i x + j h = q)
    (F : Q →L[ℝ] Hilb ℝ d) (hF : CoordinateBound F) (A : P →L[ℝ] b.V)
    (hA : ∀ x, b.adjoint (A x).val = F (i x))
    (L : Hilb ℝ d →L[ℝ] P) (hL : ‖L‖ ≤ 1)
    (U : Hilb ℝ d →L[ℝ] H) (hU : ∀ h, ‖U h‖ = ‖h‖)
    (hkill : ∀ h, F (i (L h) + j (U h)) = 0)
    {B : ℝ} (hAnorm : ‖A‖ ≤ B) :
    ∃ W : Q →L[ℝ] b.V, ‖W‖ ≤ B + κ⁻¹ ∧
      (∀ q, b.adjoint (W q).val = F q) ∧
      (∀ x, W (i x) = A x) ∧ ∀ h, W (i (L h) + j (U h)) = 0 := by
  have hJ : ‖j‖ ≤ 1 := j.opNorm_le_bound zero_le_one fun h => by
    simpa using (hnorm 0 h).le
  have hinj : Function.Injective U := ((AddMonoidHomClass.isometry_iff_norm U).mpr hU).injective
  let R := LinearMap.range U.toLinearMap
  let O := Rᗮ
  let e := LinearEquiv.ofInjective U.toLinearMap hinj
  have he (x : R) : U (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  have henorm (x : R) : ‖e.symm x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul, ← hU, he]
    rfl
  let π := (e.symm.toLinearMap.mkContinuous 1 henorm).comp R.orthogonalProjectionOnto
  let πo := O.orthogonalProjectionOnto
  have hπ (h : H) : U (π h) = R.starProjection h := he (R.orthogonalProjectionOnto h)
  have hπnorm : ‖π‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      R.orthogonalProjectionOnto_norm_le (norm_nonneg R.orthogonalProjectionOnto) zero_le_one).trans_eq (one_mul _)
  have hπ_left (h : Hilb ℝ d) : π (U h) = h := by
    apply hinj
    rw [hπ]
    exact R.starProjection_eq_self_iff.mpr ⟨h,rfl⟩
  have hπo_zero (h : Hilb ℝ d) : πo (U h) = 0 :=
    R.orthogonalProjectionOnto_orthogonal_apply_eq_zero ⟨h,rfl⟩
  have hdecomp (h : H) : U (π h) + (πo h).val = h := by
    rw [hπ]
    exact R.starProjection_add_starProjection_orthogonal h
  have hsub : ‖O.subtypeL‖ ≤ 1 := O.subtypeL.opNorm_le_bound zero_le_one (fun _ => by simp)
  obtain ⟨Z, hZ, hZnorm⟩ := hilbert_block_lift b hb hκ ((F.comp j).comp O.subtypeL)
    (coordinateBound_comp_contraction (coordinateBound_comp_contraction hF hJ) hsub)
  let W₀ := -(A.comp (L.comp π)) + Z.comp πo
  have hW₀ (h : H) : b.adjoint (W₀ h).val = F (j h) := by
    change ((blockAdjointLinear b).comp b.V.subtype) (-(A (L (π h))) + Z (πo h)) = _
    rw [map_add, map_neg]
    change -b.adjoint (A (L (π h))).val + b.adjoint (Z (πo h)).val = _
    rw [hA, hZ]
    have ht := hkill (π h)
    rw [map_add] at ht
    change -F (i (L (π h))) + F (j (πo h).val) = _
    rw [← eq_neg_of_add_eq_zero_right ht, ← map_add, ← map_add, hdecomp]
  have hW₀norm : ‖W₀‖ ≤ B + κ⁻¹ := by
    have hh : ‖L.comp π‖ ≤ 1 :=
      (L.opNorm_comp_le π).trans
        ((mul_le_mul hL hπnorm (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    unfold W₀
    refine (norm_add_le (-(A.comp (L.comp π))) (Z.comp πo)).trans ?_
    rw [norm_neg (A.comp (L.comp π))]
    exact add_le_add (((A.opNorm_comp_le (L.comp π)).trans
      (mul_le_of_le_one_right (norm_nonneg _) hh)).trans hAnorm)
      (((Z.opNorm_comp_le πo).trans
        (mul_le_of_le_one_right (norm_nonneg _) O.orthogonalProjectionOnto_norm_le)).trans hZnorm)
  obtain ⟨W, hW, hWadj, heq⟩ := lift_on_sum_of_components i j hnorm hsurj F A W₀ hA hW₀
    (hAnorm.trans (le_add_of_nonneg_right (inv_nonneg.mpr hκ.le))) hW₀norm
  refine ⟨W, hW, hWadj, fun x => by simpa using heq x 0, fun h => ?_⟩
  rw [heq]
  change A (L h) + (-A (L (π (U h))) + Z (πo (U h))) = 0
  simp only [hπ_left, hπo_zero, map_zero, add_zero, add_neg_cancel]
end ChainLift

end ScalarPlusNuclear.Proofs

end

-- QuotientOperator
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Descend a bounded linear formula through the sum map to its range. -/
theorem assemble_operator_on_sum {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    {P Q : Submodule ℝ X} (C : Z →ₗ[ℝ] X) (hQ : Q = P ⊔ LinearMap.range C)
    (f : P →ₗ[ℝ] Y) (p : Z →ₗ[ℝ] Y) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (x : P) z, ‖f x + p z‖ ≤ B * ‖x.val + C z‖) :
    ∃ F : Q →L[ℝ] Y, ‖F‖ ≤ B ∧
      ∀ (x : P) z (hxz : x.val + C z ∈ Q), F ⟨x.val + C z,hxz⟩ = f x + p z := by
  let S : P × Z →ₗ[ℝ] X := P.subtype.coprod C
  have hmem (xz : P × Z) : S xz ∈ Q := by
    rw [hQ, Submodule.mem_sup]
    exact ⟨xz.1.val, xz.1.prop, C xz.2, ⟨xz.2,rfl⟩, rfl⟩
  let L := S.codRestrict Q hmem
  have hsurj : Function.Surjective L := by
    intro y
    have hy : y.val ∈ P ⊔ LinearMap.range C := hQ.le y.prop
    rw [Submodule.mem_sup] at hy
    rcases hy with ⟨x, hx, _, ⟨z,rfl⟩, heq⟩
    exact ⟨(⟨x,hx⟩,z), Subtype.ext heq⟩
  let G := f.coprod p
  have hG (xz : P × Z) : ‖G xz‖ ≤ B * ‖L xz‖ := hbound xz.1 xz.2
  have hker : LinearMap.ker L ≤ LinearMap.ker G := by
    intro x hx
    have hk := hG x
    rw [LinearMap.mem_ker.mp hx, norm_zero, mul_zero] at hk
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp hk)
  let K := (LinearMap.ker L).liftQ G hker
  let M := K.comp (L.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hM (xz : P × Z) : M (L xz) = G xz := by simp [M, K]
  have hMbound (y : Q) : ‖M y‖ ≤ B * ‖y‖ := by
    obtain ⟨xz,rfl⟩ := hsurj y
    simpa only [hM] using hG xz
  exact ⟨M.mkContinuous B hMbound, M.mkContinuous_norm_le hB hMbound,
    fun x z _ => hM (x,z)⟩

/-- Glue bounded pieces across the normalized quotient relation. -/
theorem glue_quotient_operator {d : ℕ} {b : ACBlock d} {η : ℝ}
    {P Q : Submodule ℝ X} {D : Hilb ℝ d →L[ℝ] X}
    (C : Coordinates b.N →ₗ[ℝ] X) (hQ : Q = P ⊔ LinearMap.range C)
    (hD : ∀ h, D h ∈ P) (hC : ∀ v ∈ b.V, C v = η • D (b.adjoint v))
    (hn : ∀ x ∈ P, ∀ y, ‖x + C y‖ =
      ⨅ v : b.V, ‖x - η • D (b.adjoint v.val)‖ + meanL1 (y + v.val))
    (A : P →L[ℝ] Y) (p : Coordinates b.N →ₗ[ℝ] Y) {B : ℝ}
    (hA : ‖A‖ ≤ B) (hp : ∀ y, ‖p y‖ ≤ B * meanL1 y)
    (hglue : ∀ (v : b.V) (hv : C v.val ∈ P), p v.val = A ⟨C v.val,hv⟩) :
    ∃ F : Q →L[ℝ] Y, ‖F‖ ≤ B ∧
      ∀ (x : P) y (hxy : x.val + C y ∈ Q), F ⟨x.val + C y,hxy⟩ = A x + p y := by
  have hB := (norm_nonneg A).trans hA
  refine assemble_operator_on_sum C hQ A.toLinearMap p hB fun x y => ?_
  change ‖A x + p y‖ ≤ _
  rcases hB.eq_or_lt with hz | hpos
  · have h0 : ‖A x‖ ≤ 0 := by simpa only [← hz, zero_mul] using A.le_of_opNorm_le hA x
    have h1 : ‖p y‖ ≤ 0 := by simpa only [← hz, zero_mul] using hp y
    rw [← hz, zero_mul]
    exact (norm_add_le _ _).trans (by linarith)
  rw [mul_comm B]
  apply (div_le_iff₀ hpos).1
  rw [hn x.val x.prop]
  apply le_ciInf
  intro v
  have hv : C v.val ∈ P := by rw [hC _ v.prop]; exact P.smul_mem _ (hD _)
  rw [← hC _ v.prop]
  apply (div_le_iff₀ hpos).2
  let w : P := ⟨C v.val,hv⟩
  have hsum : A x + p y = A (x - w) + p (y + v.val) := by
    rw [map_sub, map_add, hglue v hv]
    change A x + _ = A x - A w + (_ + A w)
    abel
  rw [hsum, mul_comm _ B, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (A.le_of_opNorm_le hA (x - w)) (hp _))

end ScalarPlusNuclear.Proofs

end

-- QuotientLifting
noncomputable section

open scoped InnerProductSpace BigOperators

namespace ScalarPlusNuclear.Proofs

def meanPairLeft {N : ℕ} (y : Coordinates N) : Coordinates N →ₗ[ℝ] ℝ where
  toFun := fun x => meanPair x y
  map_add' x z := meanPair_add x z y
  map_smul' a x := by
    simp only [meanPair, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, mul_div_assoc]

theorem meanL1_single_one {N : ℕ} (i : Fin N) :
    meanL1 (Pi.single i (1 : ℝ) : Coordinates N) = 1 / N := by
  simp [meanL1, Pi.single_apply, apply_ite abs]

theorem abs_meanPair_le {N : ℕ} (x y : Coordinates N) :
    |meanPair x y| ≤ meanL1 x * ‖y‖ := by
  unfold meanPair meanL1
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ)), div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i) (abs_nonneg _)

theorem eq_of_meanPair_eq {N : ℕ} (hN : 0 < N) {x z : Coordinates N}
    (h : ∀ y, meanPair y x = meanPair y z) : x = z := by
  apply sub_eq_zero.mp
  apply coord_eq_zero_of_meanPair_eq_zero hN
  have hs := h (x - z)
  rw [meanPair_swap, show meanPair (x - z) (x - z) =
    meanPairLeft (x - z) (x - z) from rfl, map_sub]
  change meanPair x (x - z) - meanPair z (x - z) = _
  rw [meanPair_swap x (x - z), meanPair_swap z (x - z), hs, sub_self]

theorem block_mem_R_of_orthogonal_V {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (x : Coordinates b.N)
    (hx : ∀ v ∈ b.V, meanPair v x = 0) : x ∈ b.R := by
  have hx' : x ∈ b.V ⊔ b.R := by rw [hb.2.1]; exact Submodule.mem_top
  obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.mp hx'
  have h := hx v hv
  rw [meanPair_swap v (v + z), meanPair_add, meanPair_swap z v,
    block_orthogonal_V_R b hb hv hz, add_zero] at h
  simpa only [coord_eq_zero_of_meanPair_eq_zero b.positive h, zero_add] using hz

def meanPairTranspose {M N : ℕ} (A : Coordinates M →ₗ[ℝ] Coordinates N) :
    Coordinates N →ₗ[ℝ] Coordinates M :=
  LinearMap.pi fun i => (M : ℝ) • meanPairLeft (A (Pi.single i 1))

theorem meanPairTranspose_pairing {M N : ℕ} (hM : 0 < M)
    (A : Coordinates M →ₗ[ℝ] Coordinates N) (x : Coordinates M) (y : Coordinates N) :
    meanPair x (meanPairTranspose A y) = meanPair (A x) y := by
  let Λ := (meanPairLeft y).comp A
  have h := congrArg Λ (coord_sum_single x)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  change (∑ i, x i * meanPair (A (Pi.single i 1)) y) = meanPair (A x) y at h
  rw [← h, meanPair, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  change x i * ((M : ℝ) * meanPair y (A (Pi.single i 1))) / M = _
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [meanPair_swap y]
  field_simp

theorem meanPairTranspose_bound {M N : ℕ} (hM : 0 < M)
    (A : Coordinates M →ₗ[ℝ] Coordinates N) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ x, ‖A x‖ ≤ C * meanL1 x) (y : Coordinates N) :
    ‖meanPairTranspose A y‖ ≤ C * meanL1 y := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (meanL1_nonneg y))).2
  intro i
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  change |(M : ℝ) * meanPair y (A (Pi.single i 1))| ≤ _
  rw [abs_mul, abs_of_pos hM']
  calc
    _ ≤ (M : ℝ) * (meanL1 y * ‖A (Pi.single i 1)‖) :=
      mul_le_mul_of_nonneg_left (abs_meanPair_le _ _) hM'.le
    _ ≤ (M : ℝ) * (meanL1 y * (C * (1 / (M : ℝ)))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (meanL1_nonneg _)) hM'.le
      simpa only [meanL1_single_one] using hA (Pi.single i 1)
    _ = _ := by field_simp

theorem block_adjoint_zero_on_R {d : ℕ} (b : ACBlock d) {κ : ℝ} (hb : b.admissible κ)
    {x : Coordinates b.N} (hx : x ∈ b.R) : b.adjoint x = 0 := by
  have h := hb.2.2.2.1 (b.I (b.adjoint x)) (LinearMap.mem_range_self _ _) x hx
  rw [← inner_adjoint, real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

theorem meanPair_S_V_eq_inner_adjoint {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) {y z : Coordinates b.N} (hy : y ∈ b.S) (hz : z ∈ b.V) :
    meanPair y z = ⟪b.adjoint y, b.adjoint z⟫_ℝ := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨h,rfl⟩ := hu
  have hA : b.adjoint (b.I h + v) = h := by
    change blockAdjointLinear b (b.I h + v) = h
    rw [map_add]
    change b.adjoint (b.I h) + b.adjoint v = h
    rw [block_adjoint_is_leftInverse b hb, block_adjoint_zero_on_R b hb hv, add_zero]
  rw [hA, meanPair_add, meanPair_swap v z, block_orthogonal_V_R b hb hz hv,
    add_zero, inner_adjoint]

private theorem transpose_inner_map {d N : ℕ} (b : ACBlock d) (T : Coordinates N →ₗ[ℝ] Hilb ℝ d)
    (hN : 0 < N) (hT : ∀ x, ‖T x‖ ≤ meanL1 x) {κ : ℝ} (hκ : 0 < κ)
    (hb : b.admissible κ) :
    ∃ p : b.S →ₗ[ℝ] Coordinates N,
      (∀ y x, meanPair x (p y) = ⟪b.adjoint y.val, T x⟫_ℝ) ∧
      ∀ y, ‖p y‖ ≤ κ⁻¹ * meanL1 y.val := by
  let P := LinearMap.pi fun i : Fin N =>
    (N : ℝ) • (innerSL ℝ (T (Pi.single i 1))).toLinearMap
  let p := P.comp ((blockAdjointLinear b).comp b.S.subtype)
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨p, ?_, ?_⟩
  · intro y x
    let Λ := (innerSL ℝ (b.adjoint y.val)).toLinearMap.comp T
    have h := congrArg Λ (coord_sum_single x)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    change (∑ i, x i * ⟪b.adjoint y.val, T (Pi.single i 1)⟫_ℝ) =
      ⟪b.adjoint y.val, T x⟫_ℝ at h
    rw [← h, meanPair, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    change x i * ((N : ℝ) * ⟪T (Pi.single i 1), b.adjoint y.val⟫_ℝ) / N = _
    rw [real_inner_comm (T (Pi.single i 1))]
    field_simp
  · intro y
    have hy : ‖b.adjoint y.val‖ ≤ κ⁻¹ * meanL1 y.val := by
      rw [← div_eq_inv_mul]
      apply (adjoint_le_sqrt_meanPair b hb y.val).trans
      apply (le_div_iff₀ hκ).2
      rw [mul_comm]
      exact hb.2.2.2.2.2 _ (Or.inr y.prop)
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (inv_nonneg.mpr hκ.le)
      (meanL1_nonneg _))).2 fun i => ?_
    change |(N : ℝ) * ⟪T (Pi.single i 1), b.adjoint y.val⟫_ℝ| ≤ _
    rw [abs_mul, abs_of_pos hN']
    calc
      _ ≤ (N : ℝ) * (‖T (Pi.single i 1)‖ * ‖b.adjoint y.val‖) := by
        apply mul_le_mul_of_nonneg_left _ hN'.le
        simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (T (Pi.single i 1)) (b.adjoint y.val)
      _ ≤ (N : ℝ) * ((1 / (N : ℝ)) * ‖b.adjoint y.val‖) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hN'.le
        simpa only [meanL1_single_one] using hT (Pi.single i 1)
      _ = ‖b.adjoint y.val‖ := by field_simp
      _ ≤ _ := hy

private theorem extend_to_coordinates {d N : ℕ} (b : ACBlock d) (A : b.V →ₗ[ℝ] Coordinates N)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ x, ‖A x‖ ≤ C * meanL1 x.val) :
    ∃ Z : Coordinates b.N →ₗ[ℝ] Coordinates N,
      (∀ x : b.V, Z x.val = A x) ∧ ∀ y, ‖Z y‖ ≤ C * meanL1 y := by
  let μ := meanL1Seminorm b.N
  let s := Seminorm.of (fun y => C * μ y)
    (fun y z => (mul_le_mul_of_nonneg_left (map_add_le_add μ y z) hC).trans_eq (mul_add _ _ _))
    (fun a y => by rw [map_smul_eq_mul]; ring)
  have ext (t : Fin N) : ∃ z : Coordinates b.N →ₗ[ℝ] ℝ,
      (∀ x : b.V, z x.val = A x t) ∧ ∀ y, |z y| ≤ C * meanL1 y := by
    apply Module.Dual.exists_extension_of_le_seminorm_real b.V ((LinearMap.proj t).comp A)
      (p := s)
    intro x
    change A x t ≤ C * meanL1 x.val
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (A x) t).trans (hA x)
  choose z hz hz' using ext
  refine ⟨LinearMap.pi z, fun x => funext fun t => hz t x, fun y => ?_⟩
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg hC (meanL1_nonneg y))).2 fun t => hz' t y

/-- Lift the prescribed coordinates on an earlier quotient while respecting its old values. -/
theorem earlier_quotient_coordinate_lift {d e : ℕ} (b : ACBlock d) (c : ACBlock e)
    {κ M a B : ℝ} (hb : b.admissible κ) (hc : c.admissible κ) (hκ : 0 < κ)
    (ha : 0 ≤ a) (hM : 0 ≤ M) (hB : a + M * (κ⁻¹ + a) ≤ B)
    (hext : ACBlock.extension c.S b.R M) (A : b.V →ₗ[ℝ] c.V)
    (hA : ∀ v, ‖A v‖ ≤ a * meanL1 v.val)
    (T : Coordinates b.N →ₗ[ℝ] Hilb ℝ e) (hT : ∀ z, ‖T z‖ ≤ meanL1 z)
    (hcompat : ∀ v : b.V, c.adjoint (A v).val = T v.val) :
    ∃ Z : Coordinates b.N →ₗ[ℝ] c.V,
      (∀ v : b.V, Z v.val = A v) ∧
      (∀ x, c.adjoint (Z x).val = T x) ∧ ∀ x, ‖Z x‖ ≤ B * meanL1 x := by
  obtain ⟨p, hp, hpnorm⟩ := transpose_inner_map c T b.positive hT hκ hc
  obtain ⟨Z₀, hZ₀, hZ₀norm⟩ := extend_to_coordinates b (c.V.subtype.comp A) ha hA
  let p₀ := meanPairTranspose Z₀
  have hp₀ (y : Coordinates c.N) (v : b.V) : meanPair v.val (p₀ y) = meanPair y (A v).val := by
    rw [meanPairTranspose_pairing b.positive Z₀, hZ₀]
    exact meanPair_swap _ _
  have hp₀norm := meanPairTranspose_bound b.positive Z₀ ha hZ₀norm
  let diff : c.S →ₗ[ℝ] Coordinates b.N := p - p₀.comp c.S.subtype
  have hdiff (y : c.S) : diff y ∈ b.R := by
    apply block_mem_R_of_orthogonal_V b hb
    intro v hv
    let w : b.V := ⟨v,hv⟩
    rw [meanPair_swap v]
    change meanPairLeft v (p y - p₀ y.val) = 0
    rw [map_sub]
    change meanPair (p y) v - meanPair (p₀ y.val) v = 0
    rw [meanPair_swap (p y), meanPair_swap (p₀ y.val)]
    rw [hp, hp₀ y.val w, meanPair_S_V_eq_inner_adjoint c hc y.prop (A w).prop]
    rw [hcompat w]
    exact sub_self _
  let dR := diff.codRestrict b.R hdiff
  have hdRnorm (y : c.S) : ‖dR y‖ ≤ (κ⁻¹ + a) * meanL1 y.val := by
    change ‖p y - p₀ y.val‖ ≤ _
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hpnorm y) (hp₀norm y.val))
  obtain ⟨p₁, hp₁, hp₁norm⟩ := hext dR (κ⁻¹ + a)
    (add_nonneg (inv_nonneg.mpr hκ.le) ha) hdRnorm
  let pAll := p₀ + b.R.subtype.comp p₁
  have hAllS (y : c.S) : pAll y.val = p y := by
    have h₁ := congrArg Subtype.val (hp₁ y)
    change (p₁ y.val).val = p y - p₀ y.val at h₁
    change p₀ y.val + (p₁ y.val).val = p y
    rw [h₁]
    abel
  have hAllB (y : Coordinates c.N) : ‖pAll y‖ ≤ B * meanL1 y := by
    change ‖p₀ y + (p₁ y).val‖ ≤ _
    calc
      _ ≤ a * meanL1 y + M * (κ⁻¹ + a) * meanL1 y :=
        (norm_add_le _ _).trans (add_le_add (hp₀norm y) (hp₁norm y))
      _ ≤ B * meanL1 y := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right hB (meanL1_nonneg _)
  have B_nonneg : 0 ≤ B :=
    (add_nonneg ha (mul_nonneg hM (add_nonneg (inv_nonneg.mpr hκ.le) ha))).trans hB
  let Zraw := meanPairTranspose pAll
  have hZpair (x : Coordinates b.N) (y : Coordinates c.N) :
      meanPair y (Zraw x) = meanPair x (pAll y) :=
    (meanPairTranspose_pairing c.positive pAll y x).trans (meanPair_swap _ _)
  have hZmem (x : Coordinates b.N) : Zraw x ∈ c.V := by
    apply block_mem_V_of_orthogonal_R c hc
    intro y hy
    have hyS : y ∈ c.S := (show c.R ≤ c.S from le_sup_right) hy
    rw [meanPair_swap, hZpair, hAllS ⟨y,hyS⟩, hp,
      block_adjoint_zero_on_R c hc hy, inner_zero_left]
  let Z := Zraw.codRestrict c.V hZmem
  refine ⟨Z, ?_, ?_, meanPairTranspose_bound c.positive pAll B_nonneg hAllB⟩
  · intro v
    apply Subtype.ext
    apply eq_of_meanPair_eq c.positive
    intro y
    rw [show (Z v.val).val = Zraw v.val from rfl, hZpair]
    rw [meanPair_swap v.val]
    change meanPairLeft v.val (p₀ y + (p₁ y).val) = _
    rw [map_add]
    change meanPair (p₀ y) v.val + meanPair (p₁ y).val v.val = _
    rw [meanPair_swap (p₀ y), meanPair_swap (p₁ y).val]
    rw [hp₀, block_orthogonal_V_R b hb v.prop (p₁ y).prop, add_zero]
  · intro x
    apply ext_inner_left ℝ
    intro y
    have hyS : c.I y ∈ c.S := (show c.H ≤ c.S from le_sup_left)
      (LinearMap.mem_range_self _ _)
    rw [inner_adjoint, show (Z x).val = Zraw x from rfl, hZpair,
      hAllS ⟨c.I y,hyS⟩, hp, block_adjoint_is_leftInverse c hc]

theorem opNorm_le_one_of_coordinateBound {d : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E →L[ℝ] Hilb ℝ d} (hF : CoordinateBound F) :
    ‖F‖ ≤ 1 := by
  apply F.opNorm_le_bound zero_le_one
  intro x
  rw [one_mul, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, ?_⟩
  calc
    (∑ i, ‖F x i‖ ^ 2) ≤ ∑ i : Fin d, (‖(EuclideanSpace.proj i).comp F‖ * ‖x‖) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (((EuclideanSpace.proj i).comp F).le_opNorm x) 2
    _ = (∑ i : Fin d, ‖(EuclideanSpace.proj i).comp F‖ ^ 2) * ‖x‖ ^ 2 := by
      simp only [mul_pow, Finset.sum_mul]
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) hF

theorem extend_earlier_quotient_lift {d e : ℕ} (b : ACBlock d) (c : ACBlock e)
    {κ M η B : ℝ} (hb : b.admissible κ) (hc : c.admissible κ) (hκ : 0 < κ)
    (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hsmall : (1 + M) * (2 * η / κ) ≤ 1 / 2) (hB : 2 * M / κ ≤ B)
    (hext : ACBlock.extension c.S b.R M) {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {P Q : Submodule ℝ X}
    {D : Hilb ℝ d →L[ℝ] X} (hstep : QuotientStep η b D P Q)
    (F : Q →L[ℝ] Hilb ℝ e) (hF : CoordinateBound F)
    (A : P →L[ℝ] c.V) (hAnorm : ‖A‖ ≤ B)
    (hA : ∀ (x : P) (hx : x.val ∈ Q), c.adjoint (A x).val = F ⟨x.val,hx⟩) :
    ∃ W : Q →L[ℝ] c.V, ‖W‖ ≤ B ∧
      (∀ q, c.adjoint (W q).val = F q) ∧
      ∀ (x : P) (hx : x.val ∈ Q), W ⟨x.val,hx⟩ = A x := by
  obtain ⟨hDnorm, hD, C, hQ, hC, hn⟩ := hstep
  have hB₀ := (norm_nonneg A).trans hAnorm
  have hCP (v : b.V) : C v.val ∈ P := by rw [hC _ v.prop]; exact P.smul_mem _ (hD _)
  have hCQ (x : Coordinates b.N) : C x ∈ Q :=
    (show LinearMap.range C ≤ Q from le_sup_right.trans hQ.ge) (LinearMap.mem_range_self _ _)
  have hCp : P ≤ Q := le_sup_left.trans hQ.ge
  let Cₚ := (C.comp b.V.subtype).codRestrict P hCP
  let Cq := C.codRestrict Q hCQ
  let A₁ := A.toLinearMap.comp Cₚ
  let T := F.toLinearMap.comp Cq
  let θ := 2 * η / κ
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  let a := θ * B
  have ha : 0 ≤ a := mul_nonneg hθ hB₀
  have haB : a + M * (κ⁻¹ + a) ≤ B := by
    calc
      _ = M / κ + ((1 + M) * θ) * B := by dsimp [a]; ring
      _ ≤ B / 2 + (1 / 2) * B := by
        apply add_le_add _ (mul_le_mul_of_nonneg_right hsmall hB₀)
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
        rw [show M / κ * 2 = 2 * M / κ by ring]
        exact hB
      _ = _ := by ring
  have hA₁ (v : b.V) : ‖A₁ v‖ ≤ a * meanL1 v.val := by
    have hDθ : ‖C v.val‖ ≤ θ * meanL1 v.val := by
      rw [hC _ v.prop, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
      calc
        _ ≤ η * (2 * ‖b.adjoint v.val‖) :=
          mul_le_mul_of_nonneg_left (D.le_of_opNorm_le hDnorm _) hη
        _ ≤ η * (2 * (meanL1 v.val / κ)) := by
          gcongr
          exact adjoint_le_meanL1_div b hb hκ v.prop
        _ = _ := by dsimp [θ]; ring
    exact ((A.le_of_opNorm_le hAnorm (Cₚ v)).trans
      (mul_le_mul_of_nonneg_left hDθ hB₀)).trans_eq (by dsimp [a]; ring)
  have hCnorm (x : Coordinates b.N) : ‖C x‖ ≤ meanL1 x := by
    have h := hn 0 P.zero_mem x
    rw [zero_add] at h
    rw [h]
    have hlow : BddBelow (Set.range (fun v : b.V => ‖(0 : X) - η • D (b.adjoint v.val)‖ +
        meanL1 (x + v.val))) := ⟨0, Set.forall_mem_range.mpr
          (fun _ => add_nonneg (norm_nonneg _) (meanL1_nonneg _))⟩
    have hadj : b.adjoint (0 : Coordinates b.N) = 0 := (blockAdjointLinear b).map_zero
    simpa [hadj] using ciInf_le hlow (0 : b.V)
  have hT (x : Coordinates b.N) : ‖T x‖ ≤ meanL1 x :=
    ((F.le_of_opNorm_le (opNorm_le_one_of_coordinateBound hF) (Cq x)).trans_eq (one_mul _)).trans (hCnorm x)
  have hcompat (v : b.V) : c.adjoint (A₁ v).val = T v.val := hA (Cₚ v) (hCQ v.val)
  obtain ⟨Z, hZold, hZadj, hZnorm⟩ :=
    earlier_quotient_coordinate_lift b c hb hc hκ ha hM haB hext A₁ hA₁ T hT hcompat
  obtain ⟨W, hWnorm, hW⟩ := glue_quotient_operator C hQ hD hC hn A Z hAnorm hZnorm
    (fun v _ => hZold v)
  refine ⟨W, hWnorm, ?_, fun x hx => ?_⟩
  · intro q
    have hq : q.val ∈ P ⊔ LinearMap.range C := hQ.le q.prop
    obtain ⟨x, hx, z, ⟨y,rfl⟩, heq⟩ := Submodule.mem_sup.mp hq
    have hq' : (⟨x + C y, heq.symm ▸ q.prop⟩ : Q) = q := Subtype.ext heq
    rw [← hq', hW ⟨x,hx⟩ y (heq.symm ▸ q.prop)]
    have H : (⟨x + C y, heq.symm ▸ q.prop⟩ : Q) = ⟨x,hCp hx⟩ + Cq y := Subtype.ext rfl
    rw [H, map_add]
    change (blockAdjointLinear c).comp c.V.subtype (A ⟨x,hx⟩ + Z y) = _
    rw [map_add]
    exact congrArg₂ (· + ·) (hA ⟨x,hx⟩ (hCp hx)) (hZadj y)
  · have h0 : x.val + C 0 ∈ Q := by simpa using hx
    have he := hW x 0 h0
    have hh : (⟨x.val + C 0,h0⟩ : Q) = ⟨x.val,hx⟩ := Subtype.ext (by simp)
    simpa [hh] using he

end ScalarPlusNuclear.Proofs

end

-- TensorExtension
noncomputable section

namespace ScalarPlusNuclear.Proofs

open scoped BigOperators

variable {N : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The finite tables generated by scalar rows in a given source subspace. -/
def operatorTables (U : Submodule ℝ (Coordinates N)) (Y : Type)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Submodule ℝ (Fin N → Dual ℝ Y) :=
  Submodule.span ℝ {z | ∃ (u : U) (f : Dual ℝ Y), z = fun i => u.val i • f}

def operatorTable (U : Submodule ℝ (Coordinates N)) (u : U) (f : Dual ℝ Y) :
    operatorTables U Y :=
  ⟨fun i => u.val i • f, Submodule.subset_span ⟨u, f, rfl⟩⟩

private theorem finiteDual_eval [FiniteDimensional ℝ Y] (F : Dual ℝ Y →ₗ[ℝ] ℝ) :
    ∃ y : Y, ∀ f : Dual ℝ Y, f y = F f := by
  let b := Module.finBasis ℝ Y
  let δ (i : Fin (Module.finrank ℝ Y)) : Dual ℝ Y := (b.coord i).toContinuousLinearMap
  refine ⟨∑ i, F (δ i) • b i, fun f => ?_⟩
  have hf : f = ∑ i, f (b i) • δ i := by
    ext y
    calc
      f y = f (∑ i, (b.repr y) i • b i) := congrArg f (b.sum_repr y).symm
      _ = (∑ i, f (b i) • δ i) y := by
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
        change (∑ i, (b.repr y) i * f (b i)) = ∑ i, f (b i) * (b.repr y) i
        exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [map_sum]
  conv_rhs => rw [hf, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- The bounded functional on the projective tensor rows extends the operator. -/
theorem operator_extension_of_table_functional [FiniteDimensional ℝ Y]
    (U : Submodule ℝ (Coordinates N)) (T : U →ₗ[ℝ] Y) {C : ℝ} (hC : 0 ≤ C)
    (F : operatorTables U Y →ₗ[ℝ] ℝ)
    (hT : ∀ u f, F (operatorTable U u f) = f (T u))
    (hF : ∀ z : operatorTables U Y, |F z| ≤ (C / (N : ℝ)) * ∑ i, ‖z.val i‖) :
    ∃ L : Coordinates N →ₗ[ℝ] Y, (∀ u : U, L u.val = T u) ∧
      ∀ x, ‖L x‖ ≤ C * meanL1 x := by
  classical
  let a := C / (N : ℝ)
  have ha : 0 ≤ a := div_nonneg hC (Nat.cast_nonneg _)
  let μ : Seminorm ℝ (Fin N → Dual ℝ Y) := Seminorm.of
    (fun z => a * ∑ i, ‖z i‖)
    (fun z w => by
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => norm_add_le (z i) (w i))) ha)
    (fun c z => by
      simp only [Pi.smul_apply, norm_smul, ← Finset.mul_sum]
      ring)
  obtain ⟨G, hG, hGnorm⟩ := Module.Dual.exists_extension_of_le_seminorm_real
    (operatorTables U Y) F (p := μ) (fun z => (le_abs_self _).trans (hF z))
  have hsurj (i : Fin N) : ∃ y : Y, ∀ f : Dual ℝ Y, f y = G (Pi.single i f) :=
    finiteDual_eval (G.comp (LinearMap.single ℝ (fun _ : Fin N => Dual ℝ Y) i))
  choose y hy using hsurj
  let L : Coordinates N →ₗ[ℝ] Y :=
    { toFun := fun x => ∑ i, x i • y i
      map_add' := fun x z => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul, RingHom.id_apply] }
  have hcol (i : Fin N) : ‖y i‖ ≤ a := by
    obtain ⟨f, hf, hfi⟩ := exists_dual_vector'' ℝ (y i)
    have hsum : (∑ j : Fin N, ‖(Pi.single i f : Fin N → Dual ℝ Y) j‖) = ‖f‖ := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    have hfi' : f (y i) = ‖y i‖ := hfi
    calc
      ‖y i‖ = |f (y i)| := by rw [hfi', abs_of_nonneg (norm_nonneg _)]
      _ = |G (Pi.single i f)| := by rw [hy]
      _ ≤ a * ‖f‖ := (hGnorm (Pi.single i f)).trans_eq (congrArg (a * ·) hsum)
      _ ≤ a := mul_le_of_le_one_right ha hf
  refine ⟨L, ?_, ?_⟩
  · intro u
    obtain ⟨f, _, hfi⟩ := exists_dual_vector'' ℝ (L u.val - T u)
    have hrow : (∑ i : Fin N, u.val i • Pi.single i f) = (operatorTable U u f).val := by
      funext j
      simp [operatorTable, Pi.single_apply, Finset.sum_apply, Pi.smul_apply]
    have heval : f (L u.val) = f (T u) := by
      change f (∑ i, u.val i • y i) = f (T u)
      simp only [map_sum, map_smul, hy]
      have hlin := congrArg G hrow
      simp only [map_sum, map_smul] at hlin
      rw [hlin, hG, hT]
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hz : f (L u.val - T u) = 0 := by rw [map_sub, heval, sub_self]
    exact hfi.symm.trans hz
  · intro x
    calc
      ‖L x‖ ≤ ∑ i, ‖x i • y i‖ := norm_sum_le Finset.univ (fun i => x i • y i)
      _ ≤ ∑ i, |x i| * a := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hcol i) (abs_nonneg _)
      _ = C * meanL1 x := by
        rw [← Finset.sum_mul, meanL1]
        dsimp [a]
        ring

end ScalarPlusNuclear.Proofs

end

-- TensorExtensionEquiv
noncomputable section

namespace ScalarPlusNuclear.Proofs

open scoped BigOperators

variable {N : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Pair each table column with the corresponding value of an extension. -/
def operatorTableFunctional (U : Submodule ℝ (Coordinates N))
    (L : Coordinates N →ₗ[ℝ] Y) : operatorTables U Y →ₗ[ℝ] ℝ where
  toFun z := ∑ i, (z.val i) (L (Pi.single i (1 : ℝ)))
  map_add' z w := by
    change (∑ i, (z.val i + w.val i) (L (Pi.single i (1 : ℝ)))) = _
    simp only [add_apply, Finset.sum_add_distrib]
  map_smul' a z := by
    change (∑ i, (a • z.val i) (L (Pi.single i (1 : ℝ)))) = _
    simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rfl

theorem operatorTableFunctional_rankOne (U : Submodule ℝ (Coordinates N))
    (L : Coordinates N →ₗ[ℝ] Y) (u : U) (f : Dual ℝ Y) :
    operatorTableFunctional U L (operatorTable U u f) = f (L u.val) := by
  have hcoord : (∑ i : Fin N, u.val i • Pi.single i (1 : ℝ)) = u.val := by
    funext j
    simp [Pi.single_apply, Finset.sum_apply, Pi.smul_apply]
  calc
    _ = ∑ i, u.val i * f (L (Pi.single i (1 : ℝ))) := rfl
    _ = f (L (∑ i, u.val i • Pi.single i (1 : ℝ))) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = f (L u.val) := by rw [hcoord]

theorem operatorTableFunctional_bound (U : Submodule ℝ (Coordinates N))
    (L : Coordinates N →ₗ[ℝ] Y) {C : ℝ} (hL : ∀ x, ‖L x‖ ≤ C * meanL1 x)
    (z : operatorTables U Y) :
    |operatorTableFunctional U L z| ≤ (C / (N : ℝ)) * ∑ i, ‖z.val i‖ := by
  have hcol (i : Fin N) : ‖L (Pi.single i (1 : ℝ))‖ ≤ C / (N : ℝ) := by
    simpa only [meanL1_single_one, mul_one_div] using hL (Pi.single i (1 : ℝ))
  change |∑ i, (z.val i) (L (Pi.single i (1 : ℝ)))| ≤ _
  calc
    _ ≤ ∑ i, |(z.val i) (L (Pi.single i (1 : ℝ)))| := by
      simpa only [Real.norm_eq_abs] using
        norm_sum_le Finset.univ (fun i => (z.val i) (L (Pi.single i (1 : ℝ))))
    _ ≤ ∑ i, ‖z.val i‖ * (C / (N : ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Real.norm_eq_abs]
      exact ((z.val i).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hcol i) (norm_nonneg _))
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-- The frozen extension property is equivalent to the normalized table-functional bound. -/
theorem acBlock_extension_iff_table_functional {N' : ℕ}
    (U : Submodule ℝ (Coordinates N)) (V : Submodule ℝ (Coordinates N'))
    {M : ℝ} (hM : 0 ≤ M) :
    ACBlock.extension U V M ↔
      ∀ (T : U →ₗ[ℝ] V) (c : ℝ), 0 ≤ c →
        (∀ u : U, ‖T u‖ ≤ c * meanL1 u.val) →
        ∃ F : operatorTables U V →ₗ[ℝ] ℝ,
          (∀ u f, F (operatorTable U u f) = f (T u)) ∧
          ∀ z : operatorTables U V, |F z| ≤ (M * c / (N : ℝ)) * ∑ i, ‖z.val i‖ := by
  constructor
  · intro h T c hc hT
    obtain ⟨L, hLT, hL⟩ := h T c hc hT
    refine ⟨operatorTableFunctional U L, fun u f => ?_, operatorTableFunctional_bound U L hL⟩
    rw [operatorTableFunctional_rankOne, hLT]
  · intro h T c hc hT
    obtain ⟨F, hFT, hF⟩ := h T c hc hT
    exact operator_extension_of_table_functional U T (mul_nonneg hM hc) F hFT hF

end ScalarPlusNuclear.Proofs

end

-- ProjectiveRowExtension
noncomputable section

open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

/-- A uniform projective decomposition estimate for finite tables implies the frozen
extension property. The cost bound may be attained only up to an arbitrarily small error. -/
theorem acBlock_extension_of_approximate_projective_row_decomposition {N N' : ℕ}
    (U : Submodule ℝ (Coordinates N)) (V : Submodule ℝ (Coordinates N'))
    {M : ℝ} (hM : 0 ≤ M)
    (hdecomp : ∀ (z : operatorTables U V) (ε : ℝ), 0 < ε →
      ∃ (m : ℕ) (u : Fin m → U) (f : Fin m → Dual ℝ V),
        z = ∑ i, operatorTable U (u i) (f i) ∧
        ∑ i, meanL1 (u i).val * ‖f i‖ ≤ (M / (N : ℝ)) * (∑ j, ‖z.val j‖) + ε) :
    ACBlock.extension U V M := by
  refine (acBlock_extension_iff_table_functional U V hM).mpr ?_
  intro T c hc hT
  obtain ⟨L, hL⟩ := T.exists_extend
  have hL' (u : U) : L u.val = T u := DFunLike.congr_fun hL u
  let F := operatorTableFunctional U L
  have hF (u : U) (f : Dual ℝ V) : F (operatorTable U u f) = f (T u) := by
    change operatorTableFunctional U L (operatorTable U u f) = _
    rw [operatorTableFunctional_rankOne, hL']
  refine ⟨F, hF, fun z => le_of_forall_pos_le_add fun ε hε => ?_⟩
  have hden : 0 < c + 1 := by positivity
  let δ := ε / (c + 1)
  obtain ⟨m, u, f, hz, hcost⟩ := hdecomp z δ (div_pos hε hden)
  have hδ : c * δ ≤ ε := by
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  have hFz : F z = ∑ i, f i (T (u i)) := by
    rw [hz, map_sum]
    exact Finset.sum_congr rfl (fun i _ => hF (u i) (f i))
  rw [hFz]
  calc
    _ ≤ ∑ i, |f i (T (u i))| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i => f i (T (u i)))
    _ ≤ ∑ i, c * (meanL1 (u i).val * ‖f i‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Real.norm_eq_abs]
      calc
        _ ≤ ‖f i‖ * ‖T (u i)‖ := (f i).le_opNorm _
        _ ≤ ‖f i‖ * (c * meanL1 (u i).val) := mul_le_mul_of_nonneg_left (hT _) (norm_nonneg _)
        _ = _ := by ring
    _ = c * ∑ i, meanL1 (u i).val * ‖f i‖ := by rw [Finset.mul_sum]
    _ ≤ c * ((M / (N : ℝ)) * (∑ j, ‖z.val j‖) + δ) := mul_le_mul_of_nonneg_left hcost hc
    _ = (M * c / (N : ℝ)) * (∑ j, ‖z.val j‖) + c * δ := by ring
    _ ≤ _ := add_le_add le_rfl hδ

theorem acBlock_extension_of_projective_row_decomposition {N N' : ℕ}
    (U : Submodule ℝ (Coordinates N)) (V : Submodule ℝ (Coordinates N'))
    {M : ℝ} (hM : 0 ≤ M)
    (hdecomp : ∀ z : operatorTables U V,
      ∃ (m : ℕ) (u : Fin m → U) (f : Fin m → Dual ℝ V),
        z = ∑ i, operatorTable U (u i) (f i) ∧
        ∑ i, meanL1 (u i).val * ‖f i‖ ≤ (M / (N : ℝ)) * ∑ j, ‖z.val j‖) :
    ACBlock.extension U V M := by
  apply acBlock_extension_of_approximate_projective_row_decomposition U V hM
  intro z ε hε
  obtain ⟨m, u, f, hz, hcost⟩ := hdecomp z
  exact ⟨m, u, f, hz, hcost.trans (le_add_of_nonneg_right hε.le)⟩

end ScalarPlusNuclear.Proofs

end

-- MatrixRowExtension
noncomputable section

open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

variable {N m : ℕ}

/-- One coordinate of the inclusion of a subspace into a finite sup-norm space. -/
def coordEval (V : Submodule ℝ (Coordinates m)) (j : Fin m) : Dual ℝ V :=
  (ContinuousLinearMap.proj j).comp V.subtypeL

theorem coordEval_norm_le_one (V : Submodule ℝ (Coordinates m)) (j : Fin m) :
    ‖coordEval V j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖v.val j‖ ≤ 1 * ‖v.val‖
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg v.val)).mp le_rfl j

private def operatorTableLinear (U : Submodule ℝ (Coordinates N))
    (V : Submodule ℝ (Coordinates m)) (f : Dual ℝ V) :
    U →ₗ[ℝ] operatorTables U V where
  toFun u := operatorTable U u f
  map_add' u v := by
    apply Subtype.ext
    funext i
    exact add_smul (u.val i) (v.val i) f
  map_smul' a u := by
    apply Subtype.ext
    funext i
    exact mul_smul a (u.val i) f

/-- Pair each column of a source matrix with the corresponding target coordinate. -/
def matrixColumnLift (U : Submodule ℝ (Coordinates N)) (V : Submodule ℝ (Coordinates m)) :
    (Fin m → U) →ₗ[ℝ] operatorTables U V :=
  ∑ j, (operatorTableLinear U V (coordEval V j)).comp (LinearMap.proj j)

theorem matrixColumnLift_apply (U : Submodule ℝ (Coordinates N))
    (V : Submodule ℝ (Coordinates m)) (u : Fin m → U) :
    matrixColumnLift U V u = ∑ j, operatorTable U (u j) (coordEval V j) := by
  simp only [matrixColumnLift, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rfl

private theorem dual_eq_sum_coordEval (V : Submodule ℝ (Coordinates m)) (f : Dual ℝ V) :
    ∃ a : Fin m → ℝ, f = ∑ j, a j • coordEval V j := by
  obtain ⟨L, hL⟩ := f.toLinearMap.exists_extend
  let a (j : Fin m) := L (Pi.single j (1 : ℝ))
  refine ⟨a, ?_⟩
  ext v
  have hx : (∑ j : Fin m, v.val j • Pi.single j (1 : ℝ)) = v.val := by
    funext j
    simp [Pi.single_apply, Finset.sum_apply, Pi.smul_apply]
  calc
    f v = L v.val := (DFunLike.congr_fun hL v).symm
    _ = L (∑ j, v.val j • Pi.single j (1 : ℝ)) := congrArg L hx.symm
    _ = (∑ j, a j • coordEval V j) v := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem matrixColumnLift_surjective (U : Submodule ℝ (Coordinates N))
    (V : Submodule ℝ (Coordinates m)) : Function.Surjective (matrixColumnLift U V) := by
  have hspan : operatorTables U V ≤
      (LinearMap.range (matrixColumnLift U V)).map (operatorTables U V).subtype := by
    apply Submodule.span_le.2
    rintro _ ⟨u, f, rfl⟩
    obtain ⟨a, ha⟩ := dual_eq_sum_coordEval V f
    refine ⟨operatorTable U u f, ⟨fun j => a j • u, ?_⟩, rfl⟩
    apply Subtype.ext
    funext i
    change (operatorTables U V).subtype (matrixColumnLift U V (fun j => a j • u)) i =
      u.val i • f
    rw [matrixColumnLift_apply, map_sum, Finset.sum_apply]
    change (∑ j, (a j * u.val i) • coordEval V j) = u.val i • f
    rw [ha, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, mul_comm]
  intro z
  obtain ⟨w, ⟨u, hu⟩, hw⟩ := hspan z.prop
  exact ⟨u, hu.trans (Subtype.ext hw)⟩

/-- A uniform bound on the cost of lifting finite tables to matrix columns
implies the frozen operator extension property. -/
theorem acBlock_extension_of_matrix_column_lifts (U : Submodule ℝ (Coordinates N))
    (V : Submodule ℝ (Coordinates m)) {M : ℝ} (hM : 0 ≤ M)
    (hlift : ∀ (z : operatorTables U V) (ε : ℝ), 0 < ε →
      ∃ u : Fin m → U, matrixColumnLift U V u = z ∧
        ∑ j, meanL1 (u j).val ≤ (M / (N : ℝ)) * (∑ i, ‖z.val i‖) + ε) :
    ACBlock.extension U V M := by
  apply acBlock_extension_of_approximate_projective_row_decomposition U V hM
  intro z ε hε
  obtain ⟨u, hu, hcost⟩ := hlift z ε hε
  refine ⟨m, u, coordEval V, ?_, ?_⟩
  · simpa only [matrixColumnLift_apply] using hu.symm
  · refine (Finset.sum_le_sum fun j _ => ?_).trans hcost
    exact mul_le_of_le_one_right (meanL1_nonneg _) (coordEval_norm_le_one V j)

end ScalarPlusNuclear.Proofs

end

-- MatrixColumnRows
noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {n m : ℕ}

def euclideanSubmodule (V : Submodule ℝ (Coordinates n)) : Submodule ℝ (Hilb ℝ n) :=
  V.map (WithLp.linearEquiv 2 ℝ (Coordinates n)).symm.toLinearMap

@[simp] theorem mem_euclideanSubmodule (V : Submodule ℝ (Coordinates n)) (x : Hilb ℝ n) :
    x ∈ euclideanSubmodule V ↔ x.ofLp ∈ V := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨x.ofLp, hx, rfl⟩

theorem matrixColumnLift_val (U : Submodule ℝ (Coordinates n))
    (V : Submodule ℝ (Coordinates m)) (u : Fin m → U) (i : Fin n) (v : V) :
    (matrixColumnLift U V u).val i v = ∑ j, (u j).val i * v.val j := by
  rw [matrixColumnLift_apply]
  change ((operatorTables U V).subtype (∑ j, operatorTable U (u j) (coordEval V j))) i v = _
  simp only [map_sum, Finset.sum_apply, sum_apply]
  rfl

theorem dual_coordinates_norming_extension (V : Submodule ℝ (Coordinates m)) (f : Dual ℝ V) :
    ∃ a : Coordinates m, (∀ v : V, (∑ j, a j * v.val j) = f v) ∧ ∑ j, |a j| ≤ ‖f‖ := by
  classical
  obtain ⟨g, hg, hnorm⟩ := exists_extension_norm_eq V f
  let a (j : Fin m) := g (Pi.single j (1 : ℝ))
  have hsum (x : Coordinates m) : g x = ∑ j, a j * x j := by
    have hx : (∑ j : Fin m, x j • Pi.single j (1 : ℝ)) = x := by
      funext j
      simp [Pi.single_apply, Finset.sum_apply, Pi.smul_apply]
    nth_rw 1 [← hx]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨a, fun v => (hsum _).symm.trans (hg v), ?_⟩
  let x : Coordinates m := fun j => if 0 ≤ a j then 1 else -1
  have hx : ‖x‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    by_cases hj : 0 ≤ a j <;> simp [x, hj]
  have h : (∑ j, |a j|) = g x := by
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : 0 ≤ a j <;> simp [x, hj, abs_of_nonneg, abs_of_neg (not_le.mp hj)]
  rw [h]
  exact ((le_abs_self _).trans (g.le_opNorm x)).trans
    (((mul_le_mul_of_nonneg_left hx (norm_nonneg g)).trans_eq (mul_one _)).trans_eq hnorm)

theorem realInner_coord_sum (x y : Hilb ℝ m) :
    ⟪x, y⟫_ℝ = ∑ j, x j * y j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

def matrixFromColumns {U : Submodule ℝ (Coordinates n)} (u : Fin m → U) : EuclideanMatrix n m :=
  WithLp.toLp 2 (fun p => (u p.2).val p.1)

/-- Choose a row correction in the orthogonal complement of the target
subspace whose row errors have total absolute sum bounded by the table norm. -/
theorem exists_norming_matrix_rows (U : Submodule ℝ (Coordinates n))
    (V : Submodule ℝ (Coordinates m)) (z : operatorTables U V)
    (u : Fin m → U) (hu : matrixColumnLift U V u = z) :
    ∃ Y : EuclideanMatrix n m,
      (∀ i, euclideanRow Y i ∈ (euclideanSubmodule V)ᗮ) ∧
      (∀ i : Fin n, (∑ j : Fin m, |matrixFromColumns u (i,j) - Y (i,j)|) ≤ ‖z.val i‖) := by
  choose a had hacost using fun i : Fin n => dual_coordinates_norming_extension V (z.val i)
  let Y : EuclideanMatrix n m := WithLp.toLp 2 (fun p => (u p.2).val p.1 - a p.1 p.2)
  refine ⟨Y, ?_, ?_⟩
  · intro i
    apply (Submodule.mem_orthogonal _ _).mpr
    intro x hx
    let v : V := ⟨x.ofLp, (mem_euclideanSubmodule V x).mp hx⟩
    rw [realInner_coord_sum]
    change (∑ j, v.val j * ((u j).val i - a i j)) = 0
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    simp only [mul_comm (v.val _)]
    rw [← matrixColumnLift_val U V u i v, hu, had i v]
  · intro i
    change (∑ j, |(u j).val i - ((u j).val i - a i j)|) ≤ ‖z.val i‖
    simp only [sub_sub_cancel]
    exact hacost i

theorem matrixColumnLift_norm_row (U : Submodule ℝ (Coordinates n))
    (V : Submodule ℝ (Coordinates m)) (u : Fin m → U) (i : Fin n) :
    ‖(matrixColumnLift U V u).val i‖ ≤ ∑ j, |matrixFromColumns u (i,j)| := by
  have he : (matrixColumnLift U V u).val i = ∑ j, (u j).val i • coordEval V j := by
    ext v
    rw [matrixColumnLift_val]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    rfl
  rw [he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (coordEval_norm_le_one V j)

def matrixToColumns (U : Submodule ℝ (Coordinates n)) (A : EuclideanMatrix n m)
    (h : ∀ j, euclideanColumn A j ∈ euclideanSubmodule U) : Fin m → U :=
  fun j => ⟨(euclideanColumn A j).ofLp, (mem_euclideanSubmodule U _).mp (h j)⟩

theorem matrixToColumns_matrixFromColumns (U : Submodule ℝ (Coordinates n))
    (A : EuclideanMatrix n m) (h : ∀ j, euclideanColumn A j ∈ euclideanSubmodule U) :
    matrixFromColumns (matrixToColumns U A h) = A := rfl

theorem matrixColumnLift_eq_of_row_difference (U : Submodule ℝ (Coordinates n))
    (V : Submodule ℝ (Coordinates m)) (u v : Fin m → U)
    (h : ∀ i, euclideanRow (matrixFromColumns u - matrixFromColumns v) i ∈ (euclideanSubmodule V)ᗮ) :
    matrixColumnLift U V u = matrixColumnLift U V v := by
  apply Subtype.ext
  funext i
  ext z
  rw [matrixColumnLift_val, matrixColumnLift_val, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hz : WithLp.toLp 2 z.val ∈ euclideanSubmodule V := (mem_euclideanSubmodule V _).mpr z.prop
  have hs := (Submodule.mem_orthogonal _ _).mp (h i) _ hz
  rw [realInner_coord_sum] at hs
  change ∑ j, z.val j * ((u j).val i - (v j).val i) = 0 at hs
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hs
  ring

end ScalarPlusNuclear.Proofs

end

-- AdaptiveBlocks
noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal

namespace ScalarPlusNuclear.Proofs

/-- The recursive construction retains the Kashin bound on the R summand. -/
def BlockInvariant (κ : ℝ) {d : ℕ} (b : ACBlock d) : Prop :=
  b.admissible κ ∧ ∀ z ∈ b.R, κ * Real.sqrt (meanPair z z) ≤ meanL1 z

/-- The finite-dimensional existence claim needed at one step of the strategy. -/
def OneBlockExistence (κ M : ℝ) : Prop :=
  ∀ (past : List ℕ) (previous : ∀ i : Fin past.length, ACBlock past[i.val]),
    (∀ i, BlockInvariant κ (previous i)) →
    ∀ d : ℕ, 0 < d →
      ∃ b : ACBlock d, BlockInvariant κ b ∧
        (∀ i, ACBlock.extension b.S (previous i).R M ∧
          ACBlock.extension b.V (previous i).V M)

private def PositiveRequest (past : List ℕ) (d : ℕ) : Prop :=
  (∀ n ∈ past, 0 < n) ∧ 0 < d

private def emptyBlock (d : ℕ) : ACBlock d where
  N := 1
  positive := Nat.one_pos
  W := ⊥
  R := ⊥
  I := 0

private theorem previous_positive {past : List ℕ} {d : ℕ}
    (h : PositiveRequest past d) (i : Fin past.length) :
    PositiveRequest (past.take i) past[i.val] :=
  ⟨fun n hn => h.1 n (List.mem_of_mem_take hn), h.1 _ (List.getElem_mem i.isLt)⟩

private noncomputable def adaptiveBlock {κ M : ℝ} (H : OneBlockExistence κ M)
    (past : List ℕ) (d : ℕ) : {b : ACBlock d // PositiveRequest past d → BlockInvariant κ b} :=
  if h : PositiveRequest past d then
    let previous (i : Fin past.length) :=
      adaptiveBlock H (past.take i) past[i.val]
    let e := H past (fun i => (previous i).val)
      (fun i => (previous i).property (previous_positive h i)) d h.2
    ⟨Classical.choose e, fun _ => (Classical.choose_spec e).1⟩
  else ⟨emptyBlock d, fun h' => (h h').elim⟩
termination_by past.length
decreasing_by simp [List.length_take]

private theorem adaptiveBlock_spec {κ M : ℝ} (H : OneBlockExistence κ M)
    (past : List ℕ) (d : ℕ) (h : PositiveRequest past d) :
    let b := (adaptiveBlock H past d).val
    (∀ i : Fin past.length,
      let previous := (adaptiveBlock H (past.take i) past[i.val]).val
      ACBlock.extension b.S previous.R M ∧ ACBlock.extension b.V previous.V M) := by
  let previous (i : Fin past.length) := adaptiveBlock H (past.take i) past[i.val]
  let e := H past (fun i => (previous i).val)
    (fun i => (previous i).property (previous_positive h i)) d h.2
  have heq : (adaptiveBlock H past d).val = Classical.choose e := by
    rw [adaptiveBlock]
    simp only [dif_pos h]
  dsimp only
  rw [heq]
  exact (Classical.choose_spec e).2

private theorem take_history (dim : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    (((List.range j).map dim).take i) = (List.range i).map dim := by
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

private theorem extension_congr {M : ℝ} {chooseBlock : List ℕ → (d : ℕ) → ACBlock d}
    {h₁ h₂ : List ℕ} {d e d' : ℕ} (hh : h₁ = h₂) (hd : d = e) (b : ACBlock d') :
    (ACBlock.extension b.S (chooseBlock h₁ d).R M ∧
      ACBlock.extension b.V (chooseBlock h₁ d).V M) →
    (ACBlock.extension b.S (chooseBlock h₂ e).R M ∧
      ACBlock.extension b.V (chooseBlock h₂ e).V M) := by
  subst h₂
  subst e
  exact id

theorem lemma21_of_oneBlockExistence {κ M : ℝ} (hκ : 0 < κ) (hM : 1 ≤ M)
    (H : OneBlockExistence κ M) : ScalarPlusNuclear.Lemma21 := by
  let chooseBlock := fun past d => (adaptiveBlock H past d).val
  refine ⟨κ, M, hκ, hM, chooseBlock, ?_⟩
  intro dim hdim
  let past := fun j => (List.range j).map dim
  have hpos (j : ℕ) : PositiveRequest (past j) (dim j) := by
    refine ⟨fun n hn => ?_, hdim j⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hn
    exact hdim i
  refine ⟨fun j => ((adaptiveBlock H (past j) (dim j)).property (hpos j)).1, ?_⟩
  · intro i j hij
    let L := past j
    have hi : i < L.length := by simpa [L, past] using hij
    have hspec := (adaptiveBlock_spec H L (dim j) (hpos j)) ⟨i, hi⟩
    have hp : L.take i = past i := take_history dim hij.le
    have he : L[i] = dim i := by simp [L, past]
    change ACBlock.extension (chooseBlock L (dim j)).S
        (chooseBlock (L.take i) L[i]).R M ∧
      ACBlock.extension (chooseBlock L (dim j)).V
        (chooseBlock (L.take i) L[i]).V M at hspec
    exact extension_congr (chooseBlock := chooseBlock) hp he _ hspec

end ScalarPlusNuclear.Proofs

end

-- BlockSampling
noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace ScalarPlusNuclear.Proofs

/-- Finitely many properties whose failure probabilities tend to zero hold
simultaneously on some sample for every sufficiently large index. -/
theorem eventually_exists_of_finite_failures {ι : Type} [Fintype ι]
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (good : ∀ n, ι → Ω n → Prop)
    (hf : ∀ i, Tendsto (fun n => μ n {ω | ¬ good n i ω}) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃ ω : Ω n, ∀ i, good n i ω := by
  classical
  have hsum : Tendsto (fun n => ∑ i, μ n {ω | ¬ good n i ω}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hf i)
  filter_upwards [(tendsto_order.mp hsum).2 1 zero_lt_one] with n hlt
  by_contra! h
  have heq : (⋃ i, {ω : Ω n | ¬ good n i ω}) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    obtain ⟨i, hi⟩ := h ω
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  have hle := measure_iUnion_fintype_le (μ n) (fun i => {ω | ¬ good n i ω})
  rw [heq, measure_univ] at hle
  exact (not_lt_of_ge hle) hlt


end ScalarPlusNuclear.Proofs

end

-- MatrixSparseExtension
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {n m : ℕ}

theorem matrixAbsSum_smul (a : ℝ) (A : EuclideanMatrix n m) :
    matrixAbsSum (a • A) = |a| * matrixAbsSum A := by
  simp only [matrixAbsSum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

private theorem columnCost_le_of_normed_table
    (hn : 0 < n) (hm : 0 < m) (U : Submodule ℝ (Coordinates n)) (V : Submodule ℝ (Coordinates m))
    {κ c β δ γ ζ η : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hU : EuclideanKashin κ (euclideanSubmodule U)) (hV : EuclideanKashin c (euclideanSubmodule V)ᗮ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hκβ : Real.sqrt β ≤ κ / 2) (hcβ : Real.sqrt β ≤ c / 2)
    (hδ : 0 < δ) (hγ : 0 < γ) (hζ : 0 < ζ)
    (hsparse : DeletionSparseLower (euclideanSubmodule U) (euclideanSubmodule V)ᗮ β δ γ)
    (hη₀ : 0 < η) (hη : η ≤ β * ((1 - β) * δ * ζ))
    (hbudget : 2 / κ * ((1 + γ⁻¹) * ζ) + η / κ +
        Real.sqrt β * (2 / (κ * c) + (2 / κ) * (2 / c) * ((1 + γ⁻¹) * ζ + 2 / c)) ≤ 1 / 2)
    (z : operatorTables U V) :
    sInf {a : ℝ | ∃ u : Fin m → U, matrixColumnLift U V u = z ∧ a = columnNormSum (matrixFromColumns u)}
      ≤ (∑ i, ‖z.val i‖) / (η * Real.sqrt n) := by
  classical
  let S := Real.sqrt (n : ℝ)
  let P := (m : ℝ) * S
  let B := ∑ i, ‖z.val i‖
  let costs := {a : ℝ | ∃ u : Fin m → U, matrixColumnLift U V u = z ∧
    a = columnNormSum (matrixFromColumns u)}
  let a := sInf costs
  have hS : 0 < S := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hS2 : S ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hP : 0 < P := mul_pos (Nat.cast_pos.mpr hm) hS
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hne : costs.Nonempty := by
    obtain ⟨u, hu⟩ := (matrixColumnLift_surjective U V) z
    exact ⟨_, u, hu, rfl⟩
  have hbd : BddBelow costs := by
    refine ⟨0, ?_⟩
    rintro x ⟨u, _, hu⟩
    rw [hu]
    exact columnNormSum_nonneg (matrixFromColumns u)
  change a ≤ B / (η * S)
  by_contra! hh
  have ha : 0 < a := lt_of_le_of_lt (div_nonneg hB (mul_nonneg hη₀.le hS.le)) hh
  obtain ⟨b, ⟨u, hu, hb⟩, hlt⟩ := exists_lt_of_csInf_lt hne (show a < 2 * a by linarith)
  let X := matrixFromColumns u
  have hxlow : a ≤ columnNormSum X := by
    rw [← hb]
    exact csInf_le hbd ⟨u, hu, hb⟩
  have hxup : columnNormSum X < 2 * a := by rwa [← hb]
  have hxpos : 0 < columnNormSum X := ha.trans_le hxlow
  let r := P / columnNormSum X
  have hr : 0 < r := div_pos hP hxpos
  have hrX : r * columnNormSum X = P := div_mul_cancel₀ _ hxpos.ne'
  obtain ⟨Y, hY, hres⟩ := exists_norming_matrix_rows U V z u hu
  have hrcols (j : Fin m) : euclideanColumn (r • X) j ∈ euclideanSubmodule U := by
    change r • euclideanColumn X j ∈ euclideanSubmodule U
    exact (euclideanSubmodule U).smul_mem _ ((mem_euclideanSubmodule U _).mpr (u j).prop)
  have hrrows (i : Fin n) : euclideanRow (r • Y) i ∈ (euclideanSubmodule V)ᗮ := by
    change r • euclideanRow Y i ∈ (euclideanSubmodule V)ᗮ
    exact Submodule.smul_mem _ _ (hY i)
  have hrrows' (i : Fin n) :
      (∑ j : Fin m, |(r • X) (i,j) - (r • Y) (i,j)|) ≤ ∑ j : Fin m, |(r • X) (i,j)| := by
    change (∑ j : Fin m, |r * X (i,j) - r * Y (i,j)|) ≤ ∑ j : Fin m, |r * X (i,j)|
    simp only [← mul_sub, abs_mul, ← Finset.mul_sum, abs_of_pos hr]
    apply mul_le_mul_of_nonneg_left ((hres i).trans ?_) hr.le
    rw [← hu]
    exact matrixColumnLift_norm_row U V u i
  have hrabs : matrixAbsSum (r • X - r • Y) ≤ (n : ℝ) * m * η := by
    have hres' : matrixAbsSum (X - Y) ≤ B := Finset.sum_le_sum fun i _ => hres i
    have hb' : B ≤ η * S * columnNormSum X :=
      ((div_le_iff₀ (mul_pos hη₀ hS)).mp (hh.le.trans hxlow)).trans_eq (by ring)
    rw [← smul_sub, matrixAbsSum_smul, abs_of_pos hr]
    refine (mul_le_mul_of_nonneg_left (hres'.trans hb') hr.le).trans_eq ?_
    calc
      _ = η * S * (r * columnNormSum X) := by ring
      _ = _ := by rw [hrX]; dsimp [P]; rw [← hS2]; ring
  obtain ⟨A, hAcols, hArows, hAcost⟩ := exists_normalized_matrix_correction
    hn hm _ _ hκ hc hU hV hβ₀ hβ₁ hκβ hcβ hδ hγ hζ hsparse hη
    (r • X) (r • Y) hrcols hrrows (by rw [columnNormSum_smul, abs_of_pos hr, hrX]) hrrows' hrabs
  let X' := X - r⁻¹ • A
  have hX' (j : Fin m) : euclideanColumn X' j ∈ euclideanSubmodule U := by
    change euclideanColumn X j - r⁻¹ • euclideanColumn A j ∈ euclideanSubmodule U
    exact Submodule.sub_mem _ ((mem_euclideanSubmodule U _).mpr (u j).prop)
      (Submodule.smul_mem _ _ (hAcols j))
  let u' := matrixToColumns U X' hX'
  have huX' : matrixFromColumns u' = X' := matrixToColumns_matrixFromColumns U X' hX'
  have hu' : matrixColumnLift U V u' = z := by
    rw [← hu]
    apply matrixColumnLift_eq_of_row_difference
    rw [huX']
    have he : X' - matrixFromColumns u = -(r⁻¹ • A) := by
      change (X - r⁻¹ • A) - X = _
      abel
    rw [he]
    intro i
    change -(r⁻¹ • euclideanRow A i) ∈ (euclideanSubmodule V)ᗮ
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (hArows i))
  have hrescale : r • X' = r • X - A := by
    dsimp [X']
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hcost : columnNormSum X' ≤ (1 / 2 : ℝ) * columnNormSum X := by
    apply le_of_mul_le_mul_left _ hr
    rw [← abs_of_pos hr, ← columnNormSum_smul, hrescale]
    rw [abs_of_pos hr]
    calc
      _ ≤ (1 / 2 : ℝ) * P := hAcost.trans
        (mul_le_mul_of_nonneg_right hbudget hP.le)
      _ = _ := by rw [← hrX]; ring
  have hx' : columnNormSum X' ∈ costs := ⟨u', hu', congrArg columnNormSum huX'.symm⟩
  linarith [csInf_le hbd hx', hcost, hxup]

/-- The deterministic implication in the extension estimate. All constants
come from the two Kashin bounds and the deletion-uniform sparse estimate. -/
theorem acBlock_extension_of_deletionSparseLower
    (hn : 0 < n) (hm : 0 < m) (U : Submodule ℝ (Coordinates n)) (V : Submodule ℝ (Coordinates m))
    {κ c β δ γ ζ η : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hU : EuclideanKashin κ (euclideanSubmodule U)) (hV : EuclideanKashin c (euclideanSubmodule V)ᗮ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hκβ : Real.sqrt β ≤ κ / 2) (hcβ : Real.sqrt β ≤ c / 2)
    (hδ : 0 < δ) (hγ : 0 < γ) (hζ : 0 < ζ)
    (hsparse : DeletionSparseLower (euclideanSubmodule U) (euclideanSubmodule V)ᗮ β δ γ)
    (hη₀ : 0 < η) (hη : η ≤ β * ((1 - β) * δ * ζ))
    (hbudget : 2 / κ * ((1 + γ⁻¹) * ζ) + η / κ +
        Real.sqrt β * (2 / (κ * c) + (2 / κ) * (2 / c) * ((1 + γ⁻¹) * ζ + 2 / c)) ≤ 1 / 2) :
    ACBlock.extension U V η⁻¹ := by
  classical
  apply acBlock_extension_of_matrix_column_lifts U V (inv_nonneg.mpr hη₀.le)
  intro z ε hε
  let S := Real.sqrt (n : ℝ)
  have hS : 0 < S := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hS2 : S * S = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  let costs := {a : ℝ | ∃ u : Fin m → U, matrixColumnLift U V u = z ∧
    a = columnNormSum (matrixFromColumns u)}
  have hne : costs.Nonempty := by
    obtain ⟨u, hu⟩ := (matrixColumnLift_surjective U V) z
    exact ⟨_, u, hu, rfl⟩
  have ha : sInf costs ≤ (∑ i, ‖z.val i‖) / (η * S) :=
    columnCost_le_of_normed_table hn hm U V hκ hc hU hV hβ₀ hβ₁ hκβ hcβ hδ hγ hζ
      hsparse hη₀ hη hbudget z
  obtain ⟨b, ⟨u, hu, hb⟩, hcost⟩ := exists_lt_of_csInf_lt hne
    (ha.trans_lt (lt_add_of_pos_right _ (mul_pos hε hS)))
  refine ⟨u, hu, ?_⟩
  have hcoln : (∑ j, meanL1 (u j).val) ≤ columnNormSum (matrixFromColumns u) / S := by
    rw [columnNormSum, Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    have h := meanL1_le_sqrt_meanPair (u j).val
    change meanL1 (u j).val ≤ Real.sqrt (meanPair
      (euclideanColumn (matrixFromColumns u) j).ofLp (euclideanColumn (matrixFromColumns u) j).ofLp) at h
    rw [sqrt_meanPair_euclidean] at h
    exact h
  rw [← hb] at hcoln
  refine (hcoln.trans (div_le_div_of_nonneg_right hcost.le hS.le)).trans_eq ?_
  rw [add_div, mul_div_cancel_right₀ _ hS.ne', div_div, mul_assoc, hS2]
  ring

theorem exists_sparse_extension_budget {κ c β δ γ : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) (hβ : 0 < β) (hβ₁ : β < 1) (hδ : 0 < δ) (hγ : 0 < γ)
    (hsmall : Real.sqrt β * (2 / (κ * c) + (2 / κ) * (2 / c) * (2 / c)) ≤ 1 / 8) :
    ∃ ζ η : ℝ, 0 < ζ ∧ 0 < η ∧ η ≤ β * ((1 - β) * δ * ζ) ∧
      2 / κ * ((1 + γ⁻¹) * ζ) + η / κ +
        Real.sqrt β * (2 / (κ * c) + (2 / κ) * (2 / c) * ((1 + γ⁻¹) * ζ + 2 / c)) ≤ 1 / 2 := by
  let C := (2 / κ + Real.sqrt β * ((2 / κ) * (2 / c))) * (1 + γ⁻¹)
  have hC : 0 < C := by dsimp [C]; positivity
  let ζ := (1 / 8) / C
  have hζ : 0 < ζ := div_pos (by norm_num) hC
  have hζC : C * ζ = 1 / 8 := by dsimp [ζ]; rw [mul_div_cancel₀ _ hC.ne']
  let η := min (β * ((1 - β) * δ * ζ)) (κ / 8)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηκ : η / κ ≤ 1 / 8 := by
    apply (div_le_iff₀ hκ).mpr
    have h : η ≤ κ / 8 := min_le_right _ _
    exact h.trans_eq (by ring)
  refine ⟨ζ, η, hζ, hη, min_le_left _ _, ?_⟩
  calc
    _ = C * ζ + η / κ + Real.sqrt β * (2 / (κ * c) + (2 / κ) * (2 / c) * (2 / c)) := by
      dsimp [C]
      ring
    _ ≤ 1 / 8 + 1 / 8 + 1 / 8 := add_le_add (add_le_add hζC.le hηκ) hsmall
    _ ≤ _ := by norm_num

theorem uniform_acBlock_extension_of_deletionSparseLower {κ c β δ γ : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) (hβ : 0 < β) (hβ₁ : β < 1)
    (hκβ : Real.sqrt β ≤ κ / 2) (hcβ : Real.sqrt β ≤ c / 2)
    (hδ : 0 < δ) (hγ : 0 < γ)
    (hsmall : Real.sqrt β * (2 / (κ * c) + (2 / κ) * (2 / c) * (2 / c)) ≤ 1 / 8) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (n m : ℕ), 0 < n → 0 < m →
      ∀ (U : Submodule ℝ (Coordinates n)) (V : Submodule ℝ (Coordinates m)),
        EuclideanKashin κ (euclideanSubmodule U) →
        EuclideanKashin c (euclideanSubmodule V)ᗮ →
        DeletionSparseLower (euclideanSubmodule U) (euclideanSubmodule V)ᗮ β δ γ →
        ACBlock.extension U V M := by
  obtain ⟨ζ, η, hζ, hη₀, hη, hb⟩ := exists_sparse_extension_budget hκ hc hβ hβ₁ hδ hγ hsmall
  refine ⟨max 1 η⁻¹, le_max_left _ _, ?_⟩
  intro n m hn hm U V hU hV hgood T d hd hT
  obtain ⟨L, hL, hLnorm⟩ := acBlock_extension_of_deletionSparseLower hn hm U V hκ hc hU hV
    hβ.le hβ₁ hκβ hcβ hδ hγ hζ hgood hη₀ hη hb T d hd hT
  exact ⟨L, hL, fun z => (hLnorm z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hd) (meanL1_nonneg z))⟩

theorem deletionSparseLower_of_smaller_fraction {U : Submodule ℝ (Hilb ℝ n)}
    {V : Submodule ℝ (Hilb ℝ m)} {β₀ β δ γ : ℝ} (hβ : β ≤ β₀)
    (h : DeletionSparseLower U V β₀ δ γ) : DeletionSparseLower U V β δ γ := by
  intro s t hs ht A hA hrow hcol
  have hsc : (1 - β₀) * (n : ℝ) ≤ (1 - β) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hβ 1) (Nat.cast_nonneg n)
  have htc : (1 - β₀) * (m : ℝ) ≤ (1 - β) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hβ 1) (Nat.cast_nonneg m)
  exact h s t (hsc.trans hs) (htc.trans ht) A hA hrow hcol

/-- The retained-coordinate budget can always be reduced to meet the
deterministic correction bounds. -/
theorem exists_small_matrix_deletion_fraction {κ c β₀ : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) (hβ₀ : 0 < β₀) :
    ∃ β : ℝ, 0 < β ∧ β ≤ β₀ ∧ β < 1 ∧ Real.sqrt β ≤ κ / 2 ∧ Real.sqrt β ≤ c / 2 ∧
      Real.sqrt β * (2 / (κ * c) + (2 / κ) * (2 / c) * (2 / c)) ≤ 1 / 8 := by
  let C := 2 / (κ * c) + (2 / κ) * (2 / c) * (2 / c)
  have hC : 0 < C := by dsimp [C]; positivity
  let s := min (Real.sqrt β₀) (min (1 / 2) (min (κ / 2) (min (c / 2) ((1 / 8) / C))))
  have hs : 0 < s := by
    dsimp [s]
    exact lt_min (Real.sqrt_pos.mpr hβ₀) (lt_min (by norm_num)
      (lt_min (by positivity) (lt_min (by positivity) (div_pos (by norm_num) hC))))
  have h₁ : s ≤ Real.sqrt β₀ := min_le_left _ _
  have h₂ : s ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : s ≤ κ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₄ : s ≤ c / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have h₅ : s ≤ (1 / 8) / C := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨s ^ 2, sq_pos_of_pos hs, ?_, ?_, ?_, ?_, ?_⟩
  · exact (pow_le_pow_left₀ hs.le h₁ 2).trans_eq (Real.sq_sqrt hβ₀.le)
  · exact (pow_le_pow_left₀ hs.le h₂ 2).trans_lt (by norm_num)
  · simpa only [Real.sqrt_sq hs.le] using h₃
  · simpa only [Real.sqrt_sq hs.le] using h₄
  · rw [Real.sqrt_sq hs.le]
    exact (le_div_iff₀ hC).mp h₅

end ScalarPlusNuclear.Proofs

end

-- BlockMatrixExtension
noncomputable section

open scoped InnerProductSpace
open Filter MeasureTheory
open scoped Topology

namespace ScalarPlusNuclear.Proofs

private theorem euclidean_inner_eq_zero_iff {n : ℕ} (hn : 0 < n) (x y : Hilb ℝ n) :
    ⟪x, y⟫_ℝ = 0 ↔ meanPair x.ofLp y.ofLp = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    meanPair, div_eq_zero_iff, hn', or_false, mul_comm]

theorem euclideanBlock_V_orthogonal {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) : (euclideanSubmodule b.V)ᗮ = euclideanSubmodule b.R := by
  ext x
  rw [Submodule.mem_orthogonal, mem_euclideanSubmodule]
  constructor
  · intro hx
    apply block_mem_R_of_orthogonal_V b hb x.ofLp
    intro v hv
    let y : Hilb ℝ b.N := WithLp.toLp 2 v
    exact (euclidean_inner_eq_zero_iff b.positive y x).mp
      (hx y ((mem_euclideanSubmodule b.V y).mpr hv))
  · intro hx y hy
    exact (euclidean_inner_eq_zero_iff b.positive y x).mpr
      (block_orthogonal_V_R b hb ((mem_euclideanSubmodule b.V y).mp hy) hx)

theorem euclideanBlock_R_orthogonal {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) : (euclideanSubmodule b.R)ᗮ = euclideanSubmodule b.V := by
  rw [← euclideanBlock_V_orthogonal b hb, Submodule.orthogonal_orthogonal]

theorem euclideanBlock_Kashin {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : BlockInvariant κ b) : EuclideanKashin κ (euclideanSubmodule b.V) ∧
      EuclideanKashin κ (euclideanSubmodule b.S) ∧ EuclideanKashin κ (euclideanSubmodule b.R) :=
  ⟨fun x hx => hb.1.2.2.2.2.2 x.ofLp (Or.inl ((mem_euclideanSubmodule b.V x).mp hx)),
    fun x hx => hb.1.2.2.2.2.2 x.ofLp (Or.inr ((mem_euclideanSubmodule b.S x).mp hx)),
    fun x hx => hb.2 x.ofLp ((mem_euclideanSubmodule b.R x).mp hx)⟩

/-- The same deterministic constant gives both extension directions for the block recursion. -/
theorem uniform_block_extensions_of_deletionSparseLower {κ β δ γ : ℝ}
    (hκ : 0 < κ) (hβ : 0 < β) (hβ₁ : β < 1) (hκβ : Real.sqrt β ≤ κ / 2)
    (hδ : 0 < δ) (hγ : 0 < γ)
    (hsmall : Real.sqrt β * (2 / (κ * κ) + (2 / κ) * (2 / κ) * (2 / κ)) ≤ 1 / 8) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {d e : ℕ} (b : ACBlock d) (a : ACBlock e),
      BlockInvariant κ b → BlockInvariant κ a →
      DeletionSparseLower (euclideanSubmodule b.S) (euclideanSubmodule a.V) β δ γ →
      DeletionSparseLower (euclideanSubmodule b.V) (euclideanSubmodule a.R) β δ γ →
      ACBlock.extension b.S a.R M ∧ ACBlock.extension b.V a.V M := by
  obtain ⟨M, hM, h⟩ := uniform_acBlock_extension_of_deletionSparseLower
    hκ hκ hβ hβ₁ hκβ hκβ hδ hγ hsmall
  refine ⟨M, hM, ?_⟩
  intro d e b a hb ha hSR hVV
  obtain ⟨hbV, hbS, _⟩ := euclideanBlock_Kashin b hb
  obtain ⟨haV, _, haR⟩ := euclideanBlock_Kashin a ha
  rw [← euclideanBlock_R_orthogonal a ha.1] at haV hSR
  rw [← euclideanBlock_V_orthogonal a ha.1] at haR hVV
  exact ⟨h b.N a.N b.positive a.positive b.S a.R hbS haV hSR,
    h b.N a.N b.positive a.positive b.V a.V hbV haR hVV⟩

/-- The extension conditions hold on a sample satisfying the block properties
and the sparse estimates for each earlier block. -/
theorem exists_block_of_sparse_failure_probabilities {κ M β δ γ : ℝ} {past : List ℕ}
    (hExt : ∀ {d e : ℕ} (b : ACBlock d) (a : ACBlock e),
      BlockInvariant κ b → BlockInvariant κ a →
      DeletionSparseLower (euclideanSubmodule b.S) (euclideanSubmodule a.V) β δ γ →
      DeletionSparseLower (euclideanSubmodule b.V) (euclideanSubmodule a.R) β δ γ →
      ACBlock.extension b.S a.R M ∧ ACBlock.extension b.V a.V M)
    (previous : ∀ i : Fin past.length, ACBlock past[i.val])
    (hPrevious : ∀ i, BlockInvariant κ (previous i)) {d : ℕ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (block : ∀ n, Ω n → ACBlock d)
    (hK : Tendsto (fun n => μ n {ω | ¬ BlockInvariant κ (block n ω)}) atTop (𝓝 0))
    (hSR : ∀ i, Tendsto (fun n => μ n {ω | ¬ DeletionSparseLower
      (euclideanSubmodule (block n ω).S) (euclideanSubmodule (previous i).V) β δ γ}) atTop (𝓝 0))
    (hVV : ∀ i, Tendsto (fun n => μ n {ω | ¬ DeletionSparseLower
      (euclideanSubmodule (block n ω).V) (euclideanSubmodule (previous i).R) β δ γ}) atTop (𝓝 0)) :
    ∃ b : ACBlock d, BlockInvariant κ b ∧
      (∀ i, ACBlock.extension b.S (previous i).R M ∧
        ACBlock.extension b.V (previous i).V M) := by
  let good (n : ℕ) (i : (Fin past.length ⊕ Fin past.length) ⊕ Unit) (ω : Ω n) : Prop :=
    match i with
    | .inl (.inl j) => DeletionSparseLower
        (euclideanSubmodule (block n ω).S) (euclideanSubmodule (previous j).V) β δ γ
    | .inl (.inr j) => DeletionSparseLower
        (euclideanSubmodule (block n ω).V) (euclideanSubmodule (previous j).R) β δ γ
    | .inr _ => BlockInvariant κ (block n ω)
  have hGood (i : (Fin past.length ⊕ Fin past.length) ⊕ Unit) :
      Tendsto (fun n => μ n {ω | ¬ good n i ω}) atTop (𝓝 0) := by
    rcases i with (i | i) | _
    · exact hSR i
    · exact hVV i
    · exact hK
  obtain ⟨n, ω, hω⟩ := (eventually_exists_of_finite_failures μ good hGood).exists
  refine ⟨block n ω, hω (.inr ()), ?_⟩
  intro i
  exact hExt _ _ (hω (.inr ())) (hPrevious i) (hω (.inl (.inl i))) (hω (.inl (.inr i)))

end ScalarPlusNuclear.Proofs

end

-- BlockSparseSampling
noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace ScalarPlusNuclear.Proofs

theorem tendsto_measure_bad_deletionSparseLower_of_sparseColumnProjectionUpper
    {m : ℕ} (hm : 0 < m) (W : Submodule ℝ (Hilb ℝ m))
    {c β δ γ α ξ σ : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hδ₀ : 0 ≤ δ)
    (hβ : Real.sqrt β ≤ c / 2) (hδ : Real.sqrt δ ≤ c / 4) (hσ : δ + β ≤ σ)
    (hα : α ≤ 1) (hξ : ξ ≤ 1 - α) (hγ₀ : 0 ≤ γ)
    (hγ : γ ^ 2 ≤ (1 - α) * (c / 8) ^ 2 - ξ) (hW : EuclideanKashin c W)
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {dim : ∀ n, Ω n → ℕ}
    (μ : ∀ n, Measure (Ω n)) (V : ∀ n ω, Submodule ℝ (Hilb ℝ (dim n ω)))
    (hUpper : ∀ t : Finset (Fin m), Tendsto (fun n => μ n {ω |
      ¬ SparseColumnProjectionUpper (V n ω) (maskedSubmodule t W)ᗮ σ α ξ}) atTop (𝓝 0)) :
    Tendsto (fun n => μ n {ω | ¬ DeletionSparseLower (V n ω) W β δ γ}) atTop (𝓝 0) := by
  classical
  let bad (n : ℕ) (t : Finset (Fin m)) : Set (Ω n) := {ω |
    ¬ SparseColumnProjectionUpper (V n ω) (maskedSubmodule t W)ᗮ σ α ξ}
  have hsum : Tendsto (fun n => ∑ t, μ n (bad n t)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun t _ => hUpper t)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) ?_
  intro n
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le (μ n) (bad n))
  intro ω hω
  by_contra hOutside
  have hAll (t : Finset (Fin m)) :
      SparseColumnProjectionUpper (V n ω) (maskedSubmodule t W)ᗮ σ α ξ := by
    by_contra ht
    exact hOutside (Set.mem_iUnion.mpr ⟨t, ht⟩)
  exact hω (deletionSparseLower_of_sparseColumnProjectionUpper hm _ W hc hc₁ hδ₀
    hβ hδ hσ hα hξ hγ₀ hγ hW (fun t _ => hAll t))

/-- One choice of deletion, sparsity and extension constants from a
full-space sparsity threshold and the block Kashin constant. -/
theorem exists_sparse_block_thresholds {κ σ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hσ : 0 < σ) :
    ∃ β δ γ M : ℝ, 0 < β ∧ 0 < δ ∧ 0 < γ ∧ 1 ≤ M ∧ δ + β ≤ σ ∧
      Real.sqrt β ≤ κ / 2 ∧ Real.sqrt δ ≤ κ / 4 ∧
      (κ / 8) ^ 2 / 6 ≤ 1 - (2 / 3 : ℝ) ∧
      γ ^ 2 ≤ (1 - (2 / 3 : ℝ)) * (κ / 8) ^ 2 - (κ / 8) ^ 2 / 6 ∧
      (∀ {d e : ℕ} (b : ACBlock d) (a : ACBlock e),
        BlockInvariant κ b → BlockInvariant κ a →
        DeletionSparseLower (euclideanSubmodule b.S) (euclideanSubmodule a.V) β δ γ →
        DeletionSparseLower (euclideanSubmodule b.V) (euclideanSubmodule a.R) β δ γ →
        ACBlock.extension b.S a.R M ∧ ACBlock.extension b.V a.V M) := by
  obtain ⟨β, hβ, hβσ, hβ₁, hβκ, _, hbudget⟩ :=
    exists_small_matrix_deletion_fraction hκ hκ (half_pos hσ)
  let δ := min (σ / 2) ((κ / 4) ^ 2)
  let ξ := (κ / 8) ^ 2 / 6
  let γ := Real.sqrt ξ
  have hδ : 0 < δ := lt_min (half_pos hσ) (sq_pos_of_pos (by positivity))
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hγ : 0 < γ := Real.sqrt_pos.mpr hξ
  have hγsq : γ ^ 2 = ξ := Real.sq_sqrt hξ.le
  have hδσ : δ + β ≤ σ := by
    linarith [min_le_left (σ / 2) ((κ / 4) ^ 2)]
  have hδκ : Real.sqrt δ ≤ κ / 4 := by
    exact (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
  have hξ₁ : ξ ≤ 1 - (2 / 3 : ℝ) := by
    have hk : (κ / 8) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    dsimp [ξ]
    linarith
  have hγ₁ : γ ^ 2 ≤ (1 - (2 / 3 : ℝ)) * (κ / 8) ^ 2 - ξ := by
    unfold ξ at hγsq ⊢
    rw [hγsq]
    exact le_of_eq (by ring)
  obtain ⟨M, hM, h⟩ := uniform_block_extensions_of_deletionSparseLower
    hκ hβ hβ₁ hβκ hδ hγ hbudget
  exact ⟨β, δ, γ, M, hβ, hδ, hγ, hM, hδσ, hβκ, hδκ, hξ₁, hγ₁, h⟩


end ScalarPlusNuclear.Proofs

end

-- OrthogonalSynthesis
noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- The map taking Euclidean coordinates to their linear combination of the vectors. -/
def orthogonalSynthesis (v : ι → H) : EuclideanSpace ℝ ι →L[ℝ] H :=
  ∑ i, (EuclideanSpace.proj i).smulRight (v i)

@[simp] theorem orthogonalSynthesis_apply (v : ι → H) (z : EuclideanSpace ℝ ι) :
    orthogonalSynthesis v z = ∑ i, z i • v i := by
  simp [orthogonalSynthesis]

theorem orthogonalSynthesis_norm_sq (v : ι → H)
    (hv : Pairwise (fun i j => ⟪v i, v j⟫_ℝ = 0)) (z : EuclideanSpace ℝ ι) :
    ‖orthogonalSynthesis v z‖ ^ 2 = ∑ i, (z i) ^ 2 * ‖v i‖ ^ 2 := by
  classical
  rw [orthogonalSynthesis_apply, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      pow_two (z i), mul_assoc]
  · intro j _ hji
    simp only [real_inner_smul_left, real_inner_smul_right, hv hji.symm, mul_zero]
  · simp

theorem orthogonalSynthesis_norm_le (v : ι → H) (hv : Pairwise (fun i j => ⟪v i, v j⟫_ℝ = 0))
    (hnorm : ∀ i, ‖v i‖ ≤ 1) : ‖orthogonalSynthesis v‖ ≤ 1 := by
  refine (orthogonalSynthesis v).opNorm_le_bound zero_le_one fun z => ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    orthogonalSynthesis_norm_sq v hv, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  have hvi : ‖v i‖ ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (hnorm i)
  simpa only [one_pow, mul_one] using mul_le_mul_of_nonneg_left hvi (sq_nonneg (z i))

end ScalarPlusNuclear.Proofs

end

-- OrthonormalACBlock
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal
namespace ScalarPlusNuclear.Proofs

variable {ι : Type} [Fintype ι] {N d : ℕ}

def hilbertCoordinates (N : ℕ) : Hilb ℝ N ≃ₗ[ℝ] Coordinates N :=
  WithLp.linearEquiv 2 ℝ (Coordinates N)

theorem meanPair_hilbertCoordinates (x y : Hilb ℝ N) :
    meanPair (hilbertCoordinates N x) (hilbertCoordinates N y) =
      ⟪x, y⟫_ℝ / (N : ℝ) := by
  rw [PiLp.inner_apply]
  simp [meanPair, hilbertCoordinates, RCLike.inner_apply, mul_comm]

theorem sqrt_meanPair_hilbertCoordinates (x : Hilb ℝ N) :
    Real.sqrt (meanPair (hilbertCoordinates N x) (hilbertCoordinates N x)) =
      ‖x‖ / Real.sqrt (N : ℝ) := by
  rw [meanPair_hilbertCoordinates, real_inner_self_eq_norm_sq, Real.sqrt_div (sq_nonneg ‖x‖),
    Real.sqrt_sq (norm_nonneg x)]

theorem meanL1_hilbertCoordinates (x : Hilb ℝ N) :
    meanL1 (hilbertCoordinates N x) = (∑ i, |x i|) / (N : ℝ) := rfl

theorem kashin_hilbertCoordinates_iff (U : Submodule ℝ (Hilb ℝ N)) (κ : ℝ) :
    (∀ z ∈ U.map (hilbertCoordinates N).toLinearMap,
      κ * Real.sqrt (meanPair z z) ≤ meanL1 z) ↔
      ∀ x ∈ U, κ * (‖x‖ / Real.sqrt (N : ℝ)) ≤ (∑ i, |x i|) / (N : ℝ) := by
  constructor
  · intro h x hx
    have h' := h (hilbertCoordinates N x) (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
    simpa only [sqrt_meanPair_hilbertCoordinates, meanL1_hilbertCoordinates] using h'
  · rintro h _ ⟨x, hx, rfl⟩
    change κ * Real.sqrt (meanPair (hilbertCoordinates N x) (hilbertCoordinates N x)) ≤
      meanL1 (hilbertCoordinates N x)
    rw [sqrt_meanPair_hilbertCoordinates, meanL1_hilbertCoordinates]
    exact h x hx

def orthoBasisPart (b : OrthonormalBasis ι ℝ (Hilb ℝ N)) (s : Set ι) :
    Submodule ℝ (Hilb ℝ N) :=
  Submodule.span ℝ (b '' s)

private theorem orthoBasisPart_isOrtho (b : OrthonormalBasis ι ℝ (Hilb ℝ N))
    {s t : Set ι} (h : Disjoint s t) : Submodule.IsOrtho (orthoBasisPart b s) (orthoBasisPart b t) := by
  apply Submodule.isOrtho_span.mpr
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  apply b.orthonormal.inner_eq_zero
  intro hij
  subst j
  exact Set.disjoint_left.mp h hi hj

private theorem orthoBasisPart_cover (b : OrthonormalBasis ι ℝ (Hilb ℝ N))
    {s t q : Set ι} (h : ∀ i, i ∈ s ∨ i ∈ t ∨ i ∈ q) :
    orthoBasisPart b s ⊔ orthoBasisPart b t ⊔ orthoBasisPart b q = ⊤ := by
  apply top_unique
  rw [← b.toBasis.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rcases h i with hi | hi | hi
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨i, hi, rfl⟩))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨i, hi, rfl⟩))
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, hi, rfl⟩)

private theorem meanOrthogonal_map_hilbertCoordinates {U V : Submodule ℝ (Hilb ℝ N)}
    (h : Submodule.IsOrtho U V) :
    ACBlock.orthogonal (U.map (hilbertCoordinates N).toLinearMap)
      (V.map (hilbertCoordinates N).toLinearMap) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  change meanPair (hilbertCoordinates N x) (hilbertCoordinates N y) = 0
  rw [meanPair_hilbertCoordinates, h.inner_eq hx hy, zero_div]

private theorem orthogonalSynthesis_unitVec (v : Fin d → Hilb ℝ N) (i : Fin d) :
    orthogonalSynthesis v (unitVec ℝ i) = v i := by
  classical
  rw [orthogonalSynthesis_apply, Finset.sum_eq_single i]
  · simp [unitVec]
  · intro j _ hij
    simp [unitVec, EuclideanSpace.single, hij]
  · simp

private theorem orthogonalSynthesis_range (v : Fin d → Hilb ℝ N) :
    LinearMap.range (orthogonalSynthesis v).toLinearMap = Submodule.span ℝ (Set.range v) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change orthogonalSynthesis v x ∈ _
    rw [orthogonalSynthesis_apply]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨unitVec ℝ i, orthogonalSynthesis_unitVec v i⟩

def orthonormalFrameMap (v : Fin d → Hilb ℝ N) (hv : Orthonormal ℝ v) :
    Hilb ℝ d →ₗᵢ[ℝ] Hilb ℝ N where
  toLinearMap := (orthogonalSynthesis v).toLinearMap
  norm_map' x := by
    change ‖orthogonalSynthesis v x‖ = ‖x‖
    have hs : ‖orthogonalSynthesis v x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [orthogonalSynthesis_norm_sq _ (fun _ _ hij => hv.inner_eq_zero hij),
        EuclideanSpace.real_norm_sq_eq]
      simp [hv.norm_eq_one]
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hs

theorem orthonormalFrameMap_range (v : Fin d → Hilb ℝ N) (hv : Orthonormal ℝ v) :
    LinearMap.range (orthonormalFrameMap v hv).toLinearMap = Submodule.span ℝ (Set.range v) :=
  orthogonalSynthesis_range v

def middleBasisFrame (b : OrthonormalBasis ι ℝ (Hilb ℝ N)) (e : Fin d ↪ ι) :
    Hilb ℝ d →ₗᵢ[ℝ] Hilb ℝ N :=
  orthonormalFrameMap (b ∘ e) (b.orthonormal.comp e e.injective)

theorem middleBasisFrame_range (b : OrthonormalBasis ι ℝ (Hilb ℝ N)) (e : Fin d ↪ ι) :
    LinearMap.range (middleBasisFrame b e).toLinearMap = orthoBasisPart b (Set.range e) := by
  change LinearMap.range (orthogonalSynthesis (b ∘ e)).toLinearMap = _
  rw [orthogonalSynthesis_range, Set.range_comp]
  rfl

/-- Two Hilbert isometries onto the same range differ by a surjective isometry
of their common domain. -/
theorem exists_rightIsometry_of_range_eq (f g : Hilb ℝ d →ₗᵢ[ℝ] Hilb ℝ N)
    (h : LinearMap.range f.toLinearMap = LinearMap.range g.toLinearMap) :
    ∃ u : Hilb ℝ d ≃ₗᵢ[ℝ] Hilb ℝ d, ∀ x, g (u x) = f x := by
  let e := LinearIsometryEquiv.ofEq _ _ h
  refine ⟨f.equivRange.trans (e.trans g.equivRange.symm), fun x => ?_⟩
  change g (g.equivRange.symm (e (f.equivRange x))) = f x
  rw [← LinearIsometry.equivRange_apply_coe g, LinearIsometryEquiv.apply_symm_apply]
  exact LinearIsometryEquiv.coe_ofEq_apply h (f.equivRange x)

def blockOfOrthonormalBasis (hN : 0 < N) (b : OrthonormalBasis ι ℝ (Hilb ℝ N))
    (s t : Set ι) (e : Fin d ↪ ι) : ACBlock d where
  N := N
  positive := hN
  W := (orthoBasisPart b s).map (hilbertCoordinates N).toLinearMap
  R := (orthoBasisPart b t).map (hilbertCoordinates N).toLinearMap
  I := (hilbertCoordinates N).toLinearMap.comp
    (Real.sqrt (N : ℝ) • (middleBasisFrame b e).toLinearMap)

theorem blockOfOrthonormalBasis_middle (hN : 0 < N) (b : OrthonormalBasis ι ℝ (Hilb ℝ N))
    (s t : Set ι) (e : Fin d ↪ ι) :
    (blockOfOrthonormalBasis hN b s t e).H =
      (orthoBasisPart b (Set.range e)).map (hilbertCoordinates N).toLinearMap := by
  change LinearMap.range ((hilbertCoordinates N).toLinearMap.comp
    (Real.sqrt (N : ℝ) • (middleBasisFrame b e).toLinearMap)) = _
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [LinearMap.range_comp, LinearMap.range_smul _ _ (Real.sqrt_pos.mpr hn).ne',
    middleBasisFrame_range]

theorem blockOfOrthonormalBasis_V (hN : 0 < N)
    (b : OrthonormalBasis ι ℝ (Hilb ℝ N)) (s t : Set ι) (e : Fin d ↪ ι) :
    (blockOfOrthonormalBasis hN b s t e).V =
      (orthoBasisPart b (s ∪ Set.range e)).map (hilbertCoordinates N).toLinearMap := by
  unfold ACBlock.V
  rw [blockOfOrthonormalBasis_middle]
  change (orthoBasisPart b s).map (hilbertCoordinates N).toLinearMap ⊔
      (orthoBasisPart b (Set.range e)).map (hilbertCoordinates N).toLinearMap = _
  rw [← Submodule.map_sup]
  simp only [orthoBasisPart, Set.image_union, Submodule.span_union]

theorem blockOfOrthonormalBasis_S (hN : 0 < N)
    (b : OrthonormalBasis ι ℝ (Hilb ℝ N)) (s t : Set ι) (e : Fin d ↪ ι) :
    (blockOfOrthonormalBasis hN b s t e).S =
      (orthoBasisPart b (Set.range e ∪ t)).map (hilbertCoordinates N).toLinearMap := by
  unfold ACBlock.S
  rw [blockOfOrthonormalBasis_middle]
  change (orthoBasisPart b (Set.range e)).map (hilbertCoordinates N).toLinearMap ⊔
      (orthoBasisPart b t).map (hilbertCoordinates N).toLinearMap = _
  rw [← Submodule.map_sup]
  simp only [orthoBasisPart, Set.image_union, Submodule.span_union]

theorem blockOfOrthonormalBasis_meanPair (hN : 0 < N)
    (b : OrthonormalBasis ι ℝ (Hilb ℝ N)) (s t : Set ι) (e : Fin d ↪ ι)
    (x : Hilb ℝ d) :
    meanPair ((blockOfOrthonormalBasis hN b s t e).I x)
      ((blockOfOrthonormalBasis hN b s t e).I x) = ‖x‖ ^ 2 := by
  let y := middleBasisFrame b e x
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  change meanPair (hilbertCoordinates N (Real.sqrt (N : ℝ) • y))
    (hilbertCoordinates N (Real.sqrt (N : ℝ) • y)) = _
  rw [meanPair_hilbertCoordinates, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    ← pow_two, Real.sq_sqrt hn.le, real_inner_self_eq_norm_sq,
    show ‖y‖ = ‖x‖ from (middleBasisFrame b e).norm_map x]
  field_simp

theorem blockOfOrthonormalBasis_invariant (hN : 0 < N)
    (b : OrthonormalBasis ι ℝ (Hilb ℝ N)) (s t : Set ι) (e : Fin d ↪ ι)
    (hs : Disjoint s (Set.range e)) (ht : Disjoint (Set.range e) t) (hst : Disjoint s t)
    (hcover : ∀ i, i ∈ s ∨ i ∈ Set.range e ∨ i ∈ t) {κ : ℝ}
    (hV : ∀ z ∈ (blockOfOrthonormalBasis hN b s t e).V,
      κ * Real.sqrt (meanPair z z) ≤ meanL1 z)
    (hS : ∀ z ∈ (blockOfOrthonormalBasis hN b s t e).S,
      κ * Real.sqrt (meanPair z z) ≤ meanL1 z)
    (hR : ∀ z ∈ (blockOfOrthonormalBasis hN b s t e).R,
      κ * Real.sqrt (meanPair z z) ≤ meanL1 z) :
    BlockInvariant κ (blockOfOrthonormalBasis hN b s t e) := by
  let A := blockOfOrthonormalBasis hN b s t e
  have hW : A.W = (orthoBasisPart b s).map (hilbertCoordinates N).toLinearMap := rfl
  have hH := blockOfOrthonormalBasis_middle hN b s t e
  have hR' : A.R = (orthoBasisPart b t).map (hilbertCoordinates N).toLinearMap := rfl
  change BlockInvariant κ A
  refine ⟨⟨blockOfOrthonormalBasis_meanPair hN b s t e, ?_, ?_, ?_, ?_, ?_⟩, hR⟩
  · change (A.W ⊔ A.H) ⊔ A.R = ⊤
    rw [hW, hR', show A.H = _ from hH]
    change ((orthoBasisPart b s).map (hilbertCoordinates N).toLinearMap ⊔
        (orthoBasisPart b (Set.range e)).map (hilbertCoordinates N).toLinearMap) ⊔
        (orthoBasisPart b t).map (hilbertCoordinates N).toLinearMap = ⊤
    rw [← Submodule.map_sup, ← Submodule.map_sup, orthoBasisPart_cover b hcover, Submodule.map_top,
      LinearMap.range_eq_top.mpr (hilbertCoordinates N).surjective]
  · exact hW.symm ▸ hH.symm ▸ meanOrthogonal_map_hilbertCoordinates (orthoBasisPart_isOrtho b hs)
  · exact hH.symm ▸ hR'.symm ▸ meanOrthogonal_map_hilbertCoordinates (orthoBasisPart_isOrtho b ht)
  · exact hW.symm ▸ hR'.symm ▸ meanOrthogonal_map_hilbertCoordinates (orthoBasisPart_isOrtho b hst)
  · rintro z (hz | hz)
    · exact hV z hz
    · exact hS z hz

end ScalarPlusNuclear.Proofs

end

-- OrthogonalHaar
noncomputable section

open Set MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix

namespace ScalarPlusNuclear.Proofs

/-- Square orthogonal matrices in the topology of their entries. -/
abbrev OrthogonalFrame (n : ℕ) := unitary (Matrix (Fin n) (Fin n) ℝ)

private theorem orthogonalFrame_isCompact (n : ℕ) :
    IsCompact (↑(unitary (Matrix (Fin n) (Fin n) ℝ)) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  let C : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {O | ∀ i j, O i j ∈ Icc (-1 : ℝ) 1}
  have hC : IsCompact C := by
    exact isCompact_pi_infinite (s := fun _ : Fin n => {v : Fin n → ℝ | ∀ j, v j ∈ Icc (-1) 1})
      fun _ => isCompact_pi_infinite (s := fun _ : Fin n => Icc (-1 : ℝ) 1) fun _ => isCompact_Icc
  refine hC.of_isClosed_subset isClosed_unitary ?_
  intro O hO i j
  exact abs_le.mp (by
    simpa only [Real.norm_eq_abs] using entry_norm_bound_of_unitary hO i j)

instance orthogonalFrame_compactSpace (n : ℕ) : CompactSpace (OrthogonalFrame n) :=
  isCompact_iff_compactSpace.mp (orthogonalFrame_isCompact n)

instance orthogonalFrame_measurableSpace (n : ℕ) : MeasurableSpace (OrthogonalFrame n) :=
  borel _

instance orthogonalFrame_borelSpace (n : ℕ) : BorelSpace (OrthogonalFrame n) := ⟨rfl⟩

private def framePositiveCompact (n : ℕ) : PositiveCompacts (OrthogonalFrame n) :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

/-- Haar probability measure of the full orthogonal frame. -/
def orthogonalHaar (n : ℕ) : Measure (OrthogonalFrame n) :=
  Measure.haarMeasure (framePositiveCompact n)

instance orthogonalHaar_probability (n : ℕ) : IsProbabilityMeasure (orthogonalHaar n) :=
  ⟨haarMeasure_self (K₀ := framePositiveCompact n)⟩

instance orthogonalHaar_haar (n : ℕ) : IsHaarMeasure (orthogonalHaar n) :=
  inferInstanceAs (IsHaarMeasure (Measure.haarMeasure (framePositiveCompact n)))

instance orthogonalHaar_rightInvariant (n : ℕ) : IsMulRightInvariant (orthogonalHaar n) := by
  constructor
  intro u
  let ν := (orthogonalHaar n).map (· * u)
  have : IsProbabilityMeasure ν := ⟨by
    dsimp [ν]
    rw [Measure.map_apply (measurable_mul_const u) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsHaarMeasure ν := isHaarMeasure_map_mul_right (orthogonalHaar n) u
  exact isHaarMeasure_eq_of_isProbabilityMeasure ν (orthogonalHaar n)

theorem orthogonalHaar_mul_left {n : ℕ} (u : OrthogonalFrame n) :
    MeasurePreserving (u * ·) (orthogonalHaar n) (orthogonalHaar n) :=
  measurePreserving_mul_left _ u

theorem orthogonalHaar_mul_right {n : ℕ} (u : OrthogonalFrame n) :
    MeasurePreserving (· * u) (orthogonalHaar n) (orthogonalHaar n) :=
  measurePreserving_mul_right _ u

/-- The Euclidean action of an orthogonal matrix. -/
def orthogonalFrameAction {n : ℕ} : OrthogonalFrame n ≃* (Hilb ℝ n ≃ₗᵢ[ℝ] Hilb ℝ n) :=
  let f := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  let f' : Matrix (Fin n) (Fin n) ℝ ≃⋆* (Hilb ℝ n →L[ℝ] Hilb ℝ n) :=
    { f.toMulEquiv with map_star' := map_star f }
  (Unitary.mapEquiv f').toMulEquiv.trans Unitary.linearIsometryEquiv

/-- The basis obtained by applying an orthogonal matrix to the coordinate basis. -/
def orthogonalFrameBasis {n : ℕ} (u : OrthogonalFrame n) : OrthonormalBasis (Fin n) ℝ (Hilb ℝ n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).map (orthogonalFrameAction u)

end ScalarPlusNuclear.Proofs

end

-- HaarOrbitLaw
noncomputable section

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace ScalarPlusNuclear.Proofs

/-- An invariant probability supported on a single orbit is the orbit law of
right-invariant Haar probability. Orbit representatives need no measurable choice. -/
theorem invariant_probability_eq_orbit_law {G X : Type*}
    [Group G] [MeasurableSpace G] [MeasurableSpace X] [MeasurableMul G]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsMulRightInvariant μ]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (act : G → X → X) (ha : Measurable (Function.uncurry act))
    (hact : ∀ g h x, act g (act h x) = act (g * h) x) (x₀ : X)
    (hν : ∀ g, ν.map (act g) = ν)
    (horbit : ∀ᵐ x ∂ν, ∃ g, act g x₀ = x) :
    ν = μ.map (fun g => act g x₀) := by
  ext s hs
  let χ : X → ℝ≥0∞ := s.indicator (fun _ => 1)
  have hχ : Measurable χ := measurable_const.indicator hs
  have hbase : Measurable (fun g => act g x₀) := ha.of_uncurry_right
  have hIν (g : G) : (∫⁻ x, χ (act g x) ∂ν) = ∫⁻ x, χ x ∂ν := by
    rw [← lintegral_map hχ ha.of_uncurry_left, hν]
  have hIμ : ∀ᵐ x ∂ν, (∫⁻ g, χ (act g x) ∂μ) = ∫⁻ g, χ (act g x₀) ∂μ := by
    filter_upwards [horbit] with x hx
    obtain ⟨g₀, rfl⟩ := hx
    simp_rw [hact]
    let f : G → ℝ≥0∞ := fun g => χ (act g x₀)
    change (∫⁻ g, f (g * g₀) ∂μ) = ∫⁻ g, f g ∂μ
    have he := lintegral_map (μ := μ) (hχ.comp hbase) (measurable_mul_const g₀)
    rw [map_mul_right_eq_self μ g₀] at he
    exact he.symm
  calc
    ν s = ∫⁻ x, χ x ∂ν := by simp [χ, hs]
    _ = ∫⁻ g, ∫⁻ x, χ (act g x) ∂ν ∂μ := by simp only [hIν, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ x, ∫⁻ g, χ (act g x) ∂μ ∂ν := lintegral_lintegral_swap (hχ.comp ha).aemeasurable
    _ = ∫⁻ g, χ (act g x₀) ∂μ := by
      rw [lintegral_congr_ae hIμ, lintegral_const, measure_univ, mul_one]
    _ = μ.map (fun g => act g x₀) s := by rw [← lintegral_map hχ hbase]; simp [χ, hs]

end ScalarPlusNuclear.Proofs

end

-- MeasurableGramSchmidt
noncomputable section

open Set MeasureTheory InnerProductSpace
open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

private theorem gramSchmidt_formula {n d : ℕ} (f : Fin d → Hilb ℝ n) (i : Fin d) :
    gramSchmidt ℝ f i = f i - ∑ j ∈ Finset.Iio i,
      (⟪gramSchmidt ℝ f j, f i⟫_ℝ / ‖gramSchmidt ℝ f j‖ ^ 2) • gramSchmidt ℝ f j :=
  eq_sub_iff_add_eq.mpr (gramSchmidt_def'' ℝ f i).symm

theorem measurable_gramSchmidt_coord {n d : ℕ} (i : Fin d) :
    Measurable (fun f : Fin d → Hilb ℝ n => gramSchmidt ℝ f i) := by
  induction i using WellFounded.induction (wellFounded_lt (α := Fin d)) with
  | h i ih =>
    have heq : (fun f : Fin d → Hilb ℝ n => gramSchmidt ℝ f i) = fun f =>
        f i - ∑ j ∈ Finset.Iio i,
          (⟪gramSchmidt ℝ f j, f i⟫_ℝ / ‖gramSchmidt ℝ f j‖ ^ 2) • gramSchmidt ℝ f j :=
      funext fun f => gramSchmidt_formula f i
    rw [heq]
    refine (measurable_pi_apply i).sub (Finset.measurable_sum _ fun j hj => ?_)
    have h := ih j (Finset.mem_Iio.mp hj)
    exact ((h.inner (measurable_pi_apply i)).div (h.norm.pow_const 2)).smul h

theorem measurable_gramSchmidtNormed {n d : ℕ} :
    Measurable (fun f : Fin d → Hilb ℝ n => gramSchmidtNormed ℝ f) := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact ((measurable_gramSchmidt_coord i).norm.inv).smul (measurable_gramSchmidt_coord i)

theorem gramSchmidt_comp_isometry {n d : ℕ} (U : Hilb ℝ n ≃ₗᵢ[ℝ] Hilb ℝ n)
    (f : Fin d → Hilb ℝ n) (i : Fin d) :
    gramSchmidt ℝ (U ∘ f) i = U (gramSchmidt ℝ f i) := by
  induction i using WellFounded.induction (wellFounded_lt (α := Fin d)) with
  | h i ih =>
    rw [gramSchmidt_formula (U ∘ f) i, gramSchmidt_formula f i, map_sub, map_sum]
    apply congrArg (U (f i) - ·)
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ih j (Finset.mem_Iio.mp hj), Function.comp_apply, U.inner_map_map, U.norm_map, map_smul]

theorem gramSchmidtNormed_comp_isometry {n d : ℕ} (U : Hilb ℝ n ≃ₗᵢ[ℝ] Hilb ℝ n)
    (f : Fin d → Hilb ℝ n) : gramSchmidtNormed ℝ (U ∘ f) = U ∘ gramSchmidtNormed ℝ f := by
  funext i
  simp [gramSchmidtNormed, gramSchmidt_comp_isometry]

theorem measurableSet_independent_hilbert_family {n d : ℕ} :
    MeasurableSet {f : Fin d → Hilb ℝ n | LinearIndependent ℝ f} := by
  have h : Continuous (fun f : Fin d → Hilb ℝ n => (Matrix.gram ℝ f).det) := by
    apply Continuous.matrix_det
    apply continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.gram_apply]
    exact (continuous_apply i).inner (continuous_apply j)
  convert (isClosed_singleton.preimage h).isOpen_compl.measurableSet using 1
  ext f
  exact Matrix.det_gram_ne_zero_iff_linearIndependent.symm

end ScalarPlusNuclear.Proofs

end

-- OrthogonalFrameMarginal
noncomputable section

open Set MeasureTheory MeasureTheory.Measure InnerProductSpace
open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

def orthogonalFramesAct {n d : ℕ} (u : OrthogonalFrame n) (f : Fin d → Hilb ℝ n) :
    Fin d → Hilb ℝ n := orthogonalFrameAction u ∘ f

theorem continuous_orthogonalFramesAct {n d : ℕ} : Continuous
    (Function.uncurry (orthogonalFramesAct (n := n) (d := d))) := by
  apply continuous_pi
  intro i
  let P := OrthogonalFrame n × (Fin d → Hilb ℝ n)
  let F (p : P) (j : Fin n) := ∑ k : Fin n, p.1.val j k * p.2 i k
  have hval : Continuous (fun u : OrthogonalFrame n => (u.val : Matrix (Fin n) (Fin n) ℝ)) :=
    continuous_subtype_val
  have hF : Continuous F := by
    refine continuous_pi fun j => continuous_finsetSum Finset.univ fun k _ => ?_
    have hentry : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A j k) :=
      (continuous_apply k).comp (continuous_apply j)
    have hfirst : Continuous (fun p : P => p.1.val j k) :=
      hentry.comp (hval.comp continuous_fst)
    have hsecond : Continuous (fun p : P => p.2 i k) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) k).comp
        ((continuous_apply i).comp continuous_snd)
    exact hfirst.mul hsecond
  have heq : (fun p : P => orthogonalFramesAct p.1 p.2 i) =
      (WithLp.toLp 2) ∘ F := rfl
  change Continuous (fun p : P => orthogonalFramesAct p.1 p.2 i)
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp hF

theorem orthogonalFramesAct_mul {n d : ℕ} (u v : OrthogonalFrame n) (f : Fin d → Hilb ℝ n) :
    orthogonalFramesAct u (orthogonalFramesAct v f) = orthogonalFramesAct (u * v) f := by
  funext i
  change orthogonalFrameAction u (orthogonalFrameAction v (f i)) = orthogonalFrameAction (u * v) (f i)
  rw [map_mul]
  rfl

theorem exists_orthogonalFrameAction_eq {n d : ℕ} (e : Fin d ↪ Fin n) (f : Fin d → Hilb ℝ n)
    (hf : Orthonormal ℝ f) : ∃ u : OrthogonalFrame n,
      orthogonalFramesAct u (fun i => unitVec ℝ (e i)) = f := by
  classical
  let f₀ : Fin n → Hilb ℝ n := Function.extend e f (fun _ => 0)
  have hf₀ (i : Fin d) : f₀ (e i) = f i := e.injective.extend_apply f _ i
  have hrest : (range e).domRestrict f₀ = f ∘ e.toEquivRange.symm := by
    funext j
    rw [Function.comp_apply, ← hf₀ (e.toEquivRange.symm j)]
    exact congrArg f₀ (congrArg Subtype.val (e.toEquivRange.apply_symm_apply j)).symm
  have horth : Orthonormal ℝ ((range e).domRestrict f₀) := by
    rw [hrest]
    exact hf.comp _ e.toEquivRange.symm.injective
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ (Hilb ℝ n) = Fintype.card (Fin n) by simp) horth
  refine ⟨orthogonalFrameAction.symm b.repr.symm, ?_⟩
  funext i
  change orthogonalFrameAction (orthogonalFrameAction.symm b.repr.symm) (unitVec ℝ (e i)) = f i
  rw [MulEquiv.apply_symm_apply]
  change b.repr.symm (EuclideanSpace.single (e i) 1) = f i
  rw [b.repr_symm_single, hb (e i) (mem_range_self _), hf₀]

theorem isClosed_orthonormal_hilbert_family {n d : ℕ} :
    IsClosed {f : Fin d → Hilb ℝ n | Orthonormal ℝ f} := by
  have heq : {f : Fin d → Hilb ℝ n | Orthonormal ℝ f} =
      ⋂ i : Fin d, ⋂ j : Fin d, {f : Fin d → Hilb ℝ n |
        ⟪f i, f j⟫_ℝ = if i = j then 1 else 0} := by
    ext f
    simp [orthonormal_iff_ite]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const

/-- Gram-Schmidt gives the Haar law of the indicated columns from an invariant
input distribution supported on linearly independent tuples. -/
theorem gramSchmidtNormed_map_eq_orthogonalHaar {n d : ℕ} (e : Fin d ↪ Fin n)
    (ν : Measure (Fin d → Hilb ℝ n)) [IsProbabilityMeasure ν]
    (hν : ∀ u, ν.map (orthogonalFramesAct (d := d) u) = ν)
    (hfull : ∀ᵐ f ∂ν, LinearIndependent ℝ f) :
    ν.map (gramSchmidtNormed ℝ) = (orthogonalHaar n).map
      (fun u => orthogonalFramesAct u (fun i => unitVec ℝ (e i))) := by
  let g := gramSchmidtNormed ℝ (E := Hilb ℝ n) (ι := Fin d)
  change ν.map g = _
  have hg : Measurable g := measurable_gramSchmidtNormed
  have hprob : IsProbabilityMeasure (ν.map g) := ⟨by rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine invariant_probability_eq_orbit_law (orthogonalHaar n) (ν.map g) orthogonalFramesAct
    continuous_orthogonalFramesAct.measurable orthogonalFramesAct_mul _ ?_ ?_
  · intro u
    have hu : Measurable (orthogonalFramesAct (d := d) u) :=
      (continuous_orthogonalFramesAct (d := d)).measurable.of_uncurry_left
    rw [Measure.map_map hu hg, show orthogonalFramesAct u ∘ g = g ∘ orthogonalFramesAct u from
      funext fun f => (gramSchmidtNormed_comp_isometry (orthogonalFrameAction u) f).symm,
      ← Measure.map_map hg hu, hν]
  · have h : ∀ᵐ f ∂ν.map g, Orthonormal ℝ f := by
      rw [ae_map_iff hg.aemeasurable isClosed_orthonormal_hilbert_family.measurableSet]
      filter_upwards [hfull] with f hf
      exact gramSchmidtNormed_orthonormal hf
    filter_upwards [h] with f hf
    exact exists_orthogonalFrameAction_eq e _ hf

end ScalarPlusNuclear.Proofs

end

-- GaussianRowProjection
noncomputable section

open MeasureTheory ProbabilityTheory

namespace ScalarPlusNuclear.Proofs

/-- Take the dot product of each row with the same Euclidean vector. -/
def gaussianRowDotMap {n m : ℕ} (u : Hilb ℝ m) :
    EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] Hilb ℝ n :=
  ∑ p : Fin n × Fin m, (EuclideanSpace.proj p).smulRight (u p.2 • unitVec ℝ p.1)

theorem gaussianRowDotMap_apply {n m : ℕ} (u : Hilb ℝ m)
    (A : EuclideanSpace ℝ (Fin n × Fin m)) (i : Fin n) :
    gaussianRowDotMap u A i = ∑ j : Fin m, A (i, j) * u j := by
  simp [gaussianRowDotMap, Fintype.sum_prod_type, unitVec, EuclideanSpace.single, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Pi.single_apply, mul_ite]

private theorem gaussianRowDotMap_basis {n m : ℕ} (u : Hilb ℝ m) (p : Fin n × Fin m) :
    gaussianRowDotMap u (EuclideanSpace.basisFun (Fin n × Fin m) ℝ p) =
      u p.2 • unitVec ℝ p.1 := by
  simp [gaussianRowDotMap, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply,
    ite_smul]

/-- Applying a common unit-vector test in each row of an independent Gaussian
array produces a standard Gaussian vector of row dot products. -/
theorem stdGaussian_map_rowDot {n m : ℕ} (u : Hilb ℝ m) (hu : ‖u‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))).map (gaussianRowDotMap u) =
      stdGaussian (Hilb ℝ n) := by
  apply Measure.ext_of_charFunDual
  funext f
  have hsq : ‖f.comp (gaussianRowDotMap u)‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [(EuclideanSpace.basisFun (Fin n × Fin m) ℝ).norm_dual (f.comp (gaussianRowDotMap u)),
      (EuclideanSpace.basisFun (Fin n) ℝ).norm_dual f]
    simp only [ContinuousLinearMap.comp_apply]
    simp_rw [gaussianRowDotMap_basis, map_smul, smul_eq_mul, mul_pow]
    rw [Fintype.sum_prod_type]
    have hu₂ : ∑ j, u j ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow]
    simp_rw [← Finset.sum_mul, hu₂, one_mul, EuclideanSpace.basisFun_apply, unitVec]
  have hnorm := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [charFunDual_map, charFunDual_stdGaussian, charFunDual_stdGaussian, hnorm]

end ScalarPlusNuclear.Proofs

end

-- GaussianKashinNet
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

/-- The Gaussian array as a continuous linear map in its column argument. -/
def gaussianMatrixApply {n m : ℕ} (A : EuclideanSpace ℝ (Fin n × Fin m)) :
    Hilb ℝ m →L[ℝ] Hilb ℝ n :=
  ∑ p : Fin n × Fin m, (EuclideanSpace.proj p.2).smulRight (A p • unitVec ℝ p.1)

theorem gaussianMatrixApply_eq_rowDot {n m : ℕ} (A : EuclideanSpace ℝ (Fin n × Fin m))
    (u : Hilb ℝ m) : gaussianMatrixApply A u = gaussianRowDotMap u A := by
  simp only [gaussianMatrixApply, gaussianRowDotMap, sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  change (u p.2 * A p) • unitVec ℝ p.1 = (A p * u p.2) • unitVec ℝ p.1
  rw [mul_comm]

theorem opNorm_le_two_of_net {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (s : Finset E)
    (hn : ∀ x, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1 / 2)
    {C : ℝ} (hC : 0 ≤ C) (hs : ∀ y ∈ s, ‖T y‖ ≤ C) :
    ‖T‖ ≤ 2 * C := by
  suffices h : ‖T‖ ≤ C + ‖T‖ / 2 by linarith
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hn x hx
  have hd : ‖x - y‖ ≤ 1 / 2 := by rwa [dist_eq_norm] at hxy
  have hTd : ‖T (x-y)‖ ≤ ‖T‖ / 2 := by
    have h := (T.le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg T))
    simpa only [mul_one_div] using h
  calc
    ‖T x‖ = ‖T y + T (x - y)‖ := by rw [← map_add]; congr 1; abel_nf
    _ ≤ ‖T y‖ + ‖T (x - y)‖ := norm_add_le _ _
    _ ≤ C + ‖T‖ / 2 := add_le_add (hs y hy) hTd

theorem sqrt_meanPair_eq_norm_div {n : ℕ} (x : Hilb ℝ n) :
    Real.sqrt (meanPair (WithLp.ofLp x) (WithLp.ofLp x)) = ‖x‖ / Real.sqrt n := by
  unfold meanPair
  simp_rw [← sq]
  rw [← EuclideanSpace.real_norm_sq_eq x, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg x)]

/-- A lower bound for mean absolute values on a net extends to the sphere
under an operator-norm bound. -/
theorem kashin_of_meanL1_net {n m : ℕ} (hn : 0 < n) (T : Hilb ℝ m →L[ℝ] Hilb ℝ n)
    (s : Finset (Hilb ℝ m)) {t C : ℝ} (ht : 0 < t) (hC : 0 < C)
    (hT : ‖T‖ ≤ C * Real.sqrt n)
    (hnet : ∀ x, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ t / (2 * C))
    (hs : ∀ y ∈ s, t ≤ meanL1 (WithLp.ofLp (T y))) :
    (∀ x, t / 2 * ‖x‖ ≤ meanL1 (WithLp.ofLp (T x))) ∧
      (∀ x, t / (2 * C) * Real.sqrt (meanPair (WithLp.ofLp (T x)) (WithLp.ofLp (T x))) ≤
        meanL1 (WithLp.ofLp (T x))) := by
  have hn₀ : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hnorm (x) : ‖T x‖ / Real.sqrt n ≤ C * ‖x‖ := by
    apply (div_le_iff₀ hn₀).2
    nlinarith only [T.le_opNorm x,
      mul_le_mul_of_nonneg_right hT (norm_nonneg x)]
  let L : Hilb ℝ m →ₗ[ℝ] Coordinates n :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap.comp T.toLinearMap
  let p : Seminorm ℝ (Hilb ℝ m) := (meanL1Seminorm n).comp L
  have hp (x) : p x = meanL1 (WithLp.ofLp (T x)) := rfl
  have hp_le (x) : p x ≤ C * ‖x‖ := by
    rw [hp]
    exact (meanL1_le_sqrt_meanPair _).trans ((sqrt_meanPair_eq_norm_div (T x)).trans_le (hnorm x))
  have hu (x) (hx : ‖x‖ = 1) : t / 2 ≤ p x := by
    obtain ⟨y,hy,hxy⟩ := hnet x hx
    rw [dist_comm, dist_eq_norm] at hxy
    have hsub : C * ‖y-x‖ ≤ t / 2 := (mul_le_mul_of_nonneg_left hxy hC.le).trans_eq (by field_simp)
    have hle : p y ≤ p x + p (y-x) := by
      have hh := map_add_le_add p x (y-x)
      rw [show x + (y-x) = y by abel] at hh
      exact hh
    linarith only [hle, hp_le (y-x), hsub, (hp y).symm ▸ hs y hy]
  have hall (x) : t / 2 * ‖x‖ ≤ p x := by
    by_cases hx : x = 0
    · simp [hx]
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h₁ : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxp), inv_mul_cancel₀ hxp.ne']
    have h₂ := hu (‖x‖⁻¹ • x) h₁
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxp), ← div_eq_inv_mul] at h₂
    exact (le_div_iff₀ hxp).1 h₂
  refine ⟨fun x => (hall x).trans_eq (hp x), fun x => ?_⟩
  rw [sqrt_meanPair_eq_norm_div, ← hp]
  calc
    _ ≤ (t / (2 * C)) * (C * ‖x‖) := mul_le_mul_of_nonneg_left (hnorm x) (by positivity)
    _ = t / 2 * ‖x‖ := by field_simp
    _ ≤ _ := hall x

end ScalarPlusNuclear.Proofs

end

-- GaussianColumnInvariance
noncomputable section

open MeasureTheory ProbabilityTheory

namespace ScalarPlusNuclear.Proofs

theorem euclideanColumn_injective {n m : ℕ} :
    Function.Injective (fun A : EuclideanMatrix n m => euclideanColumn A) := by
  intro A B h
  ext p
  exact congrArg (fun X : Fin m → Hilb ℝ n => X p.2 p.1) h

/-- Applying an ambient isometry to all columns is an isometry for the Frobenius norm. -/
def matrixRotateColumns {n m : ℕ} (Q : Hilb ℝ n ≃ₗᵢ[ℝ] Hilb ℝ n) :
    EuclideanMatrix n m ≃ₗᵢ[ℝ] EuclideanMatrix n m where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (f := (matrixOnColumns Q.toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap)
    (g := (matrixOnColumns Q.symm.toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap)
    (by
      apply LinearMap.ext
      intro A
      apply euclideanColumn_injective
      funext j
      change Q (Q.symm (euclideanColumn A j)) = _
      exact Q.apply_symm_apply _)
    (by
      apply LinearMap.ext
      intro A
      apply euclideanColumn_injective
      funext j
      change Q.symm (Q (euclideanColumn A j)) = _
      exact Q.symm_apply_apply _)
  norm_map' A := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖matrixOnColumns Q.toContinuousLinearEquiv.toContinuousLinearMap A‖ ^ 2 = ‖A‖ ^ 2
    rw [euclideanMatrix_norm_sq_columns, euclideanMatrix_norm_sq_columns A]
    simp only [euclideanColumn_matrixOnColumns, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.norm_map]

@[simp] theorem euclideanColumn_matrixRotateColumns {n m : ℕ}
    (Q : Hilb ℝ n ≃ₗᵢ[ℝ] Hilb ℝ n) (A : EuclideanMatrix n m) (j : Fin m) :
    euclideanColumn (matrixRotateColumns Q A) j = Q (euclideanColumn A j) := rfl

theorem stdGaussian_map_matrixRotateColumns {n m : ℕ} (Q : Hilb ℝ n ≃ₗᵢ[ℝ] Hilb ℝ n) :
    (stdGaussian (EuclideanMatrix n m)).map (matrixRotateColumns Q) =
      stdGaussian (EuclideanMatrix n m) :=
  stdGaussian_map (matrixRotateColumns Q)

theorem gaussianMatrixApply_eq_sum_columns {n m : ℕ}
    (A : EuclideanMatrix n m) (u : Hilb ℝ m) :
    gaussianMatrixApply A u = ∑ j, u j • euclideanColumn A j := by
  ext i
  rw [gaussianMatrixApply_eq_rowDot, gaussianRowDotMap_apply]
  simp [euclideanColumn, smul_eq_mul, mul_comm]

theorem gaussianMatrixApply_rotateColumns {n m : ℕ} (Q : Hilb ℝ n ≃ₗᵢ[ℝ] Hilb ℝ n)
    (A : EuclideanMatrix n m) (u : Hilb ℝ m) :
    gaussianMatrixApply (matrixRotateColumns Q A) u = Q (gaussianMatrixApply A u) := by
  rw [gaussianMatrixApply_eq_sum_columns, gaussianMatrixApply_eq_sum_columns, map_sum]
  simp only [euclideanColumn_matrixRotateColumns, map_smul]

end ScalarPlusNuclear.Proofs

end

-- GaussianSmallBall
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

private def laplaceEnvelope (t x : ℝ) : ℝ := Real.exp (-(t⁻¹) * |x|)

private theorem integral_laplaceEnvelope {t : ℝ} (ht : 0 < t) :
    Integrable (laplaceEnvelope t) ∧ (∫ x : ℝ, laplaceEnvelope t x) = 2 * t := by
  have hp : 0 < t⁻¹ := inv_pos.mpr ht
  have hneg : -(t⁻¹) < 0 := neg_lt_zero.mpr hp
  have hleft : EqOn (fun x : ℝ => Real.exp (t⁻¹ * x)) (laplaceEnvelope t) (Iic 0) := by
    intro x hx
    simp [laplaceEnvelope, abs_of_nonpos (mem_Iic.mp hx)]
  have hright : EqOn (fun x : ℝ => Real.exp (-(t⁻¹) * x)) (laplaceEnvelope t) (Ioi 0) := by
    intro x hx
    simp [laplaceEnvelope, abs_of_pos (mem_Ioi.mp hx)]
  have hl := (integrableOn_exp_mul_Iic hp 0).congr_fun hleft measurableSet_Iic
  have hr := (integrableOn_exp_mul_Ioi hneg 0).congr_fun hright measurableSet_Ioi
  have hint : Integrable (laplaceEnvelope t) := by
    have hu : (Iic (0 : ℝ) ∪ Ioi 0 : Set ℝ) = univ := by
      ext x
      simpa only [mem_union, mem_Iic, mem_Ioi, mem_univ, iff_true] using le_or_gt x 0
    exact integrableOn_univ.mp (hu ▸ integrableOn_union.mpr ⟨hl,hr⟩)
  refine ⟨hint, ?_⟩
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi hint, compl_Ioi]
  rw [setIntegral_congr_fun measurableSet_Ioi hright.symm,
    setIntegral_congr_fun measurableSet_Iic hleft.symm, integral_exp_mul_Ioi hneg,
    integral_exp_mul_Iic hp]
  simp [two_mul]

private theorem gaussianPDFReal_standard_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  have hs : 1 ≤ Real.sqrt (2 * Real.pi) := Real.le_sqrt_of_sq_le (by nlinarith [Real.two_le_pi])
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := (inv_le_one₀ (zero_lt_one.trans_le hs)).mpr hs
  have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num))
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  exact (mul_le_mul hinv hexp (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The negative absolute-value Laplace transform of a standard normal
is bounded by that of Lebesgue measure, since its density is at most one. -/
theorem integral_gaussianReal_exp_neg_abs_div_le {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, Real.exp (-|x| / t) ∂gaussianReal 0 1) ≤ 2 * t := by
  have hfun : (fun x : ℝ => Real.exp (-|x| / t)) = laplaceEnvelope t := by
    funext x
    simp [laplaceEnvelope, div_eq_inv_mul]
  rw [hfun, integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0),
    ← (integral_laplaceEnvelope ht).2]
  refine integral_mono_of_nonneg ?_ (integral_laplaceEnvelope ht).1 ?_
  · exact ae_of_all _ fun x => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_nonneg _)
  · exact ae_of_all _ fun x => mul_le_of_le_one_left (Real.exp_nonneg _) (gaussianPDFReal_standard_le_one x)

private theorem stdGaussian_integral_exp_neg_sum_abs {n : ℕ} {t : ℝ} (ht : 0 < t) :
    (∫ g : Hilb ℝ n, Real.exp (-(t⁻¹) * ∑ i, |g i|) ∂stdGaussian (Hilb ℝ n)) ≤ (2 * t) ^ n := by
  classical
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  change (∫ g : Fin n → ℝ, Real.exp (-(t⁻¹) * ∑ i, |g i|)
    ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) ≤ _
  simp only [Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_pow (ι := Fin n) (μ := gaussianReal 0 1)
      (fun x : ℝ => Real.exp (-(t⁻¹) * |x|)), Fintype.card_fin]
  apply pow_le_pow_left₀ (integral_nonneg fun _ => Real.exp_nonneg _) _ n
  simpa [div_eq_inv_mul] using integral_gaussianReal_exp_neg_abs_div_le ht

/-- The standard Gaussian measure of the scaled ℓ¹ ball in `ℝⁿ` is at most
`(6 * t) ^ n`. The bound uses normalized coordinate magnitude `t`. -/
theorem stdGaussian_sum_abs_small_ball (n : ℕ) {t : ℝ} (ht : 0 < t) :
    stdGaussian (Hilb ℝ n) {g | ∑ i, |g i| ≤ (n : ℝ) * t} ≤ ENNReal.ofReal ((6 * t) ^ n) := by
  classical
  let μ := stdGaussian (Hilb ℝ n)
  let f (g : Hilb ℝ n) : ℝ := Real.exp (-(t⁻¹) * ∑ i, |g i|)
  let A : Set (Hilb ℝ n) := {g | ∑ i, |g i| ≤ (n : ℝ) * t}
  have hf0 : 0 ≤ᵐ[μ] f := ae_of_all _ fun _ => Real.exp_nonneg _
  have hfint : Integrable f μ := by
    have hc : Continuous f := by dsimp [f]; fun_prop
    exact (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable (ae_of_all _ fun g => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (inv_nonneg.mpr ht.le)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hA : A ⊆ {g | Real.exp (-(n : ℝ)) ≤ f g} := by
    intro g hg
    change ∑ i, |g i| ≤ (n : ℝ) * t at hg
    apply Real.exp_le_exp.mpr
    calc
      -(n : ℝ) = -(t⁻¹) * ((n : ℝ) * t) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonpos_left hg (neg_nonpos.mpr (inv_nonneg.mpr ht.le))
  have hmeas : μ.real A ≤ μ.real {g | Real.exp (-(n : ℝ)) ≤ f g} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hA)
  have hmark := mul_meas_ge_le_integral_of_nonneg hf0 hfint (Real.exp (-(n : ℝ)))
  have hexp : Real.exp (-(n : ℝ)) = (Real.exp 1)⁻¹ ^ n := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul, mul_neg, mul_one]
  have hprob : μ.real A ≤ (2 * Real.exp 1 * t) ^ n := by
    apply (mul_le_mul_iff_of_pos_left (Real.exp_pos (-(n : ℝ)))).mp
    calc
      _ ≤ ∫ g, f g ∂μ := (mul_le_mul_of_nonneg_left hmeas (Real.exp_nonneg _)).trans hmark
      _ ≤ (2 * t) ^ n := stdGaussian_integral_exp_neg_sum_abs ht
      _ = _ := by
        rw [hexp, ← mul_pow]
        congr 1
        field_simp
  change μ A ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
  apply ENNReal.ofReal_le_ofReal
  refine hprob.trans (pow_le_pow_left₀ (by positivity) ?_ n)
  have hb : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) ht.le]

theorem stdGaussian_mean_abs_small_ball {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    stdGaussian (Hilb ℝ n) {g | (𝔼 i : Fin n, |g i|) ≤ t} ≤ ENNReal.ofReal ((6 * t) ^ n) := by
  have h : {g : Hilb ℝ n | (𝔼 i : Fin n, |g i|) ≤ t} = {g | ∑ i, |g i| ≤ (n : ℝ) * t} := by
    ext g
    simp only [mem_ofPred_eq, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
      div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n), mul_comm t (n : ℝ)]
  rw [h]
  exact stdGaussian_sum_abs_small_ball n ht

end ScalarPlusNuclear.Proofs

end

-- GaussianNormTail
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

private theorem gaussianPDFReal_exp_quarter (x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (x ^ 2 / 4) =
      Real.sqrt 2 * gaussianPDFReal 0 2 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, NNReal.coe_ofNat, sub_zero, mul_one]
  rw [mul_assoc, ← Real.exp_add]
  have he : -(x ^ 2) / 2 + x ^ 2 / 4 = -(x ^ 2) / (2 * 2) := by ring
  rw [he, ← mul_assoc, show 2 * Real.pi * 2 = 2 * (2 * Real.pi) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h₁ : Real.sqrt 2 ≠ 0 := by positivity
  have h₂ : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  field_simp
  rw [Real.sqrt_mul (sq_nonneg (2 : ℝ)), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem gaussianReal_exp_quarter_integrable :
    Integrable (fun x : ℝ => Real.exp (x ^ 2 / 4)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0),
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun x => gaussianPDF_lt_top)]
  simp only [smul_eq_mul, toReal_gaussianPDF, gaussianPDFReal_exp_quarter]
  exact (integrable_gaussianPDFReal 0 2).const_mul _

private theorem gaussianReal_integral_exp_quarter :
    (∫ x : ℝ, Real.exp (x ^ 2 / 4) ∂gaussianReal 0 1) = Real.sqrt 2 := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  simp_rw [smul_eq_mul, gaussianPDFReal_exp_quarter, integral_const_mul,
    integral_gaussianPDFReal_eq_one 0 (by norm_num : (2 : NNReal) ≠ 0), mul_one]

private theorem stdGaussian_exp_quarter {n : ℕ} :
    Integrable (fun g : Hilb ℝ n => Real.exp (‖g‖ ^ 2 / 4))
        (stdGaussian (Hilb ℝ n)) ∧
      (∫ g : Hilb ℝ n, Real.exp (‖g‖ ^ 2 / 4) ∂stdGaussian (Hilb ℝ n)) =
        (Real.sqrt 2) ^ n := by
  classical
  let g : (Fin n → ℝ) → Hilb ℝ n := WithLp.toLp 2
  let μ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  let f (z : Hilb ℝ n) := Real.exp (‖z‖ ^ 2 / 4)
  have hfg (x : Fin n → ℝ) : f (g x) = ∏ i : Fin n, Real.exp (x i ^ 2 / 4) := by
    rw [show f (g x) = Real.exp (‖g x‖ ^ 2 / 4) from rfl, EuclideanSpace.real_norm_sq_eq,
      Finset.sum_div, Real.exp_sum]
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hmap : μ.map g = stdGaussian (Hilb ℝ n) := map_pi_eq_stdGaussian
  constructor
  · change Integrable f (stdGaussian (Hilb ℝ n))
    rw [← hmap, integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable]
    change Integrable (fun x => f (g x)) μ
    simp_rw [hfg]
    exact Integrable.fintype_prod (fun _ : Fin n => gaussianReal_exp_quarter_integrable)
  · change (∫ z, f z ∂stdGaussian (Hilb ℝ n)) = _
    rw [← hmap, integral_map hg.aemeasurable hf.aestronglyMeasurable]
    simp_rw [hfg]
    change (∫ x : Fin n → ℝ, ∏ i : Fin n, Real.exp (x i ^ 2 / 4)
      ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) = _
    rw [integral_fintype_prod_eq_pow (ι := Fin n) (μ := gaussianReal 0 1)
      (fun x : ℝ => Real.exp (x ^ 2 / 4)), Fintype.card_fin, gaussianReal_integral_exp_quarter]

/-- An exponential upper tail for the Euclidean norm of a standard Gaussian vector. -/
theorem stdGaussian_norm_upper_tail (n : ℕ) :
    stdGaussian (Hilb ℝ n) {g | 6 * Real.sqrt n < ‖g‖} ≤ ENNReal.ofReal ((1 / 256 : ℝ) ^ n) := by
  let μ := stdGaussian (Hilb ℝ n)
  let f (g : Hilb ℝ n) := Real.exp (‖g‖ ^ 2 / 4)
  let A : Set (Hilb ℝ n) := {g | 6 * Real.sqrt n < ‖g‖}
  have hf0 : 0 ≤ᵐ[μ] f := ae_of_all _ fun _ => Real.exp_nonneg _
  have hA : A ⊆ {g | Real.exp (9 * n) ≤ f g} := by
    intro g hg
    change 6 * Real.sqrt n < ‖g‖ at hg
    have hs := (sq_le_sq₀ (by positivity : 0 ≤ 6 * Real.sqrt (n : ℝ)) (norm_nonneg g)).2 hg.le
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hs
    apply Real.exp_le_exp.mpr
    linarith
  have hmeas : μ.real A ≤ μ.real {g | Real.exp (9 * n) ≤ f g} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hA)
  have hmark := mul_meas_ge_le_integral_of_nonneg hf0 (stdGaussian_exp_quarter (n := n)).1
    (Real.exp (9 * n))
  have hprob : μ.real A ≤ (Real.sqrt 2 / Real.exp 9) ^ n := by
    apply (mul_le_mul_iff_of_pos_left (Real.exp_pos (9 * n))).mp
    calc
      _ ≤ ∫ g, f g ∂μ := (mul_le_mul_of_nonneg_left hmeas (Real.exp_nonneg _)).trans hmark
      _ = (Real.sqrt 2) ^ n := (stdGaussian_exp_quarter (n := n)).2
      _ = _ := by
        rw [mul_comm (9 : ℝ), Real.exp_nat_mul, ← mul_pow]
        congr 1
        field_simp
  have hexp : (512 : ℝ) ≤ Real.exp 9 := by
    rw [show (9 : ℝ) = (9 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    simpa only [show (2 : ℝ) ^ (9 : ℕ) = 512 by norm_num] using
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) Real.exp_one_gt_two.le 9)
  have hbase : Real.sqrt 2 / Real.exp 9 ≤ (1 / 256 : ℝ) := by
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith [show Real.sqrt 2 ≤ (2 : ℝ) from Real.sqrt_le_iff.mpr (by norm_num)]
  change μ A ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
  exact ENNReal.ofReal_le_ofReal (hprob.trans (pow_le_pow_left₀ (by positivity) hbase n))

end ScalarPlusNuclear.Proofs

end

-- BallNetVolume
noncomputable section

open MeasureTheory MeasureTheory.Measure Metric Set
open scoped NNReal ENNReal

namespace ScalarPlusNuclear.Proofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A subset of the unit ball has an internal net with the volume bound for that ball. -/
theorem exists_finite_ball_net (A : Set E) (hA : A ⊆ closedBall (0 : E) 1)
    {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset E, (↑s : Set E) ⊆ A ∧
      (∀ x ∈ A, ∃ y ∈ s, dist x y ≤ r) ∧
      (s.card : ℝ) ≤ (1 + 2 / r) ^ Module.finrank ℝ E := by
  classical
  let : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  let ε : ℝ≥0 := ⟨r, hr.le⟩
  let δ : ℝ≥0 := ε / 2
  have hε : 0 < ε := hr
  have hδ : δ ≠ 0 := (div_pos hε (by norm_num : (0 : ℝ≥0) < 2)).ne'
  obtain ⟨N, _, hN, hcover⟩ := exists_finite_isCover_of_totallyBounded hδ
    ((isCompact_closedBall (0 : E) 1).totallyBounded.subset hA)
  have htwo : 2 * δ = ε := by
    dsimp [δ]
    ring
  have hpacking : packingNumber ε A ≠ ⊤ := by
    have hle := packingNumber_two_mul_le_externalCoveringNumber δ A
    rw [htwo] at hle
    exact ((hle.trans hcover.externalCoveringNumber_le_encard).trans_lt hN.encard_lt_top).ne
  let S := maximalSeparatedSet ε A
  have hS : S.Finite := by
    apply Set.encard_ne_top_iff.mp
    change (maximalSeparatedSet ε A).encard ≠ ⊤
    rwa [encard_maximalSeparatedSet hpacking]
  let s := hS.toFinset
  have hs : (↑s : Set E) = S := hS.coe_toFinset
  have hsub : (↑s : Set E) ⊆ A := hs ▸ maximalSeparatedSet_subset
  refine ⟨s, hsub, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp ((isCover_maximalSeparatedSet hpacking).subset_iUnion_closedBall hx)
    have hy' : y ∈ (↑s : Set E) := hs.symm ▸ hy
    exact ⟨y, hy', mem_closedBall.mp hxy⟩
  · let q : ℝ := r / 2
    have hq : 0 < q := half_pos hr
    have hsep : IsSeparated (↑ε) (↑s : Set E) := hs ▸ isSeparated_maximalSeparatedSet
    have hdisj : (↑s : Set E).PairwiseDisjoint (fun y => closedBall y q) := by
      intro x hx y hy hxy
      apply closedBall_disjoint_closedBall
      have ht : (ε : ℝ≥0∞) < edist x y := hsep hx hy hxy
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at ht
      have ht' : r < dist x y := (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hxy)).mp ht
      dsimp [q]
      linarith
    have hball : (⋃ y ∈ s, closedBall y q) ⊆ closedBall (0 : E) (1 + q) := by
      intro z hz
      obtain ⟨y, hy, hz⟩ := mem_iUnion₂.mp hz
      have hy' : dist y 0 ≤ (1 : ℝ) := hA (hsub hy)
      exact closedBall_subset_closedBall' (by linarith : q + dist y 0 ≤ 1 + q) hz
    let : MeasurableSpace E := borel E
    let : BorelSpace E := ⟨rfl⟩
    let μ : Measure E := (Module.finBasis ℝ E).addHaar
    let : IsAddHaarMeasure μ := isAddHaarMeasure_basis_addHaar _
    let M := μ.real (ball (0 : E) 1)
    have hM : 0 < M := ENNReal.toReal_pos (measure_ball_pos μ (0 : E) zero_lt_one).ne'
      measure_ball_lt_top.ne
    let m := Module.finrank ℝ E
    have hvol : (s.card : ℝ) * (q ^ m * M) ≤ (1 + q) ^ m * M := by
      have hb := measureReal_mono (μ := μ) hball measure_closedBall_lt_top.ne
      rw [measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_closedBall)
        (fun _ _ => measure_closedBall_lt_top.ne),
        μ.addHaar_real_closedBall (0 : E) (show 0 ≤ 1 + q by positivity)] at hb
      simpa only [μ.addHaar_real_closedBall _ hq.le, Finset.sum_const, nsmul_eq_mul] using hb
    have hvol' : (s.card : ℝ) * q ^ m ≤ (1 + q) ^ m :=
      le_of_mul_le_mul_right (by simpa only [mul_assoc] using hvol) hM
    calc
      (s.card : ℝ) ≤ (1 + q) ^ m / q ^ m := (le_div_iff₀ (pow_pos hq _)).mpr hvol'
      _ = ((1 + q) / q) ^ m := (div_pow _ _ _).symm
      _ = (1 + 2 / r) ^ Module.finrank ℝ E := by
        congr 1
        dsimp [q]
        field_simp
        ring

end ScalarPlusNuclear.Proofs

end

-- GaussianKashinProbability
noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped BigOperators ENNReal

namespace ScalarPlusNuclear.Proofs

private theorem gaussian_bad_net {n m : ℕ} (s : Finset (Hilb ℝ m))
    (S : Hilb ℝ n → Prop) (hS : MeasurableSet {v | S v})
    (hs : ∀ u ∈ s, ‖u‖ = 1) {b : ℝ} (_hb : 0 ≤ b)
    (h : stdGaussian (Hilb ℝ n) {v | S v} ≤ ENNReal.ofReal b) :
    stdGaussian (EuclideanSpace ℝ (Fin n × Fin m)) {A | ∃ u ∈ s, S (gaussianMatrixApply A u)} ≤
      ENNReal.ofReal ((s.card : ℝ) * b) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))
  let B (u : Hilb ℝ m) : Set (EuclideanSpace ℝ (Fin n × Fin m)) :=
    (gaussianRowDotMap u) ⁻¹' {v | S v}
  have hB (u) (hu : u ∈ s) : μ (B u) ≤ ENNReal.ofReal b := by
    change μ ((gaussianRowDotMap u) ⁻¹' {v | S v}) ≤ _
    rw [← Measure.map_apply (gaussianRowDotMap u).continuous.measurable hS]
    change (stdGaussian _).map (gaussianRowDotMap u) {v | S v} ≤ _
    rwa [stdGaussian_map_rowDot u (hs u hu)]
  have hset : {A | ∃ u ∈ s, S (gaussianMatrixApply A u)} = ⋃ u ∈ s, B u := by
    ext A
    simp [B, gaussianMatrixApply_eq_rowDot]
  rw [hset]
  calc
    μ (⋃ u ∈ s, B u) ≤ ∑ u ∈ s, μ (B u) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ s, ENNReal.ofReal b := Finset.sum_le_sum hB
    _ = _ := by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        Finset.sum_const, nsmul_eq_mul]

theorem gaussianMatrix_opNorm_upper_tail {n m : ℕ} (hmn : m ≤ n) :
    stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))
      {A | 12 * Real.sqrt n < ‖gaussianMatrixApply A‖} ≤ ENNReal.ofReal ((1 / 16 : ℝ) ^ n) := by
  let U := sphere (0 : Hilb ℝ m) 1
  obtain ⟨s, hs, hcover, hcard⟩ := exists_finite_ball_net U sphere_subset_closedBall
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hu (x) (hx : x ∈ s) : ‖x‖ = 1 := by simpa [U, mem_sphere] using hs hx
  have hsub : {A : EuclideanSpace ℝ (Fin n × Fin m) | 12 * Real.sqrt n < ‖gaussianMatrixApply A‖} ⊆
      {A | ∃ u ∈ s, 6 * Real.sqrt n < ‖gaussianMatrixApply A u‖} := by
    intro A hA
    by_contra! h
    have hbound := opNorm_le_two_of_net (gaussianMatrixApply A) s
      (fun x hx => hcover x (by simpa [U, mem_sphere] using hx))
      (show 0 ≤ 6 * Real.sqrt (n : ℝ) by positivity)
      (fun y hy => le_of_not_gt (fun h' => h ⟨y, hy, h'⟩))
    change 12 * Real.sqrt n < ‖gaussianMatrixApply A‖ at hA
    linarith
  refine (measure_mono hsub).trans ((gaussian_bad_net s _
    (measurableSet_lt measurable_const continuous_norm.measurable) hu (by positivity)
      (stdGaussian_norm_upper_tail n)).trans (ENNReal.ofReal_le_ofReal ?_))
  have hcard' : (s.card : ℝ) ≤ (5 : ℝ) ^ m := by
    norm_num [finrank_euclideanSpace_fin] at hcard
    exact hcard
  calc
    _ ≤ (5 : ℝ) ^ m * (1 / 256 : ℝ) ^ n := mul_le_mul_of_nonneg_right hcard' (by positivity)
    _ ≤ (5 : ℝ) ^ n * (1 / 256 : ℝ) ^ n := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hmn) (by positivity)
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- Quantitative Kashin estimate for rectangular Gaussian arrays with
at most two thirds as many columns as rows. -/
theorem gaussianMatrix_kashin_rank_bad_probability {n m : ℕ} (hn : 0 < n) (hmn : 3 * m ≤ 2 * n) :
    stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))
      {A | ¬ (Function.Injective (gaussianMatrixApply A) ∧
        ‖gaussianMatrixApply A‖ ≤ 12 * Real.sqrt n ∧
        ∀ x, (1 / 2 ^ (30 : ℕ) : ℝ) / 24 *
          Real.sqrt (meanPair (WithLp.ofLp (gaussianMatrixApply A x))
            (WithLp.ofLp (gaussianMatrixApply A x))) ≤
            meanL1 (WithLp.ofLp (gaussianMatrixApply A x)))} ≤
      ENNReal.ofReal ((1 / 16 : ℝ) ^ n + (1 / 8 : ℝ) ^ n) := by
  classical
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))
  let t : ℝ := 1 / 2 ^ (30 : ℕ)
  have ht : 0 < t := by positivity
  let U := sphere (0 : Hilb ℝ m) 1
  obtain ⟨s, hs, hscover, hscard⟩ := exists_finite_ball_net U sphere_subset_closedBall
    (show (0 : ℝ) < 1/2 by norm_num)
  obtain ⟨r, hr, hrcover, hrcard⟩ := exists_finite_ball_net U sphere_subset_closedBall
    (show (0 : ℝ) < t/24 by positivity)
  have hsunit (x) (hx : x ∈ s) : ‖x‖ = 1 := by simpa [U, mem_sphere] using hs hx
  have hrunit (x) (hx : x ∈ r) : ‖x‖ = 1 := by simpa [U, mem_sphere] using hr hx
  let A₁ : Set (EuclideanSpace ℝ (Fin n × Fin m)) :=
    {A | ∃ u ∈ s, 6 * Real.sqrt n < ‖gaussianMatrixApply A u‖}
  let A₂ : Set (EuclideanSpace ℝ (Fin n × Fin m)) :=
    {A | ∃ u ∈ r, meanL1 (WithLp.ofLp (gaussianMatrixApply A u)) ≤ t}
  have h₁ : μ A₁ ≤ ENNReal.ofReal ((1 / 16 : ℝ) ^ n) := by
    have h := gaussian_bad_net s (fun z => 6 * Real.sqrt n < ‖z‖)
      (measurableSet_lt measurable_const continuous_norm.measurable) hsunit
      (by positivity) (stdGaussian_norm_upper_tail n)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcard : (s.card : ℝ) ≤ (5 : ℝ) ^ m := by
      norm_num [finrank_euclideanSpace_fin] at hscard
      exact hscard
    calc
      _ ≤ (5 : ℝ) ^ m * (1 / 256 : ℝ) ^ n := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (5 : ℝ) ^ n * (1 / 256 : ℝ) ^ n := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h₂ : μ A₂ ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ n) := by
    have hS : {z : Hilb ℝ n | meanL1 (WithLp.ofLp z) ≤ t} =
        {z | ∑ i, |z i| ≤ (n : ℝ) * t} := by
      ext z
      simp only [mem_ofPred_eq, meanL1, div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n),
        mul_comm t (n : ℝ)]
    have hS' : MeasurableSet {z : Hilb ℝ n | meanL1 (WithLp.ofLp z) ≤ t} := by
      rw [hS]
      exact measurableSet_le (by fun_prop) measurable_const
    have hprob : stdGaussian (Hilb ℝ n) {z | meanL1 (WithLp.ofLp z) ≤ t} ≤
        ENNReal.ofReal ((6 * t) ^ n) := by
      rw [hS]
      exact stdGaussian_sum_abs_small_ball n ht
    have h := gaussian_bad_net r (fun z => meanL1 (WithLp.ofLp z) ≤ t)
      hS' hrunit (by positivity) hprob
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcard : (r.card : ℝ) ≤ ((2 : ℝ) ^ (36 : ℕ)) ^ m := by
      rw [finrank_euclideanSpace_fin] at hrcard
      have hconst : 1 + 2 / (t / 24) ≤ (2 : ℝ) ^ (36 : ℕ) := by norm_num [t]
      exact hrcard.trans (pow_le_pow_left₀ (by positivity) hconst _)
    have hcount : ((2 : ℝ) ^ (36 : ℕ)) ^ m ≤ ((2 : ℝ) ^ (24 : ℕ)) ^ n := by
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hbase : 6 * t ≤ ((2 : ℝ) ^ (27 : ℕ))⁻¹ := by norm_num [t]
    calc
      _ ≤ ((2 : ℝ) ^ (24 : ℕ)) ^ n * (((2 : ℝ) ^ (27 : ℕ))⁻¹) ^ n :=
        mul_le_mul (hcard.trans hcount) (pow_le_pow_left₀ (by positivity) hbase _)
          (by positivity) (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num
  have hgood (A : EuclideanSpace ℝ (Fin n × Fin m)) (hA₁ : A ∉ A₁) (hA₂ : A ∉ A₂) :
      Function.Injective (gaussianMatrixApply A) ∧ ‖gaussianMatrixApply A‖ ≤ 12 * Real.sqrt n ∧
        ∀ x, t / 24 * Real.sqrt (meanPair (WithLp.ofLp (gaussianMatrixApply A x))
          (WithLp.ofLp (gaussianMatrixApply A x))) ≤ meanL1 (WithLp.ofLp (gaussianMatrixApply A x)) := by
    have hU (x : Hilb ℝ m) (hx : ‖x‖ = 1) : x ∈ U := by simpa [U, mem_sphere] using hx
    have hup : ‖gaussianMatrixApply A‖ ≤ 12 * Real.sqrt n := by
      convert opNorm_le_two_of_net (gaussianMatrixApply A) s (fun x hx => hscover x (hU x hx))
        (show 0 ≤ 6 * Real.sqrt (n : ℝ) by positivity)
        (fun x hx => le_of_not_gt (fun h => hA₁ ⟨x,hx,h⟩)) using 1
      ring
    have hk := kashin_of_meanL1_net hn (gaussianMatrixApply A) r ht
      (show (0 : ℝ) < 12 by norm_num) hup
      (fun x hx => by simpa only [show (2 : ℝ) * 12 = 24 by norm_num] using hrcover x (hU x hx))
      (fun x hx => le_of_lt (lt_of_not_ge (fun h => hA₂ ⟨x,hx,h⟩)))
    refine ⟨?_, hup, by simpa only [show (2 : ℝ) * 12 = 24 by norm_num] using hk.2⟩
    intro x y hxy
    have hsub : gaussianMatrixApply A (x-y) = 0 := by rw [map_sub, hxy, sub_self]
    have hker := hk.1 (x-y)
    simp only [hsub, WithLp.ofLp_zero, meanL1, Pi.zero_apply, abs_zero, Finset.sum_const_zero,
      zero_div] at hker
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hker (by positivity)) (norm_nonneg _)))
  have hsub : {A | ¬ (Function.Injective (gaussianMatrixApply A) ∧
        ‖gaussianMatrixApply A‖ ≤ 12 * Real.sqrt n ∧
        ∀ x, t / 24 * Real.sqrt (meanPair (WithLp.ofLp (gaussianMatrixApply A x))
          (WithLp.ofLp (gaussianMatrixApply A x))) ≤ meanL1 (WithLp.ofLp (gaussianMatrixApply A x)))} ⊆
        A₁ ∪ A₂ := by
    intro A hA
    by_contra hab
    exact hA (hgood A (fun hp => hab (Or.inl hp)) (fun hp => hab (Or.inr hp)))
  refine (measure_mono hsub).trans ((measure_union_le A₁ A₂).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add h₁ h₂

theorem gaussianMatrix_kashin_bad_probability {n m : ℕ} (hn : 0 < n) (hmn : 3 * m ≤ 2 * n) :
    stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))
      {A | ¬ (‖gaussianMatrixApply A‖ ≤ 12 * Real.sqrt n ∧
        ∀ x, (1 / 2 ^ (30 : ℕ) : ℝ) / 24 *
          Real.sqrt (meanPair (WithLp.ofLp (gaussianMatrixApply A x))
            (WithLp.ofLp (gaussianMatrixApply A x))) ≤
            meanL1 (WithLp.ofLp (gaussianMatrixApply A x)))} ≤
      ENNReal.ofReal ((1 / 16 : ℝ) ^ n + (1 / 8 : ℝ) ^ n) := by
  refine (measure_mono ?_).trans (gaussianMatrix_kashin_rank_bad_probability hn hmn)
  exact fun _ hA h => hA h.2

theorem gaussianMatrix_not_injective_probability {n m : ℕ} (hn : 0 < n) (hmn : 3 * m ≤ 2 * n) :
    stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))
      {A | ¬ Function.Injective (gaussianMatrixApply A)} ≤
      ENNReal.ofReal ((1 / 16 : ℝ) ^ n + (1 / 8 : ℝ) ^ n) := by
  refine (measure_mono ?_).trans (gaussianMatrix_kashin_rank_bad_probability hn hmn)
  exact fun _ hA h => hA h.1

theorem gaussianMatrix_injective_probability_pos {n m : ℕ}
    (hn : 0 < n) (hmn : 3 * m ≤ 2 * n) :
    0 < stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))
      {A | Function.Injective (gaussianMatrixApply A)} := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))
  let A := {A : EuclideanSpace ℝ (Fin n × Fin m) | Function.Injective (gaussianMatrixApply A)}
  have hcompl : μ Aᶜ < 1 := by
    refine (gaussianMatrix_not_injective_probability hn hmn).trans_lt ?_
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2
    have h₁ : (1 / 16 : ℝ) ^ n ≤ 1 / 16 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [pow_succ]
      exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₂ : (1 / 8 : ℝ) ^ n ≤ 1 / 8 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [pow_succ]
      exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    linarith
  change 0 < μ A
  by_contra! h
  have hzero := le_antisymm h bot_le
  have hu := measure_union_le (μ := μ) A Aᶜ
  rw [union_compl_self, measure_univ, hzero, zero_add] at hu
  exact (not_lt_of_ge hu) hcompl

end ScalarPlusNuclear.Proofs

end

-- GaussianHaarMarginal
noncomputable section

open Set MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ProbabilityTheory ENNReal

namespace ScalarPlusNuclear.Proofs

theorem continuous_euclideanColumns {n d : ℕ} :
    Continuous (fun A : EuclideanMatrix n d => euclideanColumn A) := by
  refine continuous_pi fun j => (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp ?_
  exact continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Fin n × Fin d => ℝ) (i,j)

theorem linearIndependent_euclideanColumn_iff {n d : ℕ} (A : EuclideanMatrix n d) :
    LinearIndependent ℝ (euclideanColumn A) ↔ Function.Injective (gaussianMatrixApply A) := by
  rw [Fintype.linearIndependent_iffₛ]
  constructor
  · intro h x y hxy
    rw [gaussianMatrixApply_eq_sum_columns, gaussianMatrixApply_eq_sum_columns] at hxy
    exact PiLp.ext (h _ _ hxy)
  · intro h x y hxy i
    have heq := h (a₁ := WithLp.toLp 2 x) (a₂ := WithLp.toLp 2 y) (by
      rw [gaussianMatrixApply_eq_sum_columns, gaussianMatrixApply_eq_sum_columns]
      exact hxy)
    exact congrArg (fun a : Hilb ℝ d => a i) heq

/-- Law of the columns of the rectangular standard Gaussian matrix. -/
def gaussianColumnLaw (n d : ℕ) : Measure (Fin d → Hilb ℝ n) :=
  (stdGaussian (EuclideanMatrix n d)).map euclideanColumn

instance gaussianColumnLaw_probability (n d : ℕ) :
    IsProbabilityMeasure (gaussianColumnLaw n d) :=
  ⟨by rw [gaussianColumnLaw, Measure.map_apply continuous_euclideanColumns.measurable
    MeasurableSet.univ, preimage_univ, measure_univ]⟩

theorem gaussianColumnLaw_map_orthogonalFramesAct {n d : ℕ} (u : OrthogonalFrame n) :
    (gaussianColumnLaw n d).map (orthogonalFramesAct u) = gaussianColumnLaw n d := by
  have hu : Measurable (orthogonalFramesAct (d := d) u) :=
    (continuous_orthogonalFramesAct (d := d)).measurable.of_uncurry_left
  have h := continuous_euclideanColumns (n := n) (d := d)
  let Q := orthogonalFrameAction u
  rw [gaussianColumnLaw, Measure.map_map hu h.measurable]
  change (stdGaussian (EuclideanMatrix n d)).map
      (euclideanColumn ∘ matrixRotateColumns Q) = _
  rw [← Measure.map_map h.measurable (matrixRotateColumns Q).continuous.measurable,
    stdGaussian_map_matrixRotateColumns]

theorem gaussianColumnLaw_independent_pos {n d : ℕ} (hn : 0 < n) (hd : 3 * d ≤ 2 * n) :
    0 < gaussianColumnLaw n d {f | LinearIndependent ℝ f} := by
  rw [gaussianColumnLaw, Measure.map_apply continuous_euclideanColumns.measurable
    measurableSet_independent_hilbert_family]
  exact (gaussianMatrix_injective_probability_pos hn hd).trans_le (measure_mono
    fun A hA => (linearIndependent_euclideanColumn_iff A).mpr hA)

theorem gaussianColumnLaw_not_independent_le {n d : ℕ} (hn : 0 < n) (hd : 3 * d ≤ 2 * n) :
    gaussianColumnLaw n d {f | ¬ LinearIndependent ℝ f} ≤
      ENNReal.ofReal ((1 / 16 : ℝ) ^ n + (1 / 8 : ℝ) ^ n) := by
  change gaussianColumnLaw n d {f | LinearIndependent ℝ f}ᶜ ≤ _
  rw [gaussianColumnLaw, Measure.map_apply continuous_euclideanColumns.measurable
    measurableSet_independent_hilbert_family.compl]
  refine (measure_mono ?_).trans (gaussianMatrix_not_injective_probability hn hd)
  intro A hA h
  exact hA ((linearIndependent_euclideanColumn_iff A).mpr h)

/-- Conditioning on independent columns can increase a measurable bad-event
probability by at most two in the dimensions used for the Haar transfer. -/
theorem gaussianColumnLaw_cond_independent_le {n d : ℕ} (hn : 0 < n) (hd : 3 * d ≤ 2 * n)
    (S : Set (Fin d → Hilb ℝ n)) :
    (gaussianColumnLaw n d)[S | {f | LinearIndependent ℝ f}] ≤ 2 * gaussianColumnLaw n d S := by
  let μ := gaussianColumnLaw n d
  let E : Set (Fin d → Hilb ℝ n) := {f | LinearIndependent ℝ f}
  have hE : MeasurableSet E := measurableSet_independent_hilbert_family
  have hbad : μ Eᶜ ≤ 1 / 2 := by
    refine (gaussianColumnLaw_not_independent_le hn hd).trans ?_
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hpow {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : r ^ (j + 1) ≤ r := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hr (pow_le_one₀ hr hr')
    have h : (1 / 16 : ℝ) ^ (j + 1) + (1 / 8 : ℝ) ^ (j + 1) ≤ 1 / 2 := by
      linarith [hpow (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num),
        hpow (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)]
    simpa using ENNReal.ofReal_le_ofReal h
  have hsum := measure_add_measure_compl (μ := μ) hE
  rw [measure_univ] at hsum
  have hmass : (1 / 2 : ℝ≥0∞) ≤ μ E := by
    have hsum' := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (measure_ne_top μ E) (measure_ne_top μ Eᶜ), ENNReal.toReal_one] at hsum'
    have hbad' := ENNReal.toReal_mono (show (1 / 2 : ℝ≥0∞) ≠ ∞ by norm_num) hbad
    apply (ENNReal.toReal_le_toReal (by norm_num) (measure_ne_top μ E)).mp
    norm_num at hbad' ⊢
    linarith
  rw [cond_apply hE]
  refine mul_le_mul' ?_ (measure_mono inter_subset_right)
  simpa using ENNReal.inv_le_inv.mpr hmass

private theorem independent_preimage_orthogonalFramesAct {n d : ℕ} (u : OrthogonalFrame n) :
    orthogonalFramesAct u ⁻¹' {f : Fin d → Hilb ℝ n | LinearIndependent ℝ f} =
      {f : Fin d → Hilb ℝ n | LinearIndependent ℝ f} := by
  ext f
  change LinearIndependent ℝ (orthogonalFrameAction u ∘ f) ↔ LinearIndependent ℝ f
  simp only [Fintype.linearIndependent_iffₛ, Function.comp_apply, ← map_smul, ← map_sum,
    (orthogonalFrameAction u).injective.eq_iff]

/-- The Gaussian matrix, conditioned to have independent columns, gives the
same orthonormalized column law as the corresponding columns of a Haar frame. -/
theorem gramSchmidtNormed_gaussianColumnLaw_eq_orthogonalHaar {n d : ℕ}
    (e : Fin d ↪ Fin n) (hn : 0 < n) (hd : 3 * d ≤ 2 * n) :
    ((gaussianColumnLaw n d)[|{f | LinearIndependent ℝ f}]).map (gramSchmidtNormed ℝ) =
      (orthogonalHaar n).map (fun u => orthogonalFramesAct u (fun i => unitVec ℝ (e i))) := by
  let μ := gaussianColumnLaw n d
  let E : Set (Fin d → Hilb ℝ n) := {f | LinearIndependent ℝ f}
  have hE : MeasurableSet E := measurableSet_independent_hilbert_family
  have : IsProbabilityMeasure μ[|E] :=
    cond_isProbabilityMeasure (gaussianColumnLaw_independent_pos hn hd).ne'
  apply gramSchmidtNormed_map_eq_orthogonalHaar e μ[|E] _ (ae_cond_mem hE)
  intro u
  have hu : Measurable (orthogonalFramesAct (d := d) u) :=
    (continuous_orthogonalFramesAct (d := d)).measurable.of_uncurry_left
  ext S hS
  rw [Measure.map_apply hu hS, cond_apply hE, cond_apply hE]
  congr 1
  calc
    μ (E ∩ orthogonalFramesAct u ⁻¹' S) =
        μ (orthogonalFramesAct u ⁻¹' (E ∩ S)) := by
      rw [preimage_inter, independent_preimage_orthogonalFramesAct]
    _ = μ (E ∩ S) := by
      rw [← Measure.map_apply hu (hE.inter hS)]
      exact congrArg (fun t : Measure (Fin d → Hilb ℝ n) => t (E ∩ S))
        (gaussianColumnLaw_map_orthogonalFramesAct u)

end ScalarPlusNuclear.Proofs

end

-- HaarKashinSampling
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal ProbabilityTheory Topology

namespace ScalarPlusNuclear.Proofs

def gaussianKashinConstant : ℝ := (1 / 2 ^ (30 : ℕ) : ℝ) / 24

theorem gaussianKashinConstant_pos : 0 < gaussianKashinConstant := by
  norm_num [gaussianKashinConstant]

theorem gaussianKashinConstant_le_one : gaussianKashinConstant ≤ 1 := by
  norm_num [gaussianKashinConstant]

theorem isClosed_kashinColumnSpan (n m : ℕ) (κ : ℝ) :
    IsClosed {f : Fin m → Hilb ℝ n | EuclideanKashin κ (Submodule.span ℝ (range f))} := by
  let L (c : Fin m → ℝ) (f : Fin m → Hilb ℝ n) := ∑ j, c j • f j
  have hL (c : Fin m → ℝ) : Continuous (L c) := continuous_finsetSum Finset.univ
    fun j _ => (continuous_const : Continuous (fun _ : Fin m → Hilb ℝ n => c j)).smul
      (continuous_apply j : Continuous (fun f : Fin m → Hilb ℝ n => f j))
  let A (c : Fin m → ℝ) (f : Fin m → Hilb ℝ n) :=
    κ * (‖L c f‖ / Real.sqrt (n : ℝ))
  let B (c : Fin m → ℝ) (f : Fin m → Hilb ℝ n) := (∑ i, |(L c f) i|) / (n : ℝ)
  have he : {f : Fin m → Hilb ℝ n | EuclideanKashin κ (Submodule.span ℝ (range f))} =
      ⋂ c : Fin m → ℝ, {f | A c f ≤ B c f} := by
    ext f
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro hf c
      have h := hf (L c f) ((Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c, rfl⟩)
      change κ * Real.sqrt (meanPair (hilbertCoordinates n (L c f)) (hilbertCoordinates n (L c f))) ≤
        meanL1 (hilbertCoordinates n (L c f)) at h
      simpa only [A, B, ← meanL1_hilbertCoordinates, ← sqrt_meanPair_hilbertCoordinates] using h
    · intro hf x hx
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
      change L c f = x at hc
      rw [← hc]
      change κ * Real.sqrt (meanPair (hilbertCoordinates n (L c f)) (hilbertCoordinates n (L c f))) ≤
        meanL1 (hilbertCoordinates n (L c f))
      simpa only [A, B, ← meanL1_hilbertCoordinates, ← sqrt_meanPair_hilbertCoordinates] using hf c
  rw [he]
  refine isClosed_iInter fun c => isClosed_le
    (continuous_const.mul ((hL c).norm.div_const _)) ?_
  exact (continuous_finsetSum Finset.univ fun i _ =>
    ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp (hL c)).abs).div_const _

/-- The span of the indicated columns of a Haar rotation. -/
def haarSelectedSpan {n m : ℕ} (e : Fin m ↪ Fin n) (u : OrthogonalFrame n) :
    Submodule ℝ (Hilb ℝ n) :=
  Submodule.span ℝ (range (orthogonalFramesAct u (fun i => unitVec ℝ (e i))))

theorem orthogonalHaar_kashin_bad_probability {n m : ℕ} (e : Fin m ↪ Fin n)
    (hn : 0 < n) (hmn : 3 * m ≤ 2 * n) :
    orthogonalHaar n {u | ¬ EuclideanKashin gaussianKashinConstant (haarSelectedSpan e u)} ≤
      2 * ENNReal.ofReal ((1 / 16 : ℝ) ^ n + (1 / 8 : ℝ) ^ n) := by
  let H (u : OrthogonalFrame n) := orthogonalFramesAct u (fun i => unitVec ℝ (e i))
  let S := {f : Fin m → Hilb ℝ n | ¬ EuclideanKashin gaussianKashinConstant (Submodule.span ℝ (range f))}
  have hS : MeasurableSet S := (isClosed_kashinColumnSpan n m _).measurableSet.compl
  have hH : Measurable H :=
    (continuous_orthogonalFramesAct.comp (continuous_id.prodMk continuous_const)).measurable
  have hGS : gramSchmidtNormed ℝ ⁻¹' S = S := by
    ext f
    change (¬ EuclideanKashin _ (Submodule.span ℝ (range (gramSchmidtNormed ℝ f)))) ↔
      (¬ EuclideanKashin _ (Submodule.span ℝ (range f)))
    rw [span_gramSchmidtNormed_range, span_gramSchmidt]
  change orthogonalHaar n (H ⁻¹' S) ≤ _
  rw [← Measure.map_apply hH hS, ← gramSchmidtNormed_gaussianColumnLaw_eq_orthogonalHaar e hn hmn,
    Measure.map_apply measurable_gramSchmidtNormed hS, hGS]
  refine (gaussianColumnLaw_cond_independent_le hn hmn S).trans (mul_le_mul' le_rfl ?_)
  rw [gaussianColumnLaw, Measure.map_apply continuous_euclideanColumns.measurable hS]
  refine (measure_mono ?_).trans (gaussianMatrix_kashin_bad_probability hn hmn)
  intro A hA hgood
  apply hA
  intro x hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  have he : gaussianMatrixApply A (WithLp.toLp 2 c) = x := by
    rw [gaussianMatrixApply_eq_sum_columns]
    exact hc
  have h := hgood.2 (WithLp.toLp 2 c)
  rwa [he] at h

theorem tendsto_haarKashin_bound :
    Tendsto (fun n : ℕ => 2 * ENNReal.ofReal ((1 / 16 : ℝ) ^ n + (1 / 8 : ℝ) ^ n)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => (1 / 16 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h₂ : Tendsto (fun n : ℕ => (1 / 8 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpow : Tendsto (fun n : ℕ => (1 / 16 : ℝ) ^ n + (1 / 8 : ℝ) ^ n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [add_zero] using h₁.add h₂
  have h := (ENNReal.continuous_ofReal.tendsto 0).comp hpow
  rw [ENNReal.ofReal_zero] at h
  simpa only [Function.comp_def, mul_zero] using ENNReal.Tendsto.const_mul (a := 2) h
    (Or.inr (by norm_num))

end ScalarPlusNuclear.Proofs

end

-- SparseProjectionTrace
noncomputable section

open Matrix
open scoped InnerProductSpace Matrix

namespace ScalarPlusNuclear.Proofs

variable {n m : ℕ}

/-- Coordinate matrix of orthogonal projection for the Euclidean inner product. -/
def submoduleProjectionMatrix (V : Submodule ℝ (Hilb ℝ n)) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm V.starProjection

@[simp] theorem toEuclideanCLM_submoduleProjectionMatrix (V : Submodule ℝ (Hilb ℝ n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (submoduleProjectionMatrix V) = V.starProjection :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).apply_symm_apply _

@[simp] theorem transpose_submoduleProjectionMatrix (V : Submodule ℝ (Hilb ℝ n)) :
    (submoduleProjectionMatrix V)ᵀ = submoduleProjectionMatrix V := by
  have h : star (submoduleProjectionMatrix V) = submoduleProjectionMatrix V := by
    let f := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    apply f.injective
    change f (star (submoduleProjectionMatrix V)) = f (submoduleProjectionMatrix V)
    dsimp only [f]
    rw [map_star, toEuclideanCLM_submoduleProjectionMatrix]
    exact (isSelfAdjoint_starProjection V).star_eq
  ext i j
  simpa [Matrix.star_apply] using congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) h

@[simp] theorem submoduleProjectionMatrix_mul_self (V : Submodule ℝ (Hilb ℝ n)) :
    submoduleProjectionMatrix V * submoduleProjectionMatrix V = submoduleProjectionMatrix V := by
  let f := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  apply f.injective
  change f (submoduleProjectionMatrix V * submoduleProjectionMatrix V) = f (submoduleProjectionMatrix V)
  dsimp only [f]
  rw [map_mul, toEuclideanCLM_submoduleProjectionMatrix]
  exact V.isIdempotentElem_starProjection

private theorem matrixOnColumns_frobeniusEncode (U : Matrix (Fin n) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin m) ℝ) :
    matrixOnColumns (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) U) (frobeniusEncode E) =
      frobeniusEncode (U * E) := by
  ext ⟨i,j⟩
  rw [matrixOnColumns_apply]
  change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) U
    (euclideanColumn (frobeniusEncode E) j)).ofLp i = (U * E) i j
  rw [Matrix.ofLp_toEuclideanCLM]
  rfl

private theorem matrixOnRows_frobeniusEncode (P : Matrix (Fin m) (Fin m) ℝ)
    (E : Matrix (Fin n) (Fin m) ℝ) :
    matrixOnRows (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) P) (frobeniusEncode E) =
      frobeniusEncode (E * Pᵀ) := by
  ext ⟨i,j⟩
  rw [matrixOnRows_apply]
  change (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) P
    (euclideanRow (frobeniusEncode E) i)).ofLp j = (E * Pᵀ) i j
  rw [Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem frobenius_inner_eq_trace_transpose {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
    ⟪frobeniusEncode A, frobeniusEncode B⟫_ℝ = (Aᵀ * B).trace := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Fintype.sum_prod_type, frobeniusEncode, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem trace_frobenius_norm_sq (E : Matrix (Fin n) (Fin m) ℝ) :
    (Eᵀ * E).trace = ‖frobeniusEncode E‖ ^ 2 := by
  rw [Matrix.trace, frobeniusEncode_norm_sq]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  exact Finset.sum_comm

private theorem trace_left_projection_norm_sq (U : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (hUt : Uᵀ = U) (hUid : U * U = U) :
    (U * (X * Xᵀ)).trace = ‖frobeniusEncode (U * X)‖ ^ 2 := by
  have hmul : (U * X)ᵀ * (U * X) = Xᵀ * (U * X) := by
    rw [Matrix.transpose_mul, hUt, Matrix.mul_assoc, ← Matrix.mul_assoc U U X, hUid]
  rw [← trace_frobenius_norm_sq, hmul]
  exact Matrix.trace_mul_cycle' U X Xᵀ

theorem centeredProjection_pairing_eq (V : Submodule ℝ (Hilb ℝ n))
    (Q : Submodule ℝ (Hilb ℝ m)) (E : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) :
    ⟪frobeniusEncode (submoduleProjectionMatrix V - α • 1),
      frobeniusEncode (E * submoduleProjectionMatrix Q * Eᵀ)⟫_ℝ =
      ‖matrixOnColumns V.starProjection (matrixOnRows Q.starProjection (frobeniusEncode E))‖ ^ 2 -
        α * ‖matrixOnRows Q.starProjection (frobeniusEncode E)‖ ^ 2 := by
  let U := submoduleProjectionMatrix V
  let P := submoduleProjectionMatrix Q
  let X := E * P
  have hp : X * Xᵀ = E * P * Eᵀ := by
    rw [Matrix.transpose_mul]
    change E * P * (Pᵀ * Eᵀ) = E * P * Eᵀ
    rw [show Pᵀ = P from transpose_submoduleProjectionMatrix Q,
      ← Matrix.mul_assoc, Matrix.mul_assoc E, show P * P = P from submoduleProjectionMatrix_mul_self Q]
  have hr : matrixOnRows Q.starProjection (frobeniusEncode E) = frobeniusEncode X := by
    rw [← toEuclideanCLM_submoduleProjectionMatrix Q, matrixOnRows_frobeniusEncode,
      transpose_submoduleProjectionMatrix]
  have hl : matrixOnColumns V.starProjection (frobeniusEncode X) = frobeniusEncode (U * X) := by
    rw [← toEuclideanCLM_submoduleProjectionMatrix V, matrixOnColumns_frobeniusEncode]
  rw [hr, hl, ← hp, frobeniusEncode_sub, frobeniusEncode_smul, inner_sub_left, real_inner_smul_left]
  rw [frobenius_inner_eq_trace_transpose, frobenius_inner_eq_trace_transpose,
    show Uᵀ = U from transpose_submoduleProjectionMatrix V, Matrix.transpose_one, Matrix.one_mul,
    trace_left_projection_norm_sq U X (transpose_submoduleProjectionMatrix V)
      (submoduleProjectionMatrix_mul_self V), Matrix.trace_mul_comm X Xᵀ, trace_frobenius_norm_sq]

/-- The centered quadratic projection estimate on the sparse unit sphere. -/
def CenteredSparseProjectionBound (U : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (σ α ξ : ℝ) : Prop :=
  ∀ E : Matrix (Fin n) (Fin m) ℝ, ‖frobeniusEncode E‖ = 1 →
    (∀ j, ((Finset.univ.filter fun i => E i j ≠ 0).card : ℝ) ≤ σ * n) →
    ⟪frobeniusEncode (U - α • 1), frobeniusEncode (E * P * Eᵀ)⟫_ℝ ≤ ξ

theorem sparseColumnProjectionUpper_of_centeredSparseProjectionBound
    (V : Submodule ℝ (Hilb ℝ n)) (Q : Submodule ℝ (Hilb ℝ m)) {σ α ξ : ℝ}
    (h : CenteredSparseProjectionBound (submoduleProjectionMatrix V) (submoduleProjectionMatrix Q) σ α ξ) :
    SparseColumnProjectionUpper V Q σ α ξ := by
  classical
  intro A hA
  let E : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j => A (i,j)
  have he : frobeniusEncode E = A := rfl
  by_cases hzero : A = 0
  · simp [hzero]
  let a := ‖A‖
  have ha : 0 < a := norm_pos_iff.mpr hzero
  let F := a⁻¹ • E
  have hF : ‖frobeniusEncode F‖ = 1 := by
    rw [show F = a⁻¹ • E from rfl, frobeniusEncode_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha), he, inv_mul_cancel₀ ha.ne']
  have hFsupport (j : Fin m) : ((Finset.univ.filter fun i => F i j ≠ 0).card : ℝ) ≤ σ * n := by
    refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (hA j)
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hne := (Finset.mem_filter.mp hi).2
    intro hz
    exact hne (by simp [F, E, hz])
  have hnorm := h F hF hFsupport
  rw [centeredProjection_pairing_eq] at hnorm
  have hscale : A = a • frobeniusEncode F := by
    rw [show F = a⁻¹ • E from rfl, frobeniusEncode_smul, smul_smul, mul_inv_cancel₀ ha.ne', one_smul, he]
  conv_lhs => rw [hscale]
  conv_rhs => rw [hscale]
  simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow, hF, mul_one]
  nlinarith [mul_le_mul_of_nonneg_left hnorm (sq_nonneg a)]

/-- The centered estimate defines a closed event in the matrix entries. -/
theorem isClosed_centeredSparseProjectionBound (P : Matrix (Fin m) (Fin m) ℝ) (σ α ξ : ℝ) :
    IsClosed {U : Matrix (Fin n) (Fin n) ℝ | CenteredSparseProjectionBound U P σ α ξ} := by
  classical
  let SparseUnit := {E : Matrix (Fin n) (Fin m) ℝ // ‖frobeniusEncode E‖ = 1 ∧
    ∀ j, ((Finset.univ.filter fun i => E i j ≠ 0).card : ℝ) ≤ σ * n}
  have heq : {U : Matrix (Fin n) (Fin n) ℝ | CenteredSparseProjectionBound U P σ α ξ} =
      ⋂ E : SparseUnit, {U | ⟪frobeniusEncode (U - α • 1), frobeniusEncode
        (E.val * P * E.valᵀ)⟫_ℝ ≤ ξ} := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h E => h E.val E.property.1 E.property.2,
      fun h E hE hEs => h ⟨E, hE, hEs⟩⟩
  rw [heq]
  exact isClosed_iInter fun E => isClosed_le
    ((continuous_frobeniusEncode.comp (continuous_id.sub continuous_const)).inner continuous_const)
    continuous_const

end ScalarPlusNuclear.Proofs

end

-- SparseGramCover
noncomputable section

open Matrix Metric Set
open scoped BigOperators InnerProductSpace Matrix MatrixOrder

namespace ScalarPlusNuclear.Proofs

private theorem trace_transpose_self {m n : ℕ} (E : Matrix (Fin n) (Fin m) ℝ) :
    (Eᵀ * E).trace = ‖frobeniusEncode E‖ ^ 2 := by
  rw [Matrix.trace, frobeniusEncode_norm_sq]
  simp only [diag_apply, mul_apply, transpose_apply, pow_two]
  exact Finset.sum_comm

private theorem frobeniusEncode_gram_norm {m n : ℕ} (E : Matrix (Fin n) (Fin m) ℝ) :
    ‖frobeniusEncode (Eᵀ * E)‖ ≤ ‖frobeniusEncode E‖ ^ 2 := by
  apply (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).1
  rw [frobeniusEncode_norm_sq, frobeniusEncode_norm_sq E]
  simp only [mul_apply, transpose_apply]
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, (∑ k : Fin n, E k i ^ 2) * (∑ k : Fin n, E k j ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => E k i) (fun k => E k j)
    _ = (∑ i : Fin m, ∑ k : Fin n, E k i ^ 2) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← pow_two]
    _ = _ := by rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m))) (t := Finset.univ)]

private theorem dotProduct_mulVec_transpose_self {m n : ℕ} (E : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin m → ℝ) : x ⬝ᵥ ((Eᵀ * E) *ᵥ x) = ∑ i, (E *ᵥ x) i ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, pow_two]

private theorem abs_dotProduct_mulVec_le_frobenius {m : ℕ} (E : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) : |x ⬝ᵥ (E *ᵥ x)| ≤ ‖frobeniusEncode E‖ * ∑ i, x i ^ 2 := by
  let R : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => x i * x j
  have hR : ‖frobeniusEncode R‖ = ∑ i, x i ^ 2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).1
    rw [frobeniusEncode_norm_sq]
    simp_rw [R, of_apply, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, ← pow_two]
  have hp : x ⬝ᵥ (E *ᵥ x) = ⟪frobeniusEncode E, frobeniusEncode R⟫_ℝ := by
    simp only [dotProduct, mulVec, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
      star_trivial, Fintype.sum_prod_type, frobeniusEncode, Finset.mul_sum, R, of_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hp, ← hR]
  exact abs_real_inner_le_norm _ _

private theorem gramCover_shift_quad {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (r : ℝ)
    (x : Fin m → ℝ) :
    x ⬝ᵥ ((D + r • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ x) =
      x ⬝ᵥ (D *ᵥ x) + r * ∑ i, x i ^ 2 := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul]
  simp [dotProduct, smul_eq_mul, pow_two]

/-- For a fixed column count the unit Frobenius ball admits finitely many
upper Gram bounds with uniformly bounded trace, independently of the row count. -/
theorem exists_finite_gram_cover {m : ℕ} (hm : 0 < m) :
    ∃ Q : Finset (Matrix (Fin m) (Fin m) ℝ),
      (∀ q ∈ Q, ‖frobeniusEncode q‖ ^ 2 ≤ 2) ∧
      ∀ (n : ℕ) (E : Matrix (Fin n) (Fin m) ℝ), ‖frobeniusEncode E‖ ≤ 1 →
        ∃ q ∈ Q, ∀ x : Fin m → ℝ,
          ∑ i, (E *ᵥ x) i ^ 2 ≤ ∑ j, (q *ᵥ x) j ^ 2 := by
  classical
  let r : ℝ := (m : ℝ)⁻¹
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hr : 0 < r := inv_pos.mpr hm'
  let M (z : EuclideanMatrix m m) : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => z (i,j)
  have hM (D : Matrix (Fin m) (Fin m) ℝ) : M (frobeniusEncode D) = D := by ext; rfl
  have hMf (z : EuclideanMatrix m m) : frobeniusEncode (M z) = z := by ext; rfl
  let U : Set (EuclideanMatrix m m) := {z | ‖z‖ ≤ 1 ∧ (M z).PosSemidef ∧ (M z).trace ≤ 1}
  have hU : U ⊆ closedBall (0 : EuclideanMatrix m m) 1 := by
    intro z hz
    exact mem_closedBall_zero_iff.mpr hz.1
  obtain ⟨Z, hZ, hcover, _⟩ := exists_finite_ball_net U hU hr
  let D (z : EuclideanMatrix m m) := M z + r • (1 : Matrix (Fin m) (Fin m) ℝ)
  let q (z : EuclideanMatrix m m) : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt (D z)
  have hD (z : EuclideanMatrix m m) (hz : z ∈ U) : 0 ≤ D z := by
    apply Matrix.PosSemidef.nonneg
    have hd : (r • (1 : Matrix (Fin m) (Fin m) ℝ)) = Matrix.diagonal (fun _ => r) := by
      ext i j
      by_cases hij : i = j <;> simp [one_apply, hij]
    rw [show D z = M z + r • (1 : Matrix (Fin m) (Fin m) ℝ) from rfl, hd]
    exact hz.2.1.add (posSemidef_diagonal_iff.mpr fun _ => hr.le)
  have hq (z : EuclideanMatrix m m) (hz : z ∈ U) : (q z)ᵀ * q z = D z := by
    have hqAdj : IsSelfAdjoint (q z) := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
    have ht : (q z)ᵀ = q z := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hqAdj.star_eq
    rw [ht]
    exact CFC.sqrt_mul_sqrt_self _ (hD z hz)
  refine ⟨Z.image q, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hQ
    rw [← trace_transpose_self, hq z (hZ hz)]
    change (M z + (m : ℝ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)).trace ≤ 2
    rw [trace_add, trace_smul, trace_one,
      Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ hm'.ne']
    linarith [(hZ hz).2.2]
  · intro n E hE
    let A := Eᵀ * E
    have hA : frobeniusEncode A ∈ U := by
      change ‖frobeniusEncode A‖ ≤ 1 ∧ _
      have hE' : ‖frobeniusEncode E‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (frobeniusEncode E)]
      rw [hM]
      refine ⟨(frobeniusEncode_gram_norm E).trans hE', ?_, ?_⟩
      · change (Eᵀ * E).PosSemidef
        rw [← conjTranspose_eq_transpose_of_trivial]
        exact Matrix.posSemidef_conjTranspose_mul_self E
      · rw [show A = Eᵀ * E from rfl, trace_transpose_self]
        exact hE'
    obtain ⟨z, hz, hdist⟩ := hcover _ hA
    refine ⟨q z, Finset.mem_image_of_mem q hz, fun x => ?_⟩
    have hnorm : ‖frobeniusEncode (A - M z)‖ ≤ r := by
      rw [frobeniusEncode_sub, hMf, ← dist_eq_norm]
      exact hdist
    have hc := (le_abs_self (x ⬝ᵥ ((A - M z) *ᵥ x))).trans
      ((abs_dotProduct_mulVec_le_frobenius _ x).trans
        (mul_le_mul_of_nonneg_right hnorm (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    rw [sub_mulVec, dotProduct_sub] at hc
    rw [← dotProduct_mulVec_transpose_self, ← dotProduct_mulVec_transpose_self, hq z (hZ hz),
      gramCover_shift_quad]
    exact sub_le_iff_le_add'.mp hc

end ScalarPlusNuclear.Proofs

end

-- SparseProjectionGramApproximation
noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology Matrix InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {n m : ℕ}

/-- A centered estimate for the unit sparse matrices with a common Gram bound. -/
def CenteredSparseProjectionGramBound (U : Matrix (Fin n) (Fin n) ℝ)
    (P D : Matrix (Fin m) (Fin m) ℝ) (σ α ξ : ℝ) : Prop :=
  ∀ E : Matrix (Fin n) (Fin m) ℝ, ‖frobeniusEncode E‖ = 1 →
    (∀ j, ((Finset.univ.filter fun i => E i j ≠ 0).card : ℝ) ≤ σ * n) →
    (∀ x : Fin m → ℝ, ∑ i, (E *ᵥ x) i ^ 2 ≤ ∑ j, (D *ᵥ x) j ^ 2) →
    ⟪frobeniusEncode (U - α • 1), frobeniusEncode (E * P * Eᵀ)⟫_ℝ ≤ ξ

theorem isClosed_centeredSparseProjectionGramBound
    (P D : Matrix (Fin m) (Fin m) ℝ) (σ α ξ : ℝ) :
    IsClosed {U : Matrix (Fin n) (Fin n) ℝ | CenteredSparseProjectionGramBound U P D σ α ξ} := by
  classical
  let SparseGramUnit := {E : Matrix (Fin n) (Fin m) ℝ // ‖frobeniusEncode E‖ = 1 ∧
    (∀ j, ((Finset.univ.filter fun i => E i j ≠ 0).card : ℝ) ≤ σ * n) ∧
    ∀ x : Fin m → ℝ, ∑ i, (E *ᵥ x) i ^ 2 ≤ ∑ j, (D *ᵥ x) j ^ 2}
  have heq : {U : Matrix (Fin n) (Fin n) ℝ | CenteredSparseProjectionGramBound U P D σ α ξ} =
      ⋂ E : SparseGramUnit, {U | ⟪frobeniusEncode (U - α • 1), frobeniusEncode
        (E.val * P * E.valᵀ)⟫_ℝ ≤ ξ} := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h E => h E.val E.property.1 E.property.2.1 E.property.2.2,
      fun h E hE hEs hED => h ⟨E, hE, hEs, hED⟩⟩
  rw [heq]
  exact isClosed_iInter fun E => isClosed_le
    ((continuous_frobeniusEncode.comp (continuous_id.sub continuous_const)).inner continuous_const)
    continuous_const

/-- For a fixed column count, the probability estimate need only be proved for
families with a common bounded Gram upper bound. -/
theorem tendsto_measure_bad_centeredSparseProjectionBound_of_gram
    (hm : 0 < m) (P : Matrix (Fin m) (Fin m) ℝ) {σ ξ : ℝ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {dim : ℕ → ℕ}
    (μ : ∀ n, Measure (Ω n)) (U : ∀ n, Ω n → Matrix (Fin (dim n)) (Fin (dim n)) ℝ)
    (α : ℕ → ℝ)
    (hGram : ∀ D : Matrix (Fin m) (Fin m) ℝ, ‖frobeniusEncode D‖ ^ 2 ≤ 2 →
      Tendsto (fun n => μ n {ω | ¬ CenteredSparseProjectionGramBound (U n ω) P D σ (α n) ξ})
        atTop (𝓝 0)) :
    Tendsto (fun n => μ n {ω | ¬ CenteredSparseProjectionBound (U n ω) P σ (α n) ξ})
      atTop (𝓝 0) := by
  classical
  obtain ⟨Q, hQ, hcover⟩ := exists_finite_gram_cover hm
  let bad (n : ℕ) (D : Q) : Set (Ω n) := {ω |
    ¬ CenteredSparseProjectionGramBound (U n ω) P D.val σ (α n) ξ}
  have hsum : Tendsto (fun n => ∑ D : Q, μ n (bad n D)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun D : Q => fun _ => hGram D.val (hQ _ D.property))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) ?_
  intro n
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le (μ n) (bad n))
  intro ω hω
  by_contra hNot
  apply hω
  intro E hE hEs
  obtain ⟨D, hDQ, hED⟩ := hcover (dim n) E hE.le
  have hGood : CenteredSparseProjectionGramBound (U n ω) P D σ (α n) ξ := by
    by_contra hb
    exact hNot (Set.mem_iUnion.mpr ⟨⟨D, hDQ⟩, hb⟩)
  exact hGood E hE hEs hED

theorem tendsto_measure_bad_sparseColumnProjectionUpper_of_centered
    (Q : Submodule ℝ (Hilb ℝ m)) {σ α₀ ξ : ℝ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {dim : ℕ → ℕ}
    (μ : ∀ n, Measure (Ω n)) (V : ∀ n, Ω n → Submodule ℝ (Hilb ℝ (dim n)))
    (α : ℕ → ℝ) (hα : ∀ᶠ n in atTop, α n ≤ α₀)
    (hCentered : Tendsto (fun n => μ n {ω | ¬ CenteredSparseProjectionBound
      (submoduleProjectionMatrix (V n ω)) (submoduleProjectionMatrix Q) σ (α n) ξ}) atTop (𝓝 0)) :
    Tendsto (fun n => μ n {ω | ¬ SparseColumnProjectionUpper (V n ω) Q σ α₀ ξ})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCentered
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hα] with n hn
  apply measure_mono
  intro ω hω hc
  have hg := sparseColumnProjectionUpper_of_centeredSparseProjectionBound (V n ω) Q hc
  exact hω fun E hE => (hg E hE).trans (add_le_add
    (mul_le_mul_of_nonneg_right hn (sq_nonneg _)) le_rfl)

end ScalarPlusNuclear.Proofs

end

-- RieszWalsh
noncomputable section

open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

private def walshSign (b : Bool) : ℝ := if b then 1 else -1

def walshCharacter {d : ℕ} (A : Finset (Fin d)) (e : Fin d → Bool) : ℝ :=
  ∏ i ∈ A, walshSign (e i)

private def rieszProduct {d : ℕ} (ε : ℝ) (e : Fin d → Bool) : ℝ :=
  ∏ i, (1 + ε * walshSign (e i))

/-- A signed measure density fixing the first Walsh level and suppressing higher levels. -/
def rieszWalshKernel {d : ℕ} (ε : ℝ) (e : Fin d → Bool) : ℝ :=
  (rieszProduct ε e - 1) / ε

private theorem expect_product_coordinates {d : ℕ} (f : Fin d → Bool → ℝ) :
    (𝔼 e : Fin d → Bool, ∏ i, f i (e i)) = ∏ i, (𝔼 b : Bool, f i b) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  rw [← Fintype.prod_sum]

private theorem walshCharacter_product_univ {d : ℕ} (A : Finset (Fin d)) (e : Fin d → Bool) :
    walshCharacter A e = ∏ i, if i ∈ A then walshSign (e i) else 1 := by
  classical
  rw [← Finset.prod_filter]
  simp [walshCharacter]

private theorem expect_rieszProduct_mul_walsh {d : ℕ} (ε : ℝ) (A : Finset (Fin d)) :
    (𝔼 e : Fin d → Bool, rieszProduct ε e * walshCharacter A e) = ε ^ A.card := by
  classical
  simp_rw [rieszProduct, walshCharacter_product_univ, ← Finset.prod_mul_distrib]
  rw [expect_product_coordinates (fun i : Fin d => fun b : Bool =>
    (1 + ε * walshSign b) * (if i ∈ A then walshSign b else 1))]
  have h (i : Fin d) : (𝔼 b : Bool,
      (1 + ε * walshSign b) * (if i ∈ A then walshSign b else 1)) =
        if i ∈ A then ε else 1 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
    by_cases hi : i ∈ A <;> simp [hi, walshSign] <;> ring
  simp only [h]
  rw [← Finset.prod_filter]
  simp

private theorem expect_walshCharacter {d : ℕ} (A : Finset (Fin d)) :
    (𝔼 e : Fin d → Bool, walshCharacter A e) = if A = ∅ then 1 else 0 := by
  have h := expect_rieszProduct_mul_walsh 0 A
  simp only [rieszProduct, zero_mul, add_zero, Finset.prod_const_one, one_mul] at h
  rw [h, zero_pow_eq]
  simp [Finset.card_eq_zero]

/-- The exact Walsh coefficients of the finite signed Riesz kernel. -/
theorem rieszWalshKernel_coefficient {d : ℕ} (ε : ℝ) (A : Finset (Fin d)) :
    (𝔼 e : Fin d → Bool, rieszWalshKernel ε e * walshCharacter A e) =
      (ε ^ A.card - (if A = ∅ then 1 else 0)) / ε := by
  have heq (e : Fin d → Bool) : rieszWalshKernel ε e * walshCharacter A e =
      (rieszProduct ε e * walshCharacter A e - walshCharacter A e) / ε := by
    unfold rieszWalshKernel
    ring
  simp only [heq, ← Finset.expect_div, Finset.expect_sub_distrib,
    expect_rieszProduct_mul_walsh, expect_walshCharacter]

theorem rieszWalshKernel_singleton {d : ℕ} {ε : ℝ} (hε : ε ≠ 0) (i : Fin d) :
    (𝔼 e : Fin d → Bool, rieszWalshKernel ε e * walshCharacter {i} e) = 1 := by
  rw [rieszWalshKernel_coefficient]
  simp [hε]

theorem rieszWalshKernel_higher_le {d : ℕ} {ε : ℝ} (hε : 0 < ε) (hε₀ : ε ≤ 1)
    {A : Finset (Fin d)} (hA : 2 ≤ A.card) :
    |𝔼 e : Fin d → Bool, rieszWalshKernel ε e * walshCharacter A e| ≤ ε := by
  have hne : A ≠ ∅ := by
    intro h
    simp [h] at hA
  simp only [rieszWalshKernel_coefficient, hne, ite_false, sub_zero]
  rw [abs_of_nonneg (div_nonneg (pow_nonneg hε.le _) hε.le), div_le_iff₀ hε]
  simpa only [pow_two] using pow_le_pow_of_le_one hε.le hε₀ hA

theorem rieszWalshKernel_L1_bound {d : ℕ} {ε : ℝ} (hε : 0 < ε) (hε₀ : ε ≤ 1) :
    (𝔼 e : Fin d → Bool, |rieszWalshKernel ε e|) ≤ 2 / ε := by
  have hp (e : Fin d → Bool) : 0 ≤ rieszProduct ε e := by
    unfold rieszProduct
    refine Finset.prod_nonneg fun i _ => ?_
    cases e i <;> simp [walshSign] <;> linarith
  have hmean : (𝔼 e : Fin d → Bool, rieszProduct ε e) = 1 := by
    simpa only [walshCharacter, Finset.prod_empty, mul_one, Finset.card_empty, pow_zero] using
      expect_rieszProduct_mul_walsh ε (∅ : Finset (Fin d))
  calc
    _ ≤ 𝔼 e : Fin d → Bool, (rieszProduct ε e + 1) / ε := by
      apply Finset.expect_le_expect
      intro e _
      rw [rieszWalshKernel, abs_div, abs_of_pos hε]
      apply div_le_div_of_nonneg_right _ hε.le
      rw [abs_le]
      constructor <;> linarith [hp e]
    _ = _ := by rw [← Finset.expect_div, Finset.expect_add_distrib, Fintype.expect_const, hmean]; norm_num

/-- The coordinate signs on the uniform sign cube are orthonormal. -/
theorem expect_coordinateSign_mul {d : ℕ} (i j : Fin d) :
    (𝔼 e : Fin d → Bool, (if e i then (1 : ℝ) else -1) *
      (if e j then (1 : ℝ) else -1)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    have ha (e : Fin d → Bool) : (if e i then (1 : ℝ) else -1) *
        (if e i then (1 : ℝ) else -1) = 1 := by cases e i <;> norm_num
    simp only [ha, ite_true, Fintype.expect_const]
  · have ha (e : Fin d → Bool) : (if e i then (1 : ℝ) else -1) *
        (if e j then (1 : ℝ) else -1) = walshCharacter {i,j} e := by
      rw [walshCharacter, Finset.prod_pair h]
      rfl
    simp only [ha, expect_walshCharacter, h, ite_false]
    simp

def walshCoefficient {d : ℕ} (f : (Fin d → Bool) → ℝ) (A : Finset (Fin d)) : ℝ :=
  𝔼 e : Fin d → Bool, f e * walshCharacter A e

private theorem walsh_expect_mul {d : ℕ} (A B : Finset (Fin d)) :
    (𝔼 e : Fin d → Bool, walshCharacter A e * walshCharacter B e) =
      if A = B then 1 else 0 := by
  classical
  simp_rw [walshCharacter_product_univ, ← Finset.prod_mul_distrib]
  rw [expect_product_coordinates (fun i : Fin d => fun b : Bool =>
    (if i ∈ A then walshSign b else 1) * (if i ∈ B then walshSign b else 1))]
  have h (i : Fin d) : (𝔼 b : Bool,
      (if i ∈ A then walshSign b else 1) * (if i ∈ B then walshSign b else 1)) =
      if (i ∈ A ↔ i ∈ B) then 1 else 0 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> norm_num [ha, hb, walshSign]
  simp only [h]
  by_cases hab : A = B
  · subst B
    simp
  · rw [if_neg hab]
    obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ A ↔ i ∈ B) := by
      simpa only [Finset.ext_iff, not_forall] using hab
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem sum_walsh_pair {d : ℕ} (e f : Fin d → Bool) :
    (∑ A : Finset (Fin d), walshCharacter A e * walshCharacter A f) =
      if e = f then (Fintype.card (Fin d → Bool) : ℝ) else 0 := by
  classical
  simp_rw [walshCharacter, ← Finset.prod_mul_distrib]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  have h (i : Fin d) : 1 + walshSign (e i) * walshSign (f i) =
      if e i = f i then 2 else 0 := by
    cases e i <;> cases f i <;> norm_num [walshSign]
  simp only [h]
  by_cases hef : e = f
  · subst f
    simp [Fintype.card_bool]
  · rw [if_neg hef]
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ f i := by
      simpa only [funext_iff, not_forall] using hef
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Fourier inversion for a real table on the finite sign cube. -/
theorem walsh_inversion {d : ℕ} (f : (Fin d → Bool) → ℝ) (e : Fin d → Bool) :
    (∑ A : Finset (Fin d), walshCoefficient f A * walshCharacter A e) = f e := by
  classical
  calc
    _ = 𝔼 b : Fin d → Bool, f b * (∑ A : Finset (Fin d),
          walshCharacter A b * walshCharacter A e) := by
      simp only [walshCoefficient, Finset.expect_mul, ← Finset.expect_sum_comm,
        Finset.mul_sum, mul_assoc]
    _ = _ := by
      simp only [sum_walsh_pair, mul_ite, mul_zero, Fintype.expect_eq_sum_div_card,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hcard : (Fintype.card (Fin d → Bool) : ℝ) ≠ 0 := by
        exact_mod_cast Fintype.card_pos.ne'
      exact mul_div_cancel_right₀ _ hcard

private theorem walsh_coeff_synthesis {d : ℕ} (a : Finset (Fin d) → ℝ) (B : Finset (Fin d)) :
    walshCoefficient (fun e => ∑ A : Finset (Fin d), a A * walshCharacter A e) B = a B := by
  classical
  simp only [walshCoefficient, Finset.sum_mul, mul_assoc, Finset.expect_sum_comm,
    ← Finset.mul_expect, walsh_expect_mul, mul_ite, mul_one, mul_zero]
  simp

/-- Parseval's identity for the normalized counting measure on the sign cube. -/
theorem walsh_parseval {d : ℕ} (f : (Fin d → Bool) → ℝ) :
    (𝔼 e : Fin d → Bool, (f e) ^ 2) = ∑ A : Finset (Fin d), (walshCoefficient f A) ^ 2 := by
  calc
    _ = 𝔼 e : Fin d → Bool, (∑ A : Finset (Fin d),
          walshCoefficient f A * walshCharacter A e) * f e := by
      simp only [walsh_inversion, pow_two]
    _ = _ := by
      simp only [Finset.sum_mul, Finset.expect_sum_comm, mul_assoc, ← Finset.mul_expect,
        pow_two, walshCoefficient]
      congr 1
      funext A
      have hm : (fun i => walshCharacter A i * f i) =
          (fun i => f i * walshCharacter A i) := funext fun i => mul_comm _ _
      rw [hm]

/-- Applying the Riesz Fourier multiplier to a scalar table with no singleton
coefficients reduces its normalized squared L² norm by a factor at most `ε ^ 2`. -/
theorem rieszWalsh_residual_l2 {d : ℕ} {ε : ℝ} (hε : 0 < ε) (hε₀ : ε ≤ 1)
    (f : (Fin d → Bool) → ℝ) (hf : ∀ i : Fin d, walshCoefficient f {i} = 0) :
    (𝔼 e : Fin d → Bool, (∑ A : Finset (Fin d),
        walshCoefficient (rieszWalshKernel ε) A *
        walshCoefficient f A * walshCharacter A e) ^ 2) ≤
      ε ^ 2 * (𝔼 e : Fin d → Bool, (f e) ^ 2) := by
  rw [walsh_parseval, walsh_parseval, Finset.mul_sum]
  simp only [walsh_coeff_synthesis]
  refine Finset.sum_le_sum fun A _ => ?_
  rw [mul_pow]
  by_cases hA : A.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hA
    simp [hf i]
  · have hcoef : |walshCoefficient (rieszWalshKernel ε) A| ≤ ε := by
      by_cases h0 : A = ∅
      · subst A
        simp [walshCoefficient, rieszWalshKernel_coefficient, hε.le]
      · exact rieszWalshKernel_higher_le hε hε₀ (by
          have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
          omega)
    have hsquare : walshCoefficient (rieszWalshKernel ε) A ^ 2 ≤ ε ^ 2 :=
      sq_le_sq.mpr (hcoef.trans_eq (abs_of_pos hε).symm)
    exact mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)

private def walshFlip {d : ℕ} (b : Fin d → Bool) : (Fin d → Bool) ≃ (Fin d → Bool) where
  toFun e i := if b i then e i else !(e i)
  invFun e i := if b i then e i else !(e i)
  left_inv e := by funext i; cases hb : b i <;> simp [hb]
  right_inv e := by funext i; cases hb : b i <;> simp [hb]

private theorem walsh_character_flip {d : ℕ} (A : Finset (Fin d)) (b e : Fin d → Bool) :
    walshCharacter A (walshFlip b e) = walshCharacter A b * walshCharacter A e := by
  simp only [walshCharacter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hb : b i <;> cases he : e i <;> norm_num [walshFlip, walshSign, hb, he]

/-- Convolution on the sign cube with respect to normalized counting measure. -/
def walshConvolution {d : ℕ} {X : Type} [AddCommGroup X] [Module ℝ X]
    (k : (Fin d → Bool) → ℝ) (f : (Fin d → Bool) → X) (e : Fin d → Bool) : X :=
  (Fintype.card (Fin d → Bool) : ℝ)⁻¹ • ∑ b : Fin d → Bool, k b • f (walshFlip b e)

theorem map_walshConvolution {d : ℕ} {X Z : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Z] [Module ℝ Z] (L : X →ₗ[ℝ] Z) (k : (Fin d → Bool) → ℝ)
    (f : (Fin d → Bool) → X) (e : Fin d → Bool) :
    L (walshConvolution k f e) = walshConvolution k (fun b => L (f b)) e := by
  simp only [walshConvolution, map_smul, map_sum]

theorem walshConvolution_fourier {d : ℕ} (k f : (Fin d → Bool) → ℝ) (e : Fin d → Bool) :
    walshConvolution k f e = ∑ A : Finset (Fin d),
      walshCoefficient k A * walshCoefficient f A * walshCharacter A e := by
  calc
    _ = 𝔼 b : Fin d → Bool, k b * f (walshFlip b e) := by
      rw [Fintype.expect_eq_sum_div_card, walshConvolution, smul_eq_mul, div_eq_inv_mul]
      simp only [smul_eq_mul]
    _ = 𝔼 b : Fin d → Bool, ∑ A : Finset (Fin d),
        (k b * walshCharacter A b) * (walshCoefficient f A * walshCharacter A e) := by
      congr 1
      funext b
      rw [← walsh_inversion f (walshFlip b e), Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [walsh_character_flip]
      ring
    _ = _ := by
      simp only [Finset.expect_sum_comm, ← Finset.expect_mul]
      simp only [walshCoefficient, mul_assoc]

theorem walshConvolution_coefficient {d : ℕ} (k f : (Fin d → Bool) → ℝ)
    (A : Finset (Fin d)) :
    walshCoefficient (walshConvolution k f) A = walshCoefficient k A * walshCoefficient f A := by
  have heq : walshConvolution k f = fun e => ∑ B : Finset (Fin d),
      (walshCoefficient k B * walshCoefficient f B) * walshCharacter B e :=
    funext (walshConvolution_fourier k f)
  rw [heq, walsh_coeff_synthesis]

/-- Young's convolution bound on the finite sign cube, for arbitrary normed
real ranges. The same constant holds after normalizing the L² norm. -/
theorem walshConvolution_norm_le {d : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (k : (Fin d → Bool) → ℝ) (f : (Fin d → Bool) → X) :
    ‖WithLp.toLp 2 (walshConvolution k f)‖ ≤
      (𝔼 b : Fin d → Bool, |k b|) * ‖WithLp.toLp 2 f‖ := by
  let V (b : Fin d → Bool) : PiLp 2 (fun _ : Fin d → Bool => X) :=
    WithLp.toLp 2 fun e => f (walshFlip b e)
  have hV (b : Fin d → Bool) : ‖V b‖ = ‖WithLp.toLp 2 f‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    exact Fintype.sum_equiv (walshFlip b) (fun e => ‖f (walshFlip b e)‖ ^ 2)
      (fun e => ‖f e‖ ^ 2) (fun _ => rfl)
  let N : ℝ := Fintype.card (Fin d → Bool)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hform : WithLp.toLp 2 (walshConvolution k f) = N⁻¹ • ∑ b, k b • V b := by
    apply PiLp.ext
    intro e
    simp only [walshConvolution, N, V, WithLp.ofLp_smul, WithLp.ofLp_sum,
      Pi.smul_apply, Finset.sum_apply]
  rw [hform, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN)]
  calc
    _ ≤ N⁻¹ * ∑ b, ‖k b • V b‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN)
    _ = _ := by
      simp only [norm_smul, hV, ← Finset.sum_mul, Fintype.expect_eq_sum_div_card, Real.norm_eq_abs]
      change N⁻¹ * ((∑ b, |k b|) * ‖WithLp.toLp 2 f‖) = _
      rw [← mul_assoc, ← div_eq_inv_mul]

/-- The scalar convolution estimate needed to control the higher-order
remainder after the Riesz multiplier. -/
theorem rieszWalsh_convolution_residual_l2 {d : ℕ} {ε : ℝ} (hε : 0 < ε) (hε₀ : ε ≤ 1)
    (f : (Fin d → Bool) → ℝ) (hf : ∀ i : Fin d, walshCoefficient f {i} = 0) :
    (𝔼 e : Fin d → Bool, (walshConvolution (rieszWalshKernel ε) f e) ^ 2) ≤
      ε ^ 2 * (𝔼 e : Fin d → Bool, (f e) ^ 2) := by
  simp only [walshConvolution_fourier]
  exact rieszWalsh_residual_l2 hε hε₀ f hf

theorem walsh_plancherel {d : ℕ} (f g : (Fin d → Bool) → ℝ) :
    (𝔼 e : Fin d → Bool, f e * g e) =
      ∑ A : Finset (Fin d), walshCoefficient f A * walshCoefficient g A := by
  calc
    _ = 𝔼 e : Fin d → Bool, (∑ A : Finset (Fin d),
          walshCoefficient f A * walshCharacter A e) * g e := by
      simp only [walsh_inversion]
    _ = _ := by
      simp only [Finset.sum_mul, Finset.expect_sum_comm, mul_assoc, ← Finset.mul_expect,
        walshCoefficient]
      congr 1
      funext A
      have hm : (fun i => walshCharacter A i * g i) =
          (fun i => g i * walshCharacter A i) := funext fun i => mul_comm _ _
      rw [hm]

/-- The scalar table after its singleton Walsh component is removed. -/
def walshHigher {d : ℕ} (f : (Fin d → Bool) → ℝ) (e : Fin d → Bool) : ℝ :=
  f e - ∑ A : Finset (Fin d), (if A.card = 1 then walshCoefficient f A else 0) *
    walshCharacter A e

/-- The singleton-free part of a Banach-valued sign table. -/
def walshHigherVector {d : ℕ} {X : Type} [AddCommGroup X] [Module ℝ X]
    (f : (Fin d → Bool) → X) (e : Fin d → Bool) : X :=
  f e - ∑ A : Finset (Fin d), if A.card = 1 then
    walshCharacter A e • ((Fintype.card (Fin d → Bool) : ℝ)⁻¹ •
      ∑ b : Fin d → Bool, walshCharacter A b • f b) else 0

theorem eval_walshHigherVector {d : ℕ} {X : Type} [AddCommGroup X] [Module ℝ X]
    (L : X →ₗ[ℝ] ℝ) (f : (Fin d → Bool) → X) (e : Fin d → Bool) :
    L (walshHigherVector f e) = walshHigher (fun b => L (f b)) e := by
  simp only [walshHigherVector, walshHigher, map_sub, map_sum, apply_ite, map_zero, map_smul,
    smul_eq_mul, walshCoefficient, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, ite_mul, zero_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro A _
  split_ifs
  · simp only [mul_comm (walshCharacter A _) (L (f _))]
    exact mul_comm _ _
  · rfl

theorem walshHigher_coefficient {d : ℕ} (f : (Fin d → Bool) → ℝ) (A : Finset (Fin d)) :
    walshCoefficient (walshHigher f) A = if A.card = 1 then 0 else walshCoefficient f A := by
  have h : walshCoefficient (walshHigher f) A = walshCoefficient f A -
      walshCoefficient (fun e => ∑ B : Finset (Fin d),
        (if B.card = 1 then walshCoefficient f B else 0) * walshCharacter B e) A := by
    simp only [walshCoefficient, walshHigher, sub_mul, Finset.expect_sub_distrib]
  rw [h, walsh_coeff_synthesis]
  split_ifs <;> ring

theorem walshHigher_norm_l2 {d : ℕ} (f : (Fin d → Bool) → ℝ) :
    (𝔼 e : Fin d → Bool, (walshHigher f e) ^ 2) ≤ (𝔼 e : Fin d → Bool, (f e) ^ 2) := by
  rw [walsh_parseval, walsh_parseval]
  refine Finset.sum_le_sum fun A _ => ?_
  rw [walshHigher_coefficient]
  split_ifs
  · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using sq_nonneg (walshCoefficient f A)
  · exact le_rfl

/-- Cross-pairing in Pisier's one-step construction. The singleton term has
exact coefficient one. The remaining pairing comes entirely from the
singleton-free parts of both tables. -/
theorem rieszWalsh_pairing_split {d : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (f g : (Fin d → Bool) → ℝ) :
    (𝔼 e : Fin d → Bool, walshConvolution (rieszWalshKernel ε) f e * g e) =
      (∑ A : Finset (Fin d), if A.card = 1 then
        walshCoefficient f A * walshCoefficient g A else 0) +
      (𝔼 e : Fin d → Bool, walshConvolution (rieszWalshKernel ε) (walshHigher f) e *
        walshHigher g e) := by
  rw [walsh_plancherel, walsh_plancherel, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [walshConvolution_coefficient, walshHigher_coefficient]
  by_cases hA : A.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hA
    have hk : walshCoefficient (rieszWalshKernel ε) ({i} : Finset (Fin d)) = 1 :=
      rieszWalshKernel_singleton hε i
    simp [hk]
  · simp [hA]

end ScalarPlusNuclear.Proofs

end

-- SignedPermutationAverage
noncomputable section

open scoped BigOperators Matrix
open Matrix

namespace ScalarPlusNuclear.Proofs

private def permutationSign {k : ℕ} (ε : Fin k → Bool) (i : Fin k) : ℝ :=
  if ε i then 1 else -1

private theorem permutationSign_mul_self {k : ℕ} (ε : Fin k → Bool) (i : Fin k) :
    permutationSign ε i * permutationSign ε i = 1 := by
  cases h : ε i <;> simp [permutationSign, h]

private def signDiagonal {k : ℕ} (ε : Fin k → Bool) : Matrix (Fin k) (Fin k) ℝ :=
  diagonal (permutationSign ε)

private theorem star_signDiagonal {k : ℕ} (ε : Fin k → Bool) :
    star (signDiagonal ε) = signDiagonal ε := by
  ext i j
  by_cases h : i = j <;> simp [signDiagonal, Matrix.star_apply, h, eq_comm]

private theorem signDiagonal_mem_unitary {k : ℕ} (ε : Fin k → Bool) :
    signDiagonal ε ∈ unitary (Matrix (Fin k) (Fin k) ℝ) := by
  rw [Unitary.mem_iff, star_signDiagonal]
  simp [signDiagonal, diagonal_mul_diagonal, permutationSign_mul_self]

private theorem permMatrix_mem_unitary {k : ℕ} (p : Equiv.Perm (Fin k)) :
    p.permMatrix ℝ ∈ unitary (Matrix (Fin k) (Fin k) ℝ) := by
  rw [Unitary.mem_iff]
  change (p.permMatrix ℝ).conjTranspose * p.permMatrix ℝ = 1 ∧
    p.permMatrix ℝ * (p.permMatrix ℝ).conjTranspose = 1
  simp only [conjTranspose_permMatrix, ← permMatrix_mul, inv_mul_cancel,
    mul_inv_cancel, permMatrix_one, and_self]

/-- The signed permutation acting on the first coordinate block. -/
def signedPermutationMatrix {k : ℕ} (p : Equiv.Perm (Fin k)) (ε : Fin k → Bool) :
    Matrix (Fin k) (Fin k) ℝ :=
  signDiagonal ε * p.permMatrix ℝ

theorem signedPermutationMatrix_mem_unitary {k : ℕ} (p : Equiv.Perm (Fin k)) (ε : Fin k → Bool) :
    signedPermutationMatrix p ε ∈ unitary (Matrix (Fin k) (Fin k) ℝ) :=
  (unitary _).mul_mem (signDiagonal_mem_unitary ε) (permMatrix_mem_unitary p)

private theorem expect_perm_apply {k : ℕ} (f : Fin k → ℝ) (i : Fin k) :
    (𝔼 p : Equiv.Perm (Fin k), f (p i)) = (∑ j, f j) / (k : ℝ) := by
  let : Nonempty (Fin k) := ⟨i⟩
  have heq (j : Fin k) : (𝔼 p : Equiv.Perm (Fin k), f (p i)) =
      𝔼 p : Equiv.Perm (Fin k), f (p j) := by
    apply Fintype.expect_equiv (Equiv.mulRight (Equiv.swap j i))
    intro p
    change f (p i) = f (p (Equiv.swap j i j))
    rw [Equiv.swap_apply_left]
  calc
    (𝔼 p : Equiv.Perm (Fin k), f (p i)) =
        𝔼 j : Fin k, 𝔼 p : Equiv.Perm (Fin k), f (p j) := by
      simp only [← heq, Fintype.expect_const]
    _ = 𝔼 p : Equiv.Perm (Fin k), 𝔼 j : Fin k, f (p j) := Finset.expect_comm ..
    _ = (∑ j, f j) / (k : ℝ) := by
      have hp (p : Equiv.Perm (Fin k)) : (𝔼 j : Fin k, f (p j)) = 𝔼 j : Fin k, f j :=
        Fintype.expect_equiv p _ _ (fun _ => rfl)
      simp_rw [hp, Fintype.expect_const,
        Fintype.expect_eq_sum_div_card, Fintype.card_fin]

theorem signedPermutationMatrix_conj_apply {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (p : Equiv.Perm (Fin k)) (ε : Fin k → Bool) (i j : Fin k) :
    (signedPermutationMatrix p ε * A * star (signedPermutationMatrix p ε)) i j =
      permutationSign ε i * permutationSign ε j * A (p i) (p j) := by
  rw [signedPermutationMatrix, star_mul, star_signDiagonal]
  have hp : star (p.permMatrix ℝ) = (p⁻¹).permMatrix ℝ := conjTranspose_permMatrix p
  rw [hp]
  simp only [mul_assoc]
  rw [signDiagonal, diagonal_mul]
  rw [← mul_assoc A, PEquiv.mul_toMatrix_toPEquiv,
    ← mul_assoc, PEquiv.toMatrix_toPEquiv_mul]
  rw [mul_diagonal]
  simp only [submatrix_apply, id_eq, Equiv.Perm.inv_def, Equiv.symm_symm]
  ring

/-- Averaging conjugation over signed permutations gives the scalar matrix with the same trace. -/
theorem expect_signedPermutationMatrix_conj_apply {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (i j : Fin k) :
    (𝔼 p : Equiv.Perm (Fin k), 𝔼 ε : Fin k → Bool,
      (signedPermutationMatrix p ε * A * star (signedPermutationMatrix p ε)) i j) =
      (if i = j then A.trace / (k : ℝ) else 0) := by
  simp_rw [signedPermutationMatrix_conj_apply, ← Finset.expect_mul]
  have hsign : (𝔼 ε : Fin k → Bool, permutationSign ε i * permutationSign ε j) =
      if i = j then 1 else 0 := expect_coordinateSign_mul i j
  rw [show (𝔼 p : Equiv.Perm (Fin k),
      (𝔼 ε : Fin k → Bool, permutationSign ε i * permutationSign ε j) * A (p i) (p j)) =
      𝔼 p : Equiv.Perm (Fin k), (if i = j then 1 else 0) * A (p i) (p j) by rw [hsign]]
  by_cases h : i = j
  · subst j
    simpa only [ite_true, one_mul, Matrix.trace, Matrix.diag_apply] using
      expect_perm_apply (fun j => A j j) i
  · simp [h]

private theorem star_reindexRingEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    star (reindexRingEquiv ℝ e A) = reindexRingEquiv ℝ e (star A) :=
  conjTranspose_reindex e e A

/-- Zero-pad a matrix on the second block, then transport its coordinates. -/
def matrixPadLeft {k r n : ℕ} (e : Fin k ⊕ Fin r ≃ Fin n)
    (A : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  reindexRingEquiv ℝ e (fromBlocks A 0 0 0)

/-- A signed permutation on the first block, extended by the identity. -/
def signedPermutationFrame {k r n : ℕ} (e : Fin k ⊕ Fin r ≃ Fin n)
    (p : Equiv.Perm (Fin k)) (ε : Fin k → Bool) : OrthogonalFrame n := by
  let S := signedPermutationMatrix p ε
  let B : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ := fromBlocks S 0 0 1
  refine ⟨reindexRingEquiv ℝ e B, ?_⟩
  obtain ⟨hl, hr⟩ := Unitary.mem_iff.mp (signedPermutationMatrix_mem_unitary p ε)
  change S.conjTranspose * S = 1 at hl
  change S * S.conjTranspose = 1 at hr
  have hB : B.conjTranspose * B = 1 ∧ B * B.conjTranspose = 1 := by
    simp only [B, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one,
      fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, hl, hr, fromBlocks_one, and_self]
  rw [Unitary.mem_iff, star_reindexRingEquiv, ← map_mul, ← map_mul, ← map_one (reindexRingEquiv ℝ e)]
  exact ⟨congrArg (reindexRingEquiv ℝ e) hB.1, congrArg (reindexRingEquiv ℝ e) hB.2⟩

theorem signedPermutationFrame_conj_matrixPadLeft {k r n : ℕ} (e : Fin k ⊕ Fin r ≃ Fin n)
    (A : Matrix (Fin k) (Fin k) ℝ) (p : Equiv.Perm (Fin k)) (ε : Fin k → Bool) :
    (signedPermutationFrame e p ε).val * matrixPadLeft e A * star (signedPermutationFrame e p ε).val =
      matrixPadLeft e (signedPermutationMatrix p ε * A * star (signedPermutationMatrix p ε)) := by
  simp only [signedPermutationFrame, matrixPadLeft, star_reindexRingEquiv, ← map_mul]
  congr 1
  let S := signedPermutationMatrix p ε
  change fromBlocks S 0 0 (1 : Matrix (Fin r) (Fin r) ℝ) * fromBlocks A 0 0 0 *
      (fromBlocks S 0 0 (1 : Matrix (Fin r) (Fin r) ℝ)).conjTranspose =
    fromBlocks (S * A * S.conjTranspose) 0 0 0
  simp only [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one,
    fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- Conjugating a matrix supported on the first block by uniformly averaged
signed permutations on that block replaces it by its trace per coordinate on
the first block and zero on the second block. -/
theorem expect_signedPermutationFrame_conj_apply {k r n : ℕ} (e : Fin k ⊕ Fin r ≃ Fin n)
    (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin n) :
    (𝔼 p : Equiv.Perm (Fin k), 𝔼 ε : Fin k → Bool,
      ((signedPermutationFrame e p ε).val * matrixPadLeft e A *
        star (signedPermutationFrame e p ε).val) i j) =
      matrixPadLeft e ((A.trace / (k : ℝ)) • 1) i j := by
  simp_rw [signedPermutationFrame_conj_matrixPadLeft, matrixPadLeft, coe_reindexRingEquiv,
    reindex_apply, submatrix_apply]
  cases hi : e.symm i <;> cases hj : e.symm j
  <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, Fintype.expect_const]
  rw [expect_signedPermutationMatrix_conj_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem expect_signedPermutationFrame_conj {k r n : ℕ} (e : Fin k ⊕ Fin r ≃ Fin n)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    (𝔼 p : Equiv.Perm (Fin k), 𝔼 ε : Fin k → Bool,
      (signedPermutationFrame e p ε).val * matrixPadLeft e A *
        star (signedPermutationFrame e p ε).val) =
      matrixPadLeft e ((A.trace / (k : ℝ)) • 1) := by
  ext i j
  let f := Matrix.entryLinearMap ℚ≥0 ℝ i j
  change f (𝔼 p : Equiv.Perm (Fin k), 𝔼 ε : Fin k → Bool,
    (signedPermutationFrame e p ε).val * matrixPadLeft e A *
      star (signedPermutationFrame e p ε).val) =
    f (matrixPadLeft e ((A.trace / (k : ℝ)) • 1))
  simp_rw [map_expect f]
  exact expect_signedPermutationFrame_conj_apply e A i j

theorem matrixPadLeft_smul {k r n : ℕ} (e : Fin k ⊕ Fin r ≃ Fin n)
    (c : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    matrixPadLeft e (c • A) = c • matrixPadLeft e A := by
  ext i j
  simp only [matrixPadLeft, coe_reindexRingEquiv, Matrix.smul_apply, reindex_apply, submatrix_apply]
  cases e.symm i <;> cases e.symm j <;> simp

theorem trace_matrixPadLeft {k r n : ℕ} (e : Fin k ⊕ Fin r ≃ Fin n)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    (matrixPadLeft e A).trace = A.trace := by
  simp only [matrixPadLeft, coe_reindexRingEquiv, Matrix.trace, Matrix.diag_apply, reindex_apply,
    submatrix_apply]
  rw [e.symm.sum_comp (fun i => fromBlocks A 0 0 (0 : Matrix (Fin r) (Fin r) ℝ) i i),
    Fintype.sum_sum_type]
  simp

end ScalarPlusNuclear.Proofs

end

-- SparseProjectionHaarMatrix
noncomputable section

open Matrix
open Filter
open scoped InnerProductSpace Matrix Topology

namespace ScalarPlusNuclear.Proofs

private theorem matrixPadLeft_one_unitVec_left {k r n : ℕ} (e : Fin k ⊕ Fin r ≃ Fin n)
    (j : Fin k) : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (matrixPadLeft e 1)
      (unitVec ℝ (e (Sum.inl j))) = unitVec ℝ (e (Sum.inl j)) := by
  ext i
  change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (matrixPadLeft e 1)
    (unitVec ℝ (e (Sum.inl j)))).ofLp i = (unitVec ℝ (e (Sum.inl j))).ofLp i
  simp only [Matrix.ofLp_toEuclideanCLM, unitVec, PiLp.ofLp_single, Matrix.mulVec_single_one,
    Matrix.col_apply, matrixPadLeft, coe_reindexRingEquiv, reindex_apply, submatrix_apply,
    Equiv.symm_apply_apply]
  cases hq : e.symm i with
  | inl q =>
    have he : e (Sum.inl q) = i := by rw [← hq, e.apply_symm_apply]
    subst i
    simp [Matrix.one_apply, Pi.single_apply]
  | inr q =>
    have he : e (Sum.inr q) = i := by rw [← hq, e.apply_symm_apply]
    subst i
    simp

private theorem matrixPadLeft_one_unitVec_right {k r n : ℕ} (e : Fin k ⊕ Fin r ≃ Fin n)
    (j : Fin r) : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (matrixPadLeft e 1)
      (unitVec ℝ (e (Sum.inr j))) = 0 := by
  ext i
  change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (matrixPadLeft e 1)
    (unitVec ℝ (e (Sum.inr j)))).ofLp i = 0
  simp only [Matrix.ofLp_toEuclideanCLM, unitVec, PiLp.ofLp_single, Matrix.mulVec_single_one,
    Matrix.col_apply, matrixPadLeft, coe_reindexRingEquiv, reindex_apply, submatrix_apply,
    Equiv.symm_apply_apply]
  cases e.symm i <;> simp

theorem matrixPadLeft_one_toEuclideanCLM {k r n : ℕ} (e : Fin k ⊕ Fin r ≃ Fin n) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (matrixPadLeft e 1) =
      (Submodule.span ℝ (Set.range fun j : Fin k => unitVec ℝ (e (Sum.inl j)))).starProjection := by
  let V := Submodule.span ℝ (Set.range fun j : Fin k => unitVec ℝ (e (Sum.inl j)))
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
  intro i
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (matrixPadLeft e 1) (unitVec ℝ i) =
    V.starProjection (unitVec ℝ i)
  cases hj : e.symm i with
  | inl j =>
    have he : e (Sum.inl j) = i := by rw [← hj, e.apply_symm_apply]
    rw [← he, matrixPadLeft_one_unitVec_left]
    have hjV : unitVec ℝ (e (Sum.inl j)) ∈ V := Submodule.subset_span (Set.mem_range_self j)
    exact ((V.starProjection_eq_self_iff).mpr hjV).symm
  | inr j =>
    have he : e (Sum.inr j) = i := by rw [← hj, e.apply_symm_apply]
    rw [← he, matrixPadLeft_one_unitVec_right]
    have hle : V ≤ (ℝ ∙ unitVec ℝ (e (Sum.inr j)))ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨q, rfl⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      simp [unitVec, EuclideanSpace.inner_single_left]
    have horth : unitVec ℝ (e (Sum.inr j)) ∈ Vᗮ := by
      apply Submodule.orthogonal_le hle
      rw [Submodule.orthogonal_orthogonal]
      exact Submodule.mem_span_singleton_self _
    exact ((V.starProjection_apply_eq_zero_iff).mpr horth).symm

/-- The projection onto the selected Haar columns is conjugate to the padded identity. -/
theorem submoduleProjectionMatrix_span_orthogonalFramesAct {k r n : ℕ}
    (e : Fin k ⊕ Fin r ≃ Fin n) (u : OrthogonalFrame n) :
    submoduleProjectionMatrix (Submodule.span ℝ (Set.range
      (orthogonalFramesAct u (fun j : Fin k => unitVec ℝ (e (Sum.inl j)))))) =
      u.val * matrixPadLeft e 1 * star u.val := by
  let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  let f := orthogonalFrameAction u
  let V := Submodule.span ℝ (Set.range fun j : Fin k => unitVec ℝ (e (Sum.inl j)))
  have hspan : V.map (f.toLinearEquiv : _ →ₗ[ℝ] _) =
      Submodule.span ℝ (Set.range (orthogonalFramesAct u (fun j : Fin k => unitVec ℝ (e (Sum.inl j))))) := by
    dsimp only [V]
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hstar (x : Hilb ℝ n) : T (star u.val) x = f.symm x := by
    rw [show star u.val = (u⁻¹).val from rfl]
    change orthogonalFrameAction u⁻¹ x = f.symm x
    rw [map_inv]
    rfl
  apply T.injective
  change T (submoduleProjectionMatrix _) = T (u.val * matrixPadLeft e 1 * star u.val)
  rw [show T (submoduleProjectionMatrix _) = _ from toEuclideanCLM_submoduleProjectionMatrix _,
    map_mul, map_mul]
  apply ContinuousLinearMap.ext
  intro x
  change (Submodule.span ℝ (Set.range
    (orthogonalFramesAct u (fun j : Fin k => unitVec ℝ (e (Sum.inl j)))))).starProjection x =
    f (T (matrixPadLeft e 1) (T (star u.val) x))
  rw [hstar, show T (matrixPadLeft e 1) = V.starProjection from matrixPadLeft_one_toEuclideanCLM e]
  rw [← hspan, Submodule.starProjection_map_apply]

theorem tendsto_measure_bad_sparseColumnProjectionUpper_of_haar_gram {m : ℕ}
    (hm : 0 < m) (Q : Submodule ℝ (Hilb ℝ m)) {k r N : ℕ → ℕ}
    (e : ∀ n, Fin (k n) ⊕ Fin (r n) ≃ Fin (N n)) {σ α₀ ξ : ℝ}
    (α : ℕ → ℝ) (hα : ∀ᶠ n in atTop, α n ≤ α₀)
    (hGram : ∀ D : Matrix (Fin m) (Fin m) ℝ, ‖frobeniusEncode D‖ ^ 2 ≤ 2 →
      Tendsto (fun n => orthogonalHaar (N n) {u | ¬ CenteredSparseProjectionGramBound
        (u.val * matrixPadLeft (e n) 1 * star u.val) (submoduleProjectionMatrix Q) D σ (α n) ξ})
          atTop (𝓝 0)) :
    Tendsto (fun n => orthogonalHaar (N n) {u | ¬ SparseColumnProjectionUpper
      (Submodule.span ℝ (Set.range (orthogonalFramesAct u
        (fun j : Fin (k n) => unitVec ℝ (e n (Sum.inl j)))))) Q σ α₀ ξ}) atTop (𝓝 0) := by
  let V (n : ℕ) (u : OrthogonalFrame (N n)) := Submodule.span ℝ (Set.range (orthogonalFramesAct u
    (fun j : Fin (k n) => unitVec ℝ (e n (Sum.inl j)))))
  let U (n : ℕ) (u : OrthogonalFrame (N n)) := u.val * matrixPadLeft (e n) 1 * star u.val
  apply tendsto_measure_bad_sparseColumnProjectionUpper_of_centered Q
    (fun n => orthogonalHaar (N n)) V α hα
  have h (n : ℕ) (u : OrthogonalFrame (N n)) : submoduleProjectionMatrix (V n u) = U n u :=
    submoduleProjectionMatrix_span_orthogonalFramesAct (e n) u
  simpa only [h] using tendsto_measure_bad_centeredSparseProjectionBound_of_gram hm
    (submoduleProjectionMatrix Q) (fun n => orthogonalHaar (N n)) U α hGram

end ScalarPlusNuclear.Proofs

end

-- HaarACBlock
noncomputable section

open Filter Set MeasureTheory InnerProductSpace
open scoped ENNReal Topology

namespace ScalarPlusNuclear.Proofs

def haarBlockDim (d m : ℕ) : ℕ := (m + 1) + d + (m + 1)

theorem tendsto_haarBlockDim (d : ℕ) : Tendsto (haarBlockDim d) atTop atTop := by
  refine tendsto_atTop.mpr fun k => (eventually_ge_atTop k).mono fun m hm => ?_
  unfold haarBlockDim
  omega

private def indexInterval {n : ℕ} (start len : ℕ) (hlen : start + len ≤ n) : Fin len ↪ Fin n where
  toFun i := ⟨start + i.val, by omega⟩
  inj' i j h := Fin.ext (show i.val = j.val by
    have he := congrArg Fin.val h
    change start + i.val = start + j.val at he
    omega)

private theorem mem_range_indexInterval {n start len : ℕ} (hlen : start + len ≤ n) (i : Fin n) :
    i ∈ range (indexInterval start len hlen) ↔ start ≤ i.val ∧ i.val < start + len := by
  constructor
  · rintro ⟨j, rfl⟩
    change start ≤ start + j.val ∧ start + j.val < start + len
    omega
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨i.val - start, by omega⟩, Fin.ext ?_⟩
    change start + (i.val - start) = i.val
    omega

def haarWColumns (d m : ℕ) : Fin (m + 1) ↪ Fin (haarBlockDim d m) :=
  indexInterval 0 (m + 1) (by unfold haarBlockDim; omega)

def haarMiddleColumns (d m : ℕ) : Fin d ↪ Fin (haarBlockDim d m) :=
  indexInterval (m + 1) d (by unfold haarBlockDim; omega)

def haarRColumns (d m : ℕ) : Fin (m + 1) ↪ Fin (haarBlockDim d m) :=
  indexInterval (m + 1 + d) (m + 1) (by unfold haarBlockDim; omega)

def haarVColumns (d m : ℕ) : Fin (m + 1 + d) ↪ Fin (haarBlockDim d m) :=
  indexInterval 0 (m + 1 + d) (by unfold haarBlockDim; omega)

def haarSColumns (d m : ℕ) : Fin (d + (m + 1)) ↪ Fin (haarBlockDim d m) :=
  indexInterval (m + 1) (d + (m + 1)) (by unfold haarBlockDim; omega)

def haarVCoordinates (d m : ℕ) : Fin (m + 1 + d) ⊕ Fin (m + 1) ≃ Fin (haarBlockDim d m) :=
  finSumFinEquiv

def haarSCoordinates (d m : ℕ) : Fin (d + (m + 1)) ⊕ Fin (m + 1) ≃ Fin (haarBlockDim d m) :=
  (Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc _ _ _).symm))

@[simp] theorem haarVCoordinates_inl (d m : ℕ) (i : Fin (m + 1 + d)) :
    haarVCoordinates d m (.inl i) = haarVColumns d m i := Fin.ext (Nat.zero_add _).symm

@[simp] theorem haarSCoordinates_inl (d m : ℕ) (i : Fin (d + (m + 1))) :
    haarSCoordinates d m (.inl i) = haarSColumns d m i := Fin.ext rfl

private theorem range_haarVColumns (d m : ℕ) :
    range (haarWColumns d m) ∪ range (haarMiddleColumns d m) = range (haarVColumns d m) := by
  ext i
  simp only [haarWColumns, haarMiddleColumns, haarVColumns, mem_union, mem_range_indexInterval]
  omega

private theorem range_haarSColumns (d m : ℕ) :
    range (haarMiddleColumns d m) ∪ range (haarRColumns d m) = range (haarSColumns d m) := by
  ext i
  simp only [haarMiddleColumns, haarRColumns, haarSColumns, mem_union, mem_range_indexInterval]
  omega

private def haarBasis {n : ℕ} (u : OrthogonalFrame n) : OrthonormalBasis (Fin n) ℝ (Hilb ℝ n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).map (orthogonalFrameAction u)

private theorem haarBasis_apply {n : ℕ} (u : OrthogonalFrame n) (i : Fin n) :
    haarBasis u i = orthogonalFrameAction u (unitVec ℝ i) := by
  simp only [haarBasis, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply, unitVec]

private theorem orthoBasisPart_haarBasis {n k : ℕ} (u : OrthogonalFrame n) (e : Fin k ↪ Fin n) :
    orthoBasisPart (haarBasis u) (range e) = haarSelectedSpan e u := by
  simp only [orthoBasisPart, ← range_comp, haarSelectedSpan]
  apply congrArg (fun f : Fin k → Hilb ℝ n => Submodule.span ℝ (range f))
  funext i
  exact haarBasis_apply u (e i)

def haarACBlock (d m : ℕ) (u : OrthogonalFrame (haarBlockDim d m)) : ACBlock d :=
  blockOfOrthonormalBasis (by unfold haarBlockDim; omega) (haarBasis u)
    (range (haarWColumns d m)) (range (haarRColumns d m)) (haarMiddleColumns d m)

private theorem euclideanSubmodule_hilbertCoordinates {n : ℕ} (U : Submodule ℝ (Hilb ℝ n)) :
    euclideanSubmodule (U.map (hilbertCoordinates n).toLinearMap) = U := by
  change (U.map (hilbertCoordinates n).toLinearMap).map (hilbertCoordinates n).symm.toLinearMap = U
  rw [← Submodule.map_comp, LinearEquiv.symm_comp, Submodule.map_id]

theorem haarACBlock_V (d m : ℕ) (u : OrthogonalFrame (haarBlockDim d m)) :
    euclideanSubmodule (haarACBlock d m u).V = haarSelectedSpan (haarVColumns d m) u := by
  have hV := blockOfOrthonormalBasis_V (N := haarBlockDim d m) (haarACBlock d m u).positive (haarBasis u)
    (range (haarWColumns d m)) (range (haarRColumns d m)) (haarMiddleColumns d m)
  refine (congrArg (euclideanSubmodule (n := haarBlockDim d m)) hV).trans ?_
  rw [range_haarVColumns, euclideanSubmodule_hilbertCoordinates, orthoBasisPart_haarBasis]

theorem haarACBlock_S (d m : ℕ) (u : OrthogonalFrame (haarBlockDim d m)) :
    euclideanSubmodule (haarACBlock d m u).S = haarSelectedSpan (haarSColumns d m) u := by
  have hS := blockOfOrthonormalBasis_S (N := haarBlockDim d m) (haarACBlock d m u).positive (haarBasis u)
    (range (haarWColumns d m)) (range (haarRColumns d m)) (haarMiddleColumns d m)
  refine (congrArg (euclideanSubmodule (n := haarBlockDim d m)) hS).trans ?_
  rw [range_haarSColumns, euclideanSubmodule_hilbertCoordinates, orthoBasisPart_haarBasis]

theorem haarACBlock_R (d m : ℕ) (u : OrthogonalFrame (haarBlockDim d m)) :
    euclideanSubmodule (haarACBlock d m u).R = haarSelectedSpan (haarRColumns d m) u := by
  change euclideanSubmodule ((orthoBasisPart (haarBasis u) (range (haarRColumns d m))).map
    (hilbertCoordinates (haarBlockDim d m)).toLinearMap) = _
  rw [euclideanSubmodule_hilbertCoordinates, orthoBasisPart_haarBasis]

private theorem kashin_of_euclideanSubmodule {n : ℕ} {U : Submodule ℝ (Coordinates n)} {κ : ℝ}
    (h : EuclideanKashin κ (euclideanSubmodule U)) :
    ∀ z ∈ U, κ * Real.sqrt (meanPair z z) ≤ meanL1 z := by
  intro z hz
  exact h (WithLp.toLp 2 z) ((mem_euclideanSubmodule U _).mpr hz)

theorem haarACBlock_invariant (d m : ℕ) (u : OrthogonalFrame (haarBlockDim d m)) {κ : ℝ}
    (hV : EuclideanKashin κ (haarSelectedSpan (haarVColumns d m) u))
    (hS : EuclideanKashin κ (haarSelectedSpan (haarSColumns d m) u))
    (hR : EuclideanKashin κ (haarSelectedSpan (haarRColumns d m) u)) :
    BlockInvariant κ (haarACBlock d m u) := by
  rw [← haarACBlock_V] at hV
  rw [← haarACBlock_S] at hS
  rw [← haarACBlock_R] at hR
  refine blockOfOrthonormalBasis_invariant _ _ _ _ _ ?_ ?_ ?_ ?_
    (kashin_of_euclideanSubmodule hV) (kashin_of_euclideanSubmodule hS) (kashin_of_euclideanSubmodule hR)
  · rw [Set.disjoint_left]
    intro i
    simp only [haarWColumns, haarMiddleColumns, mem_range_indexInterval]
    omega
  · rw [Set.disjoint_left]
    intro i
    simp only [haarMiddleColumns, haarRColumns, mem_range_indexInterval]
    omega
  · rw [Set.disjoint_left]
    intro i
    simp only [haarWColumns, haarRColumns, mem_range_indexInterval]
    omega
  · intro i
    have hi := i.isLt
    unfold haarBlockDim at hi
    simp only [haarWColumns, haarMiddleColumns, haarRColumns, mem_range_indexInterval]
    omega

theorem tendsto_haarACBlock_bad_invariant (d : ℕ) :
    Tendsto (fun m => orthogonalHaar (haarBlockDim d m)
      {u | ¬ BlockInvariant gaussianKashinConstant (haarACBlock d m u)}) atTop (𝓝 0) := by
  let K (n : ℕ) := 2 * ENNReal.ofReal ((1 / 16 : ℝ) ^ n + (1 / 8 : ℝ) ^ n)
  have hK : Tendsto (fun m => K (haarBlockDim d m)) atTop (𝓝 0) :=
    tendsto_haarKashin_bound.comp (tendsto_haarBlockDim d)
  have hsum : Tendsto (fun m => K (haarBlockDim d m) + K (haarBlockDim d m) + K (haarBlockDim d m))
      atTop (𝓝 0) := by simpa using (hK.add hK).add hK
  apply tendsto_order.mpr
  refine ⟨fun r hr => (not_lt_of_ge (show 0 ≤ r from zero_le) hr).elim, ?_⟩
  intro δ hδ
  filter_upwards [(tendsto_order.mp hsum).2 δ hδ, eventually_ge_atTop d] with m hm hdm
  have hn : 0 < haarBlockDim d m := by unfold haarBlockDim; omega
  let BV := {u | ¬ EuclideanKashin gaussianKashinConstant (haarSelectedSpan (haarVColumns d m) u)}
  let BS := {u | ¬ EuclideanKashin gaussianKashinConstant (haarSelectedSpan (haarSColumns d m) u)}
  let BR := {u | ¬ EuclideanKashin gaussianKashinConstant (haarSelectedSpan (haarRColumns d m) u)}
  let μ := orthogonalHaar (haarBlockDim d m)
  have hv : μ BV ≤ K (haarBlockDim d m) := orthogonalHaar_kashin_bad_probability (haarVColumns d m) hn
    (by unfold haarBlockDim; omega)
  have hs : μ BS ≤ K (haarBlockDim d m) := orthogonalHaar_kashin_bad_probability (haarSColumns d m) hn
    (by unfold haarBlockDim; omega)
  have hr : μ BR ≤ K (haarBlockDim d m) := orthogonalHaar_kashin_bad_probability (haarRColumns d m) hn
    (by unfold haarBlockDim; omega)
  have he : {u | ¬ BlockInvariant gaussianKashinConstant (haarACBlock d m u)} ⊆ BV ∪ BS ∪ BR := by
    intro u hu
    by_contra h
    apply hu
    simp only [mem_union, BV, BS, BR, mem_ofPred_eq, not_or, not_not] at h
    exact haarACBlock_invariant d m u h.1.1 h.1.2 h.2
  exact ((measure_mono he).trans (((measure_union_le (BV ∪ BS) BR).trans
    (add_le_add (measure_union_le BV BS) le_rfl)).trans (add_le_add (add_le_add hv hs) hr))).trans_lt hm

/-- The Haar projection estimate gives the recursively admissible block sequence. -/
theorem lemma21_of_haar_sparseColumnProjectionUpper {σ : ℝ} (hσ : 0 < σ)
    (hUpper : ∀ {q : ℕ}, 0 < q → ∀ d (Q : Submodule ℝ (Hilb ℝ q)),
      Tendsto (fun m => orthogonalHaar (haarBlockDim d m) {u | ¬ SparseColumnProjectionUpper
        (haarSelectedSpan (haarSColumns d m) u) Q σ (2 / 3) ((gaussianKashinConstant / 8) ^ 2 / 6)})
        atTop (𝓝 0) ∧
      Tendsto (fun m => orthogonalHaar (haarBlockDim d m) {u | ¬ SparseColumnProjectionUpper
        (haarSelectedSpan (haarVColumns d m) u) Q σ (2 / 3) ((gaussianKashinConstant / 8) ^ 2 / 6)})
        atTop (𝓝 0)) : ScalarPlusNuclear.Lemma21 := by
  obtain ⟨β, δ, γ, M, hβ, hδ, hγ, hM, hσ', hβ', hδ', hξ, hγ', hExt⟩ :=
    exists_sparse_block_thresholds gaussianKashinConstant_pos gaussianKashinConstant_le_one hσ
  apply lemma21_of_oneBlockExistence gaussianKashinConstant_pos hM
  intro past previous hPrev d _
  refine exists_block_of_sparse_failure_probabilities hExt previous hPrev
    (fun m => orthogonalHaar (haarBlockDim d m)) (haarACBlock d)
    (tendsto_haarACBlock_bad_invariant d) ?_ ?_
  · intro i
    have hK := (euclideanBlock_Kashin (previous i) (hPrev i)).1
    simp only [haarACBlock_S]
    exact tendsto_measure_bad_deletionSparseLower_of_sparseColumnProjectionUpper
      (previous i).positive (euclideanSubmodule (previous i).V)
      gaussianKashinConstant_pos gaussianKashinConstant_le_one hδ.le hβ' hδ' hσ'
      (by norm_num) hξ hγ.le hγ' hK _ _
      (fun t => (hUpper (previous i).positive d ((maskedSubmodule t (euclideanSubmodule (previous i).V))ᗮ)).1)
  · intro i
    have hK := (euclideanBlock_Kashin (previous i) (hPrev i)).2.2
    simp only [haarACBlock_V]
    exact tendsto_measure_bad_deletionSparseLower_of_sparseColumnProjectionUpper
      (previous i).positive (euclideanSubmodule (previous i).R)
      gaussianKashinConstant_pos gaussianKashinConstant_le_one hδ.le hβ' hδ' hσ'
      (by norm_num) hξ hγ.le hγ' hK _ _
      (fun t => (hUpper (previous i).positive d ((maskedSubmodule t (euclideanSubmodule (previous i).R))ᗮ)).2)

private theorem eventually_haarRankRatio_le (d : ℕ) (k : ℕ → ℕ)
    (hk : ∀ m, k m ≤ m + 1 + d) :
    ∀ᶠ m in atTop, (k m : ℝ) / (haarBlockDim d m : ℝ) ≤ 2 / 3 := by
  filter_upwards [eventually_ge_atTop d] with m hm
  have hN : 0 < haarBlockDim d m := by unfold haarBlockDim; omega
  have hratio : 3 * k m ≤ 2 * haarBlockDim d m := by
    have hkm := hk m
    unfold haarBlockDim
    omega
  have hratio' : (3 : ℝ) * (k m : ℝ) ≤ 2 * (haarBlockDim d m : ℝ) := by
    exact_mod_cast hratio
  rw [div_le_iff₀ (Nat.cast_pos.mpr hN)]
  linarith

theorem lemma21_of_haar_gram
    (h : ∃ σ : ℝ, 0 < σ ∧ ∀ {q : ℕ} (Q : Submodule ℝ (Hilb ℝ q))
      (D : Matrix (Fin q) (Fin q) ℝ), ‖frobeniusEncode D‖ ^ 2 ≤ 2 →
      ∀ {k r N : ℕ → ℕ} (e : ∀ n, Fin (k n) ⊕ Fin (r n) ≃ Fin (N n)),
        Tendsto N atTop atTop → (∀ᶠ n in atTop, 0 < k n) →
        Tendsto (fun n => orthogonalHaar (N n) {u | ¬ CenteredSparseProjectionGramBound
          (u.val * matrixPadLeft (e n) 1 * star u.val) (submoduleProjectionMatrix Q) D σ
          ((k n : ℝ) / (N n : ℝ)) ((gaussianKashinConstant / 8) ^ 2 / 6)}) atTop (𝓝 0)) :
    ScalarPlusNuclear.Lemma21 := by
  obtain ⟨σ, hσ, hGram⟩ := h
  refine lemma21_of_haar_sparseColumnProjectionUpper hσ ?_
  intro q hq d Q
  let S (m : ℕ) := d + (m + 1)
  let V (m : ℕ) := m + 1 + d
  let N := haarBlockDim d
  have hS := tendsto_measure_bad_sparseColumnProjectionUpper_of_haar_gram hq Q (haarSCoordinates d)
    (fun m => (S m : ℝ) / (N m : ℝ))
    (eventually_haarRankRatio_le d S (fun m => by dsimp [S]; omega))
    (fun D hD => hGram Q D hD (haarSCoordinates d) (tendsto_haarBlockDim d)
      (Eventually.of_forall fun m => by omega))
  have hV := tendsto_measure_bad_sparseColumnProjectionUpper_of_haar_gram hq Q (haarVCoordinates d)
    (fun m => (V m : ℝ) / (N m : ℝ))
    (eventually_haarRankRatio_le d V (fun _ => le_rfl))
    (fun D hD => hGram Q D hD (haarVCoordinates d) (tendsto_haarBlockDim d)
      (Eventually.of_forall fun m => by omega))
  exact ⟨by simpa only [haarSelectedSpan, haarSCoordinates_inl] using hS,
    by simpa only [haarSelectedSpan, haarVCoordinates_inl] using hV⟩

end ScalarPlusNuclear.Proofs

end

-- GaussianIntegrationByParts
noncomputable section

open MeasureTheory ProbabilityTheory

namespace ScalarPlusNuclear.Proofs

private theorem hasDerivAt_standardGaussianDensity (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-(x * gaussianPDFReal 0 1 x)) x := by
  have h : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x := by
    exact (((hasDerivAt_id x).pow 2).neg.div_const 2).congr_deriv (by
      norm_num
      ring)
  rw [show gaussianPDFReal 0 1 = fun y =>
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2) by
    funext y
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]]
  exact (h.exp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹)).congr_deriv (by ring)

private theorem integrable_standardGaussianDensity_mul_id :
    Integrable (fun x => x * gaussianPDFReal 0 1 x) := by
  convert (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
    ((Real.sqrt (2 * Real.pi))⁻¹) using 1
  ext x
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  rw [show -(x ^ 2) / (2 : ℝ) = -(1 / 2) * x ^ 2 by ring]
  ring

/-- Integration by parts for the standard one-dimensional Gaussian measure. -/
theorem gaussianReal_integral_mul_eq_integral_deriv {f f' : ℝ → ℝ} {C C' : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h'f : Measurable f')
    (hC : ∀ x, ‖f x‖ ≤ C) (hC' : ∀ x, ‖f' x‖ ≤ C') :
    (∫ x, x * f x ∂gaussianReal 0 1) = ∫ x, f' x ∂gaussianReal 0 1 := by
  let g := gaussianPDFReal 0 1
  have hgm : Integrable g := integrable_gaussianPDFReal _ _
  have hmeas : AEStronglyMeasurable f volume :=
    (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).aestronglyMeasurable
  have hfg : Integrable (f * g) := hgm.bdd_mul hmeas (ae_of_all _ hC)
  have hf'g : Integrable (f' * g) := hgm.bdd_mul h'f.aestronglyMeasurable (ae_of_all _ hC')
  have hfg' : Integrable (f * (fun x => -(x * g x))) :=
    integrable_standardGaussianDensity_mul_id.neg.bdd_mul hmeas (ae_of_all _ hC)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (v := g) (u' := f') (v' := fun x => -(x * g x))
    (fun x _ => hf x) (fun x _ => hasDerivAt_standardGaussianDensity x) hfg' hf'g hfg
  have heq (x : ℝ) : f x * -(x * g x) = -(g x * (x * f x)) := by ring
  simp_rw [heq, integral_neg, neg_inj] at h
  simp only [integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul]
  change (∫ x, g x * (x * f x)) = ∫ x, g x * f' x
  rw [h]
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

/-- Coordinate integration by parts for a finite product of standard Gaussian
measures. The hypotheses bound the function and its coordinate derivative. -/
theorem gaussianPi_integral_coordinate_mul_eq_integral_deriv {n : ℕ} (i : Fin (n + 1))
    {f f' : (Fin (n + 1) → ℝ) → ℝ} {C C' : ℝ}
    (hf : Measurable f) (hf' : Measurable f')
    (hC : ∀ z, ‖f z‖ ≤ C) (hC' : ∀ z, ‖f' z‖ ≤ C')
    (hD : ∀ z x, HasDerivAt (fun s => f (i.insertNth s z)) (f' (i.insertNth x z)) x) :
    (∫ x, x i * f x ∂Measure.pi (fun _ => gaussianReal 0 1)) =
      ∫ x, f' x ∂Measure.pi (fun _ => gaussianReal 0 1) := by
  let ν := gaussianReal 0 1
  let μ := Measure.pi (fun _ : Fin n => ν)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have he : MeasurePreserving e (ν.prod μ) (Measure.pi (fun _ => ν)) :=
    (measurePreserving_piFinSuccAbove (fun _ => ν) i).symm _
  rw [← he.integral_comp' (fun x => x i * f x), ← he.integral_comp' f']
  have heval (p : ℝ × (Fin n → ℝ)) : e p = i.insertNth p.1 p.2 := rfl
  change (∫ p, (e p) i * f (e p) ∂ν.prod μ) = ∫ p, f' (e p) ∂ν.prod μ
  simp only [heval, Fin.insertNth_apply_same]
  have hi : Integrable (fun x : ℝ => x) ν := (memLp_one_iff_integrable.mp
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1))
  have hleft : Integrable (fun p : ℝ × (Fin n → ℝ) => p.1 * f (i.insertNth p.1 p.2)) (ν.prod μ) := by
    simpa only [Function.comp_apply, heval] using (hi.comp_fst μ).mul_bdd
      ((hf.comp e.measurable).aestronglyMeasurable) (ae_of_all _ fun p => hC (e p))
  have hright : Integrable (fun p : ℝ × (Fin n → ℝ) => f' (i.insertNth p.1 p.2)) (ν.prod μ) := by
    simpa only [Function.comp_def, heval] using ((integrable_const (μ := ν.prod μ) C').mono'
      ((hf'.comp e.measurable).aestronglyMeasurable) (ae_of_all _ fun p => hC' (e p)))
  rw [integral_prod_symm _ hleft, integral_prod_symm _ hright]
  apply integral_congr_ae
  refine ae_of_all _ fun z => gaussianReal_integral_mul_eq_integral_deriv (hD z) ?_
    (fun x => hC (i.insertNth x z)) (fun x => hC' (i.insertNth x z))
  exact hf'.comp (e.measurable.comp (measurable_id.prodMk measurable_const))

end ScalarPlusNuclear.Proofs

end

-- GaussianComparisonWeights
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {ι : Type} [Fintype ι] [Nonempty ι]

private def expSum (β : ℝ) (x : ι → ℝ) : ℝ := ∑ i, Real.exp (β * x i)

private theorem expSum_pos (β : ℝ) (x : ι → ℝ) : 0 < expSum β x :=
  Finset.sum_pos (fun i _ => Real.exp_pos (β * x i)) Finset.univ_nonempty

def gaussianComparisonWeight (β : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (β * x i) / expSum β x

theorem gaussianComparisonWeight_nonneg (β : ℝ) (x : ι → ℝ) (i : ι) :
    0 ≤ gaussianComparisonWeight β x i :=
  div_nonneg (Real.exp_nonneg _) (expSum_pos β x).le

theorem sum_gaussianComparisonWeight (β : ℝ) (x : ι → ℝ) :
    ∑ i, gaussianComparisonWeight β x i = 1 := by
  simp only [gaussianComparisonWeight, ← Finset.sum_div]
  change expSum β x / expSum β x = 1
  exact div_self (expSum_pos β x).ne'

theorem gaussianComparisonWeight_le_one (β : ℝ) (x : ι → ℝ) (i : ι) :
    gaussianComparisonWeight β x i ≤ 1 := by
  rw [← sum_gaussianComparisonWeight β x]
  exact Finset.single_le_sum (fun j _ => gaussianComparisonWeight_nonneg β x j) (Finset.mem_univ i)

theorem continuous_gaussianComparisonWeight (β : ℝ) (i : ι) :
    Continuous (fun x : ι → ℝ => gaussianComparisonWeight β x i) := by
  refine (Real.continuous_exp.comp (continuous_const.mul (continuous_apply i))).div ?_
    (fun x => (expSum_pos β x).ne')
  exact continuous_finsetSum Finset.univ fun j _ =>
    Real.continuous_exp.comp (continuous_const.mul (continuous_apply j))

omit [Nonempty ι] in
private theorem hasDerivAt_expSum {x : ℝ → ι → ℝ} {t β : ℝ} {v : ι → ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (v i) t) :
    HasDerivAt (fun s => expSum β (x s))
      (∑ i, Real.exp (β * x t i) * (β * v i)) t :=
  HasDerivAt.fun_sum (fun i _ => ((hx i).const_mul β).exp)

/-- The derivative of the exponential weights used in Gaussian interpolation. -/
theorem hasDerivAt_gaussianComparisonWeight {x : ℝ → ι → ℝ} {t β : ℝ} {v : ι → ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (v i) t) (i : ι) :
    HasDerivAt (fun s => gaussianComparisonWeight β (x s) i)
      (β * gaussianComparisonWeight β (x t) i *
        (v i - ∑ j, gaussianComparisonWeight β (x t) j * v j)) t := by
  have hden := (expSum_pos β (x t)).ne'
  apply (((hx i).const_mul β).exp.div (hasDerivAt_expSum hx) hden).congr_deriv
  simp only [gaussianComparisonWeight, div_mul_eq_mul_div, ← Finset.sum_div]
  have hsum : ∑ j, Real.exp (β * x t j) * (β * v j) =
      β * ∑ j, Real.exp (β * x t j) * v j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]
  field_simp

def gaussianComparisonMaximum (β : ℝ) (x : ι → ℝ) : ℝ :=
  Real.log (expSum β x) / β

theorem continuous_gaussianComparisonMaximum (β : ℝ) :
    Continuous (fun x : ι → ℝ => gaussianComparisonMaximum β x) := by
  have h : Continuous (expSum (ι := ι) β) := continuous_finsetSum Finset.univ fun i _ =>
    Real.continuous_exp.comp (continuous_const.mul (continuous_apply i))
  exact (h.log fun x => (expSum_pos β x).ne').div_const β

theorem hasDerivAt_gaussianComparisonMaximum {x : ℝ → ι → ℝ} {t β : ℝ} {v : ι → ℝ}
    (hβ : β ≠ 0) (hx : ∀ i, HasDerivAt (fun s => x s i) (v i) t) :
    HasDerivAt (fun s => gaussianComparisonMaximum β (x s))
      (∑ j, gaussianComparisonWeight β (x t) j * v j) t := by
  apply (((hasDerivAt_expSum (β := β) hx).log (expSum_pos β (x t)).ne').div_const β).congr_deriv
  simp only [gaussianComparisonWeight, div_mul_eq_mul_div, ← Finset.sum_div]
  have hsum : ∑ j, Real.exp (β * x t j) * (β * v j) =
      β * ∑ j, Real.exp (β * x t j) * v j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]
  field_simp

theorem le_gaussianComparisonMaximum {β : ℝ} (hβ : 0 < β) (x : ι → ℝ) (i : ι) :
    x i ≤ gaussianComparisonMaximum β x := by
  have hexp : Real.exp (β * x i) ≤ expSum β x :=
    Finset.single_le_sum (fun j _ => Real.exp_nonneg (β * x j)) (Finset.mem_univ i)
  rw [gaussianComparisonMaximum, le_div_iff₀ hβ, mul_comm (x i) β, ← Real.log_exp (β * x i)]
  exact Real.strictMonoOn_log.monotoneOn (Real.exp_pos _) (expSum_pos β x) hexp

theorem gaussianComparisonMaximum_le {β a : ℝ} (hβ : 0 < β) {x : ι → ℝ}
    (ha : ∀ i, x i ≤ a) :
    gaussianComparisonMaximum β x ≤ a + Real.log (Fintype.card ι) / β := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hexp : expSum β x ≤ (Fintype.card ι : ℝ) * Real.exp (β * a) := by
    calc
      _ ≤ ∑ _ : ι, Real.exp (β * a) := Finset.sum_le_sum fun i _ =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ha i) hβ.le)
      _ = _ := by simp [nsmul_eq_mul]
  have hlog := Real.strictMonoOn_log.monotoneOn (expSum_pos β x)
    (mul_pos hc (Real.exp_pos _)) hexp
  rw [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
  rw [gaussianComparisonMaximum, div_le_iff₀ hβ]
  calc
    _ ≤ Real.log (Fintype.card ι) + β * a := hlog
    _ = _ := by field_simp; ring

omit [Nonempty ι] in
/-- Contraction of the soft maximum Hessian against a covariance matrix,
expressed through the variances of pairwise differences. -/
theorem gaussianComparison_covariance_contraction (w : ι → ℝ)
    (hw : ∑ i, w i = 1) (A : ι → ι → ℝ) :
    ∑ i, w i * (A i i - ∑ j, w j * A i j) =
      (∑ i, ∑ j, w i * w j * (A i i + A j j - 2 * A i j)) / 2 := by
  have h₁ (i : ι) : ∑ j, w i * w j * A i i = w i * A i i := by
    simp_rw [show ∀ j, w i * w j * A i i = w j * (w i * A i i) by intro j; ring]
    rw [← Finset.sum_mul, hw, one_mul]
  have h₂ : ∑ i, ∑ j, w i * w j * A j j = ∑ j, w j * A j j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [show ∀ i, w i * w j * A j j = w i * (w j * A j j) by intro i; ring]
    rw [← Finset.sum_mul, hw, one_mul]
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, h₁, h₂]
  have h₃ : ∑ i, ∑ j, w i * w j * (2 * A i j) = 2 * ∑ i, w i * ∑ j, w j * A i j := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h₃]
  ring

omit [Nonempty ι] in
theorem gaussianComparison_covariance_contraction_sym (w : ι → ℝ)
    (hw : ∑ i, w i = 1) (A : ι → ι → ℝ) :
    ∑ i, w i * (A i i - ∑ j, w j * A i j) =
      (∑ i, ∑ j, w i * w j * (A i i + A j j - A i j - A j i)) / 2 := by
  have hswap : ∑ i, ∑ j, w i * w j * A j i = ∑ i, ∑ j, w i * w j * A i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [gaussianComparison_covariance_contraction w hw A]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hswap]
  have htwo : ∑ i, ∑ j, w i * w j * (2 * A i j) =
      2 * ∑ i, ∑ j, w i * w j * A i j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [htwo]
  ring

end ScalarPlusNuclear.Proofs

end

-- GaussianComparisonStein
noncomputable section

open MeasureTheory ProbabilityTheory

namespace ScalarPlusNuclear.Proofs

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- A finite family of affine functionals of independent Gaussian coordinates. -/
def gaussianAffineFamily {n : ℕ} (a : ι → Fin n → ℝ) (m : ι → ℝ)
    (z : Fin n → ℝ) (i : ι) : ℝ :=
  m i + ∑ l, a i l * z l

omit [Fintype ι] [Nonempty ι] in
theorem continuous_gaussianAffineFamily {n : ℕ} (a : ι → Fin n → ℝ) (m : ι → ℝ) :
    Continuous (gaussianAffineFamily a m) := by
  refine continuous_pi fun i => continuous_const.add ?_
  exact continuous_finsetSum Finset.univ fun l _ => continuous_const.mul (continuous_apply l)

theorem integrable_gaussianPi_coordinate {n : ℕ} (l : Fin n) :
    Integrable (fun z : Fin n → ℝ => z l) (Measure.pi fun _ => gaussianReal 0 1) :=
  (measurePreserving_eval (μ := fun _ : Fin n => gaussianReal 0 1) l).integrable_comp_of_integrable
    (memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := 0) (v := 1) 1))

theorem gaussianComparisonWeight_coordinate_integral {n : ℕ}
    (a : ι → Fin (n + 1) → ℝ) (m : ι → ℝ) (β : ℝ) (i : ι) (l : Fin (n + 1)) :
    let w (z : Fin (n + 1) → ℝ) (j : ι) := gaussianComparisonWeight β (gaussianAffineFamily a m z) j
    let P := Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)
    (∫ z, z l * w z i ∂P) = ∫ z, β * w z i * (a i l - ∑ j, w z j * a j l) ∂P := by
  intro w P
  have hwcont (j : ι) : Continuous (fun z => w z j) :=
    (continuous_gaussianComparisonWeight β j).comp (continuous_gaussianAffineFamily a m)
  have hwnorm (z : Fin (n + 1) → ℝ) (j : ι) : ‖w z j‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (gaussianComparisonWeight_nonneg β _ j)]
    exact gaussianComparisonWeight_le_one β _ j
  have hderiv (z : Fin n → ℝ) (x : ℝ) (j : ι) :
      HasDerivAt (fun s => gaussianAffineFamily a m (l.insertNth s z) j) (a j l) x := by
    have heq (s : ℝ) : gaussianAffineFamily a m (l.insertNth s z) j =
        a j l * s + (m j + ∑ k : Fin n, a j (l.succAbove k) * z k) := by
      simp only [gaussianAffineFamily]
      rw [Fin.sum_univ_succAbove _ l]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      ring
    simp_rw [heq]
    simpa using (((hasDerivAt_id x).const_mul (a j l)).add_const
      (m j + ∑ k : Fin n, a j (l.succAbove k) * z k))
  refine gaussianPi_integral_coordinate_mul_eq_integral_deriv l
    (C' := ‖β‖ * (‖a i l‖ + ∑ j, ‖a j l‖)) (hwcont i).measurable
    ?_ (fun z => hwnorm z i) ?_ (fun z x => hasDerivAt_gaussianComparisonWeight (hderiv z x) i)
  · exact ((continuous_const.mul (hwcont i)).mul (continuous_const.sub
      (continuous_finsetSum Finset.univ fun j _ => (hwcont j).mul continuous_const))).measurable
  · intro z
    have hs : ‖∑ j, w z j * a j l‖ ≤ ∑ j, ‖a j l‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hwnorm z j)
    calc
      ‖β * w z i * (a i l - ∑ j, w z j * a j l)‖
          ≤ ‖β * w z i‖ * (‖a i l‖ + ∑ j, ‖a j l‖) := by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_right hs _))
              (norm_nonneg _)
      _ ≤ ‖β‖ * (‖a i l‖ + ∑ j, ‖a j l‖) := by
        rw [norm_mul]
        gcongr
        exact mul_le_of_le_one_right (norm_nonneg _) (hwnorm z i)

/-- Integration of a weighted Gaussian linear functional gives the corresponding
weighted contraction of the coefficients. -/
theorem gaussianComparisonWeight_integral {n : ℕ}
    (a b : ι → Fin (n + 1) → ℝ) (m : ι → ℝ) (β : ℝ) :
    let w (z : Fin (n + 1) → ℝ) (j : ι) := gaussianComparisonWeight β (gaussianAffineFamily a m z) j
    let A (i j : ι) := ∑ l, b i l * a j l
    let P := Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)
    (∫ z, ∑ i, w z i * (∑ l, b i l * z l) ∂P) =
      ∫ z, β * ∑ i, w z i * (A i i - ∑ j, w z j * A i j) ∂P := by
  intro w A P
  have hwcont (j : ι) : Continuous (fun z => w z j) :=
    (continuous_gaussianComparisonWeight β j).comp (continuous_gaussianAffineFamily a m)
  have hwnorm (z : Fin (n + 1) → ℝ) (j : ι) : ‖w z j‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (gaussianComparisonWeight_nonneg β _ j)]
    exact gaussianComparisonWeight_le_one β _ j
  have hwint (i : ι) : Integrable (fun z => w z i) P :=
    (integrable_const 1).mono' (hwcont i).aestronglyMeasurable (ae_of_all _ fun z => hwnorm z i)
  let u (i : ι) (l : Fin (n + 1)) (z : Fin (n + 1) → ℝ) := z l * w z i
  let v (i : ι) (l : Fin (n + 1)) (z : Fin (n + 1) → ℝ) :=
    β * w z i * (a i l - ∑ j, w z j * a j l)
  have hu (i : ι) (l : Fin (n + 1)) : Integrable (u i l) P :=
    (integrable_gaussianPi_coordinate l).mul_bdd (hwcont i).aestronglyMeasurable
      (ae_of_all _ fun z => hwnorm z i)
  have hv (i : ι) (l : Fin (n + 1)) : Integrable (v i l) P := by
    have hi := (integrable_const (a i l)).sub
      (integrable_finsetSum Finset.univ fun j _ => (hwint j).mul_const (a j l))
    have hm : AEStronglyMeasurable (fun z => β * w z i) P :=
      (continuous_const.mul (hwcont i)).aestronglyMeasurable
    exact hi.bdd_mul hm (ae_of_all _ fun z => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hwnorm z i))
  have heq (i : ι) (l : Fin (n + 1)) : (∫ z, u i l z ∂P) = ∫ z, v i l z ∂P :=
    gaussianComparisonWeight_coordinate_integral a m β i l
  have hleft (z : Fin (n + 1) → ℝ) :
      ∑ i, w z i * (∑ l, b i l * z l) = ∑ i, ∑ l, b i l * u i l z := by
    simp only [u, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have hright (z : Fin (n + 1) → ℝ) :
      β * ∑ i, w z i * (A i i - ∑ j, w z j * A i j) = ∑ i, ∑ l, b i l * v i l z := by
    simp only [A, v, Finset.mul_sum, mul_sub]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (f := fun j l => β * (w z i * (w z j * (b i l * a j l))))]
    rw [Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hleft, hright]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun l _ => (hu i l).const_mul _)),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun l _ => (hv i l).const_mul _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun l _ => (hu i l).const_mul _),
    integral_finsetSum _ (fun l _ => (hv i l).const_mul _)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [integral_const_mul, heq]

theorem gaussianComparisonWeight_integral_nonneg {n : ℕ}
    (a b : ι → Fin (n + 1) → ℝ) (m : ι → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hinc : ∀ i j, 0 ≤ ∑ l, (b i l - b j l) * (a i l - a j l)) :
    0 ≤ ∫ z, ∑ i, gaussianComparisonWeight β (gaussianAffineFamily a m z) i *
        (∑ l, b i l * z l) ∂Measure.pi (fun _ => gaussianReal 0 1) := by
  rw [gaussianComparisonWeight_integral a b m β]
  apply integral_nonneg
  intro z
  let w (i : ι) := gaussianComparisonWeight β (gaussianAffineFamily a m z) i
  let A (i j : ι) := ∑ l, b i l * a j l
  change 0 ≤ β * ∑ i, w i * (A i i - ∑ j, w j * A i j)
  rw [gaussianComparison_covariance_contraction_sym w (sum_gaussianComparisonWeight _ _) A]
  refine mul_nonneg hβ (div_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (gaussianComparisonWeight_nonneg _ _ _)
      (gaussianComparisonWeight_nonneg _ _ _)) ?_) (by norm_num))
  have heq (i j : ι) : A i i + A j j - A i j - A j i =
      ∑ l, (b i l - b j l) * (a i l - a j l) := by
    simp only [A, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [heq]
  exact hinc i j

end ScalarPlusNuclear.Proofs

end

-- GaussianInterpolation
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ScalarPlusNuclear.Proofs

variable {ι : Type} [Fintype ι] [Nonempty ι]

private theorem norm_mul_cos_add_mul_sin_le (t u v : ℝ) :
    ‖Real.cos t * u + Real.sin t * v‖ ≤ ‖u‖ + ‖v‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Real.norm_eq_abs (Real.cos t)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one t)
  · rw [norm_mul, Real.norm_eq_abs (Real.sin t)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one t)

theorem gaussianComparisonMaximum_integral_le {n : ℕ}
    (u v : ι → Fin (n + 1) → ℝ) (m : ι → ℝ) {β : ℝ} (hβ : 0 < β)
    (horth : ∀ i j, ∑ l, u i l * v j l = 0)
    (hinc : ∀ i j, ∑ l, (u i l - u j l) ^ 2 ≤ ∑ l, (v i l - v j l) ^ 2) :
    let P := Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)
    (∫ z, gaussianComparisonMaximum β (gaussianAffineFamily u m z) ∂P) ≤
      ∫ z, gaussianComparisonMaximum β (gaussianAffineFamily v m z) ∂P := by
  intro P
  let a (t : ℝ) (i : ι) (l : Fin (n + 1)) := Real.cos t * u i l + Real.sin t * v i l
  let b (t : ℝ) (i : ι) (l : Fin (n + 1)) := -Real.sin t * u i l + Real.cos t * v i l
  let B (z : Fin (n + 1) → ℝ) (i : ι) := ‖m i‖ + ∑ l, (‖u i l‖ + ‖v i l‖) * ‖z l‖
  let L (z : Fin (n + 1) → ℝ) := ∑ i, B z i
  let F (t : ℝ) (z : Fin (n + 1) → ℝ) := gaussianComparisonMaximum β (gaussianAffineFamily (a t) m z)
  let D (t : ℝ) (z : Fin (n + 1) → ℝ) :=
    ∑ i, gaussianComparisonWeight β (gaussianAffineFamily (a t) m z) i * (∑ l, b t i l * z l)
  have hB (z : Fin (n + 1) → ℝ) (i : ι) : 0 ≤ B z i := by dsimp [B]; positivity
  have hL (z : Fin (n + 1) → ℝ) (i : ι) : B z i ≤ L z :=
    Finset.single_le_sum (fun j _ => hB z j) (Finset.mem_univ i)
  have hLint : Integrable L P := by
    refine integrable_finsetSum _ fun i _ => (integrable_const _).add ?_
    exact integrable_finsetSum _ fun l _ => (integrable_gaussianPi_coordinate l).norm.const_mul _
  have ha (t : ℝ) (z : Fin (n + 1) → ℝ) (i : ι) :
      ‖gaussianAffineFamily (a t) m z i‖ ≤ B z i := by
    refine (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans ?_) _)
    apply Finset.sum_le_sum
    intro l _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_mul_cos_add_mul_sin_le t _ _) (norm_nonneg _)
  have hb (t : ℝ) (i : ι) (l : Fin (n + 1)) : ‖b t i l‖ ≤ ‖u i l‖ + ‖v i l‖ := by
    change ‖-Real.sin t * u i l + Real.cos t * v i l‖ ≤ _
    refine (norm_add_le (-Real.sin t * u i l) (Real.cos t * v i l)).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_neg, Real.norm_eq_abs (Real.sin t)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one t)
    · rw [norm_mul, Real.norm_eq_abs (Real.cos t)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one t)
  have hD_bound (t : ℝ) (z : Fin (n + 1) → ℝ) : ‖D t z‖ ≤ L z := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Real.norm_of_nonneg (gaussianComparisonWeight_nonneg _ _ _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (gaussianComparisonWeight_le_one _ _ _)).trans ?_
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)).trans
      (le_add_of_nonneg_left (norm_nonneg (m i)))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb t i l) (norm_nonneg _)
  have hdiff (t : ℝ) (z : Fin (n + 1) → ℝ) : HasDerivAt (fun s => F s z) (D t z) t := by
    apply hasDerivAt_gaussianComparisonMaximum hβ.ne'
    intro i
    have h : HasDerivAt (fun s => ∑ l, a s i l * z l) (∑ l, b t i l * z l) t :=
      HasDerivAt.fun_sum fun l _ => (((Real.hasDerivAt_cos t).mul_const (u i l)).add
        ((Real.hasDerivAt_sin t).mul_const (v i l))).mul_const (z l)
    exact h.const_add (m i)
  have hcontF (t : ℝ) : Continuous (F t) :=
    (continuous_gaussianComparisonMaximum β).comp (continuous_gaussianAffineFamily (a t) m)
  have hcontD (t : ℝ) : Continuous (D t) := by
    refine continuous_finsetSum _ fun i _ => (continuous_gaussianComparisonWeight β i |>.comp
      (continuous_gaussianAffineFamily (a t) m)).mul ?_
    exact continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_apply l)
  have hFint (t : ℝ) : Integrable (F t) P := by
    let k := Real.log (Fintype.card ι) / β
    have hk : 0 ≤ k := div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) hβ.le
    refine (hLint.add (integrable_const k)).mono' (hcontF t).aestronglyMeasurable ?_
    apply ae_of_all
    intro z
    change ‖F t z‖ ≤ L z + k
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · let i : ι := Classical.choice ‹Nonempty ι›
      calc
        -(L z + k) ≤ -(B z i) := by linarith [hL z i]
        _ ≤ gaussianAffineFamily (a t) m z i := (abs_le.mp (ha t z i)).1
        _ ≤ F t z := le_gaussianComparisonMaximum hβ _ i
    · exact gaussianComparisonMaximum_le hβ fun i =>
        (le_abs_self _).trans ((ha t z i).trans (hL z i))
  have hΦ (t : ℝ) : HasDerivAt (fun s => ∫ z, F s z ∂P) (∫ z, D t z ∂P) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) (by simp)
      (Eventually.of_forall fun s => (hcontF s).aestronglyMeasurable) (hFint t)
      (hcontD t).aestronglyMeasurable (ae_of_all _ fun z s _ => hD_bound s z) hLint
      (ae_of_all _ fun z s _ => hdiff s z)).2
  have hinc' {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 2)) (i j : ι) :
      0 ≤ ∑ l, (b t i l - b t j l) * (a t i l - a t j l) := by
    have hcross : ∑ l, (u i l - u j l) * (v i l - v j l) = 0 := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, horth, sub_zero]
    have heq (l : Fin (n + 1)) : (b t i l - b t j l) * (a t i l - a t j l) =
        (Real.sin t * Real.cos t) * ((v i l - v j l) ^ 2 - (u i l - u j l) ^ 2) +
        (Real.cos t ^ 2 - Real.sin t ^ 2) * ((u i l - u j l) * (v i l - v j l)) := by
      dsimp [a, b]
      ring
    simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hcross,
      mul_zero, add_zero]
    have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    have hcos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    exact mul_nonneg (mul_nonneg hsin hcos) (sub_nonneg.mpr (hinc i j))
  have hmono : MonotoneOn (fun s => ∫ z, F s z ∂P) (Set.Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun t => (hΦ t).continuousAt).continuousOn
      (fun t _ => (hΦ t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hΦ t).deriv]
    exact gaussianComparisonWeight_integral_nonneg (a t) (b t) m hβ.le
      (hinc' (interior_subset ht))
  have hπ : 0 ≤ Real.pi / 2 := by positivity
  simpa [F, a] using hmono (show (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) from ⟨le_rfl, hπ⟩)
    (show Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) from ⟨hπ, le_rfl⟩) hπ

private theorem integrable_gaussianAffineFamily_maximum {n : ℕ} (a : ι → Fin n → ℝ) (m : ι → ℝ) :
    Integrable (fun z => Finset.univ.sup' Finset.univ_nonempty (gaussianAffineFamily a m z))
      (Measure.pi fun _ => gaussianReal 0 1) := by
  let A (z : Fin n → ℝ) (i : ι) := gaussianAffineFamily a m z i
  have hcont (i : ι) : Continuous (fun z => A z i) :=
    (continuous_apply i).comp (continuous_gaussianAffineFamily a m)
  have hint (i : ι) : Integrable (fun z => A z i) (Measure.pi fun _ => gaussianReal 0 1) :=
    (integrable_const _).add (integrable_finsetSum _ fun l _ =>
      (integrable_gaussianPi_coordinate l).const_mul (a i l))
  refine (integrable_finsetSum Finset.univ fun i _ => (hint i).norm).mono'
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ => hcont i).aestronglyMeasurable ?_
  apply ae_of_all
  intro z
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (A z)
  change ‖Finset.univ.sup' Finset.univ_nonempty (A z)‖ ≤ ∑ i, ‖A z i‖
  rw [heq]
  exact Finset.single_le_sum (fun j _ => norm_nonneg (A z j)) hi

/-- Finite Sudakov–Fernique comparison, allowing a common deterministic mean
at each index. The two families are represented in orthogonal coordinates of
a single standard Gaussian. -/
theorem gaussianAffineFamily_integral_maximum_le {n : ℕ}
    (u v : ι → Fin (n + 1) → ℝ) (m : ι → ℝ)
    (horth : ∀ i j, ∑ l, u i l * v j l = 0)
    (hinc : ∀ i j, ∑ l, (u i l - u j l) ^ 2 ≤ ∑ l, (v i l - v j l) ^ 2) :
    let P := Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)
    (∫ z, Finset.univ.sup' Finset.univ_nonempty (gaussianAffineFamily u m z) ∂P) ≤
      ∫ z, Finset.univ.sup' Finset.univ_nonempty (gaussianAffineFamily v m z) ∂P := by
  intro P
  apply le_of_forall_pos_le_add
  intro ε hε
  let c := Real.log (Fintype.card ι)
  have hc : 0 ≤ c := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  let β := (c + 1) / ε
  have hβ : 0 < β := div_pos (by linarith) hε
  have hδ : c / β ≤ ε := by
    rw [div_le_iff₀ hβ]
    have heq : ε * β = c + 1 := by dsimp [β]; field_simp
    rw [heq]
    linarith
  let A (a : ι → Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℝ) :=
    Finset.univ.sup' Finset.univ_nonempty (gaussianAffineFamily a m z)
  let F (a : ι → Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℝ) :=
    gaussianComparisonMaximum β (gaussianAffineFamily a m z)
  have hlo (a : ι → Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℝ) : A a z ≤ F a z :=
    Finset.sup'_le _ _ fun i _ => le_gaussianComparisonMaximum hβ _ i
  have hhi (a : ι → Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℝ) : F a z ≤ A a z + c / β :=
    gaussianComparisonMaximum_le hβ fun i => Finset.le_sup' _ (Finset.mem_univ i)
  have hA (a : ι → Fin (n + 1) → ℝ) : Integrable (A a) P := integrable_gaussianAffineFamily_maximum a m
  have hF (a : ι → Fin (n + 1) → ℝ) : Integrable (F a) P := by
    refine ((hA a).norm.add (integrable_const (c / β))).mono'
      ((continuous_gaussianComparisonMaximum β).comp
        (continuous_gaussianAffineFamily a m)).aestronglyMeasurable ?_
    refine ae_of_all _ fun z => ?_
    change ‖F a z‖ ≤ ‖A a z‖ + c / β
    simp only [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [hlo a z, (neg_abs_le (A a z)), div_nonneg hc hβ.le]
    · exact (hhi a z).trans (add_le_add_left (le_abs_self _) _)
  change (∫ z, A u z ∂P) ≤ (∫ z, A v z ∂P) + ε
  calc
    _ ≤ ∫ z, F u z ∂P := integral_mono (hA u) (hF u) (hlo u)
    _ ≤ ∫ z, F v z ∂P := gaussianComparisonMaximum_integral_le u v m hβ horth hinc
    _ ≤ ∫ z, (A v z + c / β) ∂P :=
      integral_mono (hF v) ((hA v).add (integrable_const _)) (hhi v)
    _ ≤ _ := by
      rw [integral_add (hA v) (integrable_const _), integral_const]
      simpa using add_le_add_right hδ (∫ z, A v z ∂P)

end ScalarPlusNuclear.Proofs

end

-- GaussianDirectSumComparison
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- Gaussian comparison for two families on different Euclidean coordinate
spaces, with the same deterministic means. -/
theorem stdGaussian_integral_inner_maximum_le {J K : Type} [Fintype J] [Fintype K] [Nonempty J]
    (u : ι → EuclideanSpace ℝ J) (v : ι → EuclideanSpace ℝ K) (m : ι → ℝ)
    (hinc : ∀ i j, ‖u i - u j‖ ≤ ‖v i - v j‖) :
    (∫ z, Finset.univ.sup' Finset.univ_nonempty (fun i => m i + ⟪u i, z⟫_ℝ)
      ∂stdGaussian (EuclideanSpace ℝ J)) ≤
    ∫ z, Finset.univ.sup' Finset.univ_nonempty (fun i => m i + ⟪v i, z⟫_ℝ)
      ∂stdGaussian (EuclideanSpace ℝ K) := by
  let ν := gaussianReal 0 1
  let d := Fintype.card (J ⊕ K)
  let n := d - 1
  have hd : 0 < d := Fintype.card_pos
  let e : Fin (n + 1) ≃ J ⊕ K :=
    (finCongr (show n + 1 = d by omega)).trans (Fintype.equivFin _).symm
  let q := MeasurableEquiv.piCongrLeft (fun _ : J ⊕ K => ℝ) e
  let p := MeasurableEquiv.sumPiEquivProdPi (fun _ : J ⊕ K => ℝ)
  have hq : MeasurePreserving q (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) :=
    measurePreserving_piCongrLeft (fun _ => ν) e
  have hp : MeasurePreserving p (Measure.pi fun _ => ν)
      ((Measure.pi fun _ : J => ν).prod (Measure.pi fun _ : K => ν)) :=
    measurePreserving_sumPiEquivProdPi (fun _ => ν)
  have hq_apply (z : Fin (n + 1) → ℝ) (x : J ⊕ K) : q z x = z (e.symm x) := by
    simpa only [q, e.apply_symm_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e z (e.symm x)
  let U (i : ι) (l : Fin (n + 1)) := Sum.elim (u i).ofLp (fun _ => 0) (e l)
  let V (i : ι) (l : Fin (n + 1)) := Sum.elim (fun _ => 0) (v i).ofLp (e l)
  have horth (i j : ι) : ∑ l, U i l * V j l = 0 := by
    change ∑ l, (fun x => Sum.elim (u i).ofLp (fun _ => 0) x *
      Sum.elim (fun _ => 0) (v j).ofLp x) (e l) = 0
    rw [e.sum_comp (fun x => Sum.elim (u i).ofLp (fun _ => 0) x *
      Sum.elim (fun _ => 0) (v j).ofLp x)]
    simp [Fintype.sum_sum_type]
  have hinc' (i j : ι) : ∑ l, (U i l - U j l) ^ 2 ≤ ∑ l, (V i l - V j l) ^ 2 := by
    change (∑ l, (fun x => (Sum.elim (u i).ofLp (fun _ => 0) x -
      Sum.elim (u j).ofLp (fun _ => 0) x) ^ 2) (e l)) ≤
      ∑ l, (fun x => (Sum.elim (fun _ => 0) (v i).ofLp x -
        Sum.elim (fun _ => 0) (v j).ofLp x) ^ 2) (e l)
    rw [e.sum_comp (fun x => (Sum.elim (u i).ofLp (fun _ => 0) x -
        Sum.elim (u j).ofLp (fun _ => 0) x) ^ 2),
      e.sum_comp (fun x => (Sum.elim (fun _ => 0) (v i).ofLp x -
        Sum.elim (fun _ => 0) (v j).ofLp x) ^ 2)]
    simpa [Fintype.sum_sum_type, EuclideanSpace.real_norm_sq_eq] using
      (pow_le_pow_left₀ (norm_nonneg _) (hinc i j) 2)
  let FU (z : J → ℝ) := Finset.univ.sup' Finset.univ_nonempty
    (fun i => m i + ⟪u i, WithLp.toLp 2 z⟫_ℝ)
  let FV (z : K → ℝ) := Finset.univ.sup' Finset.univ_nonempty
    (fun i => m i + ⟪v i, WithLp.toLp 2 z⟫_ℝ)
  have heU (z : Fin (n + 1) → ℝ) : gaussianAffineFamily U m z =
      fun i => m i + ⟪u i, WithLp.toLp 2 (p (q z)).1⟫_ℝ := by
    funext i
    simp only [gaussianAffineFamily, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    congr 1
    change (∑ l, Sum.elim (u i).ofLp (fun _ => 0) (e l) * z l) =
      ∑ j, (q z (Sum.inl j)) * u i j
    simp only [hq_apply]
    calc
      _ = ∑ l, (fun x => Sum.elim (u i).ofLp (fun _ => 0) x * z (e.symm x)) (e l) := by simp
      _ = ∑ x, Sum.elim (u i).ofLp (fun _ => 0) x * z (e.symm x) :=
        e.sum_comp (fun x => Sum.elim (u i).ofLp (fun _ => 0) x * z (e.symm x))
      _ = _ := by simp [Fintype.sum_sum_type, mul_comm]
  have heV (z : Fin (n + 1) → ℝ) : gaussianAffineFamily V m z =
      fun i => m i + ⟪v i, WithLp.toLp 2 (p (q z)).2⟫_ℝ := by
    funext i
    simp only [gaussianAffineFamily, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    congr 1
    change (∑ l, Sum.elim (fun _ => 0) (v i).ofLp (e l) * z l) =
      ∑ j, (q z (Sum.inr j)) * v i j
    simp only [hq_apply]
    calc
      _ = ∑ l, (fun x => Sum.elim (fun _ => 0) (v i).ofLp x * z (e.symm x)) (e l) := by simp
      _ = ∑ x, Sum.elim (fun _ => 0) (v i).ofLp x * z (e.symm x) :=
        e.sum_comp (fun x => Sum.elim (fun _ => 0) (v i).ofLp x * z (e.symm x))
      _ = _ := by simp [Fintype.sum_sum_type, mul_comm]
  have hcomp := gaussianAffineFamily_integral_maximum_le U V m horth hinc'
  simp_rw [heU, heV] at hcomp
  change (∫ z, FU (p (q z)).1 ∂Measure.pi (fun _ => ν)) ≤
    ∫ z, FV (p (q z)).2 ∂Measure.pi (fun _ => ν) at hcomp
  rw [hq.integral_comp' (fun x => FU (p x).1), hq.integral_comp' (fun x => FV (p x).2),
    hp.integral_comp' (fun x => FU x.1), hp.integral_comp' (fun x => FV x.2),
    integral_fun_fst, integral_fun_snd] at hcomp
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hcomp
  rw [← map_pi_eq_stdGaussian, ← map_pi_eq_stdGaussian, integral_map, integral_map]
  · exact hcomp
  all_goals
    first
    | exact (PiLp.continuous_toLp 2 _).measurable.aemeasurable
    | apply Continuous.aestronglyMeasurable
      exact Continuous.finset_sup'_apply Finset.univ_nonempty
        (fun i _ => continuous_const.add (continuous_const.inner continuous_id))

end ScalarPlusNuclear.Proofs

end

-- GaussianSupportPositivePart
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def shiftedTest (A : ι → E) (a : ℝ) (z : E) : Option ι → ℝ
  | none => 0
  | some i => ⟪A i, z⟫_ℝ - a

/-- The positive part of a finite maximum of linear tests shifted by a
common threshold. The zero test handles an empty family. -/
def finiteSupportPositivePart (A : ι → E) (a : ℝ) (z : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (shiftedTest A a z)

theorem finiteSupportPositivePart_nonneg (A : ι → E) (a : ℝ) (z : E) :
    0 ≤ finiteSupportPositivePart A a z :=
  Finset.le_sup' (shiftedTest A a z) (Finset.mem_univ none)

theorem inner_sub_le_finiteSupportPositivePart (A : ι → E) (a : ℝ) (z : E) (i : ι) :
    ⟪A i, z⟫_ℝ - a ≤ finiteSupportPositivePart A a z :=
  Finset.le_sup' (shiftedTest A a z) (Finset.mem_univ (some i))

theorem finiteSupportPositivePart_le (A : ι → E) (a : ℝ) (z : E) {b : ℝ}
    (hb : 0 ≤ b) (hA : ∀ i, ⟪A i, z⟫_ℝ - a ≤ b) :
    finiteSupportPositivePart A a z ≤ b := by
  apply Finset.sup'_le
  rintro (_ | i) _
  · exact hb
  · exact hA i

theorem continuous_finiteSupportPositivePart (A : ι → E) (a : ℝ) :
    Continuous (finiteSupportPositivePart A a) := by
  refine Continuous.finset_sup'_apply Finset.univ_nonempty ?_
  rintro (_ | i) _
  · exact continuous_const
  · exact (continuous_const.inner continuous_id).sub continuous_const

theorem convexOn_finiteSupportPositivePart (A : ι → E) (a : ℝ) :
    ConvexOn ℝ Set.univ (finiteSupportPositivePart A a) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ s t hs ht hst
  apply finiteSupportPositivePart_le
  · exact add_nonneg (mul_nonneg hs (finiteSupportPositivePart_nonneg A a x))
      (mul_nonneg ht (finiteSupportPositivePart_nonneg A a y))
  · intro i
    simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
    calc
      _ = s * (⟪A i, x⟫_ℝ - a) + t * (⟪A i, y⟫_ℝ - a) := by
        linear_combination a * hst
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (inner_sub_le_finiteSupportPositivePart A a x i) hs)
        (mul_le_mul_of_nonneg_left (inner_sub_le_finiteSupportPositivePart A a y i) ht)

theorem finiteSupportPositivePart_le_norm (A : ι → E) (a : ℝ) (z : E) :
    finiteSupportPositivePart A a z ≤ (∑ i, ‖A i‖) * ‖z‖ + |a| := by
  apply finiteSupportPositivePart_le
  · positivity
  · intro i
    have hAi : ‖A i‖ ≤ ∑ j, ‖A j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (A j)) (Finset.mem_univ i)
    exact sub_le_iff_le_add.mpr (by
      have hnorm := (real_inner_le_norm (A i) z).trans
        (mul_le_mul_of_nonneg_right hAi (norm_nonneg z))
      linarith [neg_abs_le a])

theorem integrable_finiteSupportPositivePart [MeasurableSpace E] [BorelSpace E]
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → E} (hX : Integrable X μ) (A : ι → E) (a : ℝ) :
    Integrable (fun ω => finiteSupportPositivePart A a (X ω)) μ := by
  refine ((hX.norm.const_mul (∑ i, ‖A i‖)).add (integrable_const |a|)).mono'
    ((continuous_finiteSupportPositivePart A a).comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (finiteSupportPositivePart_nonneg A a _)]
  exact finiteSupportPositivePart_le_norm A a (X ω)

theorem stdGaussian_integral_finiteSupportPositivePart_le
    {J K : Type} [Fintype J] [Fintype K] [Nonempty J]
    (u : ι → EuclideanSpace ℝ J) (v : ι → EuclideanSpace ℝ K) (a : ℝ)
    (hzero : ∀ i, ‖u i‖ ≤ ‖v i‖) (hinc : ∀ i j, ‖u i - u j‖ ≤ ‖v i - v j‖) :
    (∫ z, finiteSupportPositivePart u a z ∂stdGaussian (EuclideanSpace ℝ J)) ≤
      ∫ z, finiteSupportPositivePart v a z ∂stdGaussian (EuclideanSpace ℝ K) := by
  let u' (i : Option ι) := i.elim 0 u
  let v' (i : Option ι) := i.elim 0 v
  let m (i : Option ι) := i.elim 0 fun _ => -a
  have hdist (i j : Option ι) : ‖u' i - u' j‖ ≤ ‖v' i - v' j‖ := by
    cases i <;> cases j <;> simp [u', v', hzero, hinc]
  have hU (z : EuclideanSpace ℝ J) : (fun i => m i + ⟪u' i, z⟫_ℝ) = shiftedTest u a z := by
    funext i
    cases i <;> simp [m, u', shiftedTest, sub_eq_add_neg, add_comm]
  have hV (z : EuclideanSpace ℝ K) : (fun i => m i + ⟪v' i, z⟫_ℝ) = shiftedTest v a z := by
    funext i
    cases i <;> simp [m, v', shiftedTest, sub_eq_add_neg, add_comm]
  simpa only [hU, hV, finiteSupportPositivePart] using stdGaussian_integral_inner_maximum_le u' v' m hdist

end ScalarPlusNuclear.Proofs

end

-- GaussianMatrixNormMean
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace ScalarPlusNuclear.Proofs

theorem continuous_gaussianMatrixApply (n m : ℕ) :
    Continuous (fun A : EuclideanMatrix n m => gaussianMatrixApply A) := by
  have heq : (fun A : EuclideanMatrix n m => gaussianMatrixApply A) =
      fun A => ∑ p : Fin n × Fin m, A p • (EuclideanSpace.proj p.2).smulRight (unitVec ℝ p.1) := by
    funext A
    unfold gaussianMatrixApply
    apply Finset.sum_congr rfl
    intro p _
    ext x
    simp [smul_smul, mul_comm]
  rw [heq]
  fun_prop

theorem gaussianMatrixApply_norm_le_frobenius {n m : ℕ} (A : EuclideanMatrix n m) :
    ‖gaussianMatrixApply A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq A,
    EuclideanSpace.real_norm_sq_eq x, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [gaussianMatrixApply_eq_rowDot, gaussianRowDotMap_apply]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A (i,j)) (fun j => x j)

private theorem stdGaussian_coordinate_hasLaw {ι : Type*} [Fintype ι] (i : ι) :
    HasLaw (fun g : EuclideanSpace ℝ ι => g i) (gaussianReal 0 1) (stdGaussian _) := by
  classical
  refine ⟨(by fun_prop : Measurable (fun g : EuclideanSpace ℝ ι => g i)).aemeasurable, ?_⟩
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  change (Measure.pi (fun _ : ι => gaussianReal 0 1)).map (fun g => g i) = _
  simp [Measure.pi_map_eval]

theorem integral_stdGaussian_euclidean_norm_sq {ι : Type*} [Fintype ι] :
    (∫ A : EuclideanSpace ℝ ι, ‖A‖ ^ 2 ∂stdGaussian _) = Fintype.card ι := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at h
  have hstd : (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1) = 1 := by simpa using h
  have hInt (i : ι) : Integrable (fun A : EuclideanSpace ℝ ι => (A i) ^ 2) (stdGaussian _) :=
    by
      have hl := stdGaussian_coordinate_hasLaw i
      have h2 : MemLp id 2 ((stdGaussian (EuclideanSpace ℝ ι)).map (fun g => g i)) := by
        rw [hl.map_eq]
        exact memLp_id_gaussianReal 2
      exact (h2.comp_of_map hl.aemeasurable).integrable_sq
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  have hmoment (i : ι) : (∫ A : EuclideanSpace ℝ ι, (A i) ^ 2 ∂stdGaussian _) = 1 :=
    ((stdGaussian_coordinate_hasLaw i).integral_comp
      (f := fun z : ℝ => z ^ 2) (by fun_prop)).trans hstd
  simp [hmoment, nsmul_eq_mul]

theorem gaussianMatrixApply_norm_memLp_two (n m : ℕ) :
    MemLp (fun A : EuclideanMatrix n m => ‖gaussianMatrixApply A‖) 2 (stdGaussian _) := by
  refine ((IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanMatrix n m))).norm).mono'
    (continuous_gaussianMatrixApply n m).norm.aestronglyMeasurable (ae_of_all _ fun A => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact gaussianMatrixApply_norm_le_frobenius A

/-- The contribution of the upper operator-norm tail is exponentially small
even after weighting by the operator norm. -/
theorem gaussianMatrix_opNorm_tail_mean_le {n m : ℕ} (hmn : m ≤ n) :
    (∫ A : EuclideanMatrix n m in {A | 12 * Real.sqrt n < ‖gaussianMatrixApply A‖},
      ‖gaussianMatrixApply A‖ ∂stdGaussian _) ≤ (n : ℝ) * (1 / 4 : ℝ) ^ n := by
  let μ := stdGaussian (EuclideanMatrix n m)
  let f (A : EuclideanMatrix n m) := ‖gaussianMatrixApply A‖
  let P := {A : EuclideanMatrix n m | 12 * Real.sqrt n < f A}
  let b := P.indicator (fun _ => (1 : ℝ))
  have hP : MeasurableSet P := measurableSet_lt measurable_const
    (continuous_gaussianMatrixApply n m).norm.measurable
  have hf : MemLp f 2 μ := gaussianMatrixApply_norm_memLp_two n m
  have hb : MemLp b 2 μ := (memLp_const (1 : ℝ)).indicator hP
  have hb₀ (A) : 0 ≤ b A := by by_cases h : A ∈ P <;> simp [b, h]
  have hbInt : (∫ A, b A ^ (2 : ℝ) ∂μ) = μ.real P := by
    have h : (fun A => b A ^ (2 : ℝ)) = b := by funext A; by_cases h : A ∈ P <;> simp [b, h]
    rw [h]
    change (∫ A, P.indicator (fun _ => (1 : ℝ)) A ∂μ) = _
    rw [integral_indicator hP, setIntegral_const, smul_eq_mul, mul_one]
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun A => norm_nonneg (gaussianMatrixApply A)) (ae_of_all _ hb₀)
    (by simpa using hf) (by simpa using hb)
  have hf2 : (∫ A, f A ^ 2 ∂μ) ≤ (n : ℝ) * m := by
    have hc : (Fintype.card (Fin n × Fin m) : ℝ) = (n : ℝ) * m := by simp
    rw [← hc, ← integral_stdGaussian_euclidean_norm_sq]
    exact integral_mono hf.integrable_sq (IsGaussian.memLp_two_id (μ := μ)).norm.integrable_sq
      fun A => pow_le_pow_left₀ (norm_nonneg _) (gaussianMatrixApply_norm_le_frobenius A) 2
  have hp : μ.real P ≤ (1 / 16 : ℝ) ^ n := by
    have h := ENNReal.toReal_mono (by simp) (gaussianMatrix_opNorm_upper_tail hmn)
    simpa [measureReal_def, μ, P, f, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (1 / 16) ^ n)] using h
  have hpow : Real.sqrt ((1 / 16 : ℝ) ^ n) = (1 / 4 : ℝ) ^ n := by
    rw [show (1 / 16 : ℝ) ^ n = ((1 / 4 : ℝ) ^ n) ^ 2 by
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
  have hsqrt : Real.sqrt ((n : ℝ) * m) ≤ n := by
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) (Nat.cast_nonneg n)⟩
  change (∫ A in P, f A ∂μ) ≤ _
  rw [← integral_indicator hP]
  have heq : P.indicator f = fun A => f A * b A := by
    funext A
    by_cases h : A ∈ P <;> simp [b, h]
  rw [heq]
  calc
    _ ≤ Real.sqrt (∫ A, f A ^ 2 ∂μ) * Real.sqrt (μ.real P) := by
      rw [← hbInt]
      simpa only [Real.sqrt_eq_rpow, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast] using hHolder
    _ ≤ _ := by
      rw [← hpow]
      exact mul_le_mul ((Real.sqrt_le_sqrt hf2).trans hsqrt) (Real.sqrt_le_sqrt hp)
        (Real.sqrt_nonneg _) (Nat.cast_nonneg _)

theorem tendsto_gaussianMatrix_opNorm_tail_mean (m : ℕ → ℕ) (hm : ∀ n, m n ≤ n) :
    Tendsto (fun n : ℕ =>
      ∫ A : EuclideanMatrix n (m n) in {A | 12 * Real.sqrt n < ‖gaussianMatrixApply A‖},
        ‖gaussianMatrixApply A‖ ∂stdGaussian _) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_self_mul_const_pow_of_lt_one (by norm_num) (by norm_num))
    (fun n => ?_) (fun n => gaussianMatrix_opNorm_tail_mean_le (hm n))
  exact integral_nonneg fun A => norm_nonneg (gaussianMatrixApply A)

theorem gaussianMatrix_opNorm_mean_le {n m : ℕ} (hn : 0 < n) (hmn : m ≤ n) :
    (∫ A : EuclideanMatrix n m, ‖gaussianMatrixApply A‖ ∂stdGaussian _) ≤ 13 * Real.sqrt n := by
  let μ := stdGaussian (EuclideanMatrix n m)
  let f (A : EuclideanMatrix n m) := ‖gaussianMatrixApply A‖
  let K := 12 * Real.sqrt (n : ℝ)
  let P := {A : EuclideanMatrix n m | K < f A}
  have hP : MeasurableSet P := measurableSet_lt measurable_const
    (continuous_gaussianMatrixApply n m).norm.measurable
  have hf : Integrable f μ := (gaussianMatrixApply_norm_memLp_two n m).integrable (by norm_num)
  have hcom : (∫ A in Pᶜ, f A ∂μ) ≤ K := by
    have h := setIntegral_mono_on hf.integrableOn (integrable_const K).integrableOn hP.compl
      (fun A hA => le_of_not_gt hA)
    refine h.trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) measureReal_le_one
  have hpow : (n : ℝ) * (1 / 4 : ℝ) ^ n ≤ 1 := by
    have hN : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self.le
    calc
      _ ≤ (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n := mul_le_mul_of_nonneg_right hN (by positivity)
      _ ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hN : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  change (∫ A, f A ∂μ) ≤ _
  rw [← integral_add_compl hP hf]
  have htail := gaussianMatrix_opNorm_tail_mean_le hmn
  change (∫ A in P, f A ∂μ) ≤ _ at htail
  dsimp [K] at hcom
  linarith

theorem integral_gaussianMatrix_opNorm_shift_posPart_le {n m : ℕ} (hmn : m ≤ n)
    {u a : ℝ} (hu : 0 ≤ u) (ha : u * (12 * Real.sqrt (n : ℝ)) ≤ a) :
    (∫ A : EuclideanMatrix n m, max 0 (u * ‖gaussianMatrixApply A‖ - a) ∂stdGaussian _) ≤
      u * ((n : ℝ) * (1 / 4 : ℝ) ^ n) := by
  let μ := stdGaussian (EuclideanMatrix n m)
  let f (A : EuclideanMatrix n m) := ‖gaussianMatrixApply A‖
  let P := {A : EuclideanMatrix n m | 12 * Real.sqrt n < f A}
  have hP : MeasurableSet P := measurableSet_lt measurable_const
    (continuous_gaussianMatrixApply n m).norm.measurable
  have hf : Integrable f μ := (gaussianMatrixApply_norm_memLp_two n m).integrable (by norm_num)
  have hEnv : Integrable (fun A => u * P.indicator f A) μ := (hf.indicator hP).const_mul u
  have ha₀ : 0 ≤ a := (show 0 ≤ u * (12 * Real.sqrt (n : ℝ)) by positivity).trans ha
  have hDom (A : EuclideanMatrix n m) : max 0 (u * f A - a) ≤ u * P.indicator f A := by
    by_cases hA : A ∈ P
    · rw [Set.indicator_of_mem hA]
      exact max_le (mul_nonneg hu (norm_nonneg _)) (sub_le_self _ ha₀)
    · rw [Set.indicator_of_notMem hA, mul_zero]
      exact max_le le_rfl (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left (le_of_not_gt hA) hu).trans ha))
  have hMeas : AEStronglyMeasurable (fun A => max 0 (u * f A - a)) μ := by
    exact (continuous_const.max ((continuous_const.mul (continuous_gaussianMatrixApply n m).norm).sub
      continuous_const)).aestronglyMeasurable
  have hInt : Integrable (fun A => max 0 (u * f A - a)) μ := hEnv.mono' hMeas (ae_of_all _ fun A => by
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact hDom A)
  calc
    _ ≤ ∫ A, u * P.indicator f A ∂μ := integral_mono hInt hEnv hDom
    _ ≤ _ := by
      rw [integral_const_mul, integral_indicator hP]
      exact mul_le_mul_of_nonneg_left (gaussianMatrix_opNorm_tail_mean_le hmn) hu

end ScalarPlusNuclear.Proofs

end

-- HaarWishartComparison
noncomputable section

open Set MeasureTheory
open scoped Matrix BigOperators

namespace ScalarPlusNuclear.Proofs

/-- Orthogonal conjugation on square coordinate matrices. -/
def frameConjugate {n : ℕ} (u : OrthogonalFrame n) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  u.val * B * star u.val

theorem frameConjugate_mul {n : ℕ} (u v : OrthogonalFrame n)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    frameConjugate u (frameConjugate v B) = frameConjugate (u * v) B := by
  simp [frameConjugate, star_mul, Matrix.mul_assoc]

theorem frameConjugate_smul {n : ℕ} (u : OrthogonalFrame n) (t : ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    frameConjugate u (t • B) = t • frameConjugate u B := by
  simp [frameConjugate]

private def frameConjugateRatLinear {n : ℕ} (u : OrthogonalFrame n) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℚ≥0] Matrix (Fin n) (Fin n) ℝ where
  toFun := frameConjugate u
  map_add' A B := by simp [frameConjugate, Matrix.mul_add, Matrix.add_mul]
  map_smul' t A := by simp [frameConjugate]

theorem continuous_frameConjugate_right {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun u : OrthogonalFrame n => frameConjugate u B) := by
  have hu : Continuous (fun u : OrthogonalFrame n => (u.val : Matrix (Fin n) (Fin n) ℝ)) :=
    continuous_subtype_val
  exact (hu.mul continuous_const).mul (continuous_star.comp hu)

theorem continuous_frameConjugate {n : ℕ} :
    Continuous (Function.uncurry (frameConjugate (n := n))) := by
  have hu : Continuous (fun p : OrthogonalFrame n × Matrix (Fin n) (Fin n) ℝ => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  exact (hu.mul continuous_snd).mul (continuous_star.comp hu)

private theorem integral_frameConjugate_mul_right {n : ℕ}
    (v : OrthogonalFrame n) (B C : Matrix (Fin n) (Fin n) ℝ)
    {Φ : Matrix (Fin n) (Fin n) ℝ → ℝ} (hΦ : Continuous Φ) :
    (∫ u, Φ (frameConjugate (u * v) B - C) ∂orthogonalHaar n) =
      ∫ u, Φ (frameConjugate u B - C) ∂orthogonalHaar n := by
  have hC : Continuous (fun u : OrthogonalFrame n => Φ (frameConjugate u B - C)) :=
    hΦ.comp ((continuous_frameConjugate_right B).sub continuous_const)
  rw [← integral_map (orthogonalHaar_mul_right v).measurable.aemeasurable
    hC.aestronglyMeasurable, (orthogonalHaar_mul_right v).map_eq]

private theorem convexOn_fintype_expect_le {ι V : Type*} [Fintype ι] [Nonempty ι]
    [AddCommGroup V] [Module ℝ V] [Module ℚ≥0 V]
    (Φ : V → ℝ) (hΦ : ConvexOn ℝ univ Φ) (X : ι → V) :
    Φ (𝔼 i, X i) ≤ 𝔼 i, Φ (X i) := by
  have havg : (𝔼 i, X i) = ∑ i, (Fintype.card ι : ℝ)⁻¹ • X i := by
    rw [Finset.expect, Finset.card_univ, ← Finset.smul_sum]
    simpa only [NNRat.cast_id, NNRat.cast_inv, NNRat.cast_natCast] using
      nnratCast_smul_eq ℚ≥0 ℝ ((Fintype.card ι : ℚ≥0)⁻¹) (∑ i, X i)
  rw [havg, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by simp
  simpa only [smul_eq_mul, ← Finset.mul_sum] using
    hΦ.map_sum_le (t := Finset.univ) (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
      (p := X) (fun _ _ => by positivity) (by simp [hcard]) (by simp)

private theorem integral_fintype_expect {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ι → Ω → ℝ) (hX : ∀ i, Integrable (X i) μ) :
    (∫ ω, 𝔼 i, X i ω ∂μ) = 𝔼 i, ∫ ω, X i ω ∂μ := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ (fun i _ => hX i)]

/-- The Haar average of a convex observable of a matrix supported on a
coordinate block dominates the average of the same observable of its scalar
trace-per-coordinate replacement on that block. -/
theorem integral_frameConjugate_matrixPadLeft_trace_le {k r n : ℕ}
    (e : Fin k ⊕ Fin r ≃ Fin n) (A : Matrix (Fin k) (Fin k) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) {Φ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hΦ : ConvexOn ℝ univ Φ) (hcΦ : Continuous Φ) :
    (∫ u, Φ (frameConjugate u ((A.trace / (k : ℝ)) • matrixPadLeft e 1) - C)
      ∂orthogonalHaar n) ≤
      ∫ u, Φ (frameConjugate u (matrixPadLeft e A) - C) ∂orthogonalHaar n := by
  let F (p : Equiv.Perm (Fin k)) (ε : Fin k → Bool) (u : OrthogonalFrame n) :=
    frameConjugate (u * signedPermutationFrame e p ε) (matrixPadLeft e A) - C
  have hm (u : OrthogonalFrame n) :
      (𝔼 p : Equiv.Perm (Fin k), 𝔼 ε : Fin k → Bool, F p ε u) =
      frameConjugate u ((A.trace / (k : ℝ)) • matrixPadLeft e 1) - C := by
    have hconj (p : Equiv.Perm (Fin k)) (ε : Fin k → Bool) :
        F p ε u = frameConjugateRatLinear u
          (frameConjugate (signedPermutationFrame e p ε) (matrixPadLeft e A)) - C := by
      change frameConjugate (u * signedPermutationFrame e p ε) (matrixPadLeft e A) - C =
        frameConjugate u (frameConjugate (signedPermutationFrame e p ε) (matrixPadLeft e A)) - C
      rw [frameConjugate_mul]
    simp_rw [hconj, Finset.expect_sub_distrib, Fintype.expect_const, ← map_expect]
    rw [show (𝔼 p : Equiv.Perm (Fin k), 𝔼 ε : Fin k → Bool,
        frameConjugate (signedPermutationFrame e p ε) (matrixPadLeft e A)) = _ from
      expect_signedPermutationFrame_conj e A, matrixPadLeft_smul]
    rfl
  have hpoint (u : OrthogonalFrame n) :
      Φ (frameConjugate u ((A.trace / (k : ℝ)) • matrixPadLeft e 1) - C) ≤
        𝔼 p : Equiv.Perm (Fin k), 𝔼 ε : Fin k → Bool, Φ (F p ε u) := by
    rw [← hm u]
    exact (convexOn_fintype_expect_le Φ hΦ (fun p => 𝔼 ε, F p ε u)).trans
      (Finset.expect_le_expect fun p _ => convexOn_fintype_expect_le Φ hΦ (fun ε => F p ε u))
  have hcont (p : Equiv.Perm (Fin k)) (ε : Fin k → Bool) :
      Continuous (fun u => Φ (F p ε u)) :=
    (hcΦ.comp ((continuous_frameConjugate_right (matrixPadLeft e A)).sub continuous_const)).comp
      (continuous_mul_const _)
  have hleft : Integrable (fun u => Φ
      (frameConjugate u ((A.trace / (k : ℝ)) • matrixPadLeft e 1) - C)) (orthogonalHaar n) :=
    (hcΦ.comp ((continuous_frameConjugate_right _).sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hright (p : Equiv.Perm (Fin k)) :
      Integrable (fun u => 𝔼 ε : Fin k → Bool, Φ (F p ε u)) (orthogonalHaar n) := by
    simp_rw [Fintype.expect_eq_sum_div_card]
    exact (integrable_finsetSum _ fun ε _ =>
      (hcont p ε).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).div_const _
  have hright' : Integrable (fun u => 𝔼 p : Equiv.Perm (Fin k), 𝔼 ε : Fin k → Bool,
      Φ (F p ε u)) (orthogonalHaar n) := by
    rw [show (fun u : OrthogonalFrame n => 𝔼 p : Equiv.Perm (Fin k),
      𝔼 ε : Fin k → Bool, Φ (F p ε u)) = fun u =>
        (∑ p : Equiv.Perm (Fin k), 𝔼 ε : Fin k → Bool, Φ (F p ε u)) /
          Fintype.card (Equiv.Perm (Fin k)) from funext fun _ => Fintype.expect_eq_sum_div_card _]
    exact (integrable_finsetSum _ fun p _ => hright p).div_const _
  refine (integral_mono hleft hright' hpoint).trans_eq ?_
  rw [integral_fintype_expect _ hright]
  have hinner (p : Equiv.Perm (Fin k)) :
      (∫ u, 𝔼 ε : Fin k → Bool, Φ (F p ε u) ∂orthogonalHaar n) =
      ∫ u, Φ (frameConjugate u (matrixPadLeft e A) - C) ∂orthogonalHaar n := by
    rw [integral_fintype_expect _ fun ε =>
      (hcont p ε).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    simp_rw [F, integral_frameConjugate_mul_right _ _ _ hcΦ, Fintype.expect_const]
  simp_rw [hinner, Fintype.expect_const]

theorem trace_frameConjugate {n : ℕ} (u : OrthogonalFrame n)
    (A : Matrix (Fin n) (Fin n) ℝ) : (frameConjugate u A).trace = A.trace := by
  rw [frameConjugate, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    (Unitary.mem_iff.mp u.property).1, Matrix.one_mul]

/-- The Haar trace comparison for any integrable random matrix that can
pointwise be conjugated into the prescribed block. The conjugating frames
need not be selected measurably. -/
theorem integral_frameConjugate_expected_trace_le {k r n : ℕ}
    (e : Fin k ⊕ Fin r ≃ Fin n) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : Ω → Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) {Φ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hΦ : ConvexOn ℝ univ Φ) (hcΦ : Continuous Φ)
    (ht : Integrable (fun x => (G x).trace) μ)
    (hblock : ∀ᵐ x ∂μ, ∃ v : OrthogonalFrame n, ∃ A : Matrix (Fin k) (Fin k) ℝ,
      G x = frameConjugate v (matrixPadLeft e A))
    (hL : Integrable (fun p : OrthogonalFrame n × Ω =>
      Φ (frameConjugate p.1 (((G p.2).trace / (k : ℝ)) • matrixPadLeft e 1) - C))
      ((orthogonalHaar n).prod μ))
    (hR : Integrable (fun p : OrthogonalFrame n × Ω =>
      Φ (frameConjugate p.1 (G p.2) - C)) ((orthogonalHaar n).prod μ)) :
    (∫ u, Φ (frameConjugate u (((∫ x, (G x).trace ∂μ) / (k : ℝ)) • matrixPadLeft e 1) - C)
      ∂orthogonalHaar n) ≤ ∫ u, ∫ x, Φ (frameConjugate u (G x) - C) ∂μ ∂orthogonalHaar n := by
  let P : Matrix (Fin n) (Fin n) ℝ := matrixPadLeft e 1
  let T (x : Ω) := (G x).trace / (k : ℝ)
  let F (u : OrthogonalFrame n) (x : Ω) := Φ (frameConjugate u (T x • P) - C)
  let H (u : OrthogonalFrame n) (x : Ω) := Φ (frameConjugate u (G x) - C)
  let J (u : OrthogonalFrame n) := Φ (frameConjugate u ((∫ x, T x ∂μ) • P) - C)
  have hJ : Integrable J (orthogonalHaar n) :=
    (hcΦ.comp ((continuous_frameConjugate_right _).sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hJL : (∫ u, J u ∂orthogonalHaar n) ≤ ∫ u, ∫ x, F u x ∂μ ∂orthogonalHaar n := by
    refine integral_mono_ae hJ hL.integral_prod_left ?_
    filter_upwards [hL.prod_right_ae] with u hu
    let L : ℝ →ᵃ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      (LinearMap.toSpanSingleton ℝ _ (frameConjugate u P)).toAffineMap - AffineMap.const ℝ ℝ C
    have hLapp (t : ℝ) : L t = frameConjugate u (t • P) - C := by
      rw [frameConjugate_smul]
      rfl
    have hconv : ConvexOn ℝ univ (Φ ∘ L) := by simpa using hΦ.comp_affineMap L
    have hcont : Continuous (Φ ∘ L) := by
      change Continuous (fun t : ℝ => Φ (L t))
      simp_rw [hLapp, frameConjugate_smul]
      exact hcΦ.comp ((continuous_id.smul continuous_const).sub continuous_const)
    have hJensen := hconv.map_integral_le hcont.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun x => mem_univ (T x)) (ht.div_const _)
      (show Integrable ((Φ ∘ L) ∘ T) μ by simpa [Function.comp_def, hLapp, F] using hu)
    simpa [Function.comp_def, hLapp, J, F] using hJensen
  have hAt : ∀ᵐ x ∂μ, (∫ u, F u x ∂orthogonalHaar n) ≤ ∫ u, H u x ∂orthogonalHaar n := by
    filter_upwards [hblock] with x hx
    obtain ⟨v,A,hA⟩ := hx
    have heq : (G x).trace = A.trace := by
      rw [hA, trace_frameConjugate, trace_matrixPadLeft]
    change (∫ u, Φ (frameConjugate u (((G x).trace / (k : ℝ)) • P) - C) ∂orthogonalHaar n) ≤
      ∫ u, Φ (frameConjugate u (G x) - C) ∂orthogonalHaar n
    rw [heq, hA]
    simp_rw [frameConjugate_mul, integral_frameConjugate_mul_right _ _ _ hcΦ]
    exact integral_frameConjugate_matrixPadLeft_trace_le e A C hΦ hcΦ
  change (∫ u, Φ
    (frameConjugate u (((∫ x, (G x).trace ∂μ) / (k : ℝ)) • P) - C) ∂orthogonalHaar n) ≤
    ∫ u, ∫ x, H u x ∂μ ∂orthogonalHaar n
  simp_rw [← integral_div]
  change (∫ u, J u ∂orthogonalHaar n) ≤ _
  refine hJL.trans ?_
  rw [integral_integral_swap (f := F) hL, integral_integral_swap (f := H) hR]
  exact integral_mono_ae hL.integral_prod_right hR.integral_prod_right hAt

end ScalarPlusNuclear.Proofs

end

-- WishartBlockAlignment
noncomputable section

open Set InnerProductSpace
open scoped Matrix

namespace ScalarPlusNuclear.Proofs

private theorem orthogonalFrameAction_unitVec_apply {n : ℕ} (u : OrthogonalFrame n)
    (i j : Fin n) : orthogonalFrameAction u (unitVec ℝ j) i = u.val i j := by
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) u.val
    (WithLp.toLp 2 (Pi.single j 1)) i = _
  rw [Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one]
  rfl

private theorem matrixPadLeft_mul_transpose_of_zero_tail {k r n : ℕ}
    (e : Fin k ⊕ Fin r ≃ Fin n) (D : Matrix (Fin n) (Fin k) ℝ)
    (hD : ∀ i j, D (e (.inr i)) j = 0) :
    D * Dᵀ = matrixPadLeft e ((D * Dᵀ).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) := by
  ext i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  simp only [matrixPadLeft, Matrix.coe_reindexRingEquiv, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply]
  cases i <;> cases j <;> simp [Matrix.mul_apply, hD]

/-- The Gram matrix of any rectangular array is conjugate to a square matrix
supported on a block of size the number of columns, even if the columns are
linearly dependent. -/
theorem exists_frameConjugate_matrixPadLeft_gram {k r n : ℕ}
    (e : Fin k ⊕ Fin r ≃ Fin n) (G : Matrix (Fin n) (Fin k) ℝ) :
    ∃ u : OrthogonalFrame n, ∃ A : Matrix (Fin k) (Fin k) ℝ,
      G * Gᵀ = frameConjugate u (matrixPadLeft e A) := by
  let c (j : Fin k) : Hilb ℝ n := WithLp.toLp 2 (fun i => G i j)
  let V := Submodule.span ℝ (range c)
  have hdim : Module.finrank ℝ V ≤ k := by
    change (range c).finrank ℝ ≤ k
    simpa only [Fintype.card_fin] using finrank_range_le_card (R := ℝ) c
  let b := stdOrthonormalBasis ℝ V
  let w (q : Fin (Module.finrank ℝ V)) : Hilb ℝ n := (b q).val
  have hw : Orthonormal ℝ w := by
    simpa [w, Function.comp_def] using b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  let s : Fin (Module.finrank ℝ V) ↪ Fin n :=
    ((Fin.castLEEmb hdim).trans Function.Embedding.inl).trans e.toEmbedding
  obtain ⟨u,hu⟩ := exists_orthogonalFrameAction_eq s w hw
  have hu' (q : Fin (Module.finrank ℝ V)) (i : Fin n) : u.val i (s q) = w q i := by
    rw [← orthogonalFrameAction_unitVec_apply]
    exact congrArg (fun v : Fin (Module.finrank ℝ V) → Hilb ℝ n => v q i) hu
  let C (j : Fin k) : V := ⟨c j, Submodule.subset_span (mem_range_self j)⟩
  let a (j : Fin k) (q : Fin (Module.finrank ℝ V)) := b.repr (C j) q
  have hsum (i : Fin n) (j : Fin k) :
      ∑ q, a j q * u.val i (s q) = G i j := by
    simp_rw [hu']
    have h := congrArg (fun x : V => x.val i) (b.sum_repr (C j))
    simpa [a, w, C, c, smul_eq_mul] using h
  let D : Matrix (Fin n) (Fin k) ℝ :=
    Matrix.of (fun i j => ∑ q : Fin (Module.finrank ℝ V), if i = s q then a j q else 0)
  have hD (i : Fin r) (j : Fin k) : D (e (.inr i)) j = 0 := by
    change (∑ q : Fin (Module.finrank ℝ V), if e (.inr i) = s q then a j q else 0) = 0
    simp [s]
  have hGD : G = u.val * D := by
    ext i j
    rw [Matrix.mul_apply]
    change G i j = ∑ t, u.val i t * ∑ q, if t = s q then a j q else 0
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm (u.val i _)]
    exact (hsum i j).symm
  refine ⟨u, (D * Dᵀ).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl), ?_⟩
  rw [← matrixPadLeft_mul_transpose_of_zero_tail e D hD, hGD, Matrix.transpose_mul]
  change (u.val * D) * (Dᵀ * star u.val) = u.val * (D * Dᵀ) * star u.val
  simp only [Matrix.mul_assoc]

end ScalarPlusNuclear.Proofs

end

-- WishartMatrixAlgebra
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace ScalarPlusNuclear.Proofs

def frobeniusDecode {n m : ℕ} (A : EuclideanMatrix n m) : Matrix (Fin n) (Fin m) ℝ :=
  fun i j => A (i, j)

@[simp] theorem frobeniusDecode_encode {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusDecode (frobeniusEncode A) = A := rfl

@[simp] theorem frobeniusEncode_decode {n m : ℕ} (A : EuclideanMatrix n m) :
    frobeniusEncode (frobeniusDecode A) = A := by ext ⟨i, j⟩; rfl

theorem continuous_frobeniusDecode {n m : ℕ} :
    Continuous (frobeniusDecode (n := n) (m := m)) := by
  exact continuous_pi fun i => continuous_pi fun j => (EuclideanSpace.proj (i, j)).continuous

theorem frobeniusEncode_norm_mul_left_le {n k m : ℕ}
    (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ) :
    ‖frobeniusEncode (A * B)‖ ≤ ‖A‖ * ‖frobeniusEncode B‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
  rw [euclideanMatrix_norm_sq_columns, mul_pow, euclideanMatrix_norm_sq_columns (frobeniusEncode B),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec (euclideanColumn (frobeniusEncode B) j)) 2

theorem frobeniusEncode_norm_mul_right_le {n k m : ℕ}
    (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ) :
    ‖frobeniusEncode (A * B)‖ ≤ ‖B‖ * ‖frobeniusEncode A‖ := by
  rw [← frobeniusEncode_norm_transpose (A * B), Matrix.transpose_mul]
  simpa only [frobeniusEncode_norm_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial B,
    Matrix.l2_opNorm_conjTranspose] using frobeniusEncode_norm_mul_left_le Bᵀ Aᵀ

theorem inner_frobeniusEncode_eq_trace {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ) :
    ⟪frobeniusEncode A, frobeniusEncode B⟫_ℝ = Matrix.trace (Aᵀ * B) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem inner_frobeniusEncode_mul_transpose {n m k : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin k) ℝ) (H : Matrix (Fin m) (Fin k) ℝ) :
    ⟪frobeniusEncode A, frobeniusEncode (G * Hᵀ)⟫_ℝ =
      ⟪frobeniusEncode (A * H), frobeniusEncode G⟫_ℝ := by
  rw [inner_frobeniusEncode_eq_trace, inner_frobeniusEncode_eq_trace, Matrix.transpose_mul,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm (Aᵀ * G) Hᵀ, ← Matrix.mul_assoc]

theorem inner_frobeniusEncode_transpose_swap {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    ⟪frobeniusEncode A, frobeniusEncode Bᵀ⟫_ℝ =
      ⟪frobeniusEncode Aᵀ, frobeniusEncode B⟫_ℝ := by
  rw [inner_frobeniusEncode_eq_trace, inner_frobeniusEncode_eq_trace,
    Matrix.transpose_transpose, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]

theorem inner_wishart_polarization {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Aᵀ = A) (G H : Matrix (Fin n) (Fin k) ℝ) :
    ⟪frobeniusEncode A, frobeniusEncode (G * Hᵀ + H * Gᵀ)⟫_ℝ =
      (2 : ℝ) * ⟪frobeniusEncode (A * H), frobeniusEncode G⟫_ℝ := by
  rw [frobeniusEncode_add, inner_add_right, inner_frobeniusEncode_mul_transpose,
    ← Matrix.transpose_transpose (H * Gᵀ), inner_frobeniusEncode_transpose_swap, hA,
    Matrix.transpose_mul, Matrix.transpose_transpose, inner_frobeniusEncode_mul_transpose, two_mul]

theorem wishart_diff_rotation {n k : ℕ} (x : EuclideanMatrix n k × EuclideanMatrix n k) :
    let y := ContinuousLinearMap.rotation (Real.pi / 4) x
    let G := frobeniusDecode x.1
    let H := frobeniusDecode x.2
    frobeniusDecode y.1 * (frobeniusDecode y.1)ᵀ -
      frobeniusDecode y.2 * (frobeniusDecode y.2)ᵀ = G * Hᵀ + H * Gᵀ := by
  intro y G H
  ext i j
  simp only [y, G, H, ContinuousLinearMap.rotation_apply, Real.cos_pi_div_four,
    Real.sin_pi_div_four, frobeniusDecode, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : (Real.sqrt 2 / 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  calc
    _ = 2 * (Real.sqrt 2 / 2) ^ 2 * (x.1 (i, l) * x.2 (j, l) + x.2 (i, l) * x.1 (j, l)) := by
      ring
    _ = _ := by rw [h]; ring

end ScalarPlusNuclear.Proofs

end

-- GaussianWishartMoments
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace ScalarPlusNuclear.Proofs

theorem norm_frobeniusDecode_eq_gaussianMatrixApply {n k : ℕ} (G : EuclideanMatrix n k) :
    ‖frobeniusDecode G‖ = ‖gaussianMatrixApply G‖ := by
  rw [Matrix.l2_opNorm_def]
  congr 1
  ext x i
  rw [gaussianMatrixApply_eq_rowDot, gaussianRowDotMap_apply]
  rfl

def gaussianWishart {n k : ℕ} (G : EuclideanMatrix n k) : EuclideanMatrix n n :=
  frobeniusEncode (frobeniusDecode G * (frobeniusDecode G)ᵀ)

theorem continuous_gaussianWishart {n k : ℕ} : Continuous (gaussianWishart (n := n) (k := k)) := by
  refine continuous_frobeniusEncode.comp (continuous_pi fun i => continuous_pi fun j => ?_)
  exact continuous_finsetSum Finset.univ fun l _ =>
    (EuclideanSpace.proj (i, l)).continuous.mul (EuclideanSpace.proj (j, l)).continuous

theorem integrable_gaussianWishart {n k : ℕ} :
    Integrable (gaussianWishart (n := n) (k := k)) (stdGaussian (EuclideanMatrix n k)) := by
  refine (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanMatrix n k))).norm.integrable_sq.mono'
    continuous_gaussianWishart.aestronglyMeasurable (ae_of_all _ fun G => ?_)
  calc
    _ ≤ ‖frobeniusDecode G‖ * ‖frobeniusEncode (frobeniusDecode G)ᵀ‖ :=
      frobeniusEncode_norm_mul_left_le _ _
    _ ≤ ‖G‖ ^ 2 := by
      rw [frobeniusEncode_norm_transpose, frobeniusEncode_decode, norm_frobeniusDecode_eq_gaussianMatrixApply,
        pow_two]
      exact mul_le_mul_of_nonneg_right (gaussianMatrixApply_norm_le_frobenius G) (norm_nonneg G)

private theorem integral_stdGaussian_coordinate_mul {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (∫ g : EuclideanSpace ℝ ι, g i * g j ∂stdGaussian (EuclideanSpace ℝ ι)) = if i = j then 1 else 0 := by
  let μ := stdGaussian (EuclideanSpace ℝ ι)
  let b := EuclideanSpace.basisFun ι ℝ
  have hLp (i : ι) : MemLp (fun g : EuclideanSpace ℝ ι => g i) 2 μ :=
    IsGaussian.memLp_dual μ (EuclideanSpace.proj i) 2 (by simp)
  have hmean (i : ι) : (∫ g : EuclideanSpace ℝ ι, g i ∂μ) = 0 :=
    integral_strongDual_stdGaussian (EuclideanSpace.proj i)
  have hc := covarianceBilin_apply_eq_cov (μ := μ) IsGaussian.memLp_two_id (b i) (b j)
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at hc
  simp only [b, EuclideanSpace.basisFun_inner] at hc
  rw [covariance_eq_sub (hLp i) (hLp j), hmean i, hmean j, mul_zero, sub_zero] at hc
  simp only [Pi.mul_apply] at hc
  rw [← hc]
  simpa only [b, EuclideanSpace.basisFun_inner] using (orthonormal_iff_ite.mp b.orthonormal) i j

theorem integral_gaussianWishart {n k : ℕ} :
    (∫ G : EuclideanMatrix n k, gaussianWishart G ∂stdGaussian (EuclideanMatrix n k)) =
      frobeniusEncode ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  ext ⟨i, j⟩
  have h := (EuclideanSpace.proj (i, j)).integral_comp_comm (integrable_gaussianWishart (n := n) (k := k))
  change (∫ G : EuclideanMatrix n k, ∑ l, G (i, l) * G (j, l) ∂stdGaussian _) =
    (∫ G : EuclideanMatrix n k, gaussianWishart G ∂stdGaussian _) (i, j) at h
  rw [← h, integral_finsetSum]
  · simp [frobeniusEncode, integral_stdGaussian_coordinate_mul, Matrix.smul_apply, Matrix.one_apply, mul_ite]
  · intro l _
    exact ((IsGaussian.memLp_dual (stdGaussian (EuclideanMatrix n k)) (EuclideanSpace.proj (i, l)) 2
      (by simp))).integrable_mul
        (IsGaussian.memLp_dual (stdGaussian (EuclideanMatrix n k)) (EuclideanSpace.proj (j, l)) 2 (by simp))

end ScalarPlusNuclear.Proofs

end

-- GaussianHaarWishart
noncomputable section

open Set MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Matrix InnerProductSpace

namespace ScalarPlusNuclear.Proofs

theorem norm_frobeniusEncode_frameConjugate {n : ℕ} (u : OrthogonalFrame n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖frobeniusEncode (frameConjugate u A)‖ = ‖frobeniusEncode A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_frobeniusEncode_eq_trace, inner_frobeniusEncode_eq_trace]
  have hunit : star u.val * u.val = 1 := (Unitary.mem_iff.mp u.property).1
  have h : (frameConjugate u A)ᵀ * frameConjugate u A = frameConjugate u (Aᵀ * A) := by
    rw [frameConjugate, Matrix.transpose_mul, Matrix.transpose_mul]
    change (u.val * (Aᵀ * star u.val)) * (u.val * A * star u.val) =
      u.val * (Aᵀ * A) * star u.val
    calc
      _ = u.val * Aᵀ * (star u.val * u.val) * A * star u.val := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hunit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h, trace_frameConjugate]

private def frobeniusEncodeLinear {n m : ℕ} :
    Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] EuclideanMatrix n m where
  toFun := frobeniusEncode
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def frobeniusTrace (n : ℕ) : EuclideanMatrix n n →L[ℝ] ℝ :=
  ∑ i : Fin n, EuclideanSpace.proj (i,i)

private theorem frobeniusTrace_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusTrace n (frobeniusEncode A) = A.trace := by
  simp [frobeniusTrace, frobeniusEncode, Matrix.trace, Matrix.diag_apply]

private theorem frobeniusDecode_matrixRotateColumns {n k : ℕ} (u : OrthogonalFrame n)
    (G : EuclideanMatrix n k) :
    frobeniusDecode (matrixRotateColumns (orthogonalFrameAction u) G) =
      u.val * frobeniusDecode G := by
  ext i j
  change euclideanColumn (matrixRotateColumns (orthogonalFrameAction u) G) j i = _
  rw [euclideanColumn_matrixRotateColumns]
  change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) u.val
    (WithLp.toLp 2 (fun l => G (l,j)))) i = _
  rw [Matrix.toEuclideanCLM_toLp]
  rfl

private theorem integrable_haar_conjugate_observable {n : ℕ} {Ω : Type*}
    [TopologicalSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hT : Continuous T) (hi : Integrable (fun x => frobeniusEncode (T x)) μ)
    (C : Matrix (Fin n) (Fin n) ℝ) {Ψ : EuclideanMatrix n n → ℝ} {L B : ℝ}
    (hΨ : Continuous Ψ) (hL : 0 ≤ L) (hGrowth : ∀ z, ‖Ψ z‖ ≤ L * ‖z‖ + B) :
    Integrable (fun p : OrthogonalFrame n × Ω =>
      Ψ (frobeniusEncode (frameConjugate p.1 (T p.2) - C))) ((orthogonalHaar n).prod μ) := by
  have hc : Continuous (fun p : OrthogonalFrame n × Ω =>
      Ψ (frobeniusEncode (frameConjugate p.1 (T p.2) - C))) :=
    hΨ.comp (continuous_frobeniusEncode.comp
      ((continuous_frameConjugate.comp (continuous_fst.prodMk (hT.comp continuous_snd))).sub
        continuous_const))
  have hmajor : Integrable (fun p : OrthogonalFrame n × Ω =>
      L * (‖frobeniusEncode (T p.2)‖ + ‖frobeniusEncode C‖) + B)
      ((orthogonalHaar n).prod μ) :=
    (((hi.norm.comp_snd _).add (integrable_const _)).const_mul _).add (integrable_const _)
  refine hmajor.mono' hc.measurable.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  let x := frobeniusEncode (frameConjugate p.1 (T p.2) - C)
  have hx : ‖x‖ ≤ ‖frobeniusEncode (T p.2)‖ + ‖frobeniusEncode C‖ := by
    change ‖frobeniusEncode (frameConjugate p.1 (T p.2) - C)‖ ≤ _
    rw [frobeniusEncode_sub]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_frobeniusEncode_frameConjugate])
  calc
    ‖Ψ x‖ ≤ L * ‖x‖ + B := hGrowth x
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hx hL) _

/-- A convex test of a scaled Haar projection is bounded by the same
test of the Gaussian Gram matrix. Both tests use the same matrix subtraction. -/
theorem integral_haarProjection_le_gaussianWishart {k r n : ℕ} (hk : 0 < k)
    (e : Fin k ⊕ Fin r ≃ Fin n) (C : Matrix (Fin n) (Fin n) ℝ)
    {Ψ : EuclideanMatrix n n → ℝ} {L B : ℝ}
    (hΨ : ConvexOn ℝ univ Ψ) (hcΨ : Continuous Ψ) (hL : 0 ≤ L)
    (hGrowth : ∀ z, ‖Ψ z‖ ≤ L * ‖z‖ + B) :
    (∫ u, Ψ (frobeniusEncode ((n : ℝ) • frameConjugate u (matrixPadLeft e 1) - C))
      ∂orthogonalHaar n) ≤
      ∫ G : EuclideanMatrix n k, Ψ (gaussianWishart G - frobeniusEncode C)
        ∂stdGaussian (EuclideanMatrix n k) := by
  let μ := stdGaussian (EuclideanMatrix n k)
  let W (G : EuclideanMatrix n k) := frobeniusDecode (gaussianWishart G)
  let P : Matrix (Fin n) (Fin n) ℝ := matrixPadLeft e 1
  let T (G : EuclideanMatrix n k) := ((W G).trace / (k : ℝ)) • P
  let Φ (B : Matrix (Fin n) (Fin n) ℝ) := Ψ (frobeniusEncode B)
  have hΦ : ConvexOn ℝ univ Φ := by
    change ConvexOn ℝ univ (Ψ ∘ (frobeniusEncodeLinear (n := n) (m := n)))
    simpa using hΨ.comp_linearMap (frobeniusEncodeLinear (n := n) (m := n))
  have hΦc : Continuous Φ := hcΨ.comp continuous_frobeniusEncode
  have hWc : Continuous W := continuous_frobeniusDecode.comp continuous_gaussianWishart
  have hWi : Integrable (fun G => frobeniusEncode (W G)) μ := by
    simpa [W] using (integrable_gaussianWishart (n := n) (k := k))
  have hTr (G : EuclideanMatrix n k) : (W G).trace = frobeniusTrace n (gaussianWishart G) := by
    change (frobeniusDecode (gaussianWishart G)).trace = _
    rw [← frobeniusTrace_apply, frobeniusEncode_decode]
  have hTrace : Integrable (fun G => (W G).trace) μ := by
    simp_rw [hTr]
    exact (frobeniusTrace n).integrable_comp integrable_gaussianWishart
  have hMean : (∫ G, (W G).trace ∂μ) = (n : ℝ) * (k : ℝ) := by
    simp_rw [hTr]
    rw [(frobeniusTrace n).integral_comp_comm integrable_gaussianWishart, integral_gaussianWishart,
      frobeniusTrace_apply]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, mul_comm]
  have hTc : Continuous T := by
    change Continuous (fun G => ((W G).trace / (k : ℝ)) • P)
    simp_rw [hTr]
    exact (((frobeniusTrace n).continuous.comp continuous_gaussianWishart).div_const _).smul
      continuous_const
  have hTi : Integrable (fun G => frobeniusEncode (T G)) μ := by
    change Integrable (fun G => ((W G).trace / (k : ℝ)) • frobeniusEncode P) μ
    exact (hTrace.div_const _).smul_const _
  have hblock : ∀ᵐ G ∂μ, ∃ u : OrthogonalFrame n, ∃ A : Matrix (Fin k) (Fin k) ℝ,
      W G = frameConjugate u (matrixPadLeft e A) := ae_of_all _ fun G => by
    simpa [W, gaussianWishart] using
      exists_frameConjugate_matrixPadLeft_gram e (frobeniusDecode G)
  have h := integral_frameConjugate_expected_trace_le e μ W C hΦ hΦc hTrace hblock
    (integrable_haar_conjugate_observable hTc hTi C hcΨ hL hGrowth)
    (integrable_haar_conjugate_observable hWc hWi C hcΨ hL hGrowth)
  have hfactor : (n : ℝ) * (k : ℝ) / (k : ℝ) = n := by
    field_simp [show (k : ℝ) ≠ 0 by positivity]
  rw [hMean, hfactor] at h
  simp_rw [frameConjugate_smul] at h
  refine h.trans_eq ?_
  have hfixed (u : OrthogonalFrame n) :
      (∫ G, Φ (frameConjugate u (W G) - C) ∂μ) =
        ∫ G, Ψ (gaussianWishart G - frobeniusEncode C) ∂μ := by
    let S := matrixRotateColumns (m := k) (orthogonalFrameAction u)
    let f (G : EuclideanMatrix n k) := Ψ (gaussianWishart G - frobeniusEncode C)
    have hf : Continuous f := hcΨ.comp (continuous_gaussianWishart.sub continuous_const)
    have hrotate (G : EuclideanMatrix n k) : W (S G) = frameConjugate u (W G) := by
      simp only [W, gaussianWishart, frobeniusDecode_encode, S, frobeniusDecode_matrixRotateColumns,
        Matrix.transpose_mul]
      change (u.val * frobeniusDecode G) * ((frobeniusDecode G)ᵀ * star u.val) =
        u.val * (frobeniusDecode G * (frobeniusDecode G)ᵀ) * star u.val
      simp only [Matrix.mul_assoc]
    calc
      _ = ∫ G, f (S G) ∂μ := by
        congr 1
        ext G
        simp only [f, Φ, ← hrotate, frobeniusEncode_sub, W, frobeniusEncode_decode]
      _ = _ := by
        rw [← integral_map S.continuous.measurable.aemeasurable hf.aestronglyMeasurable,
          stdGaussian_map_matrixRotateColumns]
  simp [hfixed, μ]

theorem integral_haarProjection_finiteSupportPositivePart_le_gaussianWishart
    {ι : Type} [Fintype ι] {k r n : ℕ} (hk : 0 < k)
    (e : Fin k ⊕ Fin r ≃ Fin n) (C : Matrix (Fin n) (Fin n) ℝ)
    (A : ι → EuclideanMatrix n n) (a : ℝ) :
    (∫ u, finiteSupportPositivePart A a
      (frobeniusEncode ((n : ℝ) • frameConjugate u (matrixPadLeft e 1) - C)) ∂orthogonalHaar n) ≤
      ∫ G : EuclideanMatrix n k, finiteSupportPositivePart A a (gaussianWishart G - frobeniusEncode C)
        ∂stdGaussian (EuclideanMatrix n k) := by
  refine integral_haarProjection_le_gaussianWishart hk e C (convexOn_finiteSupportPositivePart A a)
    (continuous_finiteSupportPositivePart A a) (L := ∑ i, ‖A i‖) (B := |a|) (by positivity) ?_
  intro z
  rw [Real.norm_of_nonneg (finiteSupportPositivePart_nonneg A a z)]
  exact finiteSupportPositivePart_le_norm A a z

end ScalarPlusNuclear.Proofs

end

-- GaussianRowDotLaw
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ScalarPlusNuclear.Proofs

private theorem gaussianRowDotMap_basis' {n m : ℕ} (u : Hilb ℝ m) (p : Fin n × Fin m) :
    gaussianRowDotMap u (EuclideanSpace.basisFun (Fin n × Fin m) ℝ p) =
      u p.2 • unitVec ℝ p.1 := by
  simp [gaussianRowDotMap, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply,
    ite_smul]

private theorem stdGaussian_map_rowDot_eq_scale {n m : ℕ} (u : Hilb ℝ m) :
    (stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))).map (gaussianRowDotMap u) =
      (stdGaussian (Hilb ℝ n)).map (‖u‖ • ContinuousLinearMap.id ℝ (Hilb ℝ n)) := by
  apply Measure.ext_of_charFunDual
  funext f
  let T := ‖u‖ • ContinuousLinearMap.id ℝ (Hilb ℝ n)
  have hT : f.comp T = ‖u‖ • f := by ext x; simp [T]
  have hsq : ‖f.comp (gaussianRowDotMap u)‖ ^ 2 = ‖f.comp T‖ ^ 2 := by
    rw [hT, norm_smul, Real.norm_of_nonneg (norm_nonneg u), mul_pow,
      (EuclideanSpace.basisFun (Fin n × Fin m) ℝ).norm_dual (f.comp (gaussianRowDotMap u)),
      (EuclideanSpace.basisFun (Fin n) ℝ).norm_dual f]
    simp only [ContinuousLinearMap.comp_apply]
    simp_rw [gaussianRowDotMap_basis', map_smul, smul_eq_mul, mul_pow]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq, mul_comm (‖u‖ ^ 2),
      Finset.sum_mul, EuclideanSpace.basisFun_apply, unitVec]
  have hnorm := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [charFunDual_map, charFunDual_map, charFunDual_stdGaussian, charFunDual_stdGaussian, hnorm]

/-- Dotting every row with the same vector gives a product Gaussian law, including
the degenerate case in which the vector is zero. -/
theorem stdGaussian_map_rowDot_pi {n m : ℕ} (u : Hilb ℝ m) :
    (stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))).map (fun A i => ∑ j : Fin m, A (i,j) * u j) =
      Measure.pi (fun _ : Fin n => gaussianReal 0 (‖u‖₊ ^ 2)) := by
  let B := EuclideanSpace ℝ (Fin n × Fin m)
  let T : Hilb ℝ n →L[ℝ] Hilb ℝ n := ‖u‖ • ContinuousLinearMap.id ℝ (Hilb ℝ n)
  let f : Hilb ℝ n → (Fin n → ℝ) := WithLp.ofLp
  let g : (Fin n → ℝ) → Hilb ℝ n := WithLp.toLp 2
  let μ := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hR : (fun A : B => fun i => ∑ j : Fin m, A (i,j) * u j) = f ∘ gaussianRowDotMap u := by
    funext A i
    exact (gaussianRowDotMap_apply u A i).symm
  rw [hR, ← Measure.map_map hf (gaussianRowDotMap u).continuous.measurable,
    stdGaussian_map_rowDot_eq_scale]
  change ((stdGaussian (Hilb ℝ n)).map T).map f = _
  rw [Measure.map_map hf T.continuous.measurable, ← show μ.map g = stdGaussian (Hilb ℝ n) from
    map_pi_eq_stdGaussian, Measure.map_map (hf.comp T.continuous.measurable) hg]
  change μ.map (fun x : Fin n → ℝ => fun i => ‖u‖ * x i) = _
  rw [Measure.pi_map_pi (fun i : Fin n => (by fun_prop : Measurable (fun x : ℝ => ‖u‖ * x)).aemeasurable)]
  have hv : NNReal.mk (‖u‖ ^ 2) (sq_nonneg _) = ‖u‖₊ ^ 2 := by
    apply Subtype.ext
    simp
  simp only [gaussianReal_map_const_mul, mul_zero, mul_one, hv]

theorem stdGaussian_rowDot_hasLaw {n m : ℕ} (u : Hilb ℝ m) (i : Fin n) :
    HasLaw (fun A : EuclideanSpace ℝ (Fin n × Fin m) => ∑ j : Fin m, A (i,j) * u j)
      (gaussianReal 0 (‖u‖₊ ^ 2)) (stdGaussian _) := by
  let R (A : EuclideanSpace ℝ (Fin n × Fin m)) (i : Fin n) := ∑ j : Fin m, A (i,j) * u j
  have hR : Measurable R := by dsimp [R]; fun_prop
  have hm (x : Fin n) : Measurable (fun A => R A x) := (measurable_pi_apply x).comp hR
  refine ⟨(hm i).aemeasurable, ?_⟩
  change (stdGaussian _).map ((fun v : Fin n → ℝ => v i) ∘ R) = _
  rw [← Measure.map_map (measurable_pi_apply i) hR, stdGaussian_map_rowDot_pi, Measure.pi_map_eval]
  simp

theorem stdGaussian_rowDot_iIndepFun {n m : ℕ} (u : Hilb ℝ m) :
    iIndepFun (fun (i : Fin n) (A : EuclideanSpace ℝ (Fin n × Fin m)) => ∑ j : Fin m, A (i,j) * u j)
      (stdGaussian _) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (stdGaussian_rowDot_hasLaw u i).aemeasurable)).2
  simp_rw [(stdGaussian_rowDot_hasLaw u _).map_eq]
  exact stdGaussian_map_rowDot_pi u

end ScalarPlusNuclear.Proofs

end

-- SparseMatrixPairing
noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

/-- The Frobenius pairing with a column-sparse matrix is controlled by fourth
powers of the other matrix. This bound retains the separate scales of the
columns. -/
theorem sparse_matrix_inner_le_of_column_card {n m s : ℕ} (Y E : EuclideanMatrix n m)
    (hs : ∀ j : Fin m, (Finset.univ.filter (fun i => E (i, j) ≠ 0)).card ≤ s) :
    |⟪Y, E⟫_ℝ| ≤ ‖E‖ * Real.sqrt (Real.sqrt (s : ℝ) *
      ∑ j : Fin m, Real.sqrt (∑ i : Fin n, Y (i, j) ^ 4)) := by
  classical
  let S (j : Fin m) := Finset.univ.filter (fun i => E (i, j) ≠ 0)
  let a (j : Fin m) := ‖euclideanColumn E j‖
  let b (j : Fin m) := Real.sqrt (∑ i ∈ S j, (Y (i, j)) ^ 2)
  have hb (j : Fin m) : b j ^ 2 = ∑ i ∈ S j, (Y (i, j)) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have ha (j : Fin m) : a j ^ 2 = ∑ i : Fin n, (E (i, j)) ^ 2 := by
    simp [a, euclideanColumn, EuclideanSpace.real_norm_sq_eq]
  have hsum (j : Fin m) :
      (∑ i : Fin n, Y (i, j) * E (i, j)) = ∑ i ∈ S j, Y (i, j) * E (i, j) := by
    symm
    simp only [S, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : E (i, j) = 0 <;> simp [h]
  have hcol (j : Fin m) : |∑ i : Fin n, Y (i, j) * E (i, j)| ≤ a j * b j := by
    rw [hsum]
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [sq_abs, mul_pow, ha, hb]
    refine (Finset.sum_mul_sq_le_sq_mul_sq (S j) (fun i => Y (i, j))
      (fun i => E (i, j))).trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hmoment (j : Fin m) : b j ^ 2 ≤
      Real.sqrt (s : ℝ) * Real.sqrt (∑ i : Fin n, Y (i, j) ^ 4) := by
    rw [hb]
    have hc := Real.sum_mul_le_sqrt_mul_sqrt (S j) (fun _ : Fin n => (1 : ℝ))
      (fun i => Y (i, j) ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← pow_mul, show 2 * 2 = (4 : ℕ) by decide] at hc
    have hcard : (S j).card ≤ s := hs j
    have hp (i : Fin n) : 0 ≤ Y (i, j) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      exact sq_nonneg _
    exact hc.trans (mul_le_mul
      (Real.sqrt_le_sqrt (by exact_mod_cast hcard))
      (Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => hp i)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hinner : ⟪Y, E⟫_ℝ = ∑ j : Fin m, ∑ i : Fin n, Y (i, j) * E (i, j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hinner]
  calc
    _ ≤ ∑ j, |∑ i : Fin n, Y (i, j) * E (i, j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, a j * b j := Finset.sum_le_sum fun j _ => hcol j
    _ ≤ Real.sqrt (∑ j, a j ^ 2) * Real.sqrt (∑ j, b j ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = ‖E‖ * Real.sqrt (∑ j, b j ^ 2) := by
      rw [← euclideanMatrix_norm_sq_columns E, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ _ := by
      gcongr
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hmoment j

end ScalarPlusNuclear.Proofs

end

-- SparseGaussianWidth
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace ProbabilityTheory Topology

namespace ScalarPlusNuclear.Proofs

def standardGaussianEvenMoment (k : ℕ) : ℝ :=
  ∫ z : ℝ, z ^ (2 * k) ∂gaussianReal 0 1

theorem standardGaussianEvenMoment_nonneg (k : ℕ) : 0 ≤ standardGaussianEvenMoment k :=
  integral_nonneg fun z => by rw [mul_comm, pow_mul]; exact sq_nonneg _

private theorem integral_gaussianReal_even_pow (v : NNReal) (k : ℕ) :
    (∫ z : ℝ, z ^ (2 * k) ∂gaussianReal 0 v) = (v : ℝ) ^ k * standardGaussianEvenMoment k := by
  have hm : (gaussianReal 0 1).map (Real.sqrt (v : ℝ) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.sq_sqrt v.coe_nonneg
  rw [← hm, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow, pow_mul (Real.sqrt (v : ℝ)) 2 k, Real.sq_sqrt v.coe_nonneg,
    integral_const_mul, standardGaussianEvenMoment]

private theorem integral_HasLaw_gaussianReal_even_pow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {v : NNReal} (hX : HasLaw X (gaussianReal 0 v) μ) (k : ℕ) :
    (∫ ω, X ω ^ (2 * k) ∂μ) = (v : ℝ) ^ k * standardGaussianEvenMoment k := by
  rw [show (fun ω => X ω ^ (2 * k)) = (fun z : ℝ => z ^ (2 * k)) ∘ X from rfl,
    hX.integral_comp (by fun_prop), integral_gaussianReal_even_pow]

private theorem hasLaw_gaussianReal_pow_four_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {v : NNReal} (hX : HasLaw X (gaussianReal 0 v) μ) :
    MemLp (fun ω => X ω ^ 4) 2 μ := by
  have hm : MemLp id 8 (μ.map X) := by
    rw [hX.map_eq]
    exact memLp_id_gaussianReal 8
  have hx : MemLp X 8 μ := hm.comp_of_map hX.aemeasurable
  have h' : MemLp (fun ω => ‖X ω‖ ^ (4 : ℝ)) (2 : ENNReal) μ := by
    have hh := (memLp_norm_rpow_iff (q := 4) hx.aestronglyMeasurable (by norm_num)
      (by simp)).2 hx
    have hdiv : (8 : ENNReal) / 4 = 2 := by
      calc
        _ = ((8 / 4 : NNReal) : ENNReal) := by rw [ENNReal.coe_div (by norm_num)]; norm_num
        _ = ((2 : NNReal) : ENNReal) := by
          congr 1
          apply Subtype.ext
          norm_num [NNReal.coe_div]
        _ = _ := by norm_num
    simpa only [hdiv, ENNReal.toReal_ofNat] using hh
  have hpow (x : ℝ) : |x| ^ (4 : ℕ) = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
  simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_eq_abs, hpow] using h'

private theorem integral_sqrt_le_sqrt_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) :
    Integrable (fun x => Real.sqrt (f x)) μ ∧
    (∫ x, Real.sqrt (f x) ∂μ) ≤ Real.sqrt (∫ x, f x ∂μ) := by
  have hs : Integrable (fun x => Real.sqrt (f x)) μ := by
    apply (hf.add (integrable_const (1 : ℝ))).mono'
      (Real.continuous_sqrt.measurable.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    change ‖Real.sqrt (f x)‖ ≤ f x + 1
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h := Real.sq_sqrt (hn x)
    change Real.sqrt (f x) ≤ f x + 1
    nlinarith [sq_nonneg (Real.sqrt (f x) - 1)]
  refine ⟨hs, Real.strictConcaveOn_sqrt.concaveOn.le_map_integral
    Real.continuous_sqrt.continuousOn isClosed_Ici (ae_of_all _ hn) hf hs⟩

private theorem gaussian_fourth_sample_mean_deviation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} {v : NNReal} (hX : ∀ i, HasLaw (X i) (gaussianReal 0 v) μ)
    (hi : iIndepFun X μ) :
    let A (ω : Ω) := (∑ i, X i ω ^ 4) / (n : ℝ)
    let K := (v : ℝ) ^ 2 * standardGaussianEvenMoment 2
    Integrable (fun ω => |A ω - K|) μ ∧
    (∫ ω, |A ω - K| ∂μ) ≤ Real.sqrt (standardGaussianEvenMoment 4 * (v : ℝ) ^ 4 / (n : ℝ)) := by
  dsimp only
  let Z (i : Fin n) (ω : Ω) := X i ω ^ 4
  let S := ∑ i, Z i
  let A (ω : Ω) := (n : ℝ)⁻¹ * S ω
  let K := (v : ℝ) ^ 2 * standardGaussianEvenMoment 2
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hZ (i : Fin n) : MemLp (Z i) 2 μ := hasLaw_gaussianReal_pow_four_memLp_two (hX i)
  have hS : MemLp S 2 μ := by
    change MemLp (fun a => (∑ i, Z i) a) 2 μ
    simp_rw [Finset.sum_apply]
    exact memLp_finsetSum Finset.univ (fun i _ => hZ i)
  have hA : MemLp A 2 μ := hS.const_mul _
  have hmean : (∫ ω, A ω ∂μ) = K := by
    rw [show (fun ω => A ω) = fun ω => (n : ℝ)⁻¹ * ∑ i, Z i ω by ext ω; simp [A, S],
      integral_const_mul, integral_finsetSum _ (fun i _ => (hZ i).integrable (by norm_num))]
    have hg (i : Fin n) : (∫ ω, Z i ω ∂μ) = K :=
      integral_HasLaw_gaussianReal_even_pow (hX i) 2
    simp only [hg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]
  have hvar : variance A μ ≤ standardGaussianEvenMoment 4 * (v : ℝ) ^ 4 / (n : ℝ) := by
    rw [show A = (fun ω => (n : ℝ)⁻¹ * S ω) from rfl, variance_const_mul]
    have hvarSum : variance S μ = ∑ i, variance (Z i) μ := by
      refine IndepFun.variance_sum (fun i _ => hZ i) (fun i _ j _ hij => ?_)
      exact (hi.indepFun hij).comp (by fun_prop : Measurable (fun z : ℝ => z ^ 4))
        (by fun_prop : Measurable (fun z : ℝ => z ^ 4))
    rw [hvarSum]
    calc
      _ ≤ ((n : ℝ)⁻¹) ^ 2 * ∑ _ : Fin n, (v : ℝ) ^ 4 * standardGaussianEvenMoment 4 := by
        gcongr with i
        calc
          _ ≤ ∫ ω, Z i ω ^ 2 ∂μ := variance_le_expectation_sq (hZ i).aestronglyMeasurable
          _ = _ := by simpa [Z, ← pow_mul] using integral_HasLaw_gaussianReal_even_pow (hX i) 4
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  field_simp
  have hInt : Integrable (fun ω => |A ω - K|) μ :=
    ((hA.integrable (by norm_num)).sub (integrable_const K)).abs
  have hSq : Integrable (fun ω => (A ω - K) ^ 2) μ :=
    (hA.sub (memLp_const K)).integrable_sq
  have hSqrt := integral_sqrt_le_sqrt_integral hSq (fun x => sq_nonneg _)
  simp only [Real.sqrt_sq_eq_abs] at hSqrt
  have hAdef (ω : Ω) : A ω = (∑ i, X i ω ^ 4) / (n : ℝ) := by simp [A, S, Z, div_eq_inv_mul]
  simp_rw [← hAdef]
  exact ⟨hInt, hSqrt.2.trans (Real.sqrt_le_sqrt (by
    simpa only [variance_eq_integral hA.aemeasurable, hmean] using hvar))⟩

def sparseGaussianWidth {n m : ℕ} (s : ℕ) (Y : EuclideanMatrix n m) : ℝ :=
  Real.sqrt (Real.sqrt (s : ℝ) * ∑ j : Fin m, Real.sqrt (∑ i : Fin n, Y (i,j) ^ 4)) /
    Real.sqrt (n : ℝ)

theorem sparseGaussianWidth_nonneg {n m : ℕ} (s : ℕ) (Y : EuclideanMatrix n m) :
    0 ≤ sparseGaussianWidth s Y := by
  unfold sparseGaussianWidth
  positivity

theorem sparseGaussianWidth_pairing_le {n m s : ℕ} (Y E : EuclideanMatrix n m)
    (hs : ∀ j : Fin m, (Finset.univ.filter (fun i => E (i,j) ≠ 0)).card ≤ s) :
    |⟪Y, E⟫_ℝ| / Real.sqrt (n : ℝ) ≤ ‖E‖ * sparseGaussianWidth s Y := by
  rw [sparseGaussianWidth, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (sparse_matrix_inner_le_of_column_card Y E hs) (by positivity)

private theorem sqrt_add_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
  rw [Real.sq_sqrt (add_nonneg hx hy)]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

private theorem sqrt_sum_upper {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs (j : ι) (hj : j ∈ s) : 0 ≤ f j := hf j (Finset.mem_insert_of_mem hj)
    exact (sqrt_add_upper (hf i (Finset.mem_insert_self _ _)) (Finset.sum_nonneg hs)).trans
      (add_le_add le_rfl (ih hs))

private theorem sparseGaussianWidth_eq_mean {n m : ℕ} (hn : 0 < n) (s : ℕ)
    (Y : EuclideanMatrix n m) : sparseGaussianWidth s Y =
    Real.sqrt (Real.sqrt ((s : ℝ) / n) *
      ∑ j : Fin m, Real.sqrt ((∑ i : Fin n, Y (i,j) ^ 4) / (n : ℝ))) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [sparseGaussianWidth, ← Real.sqrt_div (by positivity), Real.sqrt_div (Nat.cast_nonneg s)]
  congr 1
  simp_rw [Real.sqrt_div' _ hn'.le, ← Finset.sum_div]
  rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt hn'.le]

/-- The deterministic contribution to the comparator width, at its fourth moments. -/
def sparseGaussianThreshold {m : ℕ} (n s : ℕ) (v : Fin m → NNReal) : ℝ :=
  Real.sqrt (Real.sqrt ((s : ℝ) / n) * Real.sqrt (standardGaussianEvenMoment 2) *
    ∑ j, (v j : ℝ))

/-- Once the fourth moments are accounted for, the width of column-sparse matrices
has vanishing mean excess for each fixed number of columns. Only independence
between the entries of each column is used. -/
theorem integral_sparseGaussianWidth_posPart_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n m s : ℕ} (hn : 0 < n)
    {Y : Ω → EuclideanMatrix n m} (v : Fin m → NNReal)
    (hY : ∀ i j, HasLaw (fun ω => Y ω (i,j)) (gaussianReal 0 (v j)) μ)
    (hi : ∀ j, iIndepFun (fun i ω => Y ω (i,j)) μ) :
    Integrable (fun ω => max 0 (sparseGaussianWidth s (Y ω) - sparseGaussianThreshold n s v)) μ ∧
    (∫ ω, max 0 (sparseGaussianWidth s (Y ω) - sparseGaussianThreshold n s v) ∂μ) ≤
      Real.sqrt (Real.sqrt ((s : ℝ) / n)) * ∑ j : Fin m,
        Real.sqrt (Real.sqrt (Real.sqrt (standardGaussianEvenMoment 4 * (v j : ℝ) ^ 4 / (n : ℝ)))) := by
  let A (j : Fin m) (ω : Ω) := (∑ i : Fin n, Y ω (i,j) ^ 4) / (n : ℝ)
  let K (j : Fin m) := (v j : ℝ) ^ 2 * standardGaussianEvenMoment 2
  let ε (j : Fin m) := standardGaussianEvenMoment 4 * (v j : ℝ) ^ 4 / (n : ℝ)
  let d := Real.sqrt ((s : ℝ) / n)
  let H (j : Fin m) (ω : Ω) := Real.sqrt (Real.sqrt |A j ω - K j|)
  have hA₀ (j : Fin m) (ω : Ω) : 0 ≤ A j ω := by dsimp [A]; positivity
  have hK₀ := standardGaussianEvenMoment_nonneg 2
  have hK (j : Fin m) : 0 ≤ K j := by dsimp [K]; positivity
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hdecay (j : Fin m) : Integrable (H j) μ ∧
      (∫ ω, H j ω ∂μ) ≤ Real.sqrt (Real.sqrt (Real.sqrt (ε j))) := by
    have h := gaussian_fourth_sample_mean_deviation hn (fun i => hY i j) (hi j)
    change Integrable (fun ω => |A j ω - K j|) μ ∧ _ ≤ Real.sqrt (ε j) at h
    have h₁ := integral_sqrt_le_sqrt_integral h.1 (fun ω => abs_nonneg (A j ω - K j))
    have h₂ := integral_sqrt_le_sqrt_integral h₁.1 (fun ω => Real.sqrt_nonneg |A j ω - K j|)
    exact ⟨h₂.1, h₂.2.trans (Real.sqrt_le_sqrt (h₁.2.trans (Real.sqrt_le_sqrt h.2)))⟩
  have hthreshold : sparseGaussianThreshold n s v = Real.sqrt (d * ∑ j, Real.sqrt (K j)) := by
    simp only [sparseGaussianThreshold, K, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (NNReal.coe_nonneg _), ← Finset.sum_mul, d]
    congr 1
    ring
  have hpoint (ω : Ω) : max 0 (sparseGaussianWidth s (Y ω) - sparseGaussianThreshold n s v) ≤
      Real.sqrt d * ∑ j, H j ω := by
    have hsum : (∑ j, Real.sqrt (A j ω)) ≤
        (∑ j, Real.sqrt (K j)) + ∑ j, Real.sqrt |A j ω - K j| := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      exact (Real.sqrt_le_sqrt (show A j ω ≤ K j + |A j ω - K j| by
        linarith [le_abs_self (A j ω - K j)])).trans (sqrt_add_upper (hK j) (abs_nonneg _))
    rw [max_le_iff, sub_le_iff_le_add, sparseGaussianWidth_eq_mean hn, hthreshold]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ Real.sqrt (d * ((∑ j, Real.sqrt (K j)) + ∑ j, Real.sqrt |A j ω - K j|)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum hd)
      _ ≤ Real.sqrt (d * ∑ j, Real.sqrt (K j)) +
          Real.sqrt (d * ∑ j, Real.sqrt |A j ω - K j|) := by
        rw [mul_add]
        exact sqrt_add_upper (by positivity) (by positivity)
      _ ≤ _ := by
        rw [Real.sqrt_mul hd (∑ j, Real.sqrt |A j ω - K j|), add_comm (Real.sqrt d * ∑ j, H j ω)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (sqrt_sum_upper Finset.univ (fun j => Real.sqrt |A j ω - K j|)
            (fun j _ => Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _))
  have hXm (i : Fin n) (j : Fin m) : AEMeasurable (fun ω => Y ω (i,j)) μ := (hY i j).aemeasurable
  have hmeas : AEMeasurable (fun ω => max 0 (sparseGaussianWidth s (Y ω) -
      sparseGaussianThreshold n s v)) μ := by
    simp_rw [sparseGaussianWidth]
    fun_prop
  have hInt : Integrable (fun ω => Real.sqrt d * ∑ j, H j ω) μ :=
    (integrable_finsetSum Finset.univ (fun j _ => (hdecay j).1)).const_mul _
  have hWidth : Integrable (fun ω => max 0 (sparseGaussianWidth s (Y ω) -
      sparseGaussianThreshold n s v)) μ := by
    exact hInt.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact hpoint ω)
  refine ⟨hWidth, (integral_mono hWidth hInt hpoint).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => (hdecay j).1)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (hdecay j).2) (Real.sqrt_nonneg d)

theorem sparseGaussianThreshold_le {n m s : ℕ} {δ C : ℝ} (v : Fin m → NNReal)
    (hs : (s : ℝ) / n ≤ δ) (hv : (∑ j, (v j : ℝ)) ≤ C) :
    sparseGaussianThreshold n s v ≤ Real.sqrt (Real.sqrt δ *
      Real.sqrt (standardGaussianEvenMoment 2) * C) := by
  unfold sparseGaussianThreshold
  gcongr

theorem sparseGaussianWidth_excess_bound_le {n m s : ℕ} {δ C : ℝ} (v : Fin m → NNReal)
    (hs : (s : ℝ) / n ≤ δ) (hv : (∑ j, (v j : ℝ)) ≤ C) :
    Real.sqrt (Real.sqrt ((s : ℝ) / n)) * ∑ j : Fin m,
        Real.sqrt (Real.sqrt (Real.sqrt (standardGaussianEvenMoment 4 * (v j : ℝ) ^ 4 / (n : ℝ)))) ≤
      Real.sqrt (Real.sqrt δ) * (m : ℝ) *
        Real.sqrt (Real.sqrt (Real.sqrt (standardGaussianEvenMoment 4 * C ^ 4 / (n : ℝ)))) := by
  have hC (j : Fin m) : (v j : ℝ) ≤ C := by
    exact (Finset.single_le_sum (fun i _ => (v i).coe_nonneg) (Finset.mem_univ j)).trans hv
  have hK := standardGaussianEvenMoment_nonneg 4
  have hsum (x : ℝ) : (m : ℝ) * x = ∑ _ : Fin m, x := by simp [nsmul_eq_mul]
  rw [mul_assoc, hsum]
  gcongr with j
  exact hC j

theorem tendsto_sparseGaussianWidth_excess_bound (m : ℕ) (δ C : ℝ) :
    Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt δ) * (m : ℝ) *
      Real.sqrt (Real.sqrt (Real.sqrt (standardGaussianEvenMoment 4 * C ^ 4 / (n : ℝ))))) atTop (𝓝 0) := by
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hQuot : Tendsto (fun n : ℕ => standardGaussianEvenMoment 4 * C ^ 4 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hInv.const_mul (standardGaussianEvenMoment 4 * C ^ 4)
  have hRoot {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun n => Real.sqrt (f n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hf
  simpa using (hRoot (hRoot (hRoot hQuot))).const_mul (Real.sqrt (Real.sqrt δ) * (m : ℝ))

end ScalarPlusNuclear.Proofs

end

-- GaussianSparseComparator
noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

namespace ScalarPlusNuclear.Proofs

theorem frobeniusEncode_mul_right_contraction {n m : ℕ}
    (Q : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ) (hP : Pᵀ = P)
    (hcontract : ∀ x : Fin m → ℝ, ∑ i, (P *ᵥ x) i ^ 2 ≤ ∑ i, x i ^ 2) :
    ‖frobeniusEncode (Q * P)‖ ≤ ‖frobeniusEncode Q‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobeniusEncode_norm_sq, frobeniusEncode_norm_sq Q]
  apply Finset.sum_le_sum
  intro i _
  have happly (j : Fin m) : (Q * P) i j = (P *ᵥ Q i) j := by
    simp only [mul_apply, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by
      have hp : P k j = P j k := congrFun (congrFun hP j) k
      rw [hp, mul_comm]
  simpa only [happly] using hcontract (Q i)

def gaussianRightProduct {n k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ)
    (A : EuclideanMatrix n k) : EuclideanMatrix n m :=
  frobeniusEncode (frobeniusDecode A * B)

theorem gaussianRightProduct_apply {n k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ)
    (A : EuclideanMatrix n k) (i : Fin n) (j : Fin m) :
    gaussianRightProduct B A (i,j) = ∑ l : Fin k, A (i,l) * B l j := rfl

theorem gaussianRightProduct_inner {n k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ)
    (A : EuclideanMatrix n k) (E : Matrix (Fin n) (Fin m) ℝ) :
    ⟪A, frobeniusEncode (E * Bᵀ)⟫_ℝ = ⟪gaussianRightProduct B A, frobeniusEncode E⟫_ℝ := by
  simpa only [frobeniusEncode_decode, gaussianRightProduct] using
    inner_frobeniusEncode_mul_transpose (frobeniusDecode A) E B

theorem gaussianMatrixApply_frobeniusEncode_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : Hilb ℝ m) (i : Fin n) : gaussianMatrixApply (frobeniusEncode A) x i =
      (A *ᵥ WithLp.ofLp x) i := by
  rw [gaussianMatrixApply_eq_rowDot, gaussianRowDotMap_apply]
  rfl

theorem gaussianMatrixApply_frobeniusEncode_norm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    ‖gaussianMatrixApply (frobeniusEncode A)‖ = ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  congr 1
  ext x i
  rw [gaussianMatrixApply_frobeniusEncode_apply]
  rfl

/-- The comparison process obtained by right multiplication of an independent
Gaussian array has uniformly small expected width excess. -/
theorem integral_gaussianRightProduct_width_posPart_le {n k m s : ℕ}
    (hn : 0 < n) (B : Matrix (Fin k) (Fin m) ℝ) {δ C : ℝ}
    (hs : (s : ℝ) / n ≤ δ) (hB : ‖frobeniusEncode B‖ ^ 2 ≤ C) :
    let μ := stdGaussian (EuclideanMatrix n k)
    let T := Real.sqrt (Real.sqrt δ * Real.sqrt (standardGaussianEvenMoment 2) * C)
    let f := fun A : EuclideanMatrix n k => max 0 (sparseGaussianWidth s (gaussianRightProduct B A) - T)
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤ Real.sqrt (Real.sqrt δ) * (m : ℝ) *
      Real.sqrt (Real.sqrt (Real.sqrt (standardGaussianEvenMoment 4 * C ^ 4 / (n : ℝ)))) := by
  let Y := gaussianRightProduct (n := n) B
  let u (j : Fin m) : Hilb ℝ k := euclideanColumn (frobeniusEncode B) j
  let v (j : Fin m) := ‖u j‖₊ ^ 2
  let μ := stdGaussian (EuclideanMatrix n k)
  let T := Real.sqrt (Real.sqrt δ * Real.sqrt (standardGaussianEvenMoment 2) * C)
  let f (A : EuclideanMatrix n k) := max 0 (sparseGaussianWidth s (Y A) - T)
  have hsum : (∑ j, (v j : ℝ)) ≤ C := by
    simpa only [v, u, NNReal.coe_pow, coe_nnnorm, ← euclideanMatrix_norm_sq_columns] using hB
  have hY (i : Fin n) (j : Fin m) : HasLaw (fun A => Y A (i,j)) (gaussianReal 0 (v j)) μ :=
    stdGaussian_rowDot_hasLaw (u j) i
  have hi (j : Fin m) : iIndepFun (fun i A => Y A (i,j)) μ := stdGaussian_rowDot_iIndepFun (u j)
  have hμ := integral_sparseGaussianWidth_posPart_le (s := s) hn v hY hi
  have hT : sparseGaussianThreshold n s v ≤ T := sparseGaussianThreshold_le v hs hsum
  have hpt (A : EuclideanMatrix n k) : f A ≤
      max 0 (sparseGaussianWidth s (Y A) - sparseGaussianThreshold n s v) :=
    max_le_max le_rfl (sub_le_sub_left hT _)
  have hfm : Measurable f := by
    dsimp only [f, sparseGaussianWidth]
    simp_rw [Y, gaussianRightProduct_apply]
    fun_prop
  have hf : Integrable f μ := hμ.1.mono' hfm.aestronglyMeasurable (ae_of_all _ fun A => by
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact hpt A)
  exact ⟨hf, (integral_mono hf hμ.1 hpt).trans
    (hμ.2.trans (sparseGaussianWidth_excess_bound_le v hs hsum))⟩

/-- The expected shifted support maximum is controlled at any nonnegative
scale by the width above its deterministic threshold. -/
theorem integral_gaussianRightProduct_finiteSupportPositivePart_le {ι : Type} [Fintype ι]
    {n k m s : ℕ} (hn : 0 < n) (B : Matrix (Fin k) (Fin m) ℝ) {δ C : ℝ}
    (hs : (s : ℝ) / n ≤ δ) (hB : ‖frobeniusEncode B‖ ^ 2 ≤ C)
    (E : ι → Matrix (Fin n) (Fin m) ℝ) (hE : ∀ i, ‖frobeniusEncode (E i)‖ ≤ 1)
    (hsparse : ∀ i j, (Finset.univ.filter (fun l => E i l j ≠ 0)).card ≤ s)
    {t : ℝ} (ht : 0 ≤ t) (a : ℝ) :
    let μ := stdGaussian (EuclideanMatrix n k)
    let T := Real.sqrt (Real.sqrt δ * Real.sqrt (standardGaussianEvenMoment 2) * C)
    let R := Real.sqrt (Real.sqrt δ) * (m : ℝ) *
      Real.sqrt (Real.sqrt (Real.sqrt (standardGaussianEvenMoment 4 * C ^ 4 / (n : ℝ))))
    (∫ A, finiteSupportPositivePart (fun i : ι => t • frobeniusEncode (E i)) a
      (gaussianRightProduct B A) ∂μ) ≤ (t * Real.sqrt n) * R + max 0 ((t * Real.sqrt n) * T - a) := by
  intro μ T R
  let F (A : EuclideanMatrix n k) :=
    finiteSupportPositivePart (fun i : ι => t • frobeniusEncode (E i)) a (gaussianRightProduct B A)
  let W (A : EuclideanMatrix n k) := sparseGaussianWidth s (gaussianRightProduct B A)
  let S := t * Real.sqrt (n : ℝ)
  let b := max 0 (S * T - a)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hn' : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn)
  have hW := integral_gaussianRightProduct_width_posPart_le hn B hs hB
  change Integrable (fun A => max 0 (W A - T)) μ ∧ (∫ A, max 0 (W A - T) ∂μ) ≤ R at hW
  have hpoint (A : EuclideanMatrix n k) : F A ≤ S * max 0 (W A - T) + b := by
    apply finiteSupportPositivePart_le _ _ _ (by positivity)
    intro i
    have hpair := sparseGaussianWidth_pairing_le (gaussianRightProduct B A)
      (frobeniusEncode (E i)) (hsparse i)
    have hi : ⟪frobeniusEncode (E i), gaussianRightProduct B A⟫_ℝ ≤ W A * Real.sqrt n := by
      apply (div_le_iff₀ hn').1
      rw [real_inner_comm]
      exact (div_le_div_of_nonneg_right (le_abs_self _) hn'.le).trans
        (hpair.trans (mul_le_of_le_one_left (sparseGaussianWidth_nonneg _ _) (hE i)))
    calc
      _ ≤ S * W A - a := by
        rw [real_inner_smul_left]
        nlinarith only [mul_le_mul_of_nonneg_left hi ht, show S = t * Real.sqrt n from rfl]
      _ = S * (W A - T) + (S * T - a) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hS) (le_max_right _ _)
  have hG : Continuous (gaussianRightProduct (n := n) B) := by
    refine continuous_frobeniusEncode.comp ?_
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun A : EuclideanMatrix n k => ∑ l : Fin k, A (i,l) * B l j)
    fun_prop
  have hEnv : Integrable (fun A => S * max 0 (W A - T) + b) μ :=
    (hW.1.const_mul S).add (integrable_const b)
  have hF : Integrable F μ := hEnv.mono'
    (((continuous_finiteSupportPositivePart _ _).comp hG).aestronglyMeasurable)
    (ae_of_all _ fun A => by
      rw [Real.norm_of_nonneg (finiteSupportPositivePart_nonneg _ _ _)]
      exact hpoint A)
  calc
    (∫ A, F A ∂μ) ≤ ∫ A, S * max 0 (W A - T) + b ∂μ := integral_mono hF hEnv hpoint
    _ = S * (∫ A, max 0 (W A - T) ∂μ) + b := by
      rw [integral_add (hW.1.const_mul S) (integrable_const b), integral_const_mul]
      simp [μ]
    _ ≤ S * R + b := add_le_add (mul_le_mul_of_nonneg_left hW.2 hS) le_rfl

end ScalarPlusNuclear.Proofs

end

-- WishartComparison
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace ScalarPlusNuclear.Proofs

/-- Conditional Gaussian comparison for the polarized Wishart matrix with its
second Gaussian factor held fixed. -/
theorem integral_wishart_polarized_compare {ι : Type} [Fintype ι] {n m k : ℕ}
    [Nonempty (Fin n × Fin k)] (E : ι → Matrix (Fin n) (Fin m) ℝ)
    (P Q : Matrix (Fin m) (Fin m) ℝ) (hP : Pᵀ = P)
    (hE : ∀ (i : ι) (x : Fin m → ℝ), ∑ j, (E i *ᵥ x) j ^ 2 ≤ ∑ j, (Q *ᵥ x) j ^ 2)
    (H : Matrix (Fin n) (Fin k) ℝ) (a : ℝ) :
    let A (i : ι) := E i * P * (E i)ᵀ
    (∫ G, finiteSupportPositivePart (fun i => frobeniusEncode (A i)) a
      (frobeniusEncode (frobeniusDecode G * Hᵀ + H * (frobeniusDecode G)ᵀ))
        ∂stdGaussian (EuclideanMatrix n k)) ≤
      ∫ Y, finiteSupportPositivePart (fun i => (4 * ‖H‖) • frobeniusEncode (E i))
        a (frobeniusEncode (frobeniusDecode Y * (Q * P))) ∂stdGaussian (EuclideanMatrix n m) := by
  intro A
  let u (i : ι) := (2 : ℝ) • frobeniusEncode (A i * H)
  let v (i : ι) := (4 * ‖H‖) • frobeniusEncode (E i * P * Qᵀ)
  have hcontrol (B C : Matrix (Fin n) (Fin m) ℝ)
      (hB : ∀ x : Fin m → ℝ, ∑ j, (B *ᵥ x) j ^ 2 ≤ ∑ j, (Q *ᵥ x) j ^ 2)
      (hC : ∀ x : Fin m → ℝ, ∑ j, (C *ᵥ x) j ^ 2 ≤ ∑ j, (Q *ᵥ x) j ^ 2) :
      ‖(2 : ℝ) • frobeniusEncode (B * P * Bᵀ * H) - (2 : ℝ) • frobeniusEncode (C * P * Cᵀ * H)‖ ≤
        ‖(4 * ‖H‖) • frobeniusEncode (B * P * Qᵀ) -
          (4 * ‖H‖) • frobeniusEncode (C * P * Qᵀ)‖ := by
    rw [← smul_sub, ← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      Real.norm_of_nonneg (by positivity : 0 ≤ 4 * ‖H‖), ← frobeniusEncode_sub,
      ← Matrix.sub_mul, ← frobeniusEncode_sub, ← Matrix.sub_mul, ← Matrix.sub_mul]
    have h₁ := frobeniusEncode_norm_mul_right_le (B * P * Bᵀ - C * P * Cᵀ) H
    have h₂ := frobeniusEncode_gram_increment_le B C P Q hP hB hC
    rw [← frobeniusEncode_sub] at h₂
    calc
      _ ≤ 2 * (‖H‖ * ‖frobeniusEncode (B * P * Bᵀ - C * P * Cᵀ)‖) := by gcongr
      _ ≤ 2 * (‖H‖ * (2 * ‖frobeniusEncode ((B - C) * P * Qᵀ)‖)) := by gcongr
      _ = _ := by ring
  have hinc (i j : ι) : ‖u i - u j‖ ≤ ‖v i - v j‖ := hcontrol (E i) (E j) (hE i) (hE j)
  have hzero (i : ι) : ‖u i‖ ≤ ‖v i‖ := by
    simpa [A, u, v] using hcontrol (E i) 0 (hE i)
      (fun x => by simp; positivity)
  have hleft (G : EuclideanMatrix n k) :
      finiteSupportPositivePart (fun i => frobeniusEncode (A i)) a
        (frobeniusEncode (frobeniusDecode G * Hᵀ + H * (frobeniusDecode G)ᵀ)) =
      finiteSupportPositivePart u a G := by
    have hp (i : ι) : ⟪frobeniusEncode (A i),
        frobeniusEncode (frobeniusDecode G * Hᵀ + H * (frobeniusDecode G)ᵀ)⟫_ℝ = ⟪u i, G⟫_ℝ := by
      have hAi : (A i)ᵀ = A i := by simp [A, Matrix.transpose_mul, hP, Matrix.mul_assoc]
      rw [inner_wishart_polarization _ hAi, frobeniusEncode_decode]
      simp [u, real_inner_smul_left]
    apply le_antisymm <;> apply finiteSupportPositivePart_le
    · exact finiteSupportPositivePart_nonneg _ _ _
    · intro i
      rw [hp i]
      exact inner_sub_le_finiteSupportPositivePart u a G i
    · exact finiteSupportPositivePart_nonneg _ _ _
    · intro i
      rw [← hp i]
      exact inner_sub_le_finiteSupportPositivePart (fun i => frobeniusEncode (A i)) a _ i
  have hright (Y : EuclideanMatrix n m) :
      finiteSupportPositivePart (fun i => (4 * ‖H‖) • frobeniusEncode (E i))
        a (frobeniusEncode (frobeniusDecode Y * (Q * P))) = finiteSupportPositivePart v a Y := by
    have hp (i : ι) : ⟪(4 * ‖H‖) • frobeniusEncode (E i), frobeniusEncode (frobeniusDecode Y * (Q * P))⟫_ℝ =
        ⟪v i, Y⟫_ℝ := by
      rw [real_inner_smul_left, ← Matrix.mul_assoc, ← hP,
        inner_frobeniusEncode_mul_transpose, ← Matrix.transpose_transpose Q,
        inner_frobeniusEncode_mul_transpose, frobeniusEncode_decode]
      simp [v, real_inner_smul_left]
    apply le_antisymm <;> apply finiteSupportPositivePart_le
    · exact finiteSupportPositivePart_nonneg _ _ _
    · intro i
      rw [hp i]
      exact inner_sub_le_finiteSupportPositivePart v a Y i
    · exact finiteSupportPositivePart_nonneg _ _ _
    · intro i
      rw [← hp i]
      exact inner_sub_le_finiteSupportPositivePart
        (fun i => (4 * ‖H‖) • frobeniusEncode (E i)) a _ i
  simp_rw [hleft, hright]
  exact stdGaussian_integral_finiteSupportPositivePart_le u v a hzero hinc

end ScalarPlusNuclear.Proofs

end

-- WishartSymmetrization
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace ScalarPlusNuclear.Proofs

theorem integrable_polarizedWishart_finiteSupportPositivePart {ι : Type} [Fintype ι]
    {n k : ℕ} (A : ι → EuclideanMatrix n n) (a : ℝ) :
    let μ := stdGaussian (EuclideanMatrix n k)
    Integrable (fun p : EuclideanMatrix n k × EuclideanMatrix n k =>
      finiteSupportPositivePart A a (frobeniusEncode (frobeniusDecode p.1 * (frobeniusDecode p.2)ᵀ +
        frobeniusDecode p.2 * (frobeniusDecode p.1)ᵀ))) (μ.prod μ) := by
  intro μ
  let R : (EuclideanMatrix n k × EuclideanMatrix n k) →L[ℝ]
      (EuclideanMatrix n k × EuclideanMatrix n k) := ContinuousLinearMap.rotation (Real.pi / 4)
  have hm : MeasurePreserving R (μ.prod μ) (μ.prod μ) :=
    ⟨R.continuous.measurable, IsGaussian.map_rotation_eq_self integral_id_stdGaussian _⟩
  have hW : Integrable gaussianWishart μ := integrable_gaussianWishart
  have hf := integrable_finiteSupportPositivePart ((hW.comp_fst μ).sub (hW.comp_snd μ)) A a
  have he (p : EuclideanMatrix n k × EuclideanMatrix n k) :
      gaussianWishart (R p).1 - gaussianWishart (R p).2 =
        frobeniusEncode (frobeniusDecode p.1 * (frobeniusDecode p.2)ᵀ +
          frobeniusDecode p.2 * (frobeniusDecode p.1)ᵀ) := by
    dsimp only [gaussianWishart, R]
    rw [← frobeniusEncode_sub, wishart_diff_rotation]
  refine (hm.integrable_comp_of_integrable hf).congr (ae_of_all _ fun p => ?_)
  exact congrArg (finiteSupportPositivePart A a) (he p)

/-- Jensen symmetrization of a centered Wishart matrix, followed by the
Gaussian rotation which turns a difference of squares into a bilinear form. -/
theorem integral_gaussianWishart_finiteSupportPositivePart_le_polarized
    {ι : Type} [Fintype ι] {n k : ℕ} (A : ι → EuclideanMatrix n n) (a : ℝ) :
    let C := frobeniusEncode ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
    let μ := stdGaussian (EuclideanMatrix n k)
    (∫ G, finiteSupportPositivePart A a (gaussianWishart G - C) ∂μ) ≤
      ∫ H, ∫ G, finiteSupportPositivePart A a
        (frobeniusEncode (frobeniusDecode G * (frobeniusDecode H)ᵀ +
          frobeniusDecode H * (frobeniusDecode G)ᵀ)) ∂μ ∂μ := by
  intro C μ
  let Φ := finiteSupportPositivePart A a
  let f (p : EuclideanMatrix n k × EuclideanMatrix n k) :=
    Φ (gaussianWishart p.1 - gaussianWishart p.2)
  have hW : Integrable gaussianWishart μ := integrable_gaussianWishart
  have hf : Integrable f (μ.prod μ) :=
    integrable_finiteSupportPositivePart ((hW.comp_fst μ).sub (hW.comp_snd μ)) A a
  have hcont : Continuous f := (continuous_finiteSupportPositivePart A a).comp
    ((continuous_gaussianWishart.comp continuous_fst).sub
      (continuous_gaussianWishart.comp continuous_snd))
  have hle (G : EuclideanMatrix n k) : Φ (gaussianWishart G - C) ≤
      ∫ H, Φ (gaussianWishart G - gaussianWishart H) ∂μ := by
    have hi : Integrable (fun H => gaussianWishart G - gaussianWishart H) μ :=
      (integrable_const _).sub hW
    have hJ := (convexOn_finiteSupportPositivePart A a).map_integral_le
      (continuous_finiteSupportPositivePart A a).continuousOn isClosed_univ
      (ae_of_all μ fun _ => Set.mem_univ _) hi (integrable_finiteSupportPositivePart hi A a)
    rwa [integral_sub (integrable_const _) hW, integral_const, probReal_univ, one_smul,
      integral_gaussianWishart] at hJ
  let R : (EuclideanMatrix n k × EuclideanMatrix n k) →L[ℝ]
      (EuclideanMatrix n k × EuclideanMatrix n k) := ContinuousLinearMap.rotation (Real.pi / 4)
  have hm : MeasurePreserving R (μ.prod μ) (μ.prod μ) :=
    ⟨R.continuous.measurable, IsGaussian.map_rotation_eq_self integral_id_stdGaussian _⟩
  have he (x : EuclideanMatrix n k × EuclideanMatrix n k) :
      f (R x) = Φ (frobeniusEncode (frobeniusDecode x.1 * (frobeniusDecode x.2)ᵀ +
        frobeniusDecode x.2 * (frobeniusDecode x.1)ᵀ)) := by
    dsimp only [f, gaussianWishart, R]
    rw [← frobeniusEncode_sub, wishart_diff_rotation]
  calc
    _ ≤ ∫ G, ∫ H, Φ (gaussianWishart G - gaussianWishart H) ∂μ ∂μ :=
      integral_mono (integrable_finiteSupportPositivePart (hW.sub (integrable_const C)) A a)
        hf.integral_prod_left hle
    _ = ∫ p, f p ∂μ.prod μ := (integral_prod _ hf).symm
    _ = ∫ p, f (R p) ∂μ.prod μ := by
      rw [← integral_map R.continuous.measurable.aemeasurable hcont.aestronglyMeasurable, hm.map_eq]
    _ = _ := by
      change (∫ p, (f ∘ R) p ∂μ.prod μ) = _
      rw [integral_prod_symm _ (hm.integrable_comp_of_integrable hf)]
      simp_rw [Function.comp_apply, he, Φ]

end ScalarPlusNuclear.Proofs

end

-- WishartExpectationBound
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace ScalarPlusNuclear.Proofs

/-- Integrate a conditional comparison estimate, using the Gaussian operator
norm tail to handle the threshold on the second factor. -/
theorem gaussianWishart_finiteSupportPositivePart_div_le
    {ι : Type} [Fintype ι] {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (A : ι → EuclideanMatrix n n) {ξ θ ε : ℝ} (hθ : 0 ≤ θ) (hε : 0 ≤ ε)
    (hsmall : 48 * θ ≤ ξ / 2)
    (hcompare : ∀ H : EuclideanMatrix n k,
      (∫ G, finiteSupportPositivePart A ((n : ℝ) * (ξ / 2))
          (frobeniusEncode (frobeniusDecode G * (frobeniusDecode H)ᵀ +
            frobeniusDecode H * (frobeniusDecode G)ᵀ)) ∂stdGaussian (EuclideanMatrix n k)) ≤
        4 * ‖gaussianMatrixApply H‖ * Real.sqrt n * ε +
          max 0 (4 * ‖gaussianMatrixApply H‖ * Real.sqrt n * θ - (n : ℝ) * (ξ / 2))) :
    let C := frobeniusEncode ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
    (∫ G : EuclideanMatrix n k, finiteSupportPositivePart A ((n : ℝ) * (ξ / 2))
      (gaussianWishart G - C) ∂stdGaussian (EuclideanMatrix n k)) / (n : ℝ) ≤
        52 * ε + 4 * θ * Real.sqrt n * (1 / 4 : ℝ) ^ n := by
  intro C
  let μ := stdGaussian (EuclideanMatrix n k)
  let r (H : EuclideanMatrix n k) := ‖gaussianMatrixApply H‖
  let a := (n : ℝ) * (ξ / 2)
  let F (p : EuclideanMatrix n k × EuclideanMatrix n k) :=
    finiteSupportPositivePart A a (frobeniusEncode (frobeniusDecode p.1 * (frobeniusDecode p.2)ᵀ +
      frobeniusDecode p.2 * (frobeniusDecode p.1)ᵀ))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : Integrable r μ := (gaussianMatrixApply_norm_memLp_two n k).integrable (by norm_num)
  let t := 4 * Real.sqrt n * θ
  let b (H : EuclideanMatrix n k) := max 0 (t * r H - a)
  have hsqrt := Real.mul_self_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht_small : t * (12 * Real.sqrt n) ≤ a := by
    calc
      _ = (n : ℝ) * (48 * θ) := by dsimp [t]; linear_combination (48 * θ) * hsqrt
      _ ≤ a := mul_le_mul_of_nonneg_left hsmall hn'.le
  have hb : Integrable b μ := by
    simpa only [b, Pi.sub_apply, max_comm] using ((hr.const_mul t).sub (integrable_const a)).pos_part
  have hbmean : (∫ H, b H ∂μ) ≤ t * ((n : ℝ) * (1 / 4 : ℝ) ^ n) := by
    simpa [b, r, mul_assoc] using integral_gaussianMatrix_opNorm_shift_posPart_le hk ht ht_small
  have hmean : (∫ H, r H ∂μ) ≤ 13 * Real.sqrt n := gaussianMatrix_opNorm_mean_le hn hk
  have hpoint (H : EuclideanMatrix n k) :
      (∫ G, F (G, H) ∂μ) ≤ (4 * Real.sqrt n * ε) * r H + b H := by
    simpa [F, r, a, b, t, mul_assoc, mul_left_comm, mul_comm] using hcompare H
  apply (div_le_iff₀ hn').2
  refine (integral_gaussianWishart_finiteSupportPositivePart_le_polarized A a).trans ?_
  have hF : Integrable F (μ.prod μ) := integrable_polarizedWishart_finiteSupportPositivePart A a
  calc
    _ ≤ ∫ H, (4 * Real.sqrt n * ε) * r H + b H ∂μ :=
      integral_mono hF.integral_prod_right ((hr.const_mul _).add hb) hpoint
    _ = (4 * Real.sqrt n * ε) * (∫ H, r H ∂μ) + (∫ H, b H ∂μ) := by
      rw [integral_add (hr.const_mul _) hb, integral_const_mul]
    _ ≤ (4 * Real.sqrt n * ε) * (13 * Real.sqrt n) + t * ((n : ℝ) * (1 / 4 : ℝ) ^ n) :=
      add_le_add (mul_le_mul_of_nonneg_left hmean (by positivity)) hbmean
    _ = _ := by
      dsimp [t]
      linear_combination (52 * ε) * hsqrt

end ScalarPlusNuclear.Proofs

end

-- ContinuousTestMeasureCover
noncomputable section

open MeasureTheory Set TopologicalSpace

namespace ScalarPlusNuclear.Proofs

/-- For continuous tests on a second-countable parameter space, a bound
uniform over finite test families extends to all tests in a parameter set. -/
theorem measure_exists_gt_le_of_finite {X Ω : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace Ω]
    (μ : Measure Ω) (U : Set X) (f : Ω → X → ℝ) (c : ℝ) (b : ENNReal)
    (hc : ∀ ω, Continuous (f ω)) (hm : ∀ x, Measurable (fun ω => f ω x))
    (hfin : ∀ s : Finset X, (↑s : Set X) ⊆ U → μ {ω | ∃ x ∈ s, c < f ω x} ≤ b) :
    MeasurableSet {ω | ∃ x ∈ U, c < f ω x} ∧ μ {ω | ∃ x ∈ U, c < f ω x} ≤ b := by
  classical
  obtain ⟨D₀,hcnt,hdense⟩ := exists_countable_dense ↥U
  let D := (Subtype.val : ↥U → X) '' D₀
  have hDcount : D.Countable := hcnt.image _
  have hDU : D ⊆ U := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hUD : U ⊆ closure D := by
    intro x hx
    exact image_closure_subset_closure_image continuous_subtype_val
      ⟨⟨x,hx⟩,hdense _,rfl⟩
  let : Countable D := hDcount.to_subtype
  let A (x : D) : Set Ω := {ω | c < f ω x.val}
  have hUnion : {ω | ∃ x ∈ U, c < f ω x} = ⋃ x : D, A x := by
    ext ω
    rw [mem_iUnion]
    constructor
    · rintro ⟨x, hx, hω⟩
      have hopen : IsOpen {y | c < f ω y} := isOpen_lt continuous_const (hc ω)
      obtain ⟨y, hy, hDy⟩ := mem_closure_iff.1 (hUD hx) _ hopen hω
      exact ⟨⟨y, hDy⟩, hy⟩
    · rintro ⟨x, hx⟩
      exact ⟨x.val, hDU x.property, hx⟩
  rw [hUnion]
  refine ⟨MeasurableSet.iUnion (fun x => measurableSet_lt measurable_const (hm x.val)), ?_⟩
  let S (s : Finset D) := ⋃ x ∈ s, A x
  have hS : Monotone S := fun s t hst => iUnion₂_mono' fun x hx => ⟨x, hst hx, le_rfl⟩
  have hUnionS : ⋃ s : Finset D, S s = ⋃ x : D, A x := by
    ext ω
    simp only [mem_iUnion, S]
    constructor
    · rintro ⟨s, x, _, hx⟩
      exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨{x}, x, Finset.mem_singleton_self _, hx⟩
  rw [← hUnionS, hS.measure_iUnion]
  apply iSup_le
  intro s
  let t := s.image Subtype.val
  have ht : (↑t : Set X) ⊆ U := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact hDU y.property
  have hSt : S s ⊆ {ω | ∃ x ∈ t, c < f ω x} := by
    intro ω hω
    obtain ⟨x, hx, hh⟩ := mem_iUnion₂.mp hω
    exact ⟨x.val, Finset.mem_image_of_mem _ hx, hh⟩
  exact (measure_mono hSt).trans (hfin t ht)

end ScalarPlusNuclear.Proofs

end

-- FiniteSupportProbability
noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace ScalarPlusNuclear.Proofs

/-- Uniform expectation bounds for finite shifted supports control the whole
strict upper-tail event, with the gap between the thresholds in the denominator. -/
theorem measure_exists_inner_gt_le_of_integral_finiteSupportPositivePart
    {X Ω E : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsFiniteMeasure μ] (U : Set X) (A : X → E) (Z : Ω → E)
    (hA : Continuous A) (hZ : Measurable Z) (hZi : Integrable Z μ) {a c L : ℝ} (hac : a < c)
    (hInt : ∀ s : Finset X, (↑s : Set X) ⊆ U →
      (∫ ω, finiteSupportPositivePart (fun i : s => A i.val) a (Z ω) ∂μ) ≤ L) :
    MeasurableSet {ω | ∃ x ∈ U, c < ⟪A x, Z ω⟫_ℝ} ∧
    μ {ω | ∃ x ∈ U, c < ⟪A x, Z ω⟫_ℝ} ≤ ENNReal.ofReal (L / (c - a)) := by
  classical
  refine measure_exists_gt_le_of_finite μ U (fun ω x => ⟪A x, Z ω⟫_ℝ) c _
    (fun _ => hA.inner continuous_const) (fun x => (continuous_const.inner continuous_id).measurable.comp hZ) ?_
  intro s hs
  let Y (ω : Ω) := finiteSupportPositivePart (fun i : s => A i.val) a (Z ω)
  have hYi : Integrable Y μ := integrable_finiteSupportPositivePart hZi _ _
  have hY₀ : 0 ≤ᵐ[μ] Y := ae_of_all _ fun ω => finiteSupportPositivePart_nonneg _ _ _
  have hgap : 0 < c - a := sub_pos.mpr hac
  have hYmeas : AEMeasurable (fun ω => ENNReal.ofReal (Y ω)) μ := hYi.aemeasurable.ennreal_ofReal
  have hMarkov := meas_ge_le_lintegral_div hYmeas (ENNReal.ofReal_pos.mpr hgap).ne'
    ENNReal.ofReal_ne_top
  rw [← ofReal_integral_eq_lintegral_ofReal hYi hY₀] at hMarkov
  rw [ENNReal.ofReal_div_of_pos hgap]
  calc
    _ ≤ μ {ω | ENNReal.ofReal (c - a) ≤ ENNReal.ofReal (Y ω)} := by
      apply measure_mono
      rintro ω ⟨x, hx, hxc⟩
      exact ENNReal.ofReal_le_ofReal ((sub_le_sub_right hxc.le a).trans
        (inner_sub_le_finiteSupportPositivePart (fun i : s => A i.val) a (Z ω) ⟨x, hx⟩))
    _ ≤ ENNReal.ofReal (∫ ω, Y ω ∂μ) / ENNReal.ofReal (c - a) := hMarkov
    _ ≤ _ := ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (hInt s hs)) _

end ScalarPlusNuclear.Proofs

end

-- ProjectionMatrixContraction
noncomputable section

open scoped Matrix

namespace ScalarPlusNuclear.Proofs

theorem submoduleProjectionMatrix_mulVec_sq_le {m : ℕ} (Q : Submodule ℝ (Hilb ℝ m))
    (x : Fin m → ℝ) : ∑ j, (submoduleProjectionMatrix Q *ᵥ x) j ^ 2 ≤ ∑ j, x j ^ 2 := by
  let y : Hilb ℝ m := WithLp.toLp 2 x
  have hy : (Q.starProjection y).ofLp = submoduleProjectionMatrix Q *ᵥ x := by
    rw [← toEuclideanCLM_submoduleProjectionMatrix Q, Matrix.ofLp_toEuclideanCLM]
  rw [← hy, ← EuclideanSpace.real_norm_sq_eq]
  change ‖Q.starProjection y‖ ^ 2 ≤ ∑ j, y j ^ 2
  rw [← EuclideanSpace.real_norm_sq_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) (Q.norm_starProjection_apply_le y) 2

end ScalarPlusNuclear.Proofs

end

-- HaarSparseProjectionProbability
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix InnerProductSpace Topology ENNReal

namespace ScalarPlusNuclear.Proofs

private def comparatorThreshold (σ : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt σ * Real.sqrt (standardGaussianEvenMoment 2) * 2)

private def comparatorError (σ : ℝ) (m n : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt σ) * (m : ℝ) *
    Real.sqrt (Real.sqrt (Real.sqrt (standardGaussianEvenMoment 4 * (2 : ℝ) ^ 4 / n)))

private def projectionErrorBound (σ : ℝ) (m n : ℕ) : ℝ :=
  52 * comparatorError σ m n + 4 * comparatorThreshold σ * Real.sqrt n * (1 / 4 : ℝ) ^ n

private theorem integral_haarProjection_finiteFamily_le {ι : Type} [Fintype ι]
    {n k r m : ℕ} (hk : 0 < k) (e : Fin k ⊕ Fin r ≃ Fin n)
    (P D : Matrix (Fin m) (Fin m) ℝ) (hP : Pᵀ = P)
    (hPcontract : ∀ x : Fin m → ℝ, ∑ j, (P *ᵥ x) j ^ 2 ≤ ∑ j, x j ^ 2)
    (hD : ‖frobeniusEncode D‖ ^ 2 ≤ 2) {σ ξ : ℝ} (hσ : 0 ≤ σ)
    (hsmall : 48 * comparatorThreshold σ ≤ ξ / 2)
    (E : ι → Matrix (Fin n) (Fin m) ℝ) (hE : ∀ i, ‖frobeniusEncode (E i)‖ ≤ 1)
    (hsparse : ∀ i j, ((Finset.univ.filter (fun l => E i l j ≠ 0)).card : ℝ) ≤ σ * n)
    (hED : ∀ (i : ι) (x : Fin m → ℝ), ∑ j, (E i *ᵥ x) j ^ 2 ≤ ∑ j, (D *ᵥ x) j ^ 2) :
    let A (i : ι) := frobeniusEncode (E i * P * (E i)ᵀ)
    let a := (n : ℝ) * (ξ / 2)
    (∫ u, finiteSupportPositivePart A a (frobeniusEncode ((n : ℝ) •
      frameConjugate u (matrixPadLeft e 1) - (k : ℝ) • 1)) ∂orthogonalHaar n) / (n : ℝ) ≤
        projectionErrorBound σ m n := by
  intro A a
  have hnk : k ≤ n := by
    have hc := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  have hn := hk.trans_le hnk
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let s := ⌊σ * (n : ℝ)⌋₊
  have hs : (s : ℝ) / n ≤ σ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact Nat.floor_le (mul_nonneg hσ (Nat.cast_nonneg _))
  have hs' (i : ι) (j : Fin m) : (Finset.univ.filter (fun l => E i l j ≠ 0)).card ≤ s :=
    Nat.le_floor (hsparse i j)
  have hDP : ‖frobeniusEncode (D * P)‖ ^ 2 ≤ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (frobeniusEncode_mul_right_contraction D P hP hPcontract) 2).trans hD
  have hcompare (H : EuclideanMatrix n k) :
      (∫ G, finiteSupportPositivePart A a
        (frobeniusEncode (frobeniusDecode G * (frobeniusDecode H)ᵀ +
          frobeniusDecode H * (frobeniusDecode G)ᵀ)) ∂stdGaussian (EuclideanMatrix n k)) ≤
        4 * ‖gaussianMatrixApply H‖ * Real.sqrt n * comparatorError σ m n +
          max 0 (4 * ‖gaussianMatrixApply H‖ * Real.sqrt n * comparatorThreshold σ - a) := by
    let H₀ := frobeniusDecode H
    refine (integral_wishart_polarized_compare E P D hP hED H₀ a).trans ?_
    rw [norm_frobeniusDecode_eq_gaussianMatrixApply]
    exact integral_gaussianRightProduct_finiteSupportPositivePart_le hn (D * P) hs hDP E hE hs'
      (by positivity) a
  refine (div_le_div_of_nonneg_right
    (integral_haarProjection_finiteSupportPositivePart_le_gaussianWishart hk e
      ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) A a) (Nat.cast_nonneg n)).trans ?_
  apply gaussianWishart_finiteSupportPositivePart_div_le hn hnk A
    (hθ := by unfold comparatorThreshold; positivity) (hε := by unfold comparatorError; positivity)
    hsmall hcompare

private theorem orthogonalHaar_bad_centeredSparseProjectionGramBound_le
    {n k r m : ℕ} (hk : 0 < k) (e : Fin k ⊕ Fin r ≃ Fin n)
    (P D : Matrix (Fin m) (Fin m) ℝ) (hP : Pᵀ = P)
    (hPcontract : ∀ x : Fin m → ℝ, ∑ j, (P *ᵥ x) j ^ 2 ≤ ∑ j, x j ^ 2)
    (hD : ‖frobeniusEncode D‖ ^ 2 ≤ 2) {σ ξ : ℝ} (hσ : 0 ≤ σ) (hξ : 0 < ξ)
    (hsmall : 48 * comparatorThreshold σ ≤ ξ / 2) :
    orthogonalHaar n {u | ¬ CenteredSparseProjectionGramBound
        (frameConjugate u (matrixPadLeft e 1)) P D σ ((k : ℝ) / n) ξ} ≤
      ENNReal.ofReal (projectionErrorBound σ m n / (ξ / 2)) := by
  classical
  let : SecondCountableTopology (Matrix (Fin n) (Fin m) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin m → ℝ))
  let μ := orthogonalHaar n
  let α := (k : ℝ) / n
  let a := (n : ℝ) * (ξ / 2)
  let U (u : OrthogonalFrame n) := frameConjugate u (matrixPadLeft e 1)
  let Z (u : OrthogonalFrame n) := frobeniusEncode ((n : ℝ) • U u - (k : ℝ) • 1)
  let S : Set (Matrix (Fin n) (Fin m) ℝ) :=
    {E | ‖frobeniusEncode E‖ = 1 ∧
      (∀ j, ((Finset.univ.filter (fun l => E l j ≠ 0)).card : ℝ) ≤ σ * n) ∧
      ∀ x : Fin m → ℝ, ∑ j, (E *ᵥ x) j ^ 2 ≤ ∑ j, (D *ᵥ x) j ^ 2}
  let A (E : Matrix (Fin n) (Fin m) ℝ) := frobeniusEncode (E * P * Eᵀ)
  have hN : k + r = n := by simpa using Fintype.card_congr e
  have hn : 0 < n := by omega
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hU : Continuous U := continuous_frameConjugate_right _
  have hUn : Continuous (fun u => (n : ℝ) • U u) := by
    change Continuous ((n : ℝ) • U)
    exact hU.const_smul _
  have hZ : Continuous Z := continuous_frobeniusEncode.comp (hUn.sub continuous_const)
  have hA : Continuous A := by
    refine continuous_frobeniusEncode.comp (continuous_pi fun i => continuous_pi fun j => ?_)
    change Continuous (fun E : Matrix (Fin n) (Fin m) ℝ =>
      ∑ b, (∑ l, E i l * P l b) * E j b)
    fun_prop
  have hscale (u : OrthogonalFrame n) :
      Z u = (n : ℝ) • frobeniusEncode (U u - α • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    dsimp only [Z]
    rw [← frobeniusEncode_smul, smul_sub, smul_smul]
    have hα : (n : ℝ) * α = (k : ℝ) := by dsimp [α]; field_simp
    rw [hα]
  have htest (u : OrthogonalFrame n) (E : Matrix (Fin n) (Fin m) ℝ) :
      (n : ℝ) * ξ < ⟪A E, Z u⟫_ℝ ↔ ξ < ⟪frobeniusEncode (U u - α • 1), A E⟫_ℝ := by
    rw [hscale, real_inner_smul_right, real_inner_comm (A E), mul_lt_mul_iff_right₀ hn']
  have hbad : {u | ¬ CenteredSparseProjectionGramBound (U u) P D σ α ξ} =
      {u | ∃ E ∈ S, (n : ℝ) * ξ < ⟪A E, Z u⟫_ℝ} := by
    ext u
    simp only [Set.mem_ofPred_eq, CenteredSparseProjectionGramBound, htest, S, A, not_forall, not_le]
    aesop
  rw [hbad]
  have hInt (s : Finset (Matrix (Fin n) (Fin m) ℝ)) (hs : (↑s : Set _) ⊆ S) :
      (∫ u, finiteSupportPositivePart (fun i : s => A i.val) a (Z u) ∂μ) ≤
        (n : ℝ) * projectionErrorBound σ m n := by
    have h := integral_haarProjection_finiteFamily_le hk e P D hP hPcontract hD hσ hsmall
      (fun i : s => i.val) (fun i => (hs i.property).1.le)
      (fun i => (hs i.property).2.1) (fun i => (hs i.property).2.2)
    simpa [mul_comm] using (div_le_iff₀ hn').1 h
  have hac : a < (n : ℝ) * ξ :=
    mul_lt_mul_of_pos_left (by linarith) hn'
  have h := (measure_exists_inner_gt_le_of_integral_finiteSupportPositivePart μ S A Z hA hZ.measurable
    (hZ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace Z)) hac hInt).2
  have heq : (n : ℝ) * ξ - a = (n : ℝ) * (ξ / 2) := by dsimp [a]; ring
  rwa [heq, mul_div_mul_left _ _ hn'.ne'] at h

private theorem tendsto_projectionErrorBound (σ : ℝ) (m : ℕ) :
    Tendsto (projectionErrorBound σ m) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_self_mul_const_pow_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have he : Tendsto (comparatorError σ m) atTop (𝓝 0) :=
    tendsto_sparseGaussianWidth_excess_bound m σ 2
  change Tendsto (fun n => 52 * comparatorError σ m n +
    4 * comparatorThreshold σ * Real.sqrt n * (1 / 4 : ℝ) ^ n) atTop (𝓝 0)
  simpa only [mul_assoc, mul_zero, add_zero] using
    (he.const_mul (52 : ℝ)).add (hsqrt.const_mul (4 * comparatorThreshold σ))

/-- The sparse centered projection bound holds with probability tending to one
for any fixed target projection and Gram majorant. -/
theorem exists_orthogonalHaar_sparseGram_probability {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ σ : ℝ, 0 < σ ∧
    ∀ {m} (Q : Submodule ℝ (Hilb ℝ m)) (D : Matrix (Fin m) (Fin m) ℝ),
      ‖frobeniusEncode D‖ ^ 2 ≤ 2 →
      ∀ {k r N : ℕ → ℕ} (e : ∀ n, Fin (k n) ⊕ Fin (r n) ≃ Fin (N n)),
        Tendsto N atTop atTop → (∀ᶠ n in atTop, 0 < k n) →
        Tendsto (fun n => orthogonalHaar (N n) {u | ¬ CenteredSparseProjectionGramBound
            (u.val * matrixPadLeft (e n) 1 * star u.val) (submoduleProjectionMatrix Q) D σ
            ((k n : ℝ) / (N n : ℝ)) ξ}) atTop (𝓝 0) := by
  have hcont : Continuous comparatorThreshold := by
    unfold comparatorThreshold
    fun_prop
  have hT : Tendsto (fun σ => 48 * comparatorThreshold σ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [comparatorThreshold] using ((hcont.tendsto 0).const_mul (48 : ℝ)).mono_left nhdsWithin_le_nhds
  obtain ⟨σ, hσ, hsmall⟩ := ((show ∀ᶠ σ : ℝ in 𝓝[>] (0 : ℝ), 0 < σ from self_mem_nhdsWithin).and
    ((tendsto_order.1 hT).2 (ξ / 2) (by positivity))).exists
  refine ⟨σ, hσ, ?_⟩
  intro m Q D hD k r N e hN hk
  have hlim : Tendsto (fun n => ENNReal.ofReal (projectionErrorBound σ m (N n) / (ξ / 2)))
      atTop (𝓝 0) := by
    have hReal : Tendsto (fun n => projectionErrorBound σ m (N n) / (ξ / 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_div] using
        (((tendsto_projectionErrorBound σ m).comp hN).div_const (ξ / 2))
    change Tendsto (ENNReal.ofReal ∘ fun n => projectionErrorBound σ m (N n) / (ξ / 2)) atTop (𝓝 0)
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hReal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hk] with n hn
  exact orthogonalHaar_bad_centeredSparseProjectionGramBound_le hn (e n) (submoduleProjectionMatrix Q) D
    (transpose_submoduleProjectionMatrix Q) (submoduleProjectionMatrix_mulVec_sq_le Q) hD hσ.le hξ hsmall.le

end ScalarPlusNuclear.Proofs

end

open ScalarPlusNuclear ScalarPlusNuclear.Proofs

theorem h1_sol : OMA.R_mo_13394_R2.H1 := by
  have h : Lemma21 := lemma21_of_haar_gram (exists_orthogonalHaar_sparseGram_probability
    (show 0 < (gaussianKashinConstant / 8) ^ 2 / 6 by
      have := gaussianKashinConstant_pos
      positivity))
  obtain ⟨κ,M,hκ,hM,f,hf⟩ := h
  refine ⟨κ,M,hκ,hM,fun p n =>
    ⟨⟨(f p n).N,(f p n).positive⟩,(f p n).W,(f p n).R,(f p n).I⟩,?_⟩
  exact hf
end OMAWrapH1

namespace OMAWrapH2

/-!
改编自 Antonio Acuaviva 的 Banach spaces with the scalar-plus-nuclear property
及其 Lean 形式化 https://github.com/ahacua/scalar-plus-nuclear
版本 76600a70d9c64a40e5b4b7b76e7a1e3a2155dd78，Apache License 2.0。
原项目由 AI 辅助形式化。本文件为实空间情形裁剪、合并并移植到 Lean 4.33.1，
省去只用于余型与核性的高斯行收敛条件。
沿逐次商的等距嵌入取完备化。利用图子空间的迹估计提取标量部分，最后转为弱平方和估计。
-/

-- Basic
/-! Definitions for the scalar-plus-nuclear problem. All spaces are in Type 0. -/

noncomputable section
open Filter Topology
namespace ScalarPlusNuclear

abbrev Hilb (𝕜 : Type) [RCLike 𝕜] (d : ℕ) := EuclideanSpace 𝕜 (Fin d)

def unitVec (𝕜 : Type) [RCLike 𝕜] {d : ℕ} (i : Fin d) : Hilb 𝕜 d :=
  EuclideanSpace.single i 1

abbrev Dual (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] := E →L[𝕜] 𝕜

section Operators
variable {𝕜 : Type} [RCLike 𝕜] {E F : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- An absolutely convergent series of rank-one maps in operator norm. -/
def Represents (T : E →L[𝕜] F) (f : ℕ → Dual 𝕜 E) (y : ℕ → F) : Prop :=
  Summable (fun i => ‖f i‖ * ‖y i‖) ∧
  HasSum (fun i => (f i).smulRight (y i)) T

def IsNuclear (T : E →L[𝕜] F) : Prop :=
  ∃ (f : ℕ → Dual 𝕜 E) (y : ℕ → F), Represents T f y

/-- The nuclear norm is at most C. The infimum need not be attained. -/
def NuclearBound (T : E →L[𝕜] F) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ (f : ℕ → Dual 𝕜 E) (y : ℕ → F),
    Represents T f y ∧ (∑' i, ‖f i‖ * ‖y i‖) < C + ε

/-- The closed ball of the absolutely 2-summing norm, using Section 2's test maps. -/
def PiTwoBound (T : E →L[𝕜] F) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (d : ℕ) (L : Hilb 𝕜 d →L[𝕜] E), ‖L‖ ≤ 1 →
    Real.sqrt (∑ i : Fin d, ‖T (L (unitVec 𝕜 i))‖ ^ 2) ≤ C

def IsTwoSumming (T : E →L[𝕜] F) : Prop := ∃ C : ℝ, PiTwoBound T C

/-- The extended nuclear norm is infinite if there is no nuclear representation. -/
def nuclearNorm (T : E →L[𝕜] F) : ENNReal :=
  ⨅ (f : ℕ → Dual 𝕜 E) (y : ℕ → F) (_ : Represents T f y),
    ENNReal.ofReal (∑' i, ‖f i‖ * ‖y i‖)

/-- The extended 2-summing norm is infinite if no finite bound works. -/
def piTwoNorm (T : E →L[𝕜] F) : ENNReal :=
  ⨅ (C : ℝ) (_ : PiTwoBound T C), ENNReal.ofReal C

def IsStrictlySingular (T : E →L[𝕜] F) : Prop :=
  ∀ U : Submodule 𝕜 E, ¬ FiniteDimensional 𝕜 U →
    ∀ c : ℝ, 0 < c → ∃ x ∈ U, ‖T x‖ < c * ‖x‖

def IsFiniteRank (T : E →L[𝕜] F) : Prop :=
  FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap)

def IsApproximable (T : E →L[𝕜] F) : Prop :=
  T ∈ closure {S : E →L[𝕜] F | IsFiniteRank S}

end Operators

section Spaces
variable (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E]

def HasSchurProperty : Prop :=
  ∀ (x : ℕ → E) (y : E), (∀ f : Dual 𝕜 E, Tendsto (fun n => f (x n)) atTop (𝓝 (f y))) →
    Tendsto x atTop (𝓝 y)

/-- Cotype two with the uniform average over all Rademacher sign vectors. -/
def HasCotypeTwo : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (x : Fin d → E),
    Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ C *
      ((∑ s : Fin d → Bool, ‖∑ i, (if s i then (1 : 𝕜) else -1) • x i‖) / (2 : ℝ) ^ d)

def HasScalarPlusStrictlySingularProperty : Prop :=
  ∀ T : E →L[𝕜] E, ∃ a : 𝕜, IsStrictlySingular (T - a • ContinuousLinearMap.id 𝕜 E)

def HasScalarPlusCompactProperty : Prop :=
  ∀ T : E →L[𝕜] E, ∃ a : 𝕜, IsCompactOperator ⇑(T - a • ContinuousLinearMap.id 𝕜 E)

def HasScalarPlusNuclearProperty : Prop :=
  ∀ T : E →L[𝕜] E, ∃ a : 𝕜, IsNuclear (T - a • ContinuousLinearMap.id 𝕜 E)

def HasCompactApproximationProperty : Prop :=
  ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ T : E →L[𝕜] E, IsCompactOperator T ∧ ∀ x ∈ K, ‖T x - x‖ < ε

end Spaces
end ScalarPlusNuclear

end

-- Main
/-! Statements of the main results. A branch of the binary tree is a binary sequence. -/
namespace ScalarPlusNuclear

abbrev Branch := ℕ → Bool

/-- The data of a Banach space, with no countability or dimension assumptions. -/
structure Space (𝕜 : Type) [RCLike 𝕜] where
  carrier : Type
  [group : NormedAddCommGroup carrier]
  [normed : NormedSpace 𝕜 carrier]
  [complete : CompleteSpace carrier]

instance {𝕜 : Type} [RCLike 𝕜] (X : Space 𝕜) : NormedAddCommGroup X.carrier := X.group
instance {𝕜 : Type} [RCLike 𝕜] (X : Space 𝕜) : NormedSpace 𝕜 X.carrier := X.normed
instance {𝕜 : Type} [RCLike 𝕜] (X : Space 𝕜) : CompleteSpace X.carrier := X.complete

end ScalarPlusNuclear

-- Construction
/-!
# The finite-dimensional input and the real construction

This file states the numbered results of Sections 2–7. The section numbers refer
to the manuscript. The definitions use the images of the intermediate spaces
inside the completed space, so the inclusions need no choices of representatives.
Indices of the finite-dimensional data and of list entries start at zero.
Stages and their origins start at one.
-/

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory

namespace ScalarPlusNuclear

/-! ## Section 2. Finite-dimensional data -/

/-- The inherited norm on a coordinate space is the supremum norm. -/
abbrev Coordinates (N : ℕ) := Fin N → ℝ

def meanL1 {N : ℕ} (x : Coordinates N) : ℝ :=
  (∑ t, |x t|) / (N : ℝ)

def meanPair {N : ℕ} (x y : Coordinates N) : ℝ :=
  (∑ t, x t * y t) / (N : ℝ)

/-- The middle summand is the range of the specified isometry. -/
structure ACBlock (d : ℕ) where
  N : ℕ
  positive : 0 < N
  W : Submodule ℝ (Coordinates N)
  R : Submodule ℝ (Coordinates N)
  I : Hilb ℝ d →ₗ[ℝ] Coordinates N

namespace ACBlock

variable {d : ℕ} (b : ACBlock d)

def H := LinearMap.range b.I
def V := b.W ⊔ b.H
def S := b.H ⊔ b.R

def row (t : Fin b.N) : Hilb ℝ d :=
  ∑ a : Fin d, b.I (unitVec ℝ a) t • unitVec ℝ a

/-- The adjoint for the probability normalisation of the scalar product. -/
def adjoint (z : Coordinates b.N) : Hilb ℝ d :=
  (b.N : ℝ)⁻¹ • ∑ t, z t • b.row t

def orthogonal {N : ℕ} (U V : Submodule ℝ (Coordinates N)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V, meanPair u v = 0

def admissible (κ : ℝ) : Prop :=
  (∀ h, meanPair (b.I h) (b.I h) = ‖h‖ ^ 2) ∧
  b.V ⊔ b.R = ⊤ ∧
  orthogonal b.W b.H ∧ orthogonal b.H b.R ∧ orthogonal b.W b.R ∧
  ∀ z, z ∈ b.V ∨ z ∈ b.S → κ * Real.sqrt (meanPair z z) ≤ meanL1 z

/-- Quantifying over all bounds avoids putting two different norms on the
same subtype. The source carries its mean ℓ₁ norm and the target its sup norm. -/
def extension {N N' : ℕ} (U : Submodule ℝ (Coordinates N))
    (V : Submodule ℝ (Coordinates N')) (M : ℝ) : Prop :=
  ∀ (T : U →ₗ[ℝ] V) (c : ℝ), 0 ≤ c →
    (∀ u : U, ‖T u‖ ≤ c * meanL1 u.val) →
    ∃ L : Coordinates N →ₗ[ℝ] V,
      (∀ u : U, L u.val = T u) ∧ ∀ z, ‖L z‖ ≤ M * c * meanL1 z

def rowAverage (φ : Hilb ℝ d → ℝ) : ℝ :=
  (∑ t, φ (b.row t)) / (b.N : ℝ)

end ACBlock

def ACConditions (κ M : ℝ) (dim : ℕ → ℕ) (b : ∀ j, ACBlock (dim j)) : Prop :=
  (∀ j, (b j).admissible κ) ∧
  (∀ i j, i < j →
    ACBlock.extension (b j).S (b i).R M ∧ ACBlock.extension (b j).V (b i).V M)

/-- Lemma 2.1 (Aznay and Chabbabi). The choice at j may use the previous
requests and the present one, but cannot see any future request. -/
def Lemma21 : Prop :=
  ∃ κ M : ℝ, 0 < κ ∧ 1 ≤ M ∧
    ∃ chooseBlock : List ℕ → (d : ℕ) → ACBlock d,
      ∀ dim : ℕ → ℕ, (∀ j, 0 < dim j) →
        ACConditions κ M dim (fun j => chooseBlock ((List.range j).map dim) (dim j))

/-- Different branches may use different subsets of this same sequence. -/
structure ACRun where
  κ : ℝ
  M : ℝ
  κ_pos : 0 < κ
  M_ge : 1 ≤ M
  dim : ℕ → ℕ
  dim_pos : ∀ j, 0 < dim j
  block : ∀ j, ACBlock (dim j)
  valid : ACConditions κ M dim block

def ACRun.B (r : ACRun) : ℝ := (2 * r.M + 2) / r.κ

/-! ## Section 3. Operators on the lists and the quotient steps -/

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A graph retains the original pair. An extra contraction has no second map. -/
structure Entry (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) where
  d : ℕ
  L : Hilb ℝ d →L[ℝ] X
  U : Option (Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n))

def Entry.operator {n : ℕ} (e : Entry X n) (J : Hilb ℝ (2 * n) →L[ℝ] X) :
    Hilb ℝ e.d →L[ℝ] X :=
  match e.U with
  | none => e.L
  | some U => e.L + J.comp U

def IsContractionInto {d : ℕ} (E : Submodule ℝ X) (L : Hilb ℝ d →L[ℝ] X) : Prop :=
  ‖L‖ ≤ 1 ∧ ∀ h, L h ∈ E

def GraphPair {n d : ℕ} (E : Submodule ℝ X) (L : Hilb ℝ d →L[ℝ] X)
    (U : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)) : Prop :=
  0 < d ∧ d ≤ 2 * n ∧ IsContractionInto E L ∧ ∀ h, ‖U h‖ = ‖h‖

def Entry.allowed {n : ℕ} (e : Entry X n) (E : Submodule ℝ X) : Prop :=
  match e.U with
  | none => 0 < e.d ∧ e.d ≤ n ∧ IsContractionInto E e.L
  | some U => GraphPair E e.L U

/-- Density for pairs is in both operator norms, with a separate density
condition for the additional contractions. -/
def StageList {n : ℕ} (E : Submodule ℝ X) (l : ℕ → Entry X n) : Prop :=
  (∀ k, (l k).allowed E) ∧
  (∀ (d : ℕ) (L : Hilb ℝ d →L[ℝ] X) (U : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)),
    GraphPair E L U → ∀ ε : ℝ, 0 < ε →
    ∃ (k : ℕ) (L' : Hilb ℝ d →L[ℝ] X) (U' : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)),
      l k = ⟨d, L', some U'⟩ ∧ ‖L - L'‖ < ε ∧ ‖U - U'‖ < ε) ∧
  ∀ (d : ℕ) (L : Hilb ℝ d →L[ℝ] X), 0 < d → d ≤ n → IsContractionInto E L →
    ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (L' : Hilb ℝ d →L[ℝ] X),
      l k = ⟨d, L', none⟩ ∧ ‖L - L'‖ < ε

/-- Intrinsic description of (3.1). The sum is the whole next subspace and
its norm is exactly the quotient norm. The map C realises y ↦ [0,y]. -/
def QuotientStep {d : ℕ} (η : ℝ) (b : ACBlock d) (D : Hilb ℝ d →L[ℝ] X)
    (P Q : Submodule ℝ X) : Prop :=
  ‖D‖ ≤ 2 ∧ (∀ h, D h ∈ P) ∧
  ∃ C : Coordinates b.N →ₗ[ℝ] X, Q = P ⊔ LinearMap.range C ∧
    (∀ v ∈ b.V, C v = η • D (b.adjoint v)) ∧
    ∀ x ∈ P, ∀ y : Coordinates b.N, ‖x + C y‖ =
      ⨅ v : b.V, ‖x - η • D (b.adjoint v.val)‖ + meanL1 (y + v.val)

/-- At stage n, use the k-th entry on the list originating at i. -/
def Scheduled (n i k : ℕ) : Prop := 0 < i ∧ i ≤ n ∧ k < n

def NextSpace (E : ℕ → Submodule ℝ X) (P : ℕ → ℕ → ℕ → Submodule ℝ X)
    (n i k : ℕ) : Submodule ℝ X :=
  if k + 1 < n then P n i (k + 1)
  else if i < n then P n (i + 1) 0
  else E (n + 1)

/-- A realisation inside X of the increasing chain of Section 3. The index
function is strictly increasing in the prescribed order, allowing gaps. -/
structure Construction (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  η : ℝ
  η_pos : 0 < η
  small : (1 + r.M) * (2 * η / r.κ) ≤ 1 / 2
  E : ℕ → Submodule ℝ X
  J : ∀ n, Hilb ℝ (2 * n) →L[ℝ] X
  entries : ∀ n, ℕ → Entry X n
  P : ℕ → ℕ → ℕ → Submodule ℝ X
  idx : ℕ → ℕ → ℕ → ℕ
  initial : E 1 = ⊥
  finiteStage : ∀ n, 0 < n → FiniteDimensional ℝ (E n)
  dense : Dense {x : X | ∃ n, 0 < n ∧ x ∈ E n}
  hilbertSum : ∀ n, 0 < n → ∀ x ∈ E n, ∀ h, ‖x + J n h‖ = ‖x‖ + ‖h‖
  first : ∀ n, 0 < n → P n 1 0 = E n ⊔ LinearMap.range (J n).toLinearMap
  lists : ∀ n, 0 < n → StageList (E n) (entries n)
  ordered : ∀ n i k m p q, Scheduled n i k → Scheduled m p q →
    (n < m ∨ (n = m ∧ (i < p ∨ (i = p ∧ k < q)))) → idx n i k < idx m p q
  agreement : ∀ n i k, Scheduled n i k → r.dim (idx n i k) = (entries i k).d
  quotient : ∀ n i k (h : Scheduled n i k),
    QuotientStep η (cast (congrArg ACBlock (agreement n i k h)) (r.block (idx n i k)))
      ((entries i k).operator (J i)) (P n i k) (NextSpace E P n i k)

variable {r : ACRun}

def Construction.K (c : Construction r X) : ℝ := r.B / c.η

/-- Lemma 3.1. -/
def Lemma31 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    Construction r X → HasSchurProperty ℝ X

/-! ## Section 4. The two lifting assertions -/

/-- The coordinate functionals have squared norms summing to at most one. -/
def CoordinateBound {d : ℕ} (F : X →L[ℝ] Hilb ℝ d) : Prop :=
  (∑ a : Fin d, ‖(EuclideanSpace.proj a).comp F‖ ^ 2) ≤ 1

/-- For a skipped index j, the space immediately before the next used
index is the domain in the lifting assertion. -/
def Construction.firstFrom (c : Construction r X) (j n i k : ℕ) : Prop :=
  Scheduled n i k ∧ j ≤ c.idx n i k ∧
    ∀ m p q, Scheduled m p q → j ≤ c.idx m p q → c.idx n i k ≤ c.idx m p q

/-- Express annihilation on the original graph in the ambient space X. -/
def KillsRange {d : ℕ} {P : Submodule ℝ X} (D : Hilb ℝ d →L[ℝ] X)
    (A : P →L[ℝ] Y) : Prop :=
  ∀ x : P, x.val ∈ Set.range D → A x = 0

/-- Lemma 4.1. The same lift can preserve the vanishing on a graph when
the index j is used for that graph. -/
def Lemma41 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : Construction r X) (j n i k : ℕ), c.firstFrom j n i k →
    ∀ F : c.P n i k →L[ℝ] Hilb ℝ (r.dim j), CoordinateBound F →
      ∃ A : c.P n i k →L[ℝ] (r.block j).V,
        (∀ x, (r.block j).adjoint (A x).val = F x) ∧ ‖A‖ ≤ r.B ∧
        (c.idx n i k = j → (c.entries i k).U.isSome = true →
          KillsRange ((c.entries i k).operator (c.J i)) F →
          KillsRange ((c.entries i k).operator (c.J i)) A)

/-! ## Section 5. The trace estimate and graph distances -/

def Construction.skips (c : Construction r X) (j : ℕ) : Prop :=
  ∀ n i k, Scheduled n i k → c.idx n i k ≠ j

def TraceBound {d : ℕ} (D : Hilb ℝ d →L[ℝ] X) (T : X →L[ℝ] Y)
    (F : Y →L[ℝ] Hilb ℝ d) (K : ℝ) : Prop :=
  |LinearMap.trace ℝ (Hilb ℝ d) (F.comp (T.comp D)).toLinearMap| ≤ K * ‖T‖

/-- Lemma 5.1. Stating the two cases separately keeps the endomorphism
case on one space and uses exactly the same finite-dimensional run in both. -/
def Lemma51 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : Construction r X) (i k : ℕ), 0 < i →
    let e := c.entries i k
    let D := e.operator (c.J i)
    (e.U.isSome = true → ∀ (T : X →L[ℝ] X) (F : X →L[ℝ] Hilb ℝ e.d),
      CoordinateBound F → F.comp D = 0 → TraceBound D T F c.K) ∧
    (∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        (c' : Construction r Y),
      Set.Infinite {j | c'.skips j ∧ ∃ n, Scheduled n i k ∧ c.idx n i k = j} →
      ∀ (T : X →L[ℝ] Y) (F : Y →L[ℝ] Hilb ℝ e.d),
        CoordinateBound F → TraceBound D T F c.K)

/-- Corollary 5.2, for all graph pairs, including pairs outside the lists. -/
def Corollary52 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : Construction r X) (n d : ℕ) (L : Hilb ℝ d →L[ℝ] X)
    (U : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)), 0 < n → GraphPair (c.E n) L U →
    ∀ T : X →L[ℝ] X,
      let D := L + (c.J n).comp U
      Real.sqrt (∑ a : Fin d, Metric.infDist (T (D (unitVec ℝ a))) (Set.range D) ^ 2)
        ≤ c.K * ‖T‖

/-! ## Section 6. Scalar approximation -/

/-- Lemma 6.1. The scalar here may depend on the Euclidean summand. -/
def Lemma61 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : Construction r X) (T : X →L[ℝ] X) (n : ℕ), 0 < n →
    ∃ a : ℝ, |a| ≤ 2 * ‖T‖ ∧
      Real.sqrt (∑ i : Fin (2 * n), ‖(T - a • ContinuousLinearMap.id ℝ X)
        (c.J n (unitVec ℝ i))‖ ^ 2) ≤ 17 * c.K * ‖T‖

/-- Proposition 6.2. One scalar works simultaneously for all test maps. -/
def Proposition62 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : Construction r X) (T : X →L[ℝ] X),
    ∃ a : ℝ, PiTwoBound (T - a • ContinuousLinearMap.id ℝ X) (90 * c.K * ‖T‖)

end ScalarPlusNuclear

end

-- Families
/-! The tree construction and passage to complex scalars in Section 8.
These are intermediate formulations, separate from Theorems 1.1 and 1.2. -/

noncomputable section
namespace ScalarPlusNuclear

def CommonPrefix (α β : Branch) (n : ℕ) : Prop :=
  ∀ i : ℕ, i < n → α i = β i

/-- A quotient index belongs to a node and a position in that node's list of
steps. Two branches therefore use the same indices up to their separation. -/
def TreeIndices {r : ACRun} {X : Branch → Space ℝ}
    (c : ∀ α, Construction r (X α).carrier) : Prop :=
  ∀ α β : Branch, ∀ n i k m p q : ℕ, Scheduled n i k → Scheduled m p q →
    ((c α).idx n i k = (c β).idx m p q ↔
      n = m ∧ i = p ∧ k = q ∧ CommonPrefix α β n)

/-- The existence assertion for the family of real constructions.
The same finite-dimensional run is used for every branch. -/
def BranchConstructions : Prop :=
  ∃ (r : ACRun) (X : Branch → Space ℝ) (c : ∀ α, Construction r (X α).carrier),
    TreeIndices (X := X) c

def BetweenBranches : Prop :=
  ∀ (r : ACRun) (X : Branch → Space ℝ) (c : ∀ α, Construction r (X α).carrier),
    TreeIndices (X := X) c → ∀ α β, α ≠ β →
    ∀ T : (X α).carrier →L[ℝ] (X β).carrier,
      PiTwoBound T ((c α).K * ‖T‖) ∧ IsNuclear T

end ScalarPlusNuclear

end

-- Blocks
noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

theorem meanPair_nonneg {N : ℕ} (z : Coordinates N) : 0 ≤ meanPair z z := by
  exact div_nonneg (Finset.sum_nonneg fun t _ => mul_self_nonneg (z t)) (Nat.cast_nonneg N)

theorem meanPair_sq_le {N : ℕ} (x y : Coordinates N) :
    meanPair x y ^ 2 ≤ meanPair x x * meanPair y y := by
  unfold meanPair
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simp only [sq] at h
  simpa only [div_pow, div_mul_div_comm, ← sq] using
    (div_le_div_of_nonneg_right h (sq_nonneg (N : ℝ)))

theorem euclidean_sum_unitVec {d : ℕ} (h : Hilb ℝ d) :
    (∑ a : Fin d, h a • unitVec ℝ a) = h := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, unitVec]
    using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr h

theorem inner_row {d : ℕ} (b : ACBlock d) (h : Hilb ℝ d) (t : Fin b.N) :
    ⟪h, b.row t⟫_ℝ = b.I h t := by
  rw [ACBlock.row, inner_sum]
  simp_rw [real_inner_smul_right, unitVec, EuclideanSpace.inner_single_right, one_mul]
  have heq := congrArg (fun x => b.I x t) (euclidean_sum_unitVec h)
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at heq
  nth_rw 1 [← heq]
  apply Finset.sum_congr rfl
  intro a _
  simp [unitVec, mul_comm]

theorem inner_adjoint {d : ℕ} (b : ACBlock d) (h : Hilb ℝ d) (z : Coordinates b.N) :
    ⟪h, b.adjoint z⟫_ℝ = meanPair (b.I h) z := by
  rw [ACBlock.adjoint, real_inner_smul_right, inner_sum, meanPair, div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [real_inner_smul_right, inner_row, mul_comm]

theorem adjoint_le_sqrt_meanPair {d : ℕ} (b : ACBlock d)
    {κ : ℝ} (hb : b.admissible κ) (z : Coordinates b.N) :
    ‖b.adjoint z‖ ≤ Real.sqrt (meanPair z z) := by
  by_cases hz : b.adjoint z = 0
  · simp [hz, Real.sqrt_nonneg]
  · have hn := norm_pos_iff.mpr hz
    have h := meanPair_sq_le (b.I (b.adjoint z)) z
    rw [← inner_adjoint, real_inner_self_eq_norm_sq, hb.1] at h
    have hs : ‖b.adjoint z‖ ^ 2 ≤ meanPair z z := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
      calc
        ‖b.adjoint z‖ ^ 2 * ‖b.adjoint z‖ ^ 2 = (‖b.adjoint z‖ ^ 2) ^ 2 := by ring
        _ ≤ _ := h
    exact Real.le_sqrt_of_sq_le hs

theorem adjoint_le_meanL1_div {d : ℕ} (b : ACBlock d)
    {κ : ℝ} (hb : b.admissible κ) (hκ : 0 < κ) {z : Coordinates b.N} (hz : z ∈ b.V) :
    ‖b.adjoint z‖ ≤ meanL1 z / κ := by
  apply (adjoint_le_sqrt_meanPair b hb z).trans
  apply (le_div_iff₀ hκ).2
  rw [mul_comm]
  exact hb.2.2.2.2.2 z (Or.inl hz)

theorem adjoint_le_supNorm {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (z : Coordinates b.N) : ‖b.adjoint z‖ ≤ ‖z‖ := by
  apply (adjoint_le_sqrt_meanPair b hb z).trans
  rw [← Real.sqrt_sq (norm_nonneg z)]
  apply Real.sqrt_le_sqrt
  rw [meanPair, div_le_iff₀ (Nat.cast_pos.mpr b.positive), mul_comm]
  calc
    (∑ t, z t * z t) ≤ ∑ _ : Fin b.N, ‖z‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro t _
      calc
        z t * z t = |z t| ^ 2 := by rw [sq_abs, sq]
        _ ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm z t) 2
    _ = _ := by simp

def blockAdjointLinear {d : ℕ} (b : ACBlock d) : Coordinates b.N →ₗ[ℝ] Hilb ℝ d where
  toFun := b.adjoint
  map_add' x y := by
    simp only [ACBlock.adjoint, Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' a x := by
    simp only [ACBlock.adjoint, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      mul_smul, Finset.smul_sum]
    simp only [← mul_smul, mul_left_comm]

theorem block_adjoint_is_leftInverse {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (x : Hilb ℝ d) : b.adjoint (b.I x) = x := by
  have hnorm := adjoint_le_sqrt_meanPair b hb (b.I x)
  rw [hb.1, Real.sqrt_sq (norm_nonneg _)] at hnorm
  have hinner := inner_adjoint b x (b.I x)
  rw [hb.1] at hinner
  have hsub := norm_sub_sq_real x (b.adjoint (b.I x))
  rw [hinner] at hsub
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have : x - b.adjoint (b.I x) = 0 := norm_eq_zero.mp (by
    nlinarith [norm_nonneg (x - b.adjoint (b.I x))])
  exact (sub_eq_zero.mp this).symm

theorem block_adjoint_zero_on_W {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) {w : Coordinates b.N} (hw : w ∈ b.W) : b.adjoint w = 0 := by
  have h := inner_adjoint b (b.adjoint w) w
  rw [real_inner_self_eq_norm_sq] at h
  have horth := hb.2.2.1 w hw (b.I (b.adjoint w)) (LinearMap.mem_range_self _ _)
  have hsym : meanPair (b.I (b.adjoint w)) w = meanPair w (b.I (b.adjoint w)) := by
    simp only [meanPair, mul_comm]
  rw [hsym, horth] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

theorem block_sub_I_adjoint_mem_W {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) {x : Coordinates b.N} (hx : x ∈ b.V) :
    x - b.I (b.adjoint x) ∈ b.W := by
  obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨h, rfl⟩ := hu
  have hadj : b.adjoint (w + b.I h) = h := by
    change blockAdjointLinear b (w + b.I h) = h
    rw [map_add]
    change b.adjoint w + b.adjoint (b.I h) = h
    rw [block_adjoint_zero_on_W b hb hw, block_adjoint_is_leftInverse b hb, zero_add]
  simpa only [hadj, add_sub_cancel_right] using hw

theorem meanL1_nonneg {N : ℕ} (y : Coordinates N) : 0 ≤ meanL1 y := by
  unfold meanL1
  positivity

def meanL1Seminorm (N : ℕ) : Seminorm ℝ (Coordinates N) :=
  Seminorm.of meanL1 (by
    intro x y
    unfold meanL1
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_add_le (x i) (y i)) (by
    intro a x
    unfold meanL1
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum, Real.norm_eq_abs]
    ring)

end ScalarPlusNuclear.Proofs

end

-- Schedule
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ACRun}

-- Stage n+1 occupies one Hilbert addition followed by (n+1)^2 quotient steps.
private def stageStart : ℕ → ℕ
  | 0 => 0
  | n + 1 => stageStart n + (1 + (n + 1) * (n + 1))

private theorem stageStart_lt_succ (n : ℕ) : stageStart n < stageStart (n + 1) := by
  rw [stageStart]
  omega

private theorem stageStart_increasing : StrictMono stageStart :=
  strictMono_nat_of_lt_succ stageStart_lt_succ

private theorem le_stageStart : ∀ n, n ≤ stageStart n
  | 0 => Nat.zero_le _
  | n + 1 => by
    have h₁ := le_stageStart n
    have h₂ := stageStart_lt_succ n
    omega

private theorem exists_stage (t : ℕ) : ∃ n, t < stageStart (n + 1) :=
  ⟨t, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_stageStart _)⟩

private def stageAt (t : ℕ) : ℕ := Nat.find (exists_stage t)

private theorem stageAt_spec (t : ℕ) :
    stageStart (stageAt t) ≤ t ∧ t < stageStart (stageAt t + 1) := by
  refine ⟨?_, Nat.find_spec (exists_stage t)⟩
  cases hn : stageAt t with
  | zero => simp [stageStart]
  | succ n =>
    have h : n < Nat.find (exists_stage t) := by
      change n < stageAt t
      omega
    exact Nat.le_of_not_gt (Nat.find_min (exists_stage t) h)

private theorem stageAt_eq {t n : ℕ} (h₁ : stageStart n ≤ t)
    (h₂ : t < stageStart (n + 1)) : stageAt t = n := by
  obtain ⟨h₃, h₄⟩ := stageAt_spec t
  apply le_antisymm
  · by_contra! h
    exact (not_lt_of_ge (le_trans (stageStart_increasing.monotone (show n + 1 ≤ stageAt t by omega)) h₃)) h₂
  · by_contra! h
    exact (not_lt_of_ge (le_trans (stageStart_increasing.monotone (show stageAt t + 1 ≤ n by omega)) h₁)) h₄

private def slot (c : Construction r X) (n : ℕ) : ℕ → Submodule ℝ X
  | 0 => c.E (n + 1)
  | k + 1 => c.P (n + 1) (k / (n + 1) + 1) (k % (n + 1))

/-- The intervening spaces, including the Hilbert additions, in construction order. -/
def constructionChain (c : Construction r X) (t : ℕ) : Submodule ℝ X :=
  slot c (stageAt t) (t - stageStart (stageAt t))

private theorem constructionChain_offset (c : Construction r X) (n k : ℕ)
    (hk : k ≤ (n + 1) * (n + 1)) :
    constructionChain c (stageStart n + k) = slot c n k := by
  have hn : stageAt (stageStart n + k) = n := by
    apply stageAt_eq (by omega)
    rw [stageStart]
    omega
  simp [constructionChain, hn]

private theorem constructionChain_stage (c : Construction r X) (n : ℕ) :
    constructionChain c (stageStart n) = c.E (n + 1) := by
  simpa [slot] using constructionChain_offset c n 0 (Nat.zero_le _)

private theorem slot_next_quotient (c : Construction r X) (n k : ℕ)
    (h : k < (n + 1) * (n + 1)) :
    let i := k / (n + 1) + 1
    let j := k % (n + 1)
    Scheduled (n + 1) i j ∧
      constructionChain c (stageStart n + (k + 1) + 1) =
        NextSpace c.E c.P (n + 1) i j := by
  let m := n + 1
  have hm : 0 < m := Nat.succ_pos n
  let i := k / m
  let j := k % m
  have hi : i < m := (Nat.div_lt_iff_lt_mul hm).2 h
  have hj : j < m := Nat.mod_lt _ hm
  have hk : m * i + j = k := by
    simpa [i, j, Nat.add_comm] using Nat.mod_add_div k m
  have hmod (a b : ℕ) : (m * a + b) % m = b % m := by
    simp [Nat.add_mod, Nat.mul_mod_right]
  change Scheduled m (i + 1) j ∧
    constructionChain c (stageStart n + (k + 1) + 1) = NextSpace c.E c.P m (i + 1) j
  refine ⟨⟨Nat.succ_pos i, hi, hj⟩, ?_⟩
  by_cases hsmall : j + 1 < m
  · have hlt : k + 1 < m * m := by
      have hb := Nat.mul_le_mul_left m (show i + 1 ≤ m by omega)
      rw [Nat.mul_add, Nat.mul_one] at hb
      omega
    have heq : k + 1 = m * i + (j + 1) := by omega
    have hd : (k + 1) / m = i := by
      rw [heq, Nat.mul_add_div hm, Nat.div_eq_of_lt hsmall, Nat.add_zero]
    have hrem : (k + 1) % m = j + 1 := by
      rw [heq, hmod, Nat.mod_eq_of_lt hsmall]
    rw [Nat.add_assoc, constructionChain_offset c n (k + 1 + 1) hlt, slot]
    change c.P m ((k + 1) / m + 1) ((k + 1) % m) = _
    simp [NextSpace, hsmall, hd, hrem]
  · have heq : k + 1 = m * (i + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    by_cases hi' : i + 1 < m
    · have hlt : k + 1 < m * m := heq ▸ Nat.mul_lt_mul_of_pos_left hi' hm
      rw [Nat.add_assoc, constructionChain_offset c n (k + 1 + 1) hlt, slot]
      change c.P m ((k + 1) / m + 1) ((k + 1) % m) = _
      simp [NextSpace, hsmall, hi', heq, Nat.mul_comm m (i + 1)]
    · have hlast : i + 1 = m := by omega
      have hnext : stageStart n + (k + 1) + 1 = stageStart (n + 1) := by
        rw [stageStart, heq, hlast]
        change stageStart n + (m * m) + 1 = stageStart n + (1 + m * m)
        omega
      rw [hnext, constructionChain_stage]
      simp [NextSpace, hsmall, hi', m]

private theorem cast_admissible {d e : ℕ} (h : d = e) (b : ACBlock d)
    (hb : b.admissible r.κ) : (cast (congrArg ACBlock h) b).admissible r.κ := by
  subst e
  exact hb

theorem constructionChain_step (c : Construction r X) (t : ℕ) :
    (∃ (d : ℕ) (J : Hilb ℝ d →L[ℝ] X),
      constructionChain c (t + 1) = constructionChain c t ⊔ LinearMap.range J.toLinearMap ∧
      ∀ x ∈ constructionChain c t, ∀ h, ‖x + J h‖ = ‖x‖ + ‖h‖) ∨
    ∃ (d : ℕ) (b : ACBlock d) (D : Hilb ℝ d →L[ℝ] X),
      b.admissible r.κ ∧ QuotientStep c.η b D (constructionChain c t)
        (constructionChain c (t + 1)) := by
  obtain ⟨h₁, h₂⟩ := stageAt_spec t
  let n := stageAt t
  change stageStart n ≤ t at h₁
  change t < stageStart (n + 1) at h₂
  rw [stageStart] at h₂
  obtain ⟨k, hEq⟩ := Nat.exists_eq_add_of_le h₁
  rw [hEq] at h₂ ⊢
  have hk : k ≤ (n + 1) * (n + 1) := by omega
  rw [constructionChain_offset c n k hk]
  cases k with
  | zero =>
    left
    refine ⟨2 * (n + 1), c.J (n + 1), ?_, c.hilbertSum (n + 1) (Nat.succ_pos _)⟩
    rw [Nat.add_assoc, constructionChain_offset c n 1 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]
    simpa [slot] using c.first (n + 1) (Nat.succ_pos _)
  | succ k =>
    right
    have hk' : k < (n + 1) * (n + 1) := hk
    obtain ⟨hs, hnext⟩ := slot_next_quotient c n k hk'
    let i := k / (n + 1) + 1
    let j := k % (n + 1)
    let b := cast (congrArg ACBlock (c.agreement _ i j hs)) (r.block (c.idx _ i j))
    refine ⟨_, b, (c.entries i j).operator (c.J i), ?_, ?_⟩
    · exact cast_admissible (c.agreement (n + 1) i j hs) _ (r.valid.1 (c.idx (n + 1) i j))
    · rw [hnext]
      exact c.quotient _ i j hs

theorem constructionChain_monotone (c : Construction r X) : Monotone (constructionChain c) := by
  apply monotone_nat_of_le_succ
  intro t
  rcases constructionChain_step c t with ⟨_, _, h, _⟩ | ⟨_, _, _, _, _, _, C, h, _⟩
  · rw [h]
    exact le_sup_left
  · rw [h]
    exact le_sup_left

theorem construction_stages_monotone (c : Construction r X) :
    Monotone (fun n : ℕ => c.E (n + 1)) := by
  intro i j hij
  change c.E (i + 1) ≤ c.E (j + 1)
  rw [← constructionChain_stage c i, ← constructionChain_stage c j]
  exact constructionChain_monotone c (stageStart_increasing.monotone hij)

theorem construction_stage_le (c : Construction r X) {i j : ℕ}
    (hi : 0 < i) (hij : i ≤ j) : c.E i ≤ c.E j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show 0 < j by omega).ne'
  exact construction_stages_monotone c (Nat.le_of_succ_le_succ hij)

theorem constructionChain_finite (c : Construction r X) (t : ℕ) :
    FiniteDimensional ℝ (constructionChain c t) := by
  obtain ⟨_, ht⟩ := stageAt_spec t
  have h := constructionChain_monotone c ht.le
  rw [constructionChain_stage] at h
  let _ := c.finiteStage (stageAt t + 1 + 1) (Nat.succ_pos _)
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

theorem constructionChain_dense (c : Construction r X) :
    Dense (↑(⨆ t, constructionChain c t) : Set X) := by
  apply c.dense.mono
  rintro x ⟨n, hn, hx⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact Submodule.mem_iSup_of_mem (stageStart k) (constructionChain_stage c k ▸ hx)

theorem exists_firstFrom (c : Construction r X) (j : ℕ) :
    ∃ n i k, c.firstFrom j n i k := by
  have hmono : StrictMono (fun n : ℕ => c.idx (n + 1) 1 0) := by
    intro a b hab
    have hs (n : ℕ) : Scheduled (n + 1) 1 0 :=
      ⟨Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), Nat.succ_pos _⟩
    exact c.ordered _ _ _ _ _ _ (hs a) (hs b) (Or.inl (Nat.succ_lt_succ hab))
  let P := fun t => j ≤ t ∧ ∃ n i k, Scheduled n i k ∧ c.idx n i k = t
  have he : ∃ t, P t :=
    ⟨_, hmono.le_apply, j + 1, 1, 0, ⟨by omega, by omega, by omega⟩, rfl⟩
  classical
  obtain ⟨hj, n, i, k, hs, heq⟩ := Nat.find_spec he
  refine ⟨n, i, k, hs, heq ▸ hj, ?_⟩
  intro m p q hmpq hj'
  rw [heq]
  exact Nat.find_min' he ⟨hj', m, p, q, hmpq, rfl⟩

/-- Time immediately before the Hilbert addition at a positive stage. -/
def hilbertTime (n : ℕ) : ℕ := stageStart (n - 1)

/-- Time immediately before a scheduled quotient. -/
def quotientTime (n i k : ℕ) : ℕ := hilbertTime n + ((i - 1) * n + k + 1)

theorem hilbertTime_lt_quotientTime_origin {n i k : ℕ} (h : Scheduled n i k) :
    hilbertTime i < quotientTime n i k := by
  have hi : hilbertTime i ≤ hilbertTime n :=
    stageStart_increasing.monotone (Nat.sub_le_sub_right h.2.1 1)
  unfold quotientTime
  omega

private theorem quotientSlot_lt {n i k : ℕ} (h : Scheduled n i k) :
    (i - 1) * n + k < n * n := by
  have hi : i - 1 + 1 ≤ n := by
    have h₁ := h.1
    have h₂ := h.2.1
    omega
  have hle := Nat.mul_le_mul_right n hi
  rw [Nat.add_mul, one_mul] at hle
  have hk := h.2.2
  omega

private theorem quotientSlot_div_mod {n i k : ℕ} (h : Scheduled n i k) :
    ((i - 1) * n + k) / n + 1 = i ∧ ((i - 1) * n + k) % n = k := by
  have hn := h.1.trans_le h.2.1
  have hi := h.1
  have hk := h.2.2
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm (i - 1) n, Nat.mul_add_div hn, Nat.div_eq_of_lt hk]
    omega
  · simp [Nat.add_mod, Nat.mod_eq_of_lt hk]

theorem constructionChain_before_hilbert (c : Construction r X) {n : ℕ} (hn : 0 < n) :
    constructionChain c (hilbertTime n) = c.E n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact constructionChain_stage c n

theorem constructionChain_after_hilbert (c : Construction r X) {n : ℕ} (hn : 0 < n) :
    constructionChain c (hilbertTime n + 1) = c.P n 1 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change constructionChain c (stageStart n + 1) = _
  rw [constructionChain_offset c n 1 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]
  simp [slot]

theorem constructionChain_before_quotient (c : Construction r X) {n i k : ℕ}
    (h : Scheduled n i k) :
    constructionChain c (quotientTime n i k) = c.P n i k := by
  have hn := h.1.trans_le h.2.1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hv := quotientSlot_lt h
  change constructionChain c (stageStart n + ((i - 1) * (n + 1) + k + 1)) = _
  rw [constructionChain_offset c n _ hv, slot]
  obtain ⟨hd, hm⟩ := quotientSlot_div_mod h
  rw [hd, hm]

theorem constructionChain_after_quotient (c : Construction r X) {n i k : ℕ}
    (h : Scheduled n i k) :
    constructionChain c (quotientTime n i k + 1) = NextSpace c.E c.P n i k := by
  have hn := h.1.trans_le h.2.1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hv := quotientSlot_lt h
  change constructionChain c (stageStart n + ((i - 1) * (n + 1) + k + 1) + 1) = _
  obtain ⟨_, hnext⟩ := slot_next_quotient c n _ hv
  obtain ⟨hd, hm⟩ := quotientSlot_div_mod h
  rwa [hd, hm] at hnext

theorem constructionChain_location (t : ℕ) :
    (∃ n, 0 < n ∧ t = hilbertTime n) ∨
      ∃ n i k, Scheduled n i k ∧ t = quotientTime n i k := by
  let n := stageAt t
  obtain ⟨hl, hh⟩ := stageAt_spec t
  change stageStart n ≤ t at hl
  change t < stageStart (n + 1) at hh
  rw [stageStart] at hh
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hl
  rw [hs] at hh
  cases s with
  | zero => exact Or.inl ⟨n + 1, Nat.succ_pos _, by simpa [hilbertTime] using hs⟩
  | succ s =>
    right
    let i := s / (n + 1) + 1
    let k := s % (n + 1)
    have hlt : s < (n + 1) * (n + 1) := by omega
    have hi : i ≤ n + 1 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).2 hlt
    have hk : k < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
    refine ⟨n + 1, i, k, ⟨Nat.succ_pos _, hi, hk⟩, ?_⟩
    have h : (s / (n + 1)) * (n + 1) + s % (n + 1) = s := by
      calc
        _ = s % (n + 1) + (n + 1) * (s / (n + 1)) := by ac_rfl
        _ = s := Nat.mod_add_div s (n + 1)
    simpa only [quotientTime, hilbertTime, Nat.add_sub_cancel, i, k, h] using hs

private theorem quotientTime_lt_nextStage {n i k : ℕ} (h : Scheduled n i k) :
    quotientTime n i k < stageStart n := by
  have hn : 0 < n := h.1.trans_le h.2.1
  have hv := quotientSlot_lt h
  cases n with
  | zero => omega
  | succ n =>
    change stageStart n + ((i - 1) * (n + 1) + k + 1) < stageStart (n + 1)
    rw [stageStart]
    omega

theorem quotientTime_lt_of_lex {n i k m p q : ℕ} (h : Scheduled n i k)
    (h' : Scheduled m p q) (hlex : n < m ∨ (n = m ∧ (i < p ∨ (i = p ∧ k < q)))) :
    quotientTime n i k < quotientTime m p q := by
  rcases hlex with hnm | ⟨rfl, hip | ⟨rfl, hkq⟩⟩
  · exact (quotientTime_lt_nextStage h).trans_le
      ((stageStart_increasing.monotone (show n ≤ m - 1 by omega)).trans (Nat.le_add_right _ _))
  · have hpos := h.1
    have hstep := Nat.mul_le_mul_right n (show i - 1 + 1 ≤ p - 1 by omega)
    have hk := h.2.2
    rw [Nat.add_mul, one_mul] at hstep
    unfold quotientTime
    omega
  · unfold quotientTime
    omega

theorem quotientTime_lex_of_lt {n i k m p q : ℕ} (h : Scheduled n i k)
    (h' : Scheduled m p q) (ht : quotientTime n i k < quotientTime m p q) :
    n < m ∨ (n = m ∧ (i < p ∨ (i = p ∧ k < q))) := by
  by_contra! hlex
  obtain hnm | rfl := lt_or_eq_of_le hlex.1
  · exact (asymm ht) (quotientTime_lt_of_lex h' h (Or.inl hnm))
  have hpi : p ≤ i := (hlex.2 rfl).1
  obtain hpi | rfl := lt_or_eq_of_le hpi
  · exact (asymm ht) (quotientTime_lt_of_lex h' h (Or.inr ⟨rfl, Or.inl hpi⟩))
  have hqk : q ≤ k := (hlex.2 rfl).2 rfl
  obtain hqk | rfl := lt_or_eq_of_le hqk
  · exact (asymm ht) (quotientTime_lt_of_lex h' h (Or.inr ⟨rfl, Or.inr ⟨rfl, hqk⟩⟩))
  exact lt_irrefl _ ht

theorem quotientIndex_lt_of_time_lt (c : Construction r X) {n i k m p q : ℕ}
    (h : Scheduled n i k) (h' : Scheduled m p q)
    (ht : quotientTime n i k < quotientTime m p q) :
    c.idx n i k < c.idx m p q :=
  c.ordered n i k m p q h h' (quotientTime_lex_of_lt h h' ht)

theorem quotientTime_lt_of_index_lt (c : Construction r X) {n i k m p q : ℕ}
    (h : Scheduled n i k) (h' : Scheduled m p q)
    (hidx : c.idx n i k < c.idx m p q) :
    quotientTime n i k < quotientTime m p q := by
  apply quotientTime_lt_of_lex h h'
  by_contra! hlex
  obtain hnm | rfl := lt_or_eq_of_le hlex.1
  · exact (asymm hidx) (c.ordered _ _ _ _ _ _ h' h (Or.inl hnm))
  obtain hpi | rfl := lt_or_eq_of_le (hlex.2 rfl).1
  · exact (asymm hidx) (c.ordered _ _ _ _ _ _ h' h (Or.inr ⟨rfl, Or.inl hpi⟩))
  obtain hqk | rfl := lt_or_eq_of_le ((hlex.2 rfl).2 rfl)
  · exact (asymm hidx) (c.ordered _ _ _ _ _ _ h' h (Or.inr ⟨rfl, Or.inr ⟨rfl, hqk⟩⟩))
  exact lt_irrefl _ hidx

theorem quotientIndex_lt_before_firstFrom (c : Construction r X) {j n i k m p q : ℕ}
    (h : c.firstFrom j n i k) (h' : Scheduled m p q)
    (ht : quotientTime m p q < quotientTime n i k) : c.idx m p q < j := by
  by_contra! hj
  exact (not_le_of_gt (quotientIndex_lt_of_time_lt c h' h.1 ht)) (h.2.2 m p q h' hj)

end ScalarPlusNuclear.Proofs

end

-- MainReduction
noncomputable section

open TopologicalSpace

namespace ScalarPlusNuclear.Proofs

theorem construction_infiniteDimensional {r : ACRun} {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (c : Construction r X) :
    ¬ FiniteDimensional ℝ X := by
  intro h
  let n := Module.finrank ℝ X + 1
  have hnorm (x : Hilb ℝ (2 * n)) : ‖c.J n x‖ = ‖x‖ := by
    simpa using c.hilbertSum n (Nat.succ_pos _) 0 (c.E n).zero_mem x
  let J : Hilb ℝ (2 * n) →ₗᵢ[ℝ] X :=
    { toLinearMap := (c.J n).toLinearMap
      norm_map' := hnorm }
  have hdim := LinearMap.finrank_le_finrank_of_injective J.injective
  rw [finrank_euclideanSpace_fin] at hdim
  dsimp [n] at hdim
  omega


end ScalarPlusNuclear.Proofs

end

-- Lifting
noncomputable section

open scoped InnerProductSpace BigOperators

namespace ScalarPlusNuclear.Proofs

theorem meanPair_swap {N : ℕ} (x y : Coordinates N) :
    meanPair x y = meanPair y x := by
  simp only [meanPair, mul_comm]

theorem meanPair_add {N : ℕ} (x y z : Coordinates N) :
    meanPair (x + y) z = meanPair x z + meanPair y z := by
  simp only [meanPair, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]

theorem coord_eq_zero_of_meanPair_eq_zero {N : ℕ} (hN : 0 < N)
    {x : Coordinates N} (hx : meanPair x x = 0) : x = 0 := by
  have hd : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hs : ∑ t, x t * x t = 0 := (div_eq_zero_iff.mp hx).resolve_right hd
  ext t
  have ht := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (x i))
    (Finset.mem_univ t)
  rw [hs] at ht
  simp only [Pi.zero_apply]
  nlinarith [mul_self_nonneg (x t)]

theorem block_orthogonal_V_R {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) {v z : Coordinates b.N} (hv : v ∈ b.V) (hz : z ∈ b.R) :
    meanPair v z = 0 := by
  obtain ⟨w, hw, h, hh, rfl⟩ := Submodule.mem_sup.mp hv
  rw [meanPair_add, hb.2.2.2.2.1 w hw z hz, hb.2.2.2.1 h hh z hz, add_zero]

theorem block_mem_V_of_orthogonal_R {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (x : Coordinates b.N)
    (hx : ∀ z ∈ b.R, meanPair x z = 0) : x ∈ b.V := by
  have hx' : x ∈ b.V ⊔ b.R := by rw [hb.2.1]; exact Submodule.mem_top
  obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.mp hx'
  have h := hx z hz
  rw [meanPair_add, block_orthogonal_V_R b hb hv hz, zero_add] at h
  simpa only [coord_eq_zero_of_meanPair_eq_zero b.positive h, add_zero] using hv

theorem coord_sum_single {N : ℕ} (x : Coordinates N) :
    (∑ i : Fin N, x i • (Pi.single i 1 : Coordinates N)) = x := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem meanPair_representation {N : ℕ} (hN : 0 < N)
    (g : Coordinates N →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ y, |g y| ≤ C * meanL1 y) :
    ∃ z : Coordinates N, ‖z‖ ≤ C ∧ ∀ y, g y = meanPair y z := by
  let z : Coordinates N := fun i => (N : ℝ) * g (Pi.single i 1)
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨z, (pi_norm_le_iff_of_nonneg hC).2 fun i => ?_, fun y => ?_⟩
  · have h1 : meanL1 (Pi.single i (1 : ℝ) : Coordinates N) = 1 / N := by
      rw [meanL1, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    have h := hg (Pi.single i 1)
    rw [h1] at h
    change ‖(N : ℝ) * g (Pi.single i 1)‖ ≤ C
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hN']
    calc
      _ ≤ (N : ℝ) * (C * (1 / N)) := mul_le_mul_of_nonneg_left h hN'.le
      _ = C := by field_simp
  · have h := congrArg g (coord_sum_single y)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    rw [← h, meanPair]
    simp only [z, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    field_simp

theorem exists_block_adjoint_preimage {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (hκ : 0 < κ) (x : Hilb ℝ d) :
    ∃ z : b.V, b.adjoint z.val = x ∧ ‖z‖ ≤ ‖x‖ / κ := by
  let L : b.S →ₗ[ℝ] ℝ :=
    ((innerSL ℝ x).toLinearMap.comp (blockAdjointLinear b)).comp b.S.subtype
  let C := ‖x‖ / κ
  have hC : 0 ≤ C := div_nonneg (norm_nonneg _) hκ.le
  let μ := meanL1Seminorm b.N
  let p := Seminorm.of (fun y => C * μ y)
    (fun y z => (mul_le_mul_of_nonneg_left (map_add_le_add μ y z) hC).trans_eq (mul_add _ _ _))
    (fun a y => by rw [map_smul_eq_mul]; ring)
  have hL (y : b.S) : L y ≤ p y.val := by
    have hbound : ‖b.adjoint y.val‖ ≤ meanL1 y.val / κ := by
      have H := hb.2.2.2.2.2 y.val (Or.inr y.prop)
      exact (adjoint_le_sqrt_meanPair b hb _).trans
        ((le_div_iff₀ hκ).2 (by rwa [mul_comm]))
    change ⟪x, b.adjoint y.val⟫_ℝ ≤ C * meanL1 y.val
    calc
      _ ≤ ‖x‖ * ‖b.adjoint y.val‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (meanL1 y.val / κ) := mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
      _ = _ := by unfold C; ring
  obtain ⟨g, hg, hgn⟩ := Module.Dual.exists_extension_of_le_seminorm_real b.S L hL
  obtain ⟨z, hzn, hzrepr⟩ := meanPair_representation b.positive g hC hgn
  have hgS (y : Coordinates b.N) (hy : y ∈ b.S) :
      meanPair y z = ⟪x, b.adjoint y⟫_ℝ := (hzrepr y).symm.trans (hg ⟨y,hy⟩)
  have hzV : z ∈ b.V := by
    apply block_mem_V_of_orthogonal_R b hb
    intro u hu
    have huS : u ∈ b.S := (show b.R ≤ b.S from le_sup_right) hu
    have hOrth := hb.2.2.2.1 (b.I (b.adjoint u)) (LinearMap.mem_range_self _ _) u hu
    have hzero : b.adjoint u = 0 := by
      rw [← inner_adjoint, real_inner_self_eq_norm_sq] at hOrth
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hOrth)
    rw [meanPair_swap, hgS u huS, hzero, inner_zero_right]
  refine ⟨⟨z,hzV⟩, ?_, hzn⟩
  have hh (h : Hilb ℝ d) : ⟪h, b.adjoint z⟫_ℝ = ⟪h, x⟫_ℝ := by
    have hH : b.I h ∈ b.S := (show b.H ≤ b.S from le_sup_left)
      (LinearMap.mem_range_self _ _)
    rw [inner_adjoint, hgS (b.I h) hH, block_adjoint_is_leftInverse b hb, real_inner_comm]
  apply ext_inner_left ℝ
  exact hh

theorem hilbert_block_lift {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (hκ : 0 < κ) {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (F : H →L[ℝ] Hilb ℝ d) (hF : CoordinateBound F) :
    ∃ Z : H →L[ℝ] b.V, (∀ x, b.adjoint (Z x).val = F x) ∧ ‖Z‖ ≤ κ⁻¹ := by
  let e := stdOrthonormalBasis ℝ H
  choose z hzadj hzn using fun i => exists_block_adjoint_preimage b hb hκ (F (e i))
  let G := e.toBasis.constr ℝ z
  have hGe (i : Fin (Module.finrank ℝ H)) : G (e i) = z i :=
    e.toBasis.constr_basis ℝ z i
  have hformula (x : H) : G x = ∑ i, e.repr x i • z i := by
    have h := congrArg G (e.sum_repr x)
    simpa only [map_sum, map_smul, hGe] using h.symm
  have hFsum : (∑ i, ‖F (e i)‖ ^ 2) ≤ 1 := by
    have hnorm (x : Hilb ℝ d) : ‖x‖ ^ 2 = ∑ a, x a ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x
    simp only [hnorm]
    rw [Finset.sum_comm]
    have hn (a : Fin d) : (∑ i, F (e i) a ^ 2) = ‖(EuclideanSpace.proj a).comp F‖ ^ 2 :=
      (e.norm_dual ((EuclideanSpace.proj a).comp F)).symm
    simpa only [CoordinateBound, hn] using hF
  have hzsum : (∑ i, ‖z i‖ ^ 2) ≤ κ⁻¹ ^ 2 := by
    calc
      (∑ i, ‖z i‖ ^ 2) ≤ ∑ i, (‖F (e i)‖ / κ) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hzn i) 2
      _ ≤ κ⁻¹ ^ 2 := by
        simp only [div_pow, ← Finset.sum_div, inv_pow]
        exact (div_le_div_of_nonneg_right hFsum (sq_nonneg _)).trans_eq (one_div _)
  have hnorm (x : H) : ‖G x‖ ≤ κ⁻¹ * ‖x‖ := by
    rw [hformula]
    have hs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun i => |e.repr x i|) (fun i => ‖z i‖)
    have hfirst : Real.sqrt (∑ i, |e.repr x i| ^ 2) = ‖x‖ := by
      rw [← e.repr.norm_map x, EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs]
    have hsecond := Real.sqrt_le_sqrt hzsum
    rw [Real.sqrt_sq (inv_nonneg.mpr hκ.le)] at hsecond
    calc
      ‖∑ i, e.repr x i • z i‖ ≤ ∑ i, |e.repr x i| * ‖z i‖ := by
        simpa only [norm_smul, Real.norm_eq_abs] using
          norm_sum_le Finset.univ (fun i => e.repr x i • z i)
      _ ≤ ‖x‖ * κ⁻¹ := by
        rw [hfirst] at hs
        exact hs.trans (mul_le_mul_of_nonneg_left hsecond (norm_nonneg x))
      _ = _ := mul_comm _ _
  let Z := G.mkContinuous κ⁻¹ hnorm
  refine ⟨Z, ?_, G.mkContinuous_norm_le (inv_nonneg.mpr hκ.le) hnorm⟩
  have hcomp : (blockAdjointLinear b).comp (b.V.subtype.comp G) = F.toLinearMap := by
    apply e.toBasis.ext
    intro i
    change b.adjoint (G (e i)).val = _
    rw [hGe, hzadj]
    rfl
  exact fun x => LinearMap.congr_fun hcomp x

theorem coordinateBound_comp_contraction {d : ℕ} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : F →L[ℝ] Hilb ℝ d} (hG : CoordinateBound G) {J : E →L[ℝ] F} (hJ : ‖J‖ ≤ 1) :
    CoordinateBound (G.comp J) := by
  refine (Finset.sum_le_sum fun a _ => ?_).trans hG
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← ContinuousLinearMap.comp_assoc]
  exact (((EuclideanSpace.proj a).comp G).opNorm_comp_le J).trans
    (mul_le_of_le_one_right (norm_nonneg _) hJ)

section SplitSum

variable {P Q H V : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A bounded operator obtained by prescribing maps on the two summands of an ℓ₁ sum. -/
theorem assemble_hilbert_sum (i : P →L[ℝ] Q) (j : H →L[ℝ] Q)
    (hnorm : ∀ x h, ‖i x + j h‖ = ‖x‖ + ‖h‖)
    (hsurj : ∀ q, ∃ x h, i x + j h = q)
    (A : P →L[ℝ] V) (Z : H →L[ℝ] V) {B : ℝ} (hA : ‖A‖ ≤ B) (hZ : ‖Z‖ ≤ B) :
    ∃ W : Q →L[ℝ] V, ‖W‖ ≤ B ∧ ∀ x h, W (i x + j h) = A x + Z h := by
  let C := i.toLinearMap.coprod j.toLinearMap
  have hC (x : P) (h : H) : C (x,h) = i x + j h := rfl
  have hinj : Function.Injective C := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    rintro ⟨x,h⟩ hmem
    have hz : i x + j h = 0 := LinearMap.mem_ker.mp hmem
    have hsum := hnorm x h
    rw [hz, norm_zero] at hsum
    change (x,h) ∈ (⊥ : Submodule ℝ (P × H))
    have hx : x = 0 := norm_le_zero_iff.mp
      ((le_add_of_nonneg_right (norm_nonneg h)).trans_eq hsum.symm)
    have hh : h = 0 := norm_le_zero_iff.mp
      ((le_add_of_nonneg_left (norm_nonneg x)).trans_eq hsum.symm)
    simp [hx, hh]
  have hs : Function.Surjective C := by
    intro q
    obtain ⟨x,h,heq⟩ := hsurj q
    exact ⟨(x,h), heq⟩
  let e := LinearEquiv.ofBijective C ⟨hinj,hs⟩
  let W := (A.toLinearMap.coprod Z.toLinearMap).comp e.symm.toLinearMap
  have hW x h : W (i x + j h) = A x + Z h := by
    rw [← hC x h]
    change (A.toLinearMap.coprod Z.toLinearMap) (e.symm (e (x,h))) = _
    rw [e.symm_apply_apply]
    rfl
  have hB : 0 ≤ B := (norm_nonneg _).trans hA
  have hbound q : ‖W q‖ ≤ B * ‖q‖ := by
    obtain ⟨x,h,rfl⟩ := hsurj q
    rw [hW, hnorm, mul_add]
    exact (norm_add_le _ _).trans
      (add_le_add (A.le_of_opNorm_le hA x) (Z.le_of_opNorm_le hZ h))
  exact ⟨W.mkContinuous B hbound, W.mkContinuous_norm_le hB hbound, hW⟩

end SplitSum

section ChainLift

variable {d : ℕ} {b : ACBlock d} {κ : ℝ} {P Q H : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
private theorem lift_on_sum_of_components
    (i : P →L[ℝ] Q) (j : H →L[ℝ] Q) (hnorm : ∀ x h, ‖i x + j h‖ = ‖x‖ + ‖h‖)
    (hsurj : ∀ q, ∃ x h, i x + j h = q)
    (F : Q →L[ℝ] Hilb ℝ d) (A : P →L[ℝ] b.V) (Z : H →L[ℝ] b.V)
    (hA : ∀ x, b.adjoint (A x).val = F (i x))
    (hZ : ∀ h, b.adjoint (Z h).val = F (j h))
    {B : ℝ} (hAnorm : ‖A‖ ≤ B) (hZnorm : ‖Z‖ ≤ B) :
    ∃ W : Q →L[ℝ] b.V, ‖W‖ ≤ B ∧
      (∀ q, b.adjoint (W q).val = F q) ∧ ∀ x h, W (i x + j h) = A x + Z h := by
  obtain ⟨W, hWnorm, hW⟩ := assemble_hilbert_sum i j hnorm hsurj A Z hAnorm hZnorm
  refine ⟨W, hWnorm, ?_, hW⟩
  intro q
  obtain ⟨x,h,rfl⟩ := hsurj q
  rw [hW, map_add]
  change blockAdjointLinear b ((A x).val + (Z h).val) = _
  rw [map_add]
  exact congrArg₂ (· + ·) (hA x) (hZ h)

theorem extend_hilbert_sum_lift (hb : b.admissible κ) (hκ : 0 < κ)
    (i : P →L[ℝ] Q) (j : H →L[ℝ] Q) (hnorm : ∀ x h, ‖i x + j h‖ = ‖x‖ + ‖h‖)
    (hsurj : ∀ q, ∃ x h, i x + j h = q)
    (F : Q →L[ℝ] Hilb ℝ d) (hF : CoordinateBound F) (A : P →L[ℝ] b.V)
    (hA : ∀ x, b.adjoint (A x).val = F (i x))
    {B : ℝ} (hAnorm : ‖A‖ ≤ B) (hB : κ⁻¹ ≤ B) :
    ∃ W : Q →L[ℝ] b.V, ‖W‖ ≤ B ∧
      (∀ q, b.adjoint (W q).val = F q) ∧ ∀ x, W (i x) = A x := by
  have hJ : ‖j‖ ≤ 1 := j.opNorm_le_bound zero_le_one fun h => by
    simpa using (hnorm 0 h).le
  obtain ⟨Z, hZ, hZnorm⟩ := hilbert_block_lift b hb hκ (F.comp j)
    (coordinateBound_comp_contraction hF hJ)
  obtain ⟨W, hW, hWadj, heq⟩ := lift_on_sum_of_components i j hnorm hsurj F A Z hA hZ
    hAnorm (hZnorm.trans hB)
  exact ⟨W, hW, hWadj, fun x => by simpa using heq x 0⟩

/-- The lift on a Hilbert addition can be chosen to vanish on one prescribed graph. -/
theorem extend_graph_hilbert_sum_lift (hb : b.admissible κ) (hκ : 0 < κ)
    (i : P →L[ℝ] Q) (j : H →L[ℝ] Q) (hnorm : ∀ x h, ‖i x + j h‖ = ‖x‖ + ‖h‖)
    (hsurj : ∀ q, ∃ x h, i x + j h = q)
    (F : Q →L[ℝ] Hilb ℝ d) (hF : CoordinateBound F) (A : P →L[ℝ] b.V)
    (hA : ∀ x, b.adjoint (A x).val = F (i x))
    (L : Hilb ℝ d →L[ℝ] P) (hL : ‖L‖ ≤ 1)
    (U : Hilb ℝ d →L[ℝ] H) (hU : ∀ h, ‖U h‖ = ‖h‖)
    (hkill : ∀ h, F (i (L h) + j (U h)) = 0)
    {B : ℝ} (hAnorm : ‖A‖ ≤ B) :
    ∃ W : Q →L[ℝ] b.V, ‖W‖ ≤ B + κ⁻¹ ∧
      (∀ q, b.adjoint (W q).val = F q) ∧
      (∀ x, W (i x) = A x) ∧ ∀ h, W (i (L h) + j (U h)) = 0 := by
  have hJ : ‖j‖ ≤ 1 := j.opNorm_le_bound zero_le_one fun h => by
    simpa using (hnorm 0 h).le
  have hinj : Function.Injective U := ((AddMonoidHomClass.isometry_iff_norm U).mpr hU).injective
  let R := LinearMap.range U.toLinearMap
  let O := Rᗮ
  let e := LinearEquiv.ofInjective U.toLinearMap hinj
  have he (x : R) : U (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  have henorm (x : R) : ‖e.symm x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul, ← hU, he]
    rfl
  let π := (e.symm.toLinearMap.mkContinuous 1 henorm).comp R.orthogonalProjectionOnto
  let πo := O.orthogonalProjectionOnto
  have hπ (h : H) : U (π h) = R.starProjection h := he (R.orthogonalProjectionOnto h)
  have hπnorm : ‖π‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      R.orthogonalProjectionOnto_norm_le (norm_nonneg R.orthogonalProjectionOnto) zero_le_one).trans_eq (one_mul _)
  have hπ_left (h : Hilb ℝ d) : π (U h) = h := by
    apply hinj
    rw [hπ]
    exact R.starProjection_eq_self_iff.mpr ⟨h,rfl⟩
  have hπo_zero (h : Hilb ℝ d) : πo (U h) = 0 :=
    R.orthogonalProjectionOnto_orthogonal_apply_eq_zero ⟨h,rfl⟩
  have hdecomp (h : H) : U (π h) + (πo h).val = h := by
    rw [hπ]
    exact R.starProjection_add_starProjection_orthogonal h
  have hsub : ‖O.subtypeL‖ ≤ 1 := O.subtypeL.opNorm_le_bound zero_le_one (fun _ => by simp)
  obtain ⟨Z, hZ, hZnorm⟩ := hilbert_block_lift b hb hκ ((F.comp j).comp O.subtypeL)
    (coordinateBound_comp_contraction (coordinateBound_comp_contraction hF hJ) hsub)
  let W₀ := -(A.comp (L.comp π)) + Z.comp πo
  have hW₀ (h : H) : b.adjoint (W₀ h).val = F (j h) := by
    change ((blockAdjointLinear b).comp b.V.subtype) (-(A (L (π h))) + Z (πo h)) = _
    rw [map_add, map_neg]
    change -b.adjoint (A (L (π h))).val + b.adjoint (Z (πo h)).val = _
    rw [hA, hZ]
    have ht := hkill (π h)
    rw [map_add] at ht
    change -F (i (L (π h))) + F (j (πo h).val) = _
    rw [← eq_neg_of_add_eq_zero_right ht, ← map_add, ← map_add, hdecomp]
  have hW₀norm : ‖W₀‖ ≤ B + κ⁻¹ := by
    have hh : ‖L.comp π‖ ≤ 1 :=
      (L.opNorm_comp_le π).trans
        ((mul_le_mul hL hπnorm (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    unfold W₀
    refine (norm_add_le (-(A.comp (L.comp π))) (Z.comp πo)).trans ?_
    rw [norm_neg (A.comp (L.comp π))]
    exact add_le_add (((A.opNorm_comp_le (L.comp π)).trans
      (mul_le_of_le_one_right (norm_nonneg _) hh)).trans hAnorm)
      (((Z.opNorm_comp_le πo).trans
        (mul_le_of_le_one_right (norm_nonneg _) O.orthogonalProjectionOnto_norm_le)).trans hZnorm)
  obtain ⟨W, hW, hWadj, heq⟩ := lift_on_sum_of_components i j hnorm hsurj F A W₀ hA hW₀
    (hAnorm.trans (le_add_of_nonneg_right (inv_nonneg.mpr hκ.le))) hW₀norm
  refine ⟨W, hW, hWadj, fun x => by simpa using heq x 0, fun h => ?_⟩
  rw [heq]
  change A (L h) + (-A (L (π (U h))) + Z (πo (U h))) = 0
  simp only [hπ_left, hπo_zero, map_zero, add_zero, add_neg_cancel]
end ChainLift

end ScalarPlusNuclear.Proofs

end

-- QuotientOperator
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Descend a bounded linear formula through the sum map to its range. -/
theorem assemble_operator_on_sum {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    {P Q : Submodule ℝ X} (C : Z →ₗ[ℝ] X) (hQ : Q = P ⊔ LinearMap.range C)
    (f : P →ₗ[ℝ] Y) (p : Z →ₗ[ℝ] Y) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (x : P) z, ‖f x + p z‖ ≤ B * ‖x.val + C z‖) :
    ∃ F : Q →L[ℝ] Y, ‖F‖ ≤ B ∧
      ∀ (x : P) z (hxz : x.val + C z ∈ Q), F ⟨x.val + C z,hxz⟩ = f x + p z := by
  let S : P × Z →ₗ[ℝ] X := P.subtype.coprod C
  have hmem (xz : P × Z) : S xz ∈ Q := by
    rw [hQ, Submodule.mem_sup]
    exact ⟨xz.1.val, xz.1.prop, C xz.2, ⟨xz.2,rfl⟩, rfl⟩
  let L := S.codRestrict Q hmem
  have hsurj : Function.Surjective L := by
    intro y
    have hy : y.val ∈ P ⊔ LinearMap.range C := hQ.le y.prop
    rw [Submodule.mem_sup] at hy
    rcases hy with ⟨x, hx, _, ⟨z,rfl⟩, heq⟩
    exact ⟨(⟨x,hx⟩,z), Subtype.ext heq⟩
  let G := f.coprod p
  have hG (xz : P × Z) : ‖G xz‖ ≤ B * ‖L xz‖ := hbound xz.1 xz.2
  have hker : LinearMap.ker L ≤ LinearMap.ker G := by
    intro x hx
    have hk := hG x
    rw [LinearMap.mem_ker.mp hx, norm_zero, mul_zero] at hk
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp hk)
  let K := (LinearMap.ker L).liftQ G hker
  let M := K.comp (L.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hM (xz : P × Z) : M (L xz) = G xz := by simp [M, K]
  have hMbound (y : Q) : ‖M y‖ ≤ B * ‖y‖ := by
    obtain ⟨xz,rfl⟩ := hsurj y
    simpa only [hM] using hG xz
  exact ⟨M.mkContinuous B hMbound, M.mkContinuous_norm_le hB hMbound,
    fun x z _ => hM (x,z)⟩

/-- Glue bounded pieces across the normalized quotient relation. -/
theorem glue_quotient_operator {d : ℕ} {b : ACBlock d} {η : ℝ}
    {P Q : Submodule ℝ X} {D : Hilb ℝ d →L[ℝ] X}
    (C : Coordinates b.N →ₗ[ℝ] X) (hQ : Q = P ⊔ LinearMap.range C)
    (hD : ∀ h, D h ∈ P) (hC : ∀ v ∈ b.V, C v = η • D (b.adjoint v))
    (hn : ∀ x ∈ P, ∀ y, ‖x + C y‖ =
      ⨅ v : b.V, ‖x - η • D (b.adjoint v.val)‖ + meanL1 (y + v.val))
    (A : P →L[ℝ] Y) (p : Coordinates b.N →ₗ[ℝ] Y) {B : ℝ}
    (hA : ‖A‖ ≤ B) (hp : ∀ y, ‖p y‖ ≤ B * meanL1 y)
    (hglue : ∀ (v : b.V) (hv : C v.val ∈ P), p v.val = A ⟨C v.val,hv⟩) :
    ∃ F : Q →L[ℝ] Y, ‖F‖ ≤ B ∧
      ∀ (x : P) y (hxy : x.val + C y ∈ Q), F ⟨x.val + C y,hxy⟩ = A x + p y := by
  have hB := (norm_nonneg A).trans hA
  refine assemble_operator_on_sum C hQ A.toLinearMap p hB fun x y => ?_
  change ‖A x + p y‖ ≤ _
  rcases hB.eq_or_lt with hz | hpos
  · have h0 : ‖A x‖ ≤ 0 := by simpa only [← hz, zero_mul] using A.le_of_opNorm_le hA x
    have h1 : ‖p y‖ ≤ 0 := by simpa only [← hz, zero_mul] using hp y
    rw [← hz, zero_mul]
    exact (norm_add_le _ _).trans (by linarith)
  rw [mul_comm B]
  apply (div_le_iff₀ hpos).1
  rw [hn x.val x.prop]
  apply le_ciInf
  intro v
  have hv : C v.val ∈ P := by rw [hC _ v.prop]; exact P.smul_mem _ (hD _)
  rw [← hC _ v.prop]
  apply (div_le_iff₀ hpos).2
  let w : P := ⟨C v.val,hv⟩
  have hsum : A x + p y = A (x - w) + p (y + v.val) := by
    rw [map_sub, map_add, hglue v hv]
    change A x + _ = A x - A w + (_ + A w)
    abel
  rw [hsum, mul_comm _ B, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (A.le_of_opNorm_le hA (x - w)) (hp _))

end ScalarPlusNuclear.Proofs

end

-- QuotientLifting
noncomputable section

open scoped InnerProductSpace BigOperators

namespace ScalarPlusNuclear.Proofs

def meanPairLeft {N : ℕ} (y : Coordinates N) : Coordinates N →ₗ[ℝ] ℝ where
  toFun := fun x => meanPair x y
  map_add' x z := meanPair_add x z y
  map_smul' a x := by
    simp only [meanPair, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, mul_div_assoc]

theorem meanL1_single_one {N : ℕ} (i : Fin N) :
    meanL1 (Pi.single i (1 : ℝ) : Coordinates N) = 1 / N := by
  simp [meanL1, Pi.single_apply, apply_ite abs]

theorem abs_meanPair_le {N : ℕ} (x y : Coordinates N) :
    |meanPair x y| ≤ meanL1 x * ‖y‖ := by
  unfold meanPair meanL1
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ)), div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i) (abs_nonneg _)

theorem eq_of_meanPair_eq {N : ℕ} (hN : 0 < N) {x z : Coordinates N}
    (h : ∀ y, meanPair y x = meanPair y z) : x = z := by
  apply sub_eq_zero.mp
  apply coord_eq_zero_of_meanPair_eq_zero hN
  have hs := h (x - z)
  rw [meanPair_swap, show meanPair (x - z) (x - z) =
    meanPairLeft (x - z) (x - z) from rfl, map_sub]
  change meanPair x (x - z) - meanPair z (x - z) = _
  rw [meanPair_swap x (x - z), meanPair_swap z (x - z), hs, sub_self]

theorem block_mem_R_of_orthogonal_V {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (x : Coordinates b.N)
    (hx : ∀ v ∈ b.V, meanPair v x = 0) : x ∈ b.R := by
  have hx' : x ∈ b.V ⊔ b.R := by rw [hb.2.1]; exact Submodule.mem_top
  obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.mp hx'
  have h := hx v hv
  rw [meanPair_swap v (v + z), meanPair_add, meanPair_swap z v,
    block_orthogonal_V_R b hb hv hz, add_zero] at h
  simpa only [coord_eq_zero_of_meanPair_eq_zero b.positive h, zero_add] using hz

def meanPairTranspose {M N : ℕ} (A : Coordinates M →ₗ[ℝ] Coordinates N) :
    Coordinates N →ₗ[ℝ] Coordinates M :=
  LinearMap.pi fun i => (M : ℝ) • meanPairLeft (A (Pi.single i 1))

theorem meanPairTranspose_pairing {M N : ℕ} (hM : 0 < M)
    (A : Coordinates M →ₗ[ℝ] Coordinates N) (x : Coordinates M) (y : Coordinates N) :
    meanPair x (meanPairTranspose A y) = meanPair (A x) y := by
  let Λ := (meanPairLeft y).comp A
  have h := congrArg Λ (coord_sum_single x)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  change (∑ i, x i * meanPair (A (Pi.single i 1)) y) = meanPair (A x) y at h
  rw [← h, meanPair, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  change x i * ((M : ℝ) * meanPair y (A (Pi.single i 1))) / M = _
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [meanPair_swap y]
  field_simp

theorem meanPairTranspose_bound {M N : ℕ} (hM : 0 < M)
    (A : Coordinates M →ₗ[ℝ] Coordinates N) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ x, ‖A x‖ ≤ C * meanL1 x) (y : Coordinates N) :
    ‖meanPairTranspose A y‖ ≤ C * meanL1 y := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (meanL1_nonneg y))).2
  intro i
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  change |(M : ℝ) * meanPair y (A (Pi.single i 1))| ≤ _
  rw [abs_mul, abs_of_pos hM']
  calc
    _ ≤ (M : ℝ) * (meanL1 y * ‖A (Pi.single i 1)‖) :=
      mul_le_mul_of_nonneg_left (abs_meanPair_le _ _) hM'.le
    _ ≤ (M : ℝ) * (meanL1 y * (C * (1 / (M : ℝ)))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (meanL1_nonneg _)) hM'.le
      simpa only [meanL1_single_one] using hA (Pi.single i 1)
    _ = _ := by field_simp

theorem block_adjoint_zero_on_R {d : ℕ} (b : ACBlock d) {κ : ℝ} (hb : b.admissible κ)
    {x : Coordinates b.N} (hx : x ∈ b.R) : b.adjoint x = 0 := by
  have h := hb.2.2.2.1 (b.I (b.adjoint x)) (LinearMap.mem_range_self _ _) x hx
  rw [← inner_adjoint, real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

theorem meanPair_S_V_eq_inner_adjoint {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) {y z : Coordinates b.N} (hy : y ∈ b.S) (hz : z ∈ b.V) :
    meanPair y z = ⟪b.adjoint y, b.adjoint z⟫_ℝ := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨h,rfl⟩ := hu
  have hA : b.adjoint (b.I h + v) = h := by
    change blockAdjointLinear b (b.I h + v) = h
    rw [map_add]
    change b.adjoint (b.I h) + b.adjoint v = h
    rw [block_adjoint_is_leftInverse b hb, block_adjoint_zero_on_R b hb hv, add_zero]
  rw [hA, meanPair_add, meanPair_swap v z, block_orthogonal_V_R b hb hz hv,
    add_zero, inner_adjoint]

private theorem transpose_inner_map {d N : ℕ} (b : ACBlock d) (T : Coordinates N →ₗ[ℝ] Hilb ℝ d)
    (hN : 0 < N) (hT : ∀ x, ‖T x‖ ≤ meanL1 x) {κ : ℝ} (hκ : 0 < κ)
    (hb : b.admissible κ) :
    ∃ p : b.S →ₗ[ℝ] Coordinates N,
      (∀ y x, meanPair x (p y) = ⟪b.adjoint y.val, T x⟫_ℝ) ∧
      ∀ y, ‖p y‖ ≤ κ⁻¹ * meanL1 y.val := by
  let P := LinearMap.pi fun i : Fin N =>
    (N : ℝ) • (innerSL ℝ (T (Pi.single i 1))).toLinearMap
  let p := P.comp ((blockAdjointLinear b).comp b.S.subtype)
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨p, ?_, ?_⟩
  · intro y x
    let Λ := (innerSL ℝ (b.adjoint y.val)).toLinearMap.comp T
    have h := congrArg Λ (coord_sum_single x)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    change (∑ i, x i * ⟪b.adjoint y.val, T (Pi.single i 1)⟫_ℝ) =
      ⟪b.adjoint y.val, T x⟫_ℝ at h
    rw [← h, meanPair, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    change x i * ((N : ℝ) * ⟪T (Pi.single i 1), b.adjoint y.val⟫_ℝ) / N = _
    rw [real_inner_comm (T (Pi.single i 1))]
    field_simp
  · intro y
    have hy : ‖b.adjoint y.val‖ ≤ κ⁻¹ * meanL1 y.val := by
      rw [← div_eq_inv_mul]
      apply (adjoint_le_sqrt_meanPair b hb y.val).trans
      apply (le_div_iff₀ hκ).2
      rw [mul_comm]
      exact hb.2.2.2.2.2 _ (Or.inr y.prop)
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (inv_nonneg.mpr hκ.le)
      (meanL1_nonneg _))).2 fun i => ?_
    change |(N : ℝ) * ⟪T (Pi.single i 1), b.adjoint y.val⟫_ℝ| ≤ _
    rw [abs_mul, abs_of_pos hN']
    calc
      _ ≤ (N : ℝ) * (‖T (Pi.single i 1)‖ * ‖b.adjoint y.val‖) := by
        apply mul_le_mul_of_nonneg_left _ hN'.le
        simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (T (Pi.single i 1)) (b.adjoint y.val)
      _ ≤ (N : ℝ) * ((1 / (N : ℝ)) * ‖b.adjoint y.val‖) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hN'.le
        simpa only [meanL1_single_one] using hT (Pi.single i 1)
      _ = ‖b.adjoint y.val‖ := by field_simp
      _ ≤ _ := hy

private theorem extend_to_coordinates {d N : ℕ} (b : ACBlock d) (A : b.V →ₗ[ℝ] Coordinates N)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ x, ‖A x‖ ≤ C * meanL1 x.val) :
    ∃ Z : Coordinates b.N →ₗ[ℝ] Coordinates N,
      (∀ x : b.V, Z x.val = A x) ∧ ∀ y, ‖Z y‖ ≤ C * meanL1 y := by
  let μ := meanL1Seminorm b.N
  let s := Seminorm.of (fun y => C * μ y)
    (fun y z => (mul_le_mul_of_nonneg_left (map_add_le_add μ y z) hC).trans_eq (mul_add _ _ _))
    (fun a y => by rw [map_smul_eq_mul]; ring)
  have ext (t : Fin N) : ∃ z : Coordinates b.N →ₗ[ℝ] ℝ,
      (∀ x : b.V, z x.val = A x t) ∧ ∀ y, |z y| ≤ C * meanL1 y := by
    apply Module.Dual.exists_extension_of_le_seminorm_real b.V ((LinearMap.proj t).comp A)
      (p := s)
    intro x
    change A x t ≤ C * meanL1 x.val
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (A x) t).trans (hA x)
  choose z hz hz' using ext
  refine ⟨LinearMap.pi z, fun x => funext fun t => hz t x, fun y => ?_⟩
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg hC (meanL1_nonneg y))).2 fun t => hz' t y

/-- Lift the prescribed coordinates on an earlier quotient while respecting its old values. -/
theorem earlier_quotient_coordinate_lift {d e : ℕ} (b : ACBlock d) (c : ACBlock e)
    {κ M a B : ℝ} (hb : b.admissible κ) (hc : c.admissible κ) (hκ : 0 < κ)
    (ha : 0 ≤ a) (hM : 0 ≤ M) (hB : a + M * (κ⁻¹ + a) ≤ B)
    (hext : ACBlock.extension c.S b.R M) (A : b.V →ₗ[ℝ] c.V)
    (hA : ∀ v, ‖A v‖ ≤ a * meanL1 v.val)
    (T : Coordinates b.N →ₗ[ℝ] Hilb ℝ e) (hT : ∀ z, ‖T z‖ ≤ meanL1 z)
    (hcompat : ∀ v : b.V, c.adjoint (A v).val = T v.val) :
    ∃ Z : Coordinates b.N →ₗ[ℝ] c.V,
      (∀ v : b.V, Z v.val = A v) ∧
      (∀ x, c.adjoint (Z x).val = T x) ∧ ∀ x, ‖Z x‖ ≤ B * meanL1 x := by
  obtain ⟨p, hp, hpnorm⟩ := transpose_inner_map c T b.positive hT hκ hc
  obtain ⟨Z₀, hZ₀, hZ₀norm⟩ := extend_to_coordinates b (c.V.subtype.comp A) ha hA
  let p₀ := meanPairTranspose Z₀
  have hp₀ (y : Coordinates c.N) (v : b.V) : meanPair v.val (p₀ y) = meanPair y (A v).val := by
    rw [meanPairTranspose_pairing b.positive Z₀, hZ₀]
    exact meanPair_swap _ _
  have hp₀norm := meanPairTranspose_bound b.positive Z₀ ha hZ₀norm
  let diff : c.S →ₗ[ℝ] Coordinates b.N := p - p₀.comp c.S.subtype
  have hdiff (y : c.S) : diff y ∈ b.R := by
    apply block_mem_R_of_orthogonal_V b hb
    intro v hv
    let w : b.V := ⟨v,hv⟩
    rw [meanPair_swap v]
    change meanPairLeft v (p y - p₀ y.val) = 0
    rw [map_sub]
    change meanPair (p y) v - meanPair (p₀ y.val) v = 0
    rw [meanPair_swap (p y), meanPair_swap (p₀ y.val)]
    rw [hp, hp₀ y.val w, meanPair_S_V_eq_inner_adjoint c hc y.prop (A w).prop]
    rw [hcompat w]
    exact sub_self _
  let dR := diff.codRestrict b.R hdiff
  have hdRnorm (y : c.S) : ‖dR y‖ ≤ (κ⁻¹ + a) * meanL1 y.val := by
    change ‖p y - p₀ y.val‖ ≤ _
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hpnorm y) (hp₀norm y.val))
  obtain ⟨p₁, hp₁, hp₁norm⟩ := hext dR (κ⁻¹ + a)
    (add_nonneg (inv_nonneg.mpr hκ.le) ha) hdRnorm
  let pAll := p₀ + b.R.subtype.comp p₁
  have hAllS (y : c.S) : pAll y.val = p y := by
    have h₁ := congrArg Subtype.val (hp₁ y)
    change (p₁ y.val).val = p y - p₀ y.val at h₁
    change p₀ y.val + (p₁ y.val).val = p y
    rw [h₁]
    abel
  have hAllB (y : Coordinates c.N) : ‖pAll y‖ ≤ B * meanL1 y := by
    change ‖p₀ y + (p₁ y).val‖ ≤ _
    calc
      _ ≤ a * meanL1 y + M * (κ⁻¹ + a) * meanL1 y :=
        (norm_add_le _ _).trans (add_le_add (hp₀norm y) (hp₁norm y))
      _ ≤ B * meanL1 y := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right hB (meanL1_nonneg _)
  have B_nonneg : 0 ≤ B :=
    (add_nonneg ha (mul_nonneg hM (add_nonneg (inv_nonneg.mpr hκ.le) ha))).trans hB
  let Zraw := meanPairTranspose pAll
  have hZpair (x : Coordinates b.N) (y : Coordinates c.N) :
      meanPair y (Zraw x) = meanPair x (pAll y) :=
    (meanPairTranspose_pairing c.positive pAll y x).trans (meanPair_swap _ _)
  have hZmem (x : Coordinates b.N) : Zraw x ∈ c.V := by
    apply block_mem_V_of_orthogonal_R c hc
    intro y hy
    have hyS : y ∈ c.S := (show c.R ≤ c.S from le_sup_right) hy
    rw [meanPair_swap, hZpair, hAllS ⟨y,hyS⟩, hp,
      block_adjoint_zero_on_R c hc hy, inner_zero_left]
  let Z := Zraw.codRestrict c.V hZmem
  refine ⟨Z, ?_, ?_, meanPairTranspose_bound c.positive pAll B_nonneg hAllB⟩
  · intro v
    apply Subtype.ext
    apply eq_of_meanPair_eq c.positive
    intro y
    rw [show (Z v.val).val = Zraw v.val from rfl, hZpair]
    rw [meanPair_swap v.val]
    change meanPairLeft v.val (p₀ y + (p₁ y).val) = _
    rw [map_add]
    change meanPair (p₀ y) v.val + meanPair (p₁ y).val v.val = _
    rw [meanPair_swap (p₀ y), meanPair_swap (p₁ y).val]
    rw [hp₀, block_orthogonal_V_R b hb v.prop (p₁ y).prop, add_zero]
  · intro x
    apply ext_inner_left ℝ
    intro y
    have hyS : c.I y ∈ c.S := (show c.H ≤ c.S from le_sup_left)
      (LinearMap.mem_range_self _ _)
    rw [inner_adjoint, show (Z x).val = Zraw x from rfl, hZpair,
      hAllS ⟨c.I y,hyS⟩, hp, block_adjoint_is_leftInverse c hc]

theorem opNorm_le_one_of_coordinateBound {d : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E →L[ℝ] Hilb ℝ d} (hF : CoordinateBound F) :
    ‖F‖ ≤ 1 := by
  apply F.opNorm_le_bound zero_le_one
  intro x
  rw [one_mul, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, ?_⟩
  calc
    (∑ i, ‖F x i‖ ^ 2) ≤ ∑ i : Fin d, (‖(EuclideanSpace.proj i).comp F‖ * ‖x‖) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (((EuclideanSpace.proj i).comp F).le_opNorm x) 2
    _ = (∑ i : Fin d, ‖(EuclideanSpace.proj i).comp F‖ ^ 2) * ‖x‖ ^ 2 := by
      simp only [mul_pow, Finset.sum_mul]
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) hF

theorem extend_earlier_quotient_lift {d e : ℕ} (b : ACBlock d) (c : ACBlock e)
    {κ M η B : ℝ} (hb : b.admissible κ) (hc : c.admissible κ) (hκ : 0 < κ)
    (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hsmall : (1 + M) * (2 * η / κ) ≤ 1 / 2) (hB : 2 * M / κ ≤ B)
    (hext : ACBlock.extension c.S b.R M) {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {P Q : Submodule ℝ X}
    {D : Hilb ℝ d →L[ℝ] X} (hstep : QuotientStep η b D P Q)
    (F : Q →L[ℝ] Hilb ℝ e) (hF : CoordinateBound F)
    (A : P →L[ℝ] c.V) (hAnorm : ‖A‖ ≤ B)
    (hA : ∀ (x : P) (hx : x.val ∈ Q), c.adjoint (A x).val = F ⟨x.val,hx⟩) :
    ∃ W : Q →L[ℝ] c.V, ‖W‖ ≤ B ∧
      (∀ q, c.adjoint (W q).val = F q) ∧
      ∀ (x : P) (hx : x.val ∈ Q), W ⟨x.val,hx⟩ = A x := by
  obtain ⟨hDnorm, hD, C, hQ, hC, hn⟩ := hstep
  have hB₀ := (norm_nonneg A).trans hAnorm
  have hCP (v : b.V) : C v.val ∈ P := by rw [hC _ v.prop]; exact P.smul_mem _ (hD _)
  have hCQ (x : Coordinates b.N) : C x ∈ Q :=
    (show LinearMap.range C ≤ Q from le_sup_right.trans hQ.ge) (LinearMap.mem_range_self _ _)
  have hCp : P ≤ Q := le_sup_left.trans hQ.ge
  let Cₚ := (C.comp b.V.subtype).codRestrict P hCP
  let Cq := C.codRestrict Q hCQ
  let A₁ := A.toLinearMap.comp Cₚ
  let T := F.toLinearMap.comp Cq
  let θ := 2 * η / κ
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  let a := θ * B
  have ha : 0 ≤ a := mul_nonneg hθ hB₀
  have haB : a + M * (κ⁻¹ + a) ≤ B := by
    calc
      _ = M / κ + ((1 + M) * θ) * B := by dsimp [a]; ring
      _ ≤ B / 2 + (1 / 2) * B := by
        apply add_le_add _ (mul_le_mul_of_nonneg_right hsmall hB₀)
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
        rw [show M / κ * 2 = 2 * M / κ by ring]
        exact hB
      _ = _ := by ring
  have hA₁ (v : b.V) : ‖A₁ v‖ ≤ a * meanL1 v.val := by
    have hDθ : ‖C v.val‖ ≤ θ * meanL1 v.val := by
      rw [hC _ v.prop, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
      calc
        _ ≤ η * (2 * ‖b.adjoint v.val‖) :=
          mul_le_mul_of_nonneg_left (D.le_of_opNorm_le hDnorm _) hη
        _ ≤ η * (2 * (meanL1 v.val / κ)) := by
          gcongr
          exact adjoint_le_meanL1_div b hb hκ v.prop
        _ = _ := by dsimp [θ]; ring
    exact ((A.le_of_opNorm_le hAnorm (Cₚ v)).trans
      (mul_le_mul_of_nonneg_left hDθ hB₀)).trans_eq (by dsimp [a]; ring)
  have hCnorm (x : Coordinates b.N) : ‖C x‖ ≤ meanL1 x := by
    have h := hn 0 P.zero_mem x
    rw [zero_add] at h
    rw [h]
    have hlow : BddBelow (Set.range (fun v : b.V => ‖(0 : X) - η • D (b.adjoint v.val)‖ +
        meanL1 (x + v.val))) := ⟨0, Set.forall_mem_range.mpr
          (fun _ => add_nonneg (norm_nonneg _) (meanL1_nonneg _))⟩
    have hadj : b.adjoint (0 : Coordinates b.N) = 0 := (blockAdjointLinear b).map_zero
    simpa [hadj] using ciInf_le hlow (0 : b.V)
  have hT (x : Coordinates b.N) : ‖T x‖ ≤ meanL1 x :=
    ((F.le_of_opNorm_le (opNorm_le_one_of_coordinateBound hF) (Cq x)).trans_eq (one_mul _)).trans (hCnorm x)
  have hcompat (v : b.V) : c.adjoint (A₁ v).val = T v.val := hA (Cₚ v) (hCQ v.val)
  obtain ⟨Z, hZold, hZadj, hZnorm⟩ :=
    earlier_quotient_coordinate_lift b c hb hc hκ ha hM haB hext A₁ hA₁ T hT hcompat
  obtain ⟨W, hWnorm, hW⟩ := glue_quotient_operator C hQ hD hC hn A Z hAnorm hZnorm
    (fun v _ => hZold v)
  refine ⟨W, hWnorm, ?_, fun x hx => ?_⟩
  · intro q
    have hq : q.val ∈ P ⊔ LinearMap.range C := hQ.le q.prop
    obtain ⟨x, hx, z, ⟨y,rfl⟩, heq⟩ := Submodule.mem_sup.mp hq
    have hq' : (⟨x + C y, heq.symm ▸ q.prop⟩ : Q) = q := Subtype.ext heq
    rw [← hq', hW ⟨x,hx⟩ y (heq.symm ▸ q.prop)]
    have H : (⟨x + C y, heq.symm ▸ q.prop⟩ : Q) = ⟨x,hCp hx⟩ + Cq y := Subtype.ext rfl
    rw [H, map_add]
    change (blockAdjointLinear c).comp c.V.subtype (A ⟨x,hx⟩ + Z y) = _
    rw [map_add]
    exact congrArg₂ (· + ·) (hA ⟨x,hx⟩ (hCp hx)) (hZadj y)
  · have h0 : x.val + C 0 ∈ Q := by simpa using hx
    have he := hW x 0 h0
    have hh : (⟨x.val + C 0,h0⟩ : Q) = ⟨x.val,hx⟩ := Subtype.ext (by simp)
    simpa [hh] using he

end ScalarPlusNuclear.Proofs

end

-- ConstructionCompletion
noncomputable section

open UniformSpace

namespace ScalarPlusNuclear.Proofs

/-- The normed direct limit and its completion retain every given isometric inclusion. -/
theorem exists_isometric_completion {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (E : ι → Space ℝ)
    (f : ∀ i j, i ≤ j → (E i).carrier →ₗᵢ[ℝ] (E j).carrier)
    [DirectedSystem (fun i => (E i).carrier) (fun i j h => f i j h)] :
    ∃ (X : Space ℝ) (I : ∀ i, (E i).carrier →ₗᵢ[ℝ] X.carrier),
      (∀ i j h x, I j (f i j h x) = I i x) ∧
      Dense {z : X.carrier | ∃ i x, I i x = z} := by
  let G := fun i => (E i).carrier
  let A := DirectLimit G f
  let inc := DirectLimit.Module.of ℝ ι G f
  let normA : A → ℝ := DirectLimit.lift f (fun _ x => ‖x‖)
    (fun i j h x => ((f i j h).norm_map x).symm)
  let _ : Norm A := ⟨normA⟩
  have hnorm (i : ι) (x : G i) : ‖inc i x‖ = ‖x‖ := rfl
  have hcore : NormedSpace.Core ℝ A := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro z
      refine DirectLimit.induction f (fun i x => ?_) z
      change 0 ≤ ‖inc i x‖
      simpa only [hnorm] using norm_nonneg x
    · intro a z
      refine DirectLimit.induction f (fun i x => ?_) z
      change ‖a • inc i x‖ = ‖a‖ * ‖inc i x‖
      rw [← map_smul, hnorm, hnorm, norm_smul]
    · intro z w
      refine DirectLimit.induction₂ f (fun i x y => ?_) z w
      change ‖inc i x + inc i y‖ ≤ ‖inc i x‖ + ‖inc i y‖
      rw [← map_add, hnorm, hnorm, hnorm]
      exact norm_add_le x y
    · intro z
      refine DirectLimit.induction f (fun i x => ?_) z
      change ‖inc i x‖ = 0 ↔ inc i x = 0
      rw [hnorm, norm_eq_zero]
      refine ⟨fun h => h ▸ map_zero _, ?_⟩
      intro h
      have h' : ‖inc i x‖ = 0 := by
        rw [h, ← (inc i).map_zero, hnorm, norm_zero]
      exact norm_eq_zero.mp (hnorm i x ▸ h')
  let _ := NormedAddCommGroup.ofCore hcore
  let _ := NormedSpace.ofCore hcore
  let X : Space ℝ := { carrier := Completion A }
  let inA (i : ι) : (E i).carrier →ₗᵢ[ℝ] A := ⟨inc i, hnorm i⟩
  let I (i : ι) : (E i).carrier →ₗᵢ[ℝ] X.carrier := (Completion.toComplₗᵢ).comp (inA i)
  refine ⟨X, I, ?_, ?_⟩
  · intro i j h x
    change (↑(inc j (f i j h x)) : Completion A) = ↑(inc i x)
    rw [show inc j (f i j h x) = inc i x from DirectLimit.Module.of_f]
  · apply Completion.denseRange_coe.mono
    rintro _ ⟨z, rfl⟩
    refine DirectLimit.induction f (fun i x => ?_) z
    exact ⟨i, x, rfl⟩

end ScalarPlusNuclear.Proofs

end

-- ConstructionTransport
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem quotientStep_map {d : ℕ} {b : ACBlock d} {η : ℝ}
    {D : Hilb ℝ d →L[ℝ] X} {P Q : Submodule ℝ X}
    (e : X →ₗᵢ[ℝ] Y) (h : QuotientStep η b D P Q) :
    QuotientStep η b (e.toContinuousLinearMap.comp D)
      (P.map e.toLinearMap) (Q.map e.toLinearMap) := by
  obtain ⟨hD, hDP, C, hspan, hrel, hnorm⟩ := h
  refine ⟨e.norm_toContinuousLinearMap_comp.trans_le hD, fun h => ⟨D h, hDP h, rfl⟩,
    e.toLinearMap.comp C, ?_, ?_, ?_⟩
  · rw [hspan, Submodule.map_sup, LinearMap.range_comp]
  · intro v hv
    change e (C v) = η • e (D (b.adjoint v))
    rw [hrel v hv, map_smul]
  · rintro _ ⟨x, hx, rfl⟩ y
    change ‖e x + e (C y)‖ = ⨅ v : b.V,
      ‖e x - η • e (D (b.adjoint v.val))‖ + meanL1 (y + v.val)
    simp only [← map_smul, ← map_sub, ← map_add, e.norm_map, hnorm x hx]

/-- An isometric inclusion changes the first map on a list entry and retains its tag. -/
def entryMap {n : ℕ} (e : X →ₗᵢ[ℝ] Y) (a : Entry X n) : Entry Y n :=
  ⟨a.d, e.toContinuousLinearMap.comp a.L, a.U⟩

theorem entryMap_operator {n : ℕ} (e : X →ₗᵢ[ℝ] Y) (a : Entry X n)
    (J : Hilb ℝ (2 * n) →L[ℝ] X) :
    (entryMap e a).operator (e.toContinuousLinearMap.comp J) =
      e.toContinuousLinearMap.comp (a.operator J) := by
  obtain ⟨d, L, U⟩ := a
  cases U <;> ext h <;> simp [entryMap, Entry.operator] <;> rfl

private theorem contractionInto_map {d : ℕ} (e : X →ₗᵢ[ℝ] Y) (P : Submodule ℝ X)
    (L : Hilb ℝ d →L[ℝ] X) (h : IsContractionInto P L) :
    IsContractionInto (P.map e.toLinearMap) (e.toContinuousLinearMap.comp L) :=
  ⟨e.norm_toContinuousLinearMap_comp.trans_le h.1, fun x => ⟨L x, h.2 x, rfl⟩⟩

private theorem contractionInto_from_map {d : ℕ} (e : X →ₗᵢ[ℝ] Y) (P : Submodule ℝ X)
    (L : Hilb ℝ d →L[ℝ] Y) (h : IsContractionInto (P.map e.toLinearMap) L) :
    ∃ L₀ : Hilb ℝ d →L[ℝ] X, L = e.toContinuousLinearMap.comp L₀ ∧ IsContractionInto P L₀ := by
  have hL (x : Hilb ℝ d) : L x ∈ LinearMap.range e.toLinearMap := by
    obtain ⟨y, hy, he⟩ := h.2 x
    exact ⟨y, he⟩
  let L₀ := e.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (L.codRestrict (LinearMap.range e.toLinearMap) hL)
  have heq (x : Hilb ℝ d) : e (L₀ x) = L x := e.equivRange.apply_symm_apply ⟨L x, hL x⟩
    |> congrArg Subtype.val
  have hL₀ : L = e.toContinuousLinearMap.comp L₀ := by
    ext x
    exact (heq x).symm
  refine ⟨L₀, hL₀, ?_, ?_⟩
  · exact e.norm_toContinuousLinearMap_comp.symm.trans_le (hL₀ ▸ h.1)
  · intro x
    obtain ⟨y, hy, he⟩ := h.2 x
    exact e.injective (he.trans (heq x).symm) ▸ hy

private theorem comp_sub_norm {d : ℕ} (e : X →ₗᵢ[ℝ] Y) (L M : Hilb ℝ d →L[ℝ] X) :
    ‖e.toContinuousLinearMap.comp L - e.toContinuousLinearMap.comp M‖ = ‖L - M‖ := by
  rw [← ContinuousLinearMap.comp_sub]
  exact e.norm_toContinuousLinearMap_comp

theorem stageList_map {n : ℕ} {P : Submodule ℝ X} {s : ℕ → Entry X n}
    (e : X →ₗᵢ[ℝ] Y) (hs : StageList P s) :
    StageList (P.map e.toLinearMap) (fun k => entryMap e (s k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    change (entryMap e (s k)).allowed _
    have h := hs.1 k
    cases hu : (s k).U with
    | none =>
      simp only [Entry.allowed, hu] at h
      simp only [Entry.allowed, entryMap, hu]
      exact ⟨h.1, h.2.1, contractionInto_map e P _ h.2.2⟩
    | some U =>
      simp only [Entry.allowed, hu, GraphPair] at h
      simp only [Entry.allowed, entryMap, hu, GraphPair]
      exact ⟨h.1, h.2.1, contractionInto_map e P _ h.2.2.1, h.2.2.2⟩
  · intro d L U hpair ε hε
    obtain ⟨L₀, rfl, h₀⟩ := contractionInto_from_map e P L hpair.2.2.1
    obtain ⟨k, L', U', he, hL, hU⟩ := hs.2.1 d L₀ U
      ⟨hpair.1, hpair.2.1, h₀, hpair.2.2.2⟩ ε hε
    refine ⟨k, e.toContinuousLinearMap.comp L', U', ?_, ?_, hU⟩
    · change entryMap e (s k) = _
      rw [he]
      rfl
    · rwa [comp_sub_norm]
  · intro d L hd hdn hL ε hε
    obtain ⟨L₀, rfl, h₀⟩ := contractionInto_from_map e P L hL
    obtain ⟨k, L', he, hh⟩ := hs.2.2 d L₀ hd hdn h₀ ε hε
    refine ⟨k, e.toContinuousLinearMap.comp L', ?_, ?_⟩
    · change entryMap e (s k) = _
      rw [he]
      rfl
    · rwa [comp_sub_norm]

end ScalarPlusNuclear.Proofs

end

-- TreeSchedule
noncomputable section

namespace ScalarPlusNuclear.Proofs

private def prefixCode (α : Branch) (n : ℕ) : Fin (2 ^ n) :=
  Fin.cast (by simp) (Fintype.equivFin (Fin n → Bool) (fun i => α i))

private theorem prefixCode_eq {α β : Branch} {n : ℕ} :
    prefixCode α n = prefixCode β n ↔ CommonPrefix α β n := by
  constructor
  · intro he i hi
    have h := (Fintype.equivFin (Fin n → Bool)).injective (Fin.cast_injective _ he)
    exact congrFun h ⟨i, hi⟩
  · intro h
    have h' : (fun i : Fin n => α i) = fun i : Fin n => β i := funext fun i => h i i.isLt
    unfold prefixCode
    rw [h']

private def treeOffset : ℕ → ℕ
  | 0 => 0
  | n + 1 => treeOffset n + 2 ^ n * (n * n)

private theorem treeOffset_monotone : Monotone treeOffset :=
  monotone_nat_of_le_succ (fun n => by rw [treeOffset]; exact Nat.le_add_right _ _)

/-- Enumerate quotient slots by level, then by node, then by position at that node. -/
def treeQuotientIndex (α : Branch) (n i k : ℕ) : ℕ :=
  treeOffset n + ((prefixCode α n).val * (n * n) + ((i - 1) * n + k))

private theorem slot_lt {n i k : ℕ} (h : Scheduled n i k) :
    (i - 1) * n + k < n * n := by
  have hi := h.1
  have hin := h.2.1
  have hk := h.2.2
  have hmul := Nat.mul_le_mul_right n (show (i - 1) + 1 ≤ n by omega)
  rw [Nat.add_mul, one_mul] at hmul
  omega

private theorem index_lt_nextLevel (α : Branch) {n i k : ℕ} (hs : Scheduled n i k) :
    treeQuotientIndex α n i k < treeOffset (n + 1) := by
  have hslot := slot_lt hs
  have hnum := (prefixCode α n).isLt
  have hmul := Nat.mul_le_mul_right (n * n) hnum
  change ((prefixCode α n).val + 1) * (n * n) ≤ 2 ^ n * (n * n) at hmul
  rw [Nat.add_mul, one_mul] at hmul
  rw [treeQuotientIndex, treeOffset]
  omega

private theorem index_lt_of_level_lt (α β : Branch) {n i k m p q : ℕ}
    (hs : Scheduled n i k) (hnm : n < m) :
    treeQuotientIndex α n i k < treeQuotientIndex β m p q :=
  (index_lt_nextLevel α hs).trans_le
    ((treeOffset_monotone hnm).trans (Nat.le_add_right _ _))

private theorem unpack (l w s : ℕ) (hs : 0 < s) (hw : w < s) :
    (l * s + w) / s = l ∧ (l * s + w) % s = w := by
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm l s, Nat.mul_add_div hs, Nat.div_eq_of_lt hw, Nat.add_zero]
  · simp [Nat.add_mod, Nat.mod_eq_of_lt hw]

theorem treeQuotientIndex_eq_iff (α β : Branch) {n i k m p q : ℕ}
    (h : Scheduled n i k) (h' : Scheduled m p q) :
    treeQuotientIndex α n i k = treeQuotientIndex β m p q ↔
      n = m ∧ i = p ∧ k = q ∧ CommonPrefix α β n := by
  constructor
  · intro he
    have hn : n = m := le_antisymm
      (le_of_not_gt fun hlt => (ne_of_gt (index_lt_of_level_lt β α h' hlt)) he)
      (le_of_not_gt fun hlt => (ne_of_lt (index_lt_of_level_lt α β h hlt)) he)
    subst m
    have hpos : 0 < n := h.1.trans_le h.2.1
    have hp := Nat.mul_pos hpos hpos
    have hi := unpack (prefixCode α n).val ((i - 1) * n + k) (n * n) hp (slot_lt h)
    have hi' := unpack (prefixCode β n).val ((p - 1) * n + q) (n * n) hp (slot_lt h')
    have hcmp := Nat.add_left_cancel he
    have hprefix : prefixCode α n = prefixCode β n := Fin.ext
      (hi.1.symm.trans ((congrArg (· / (n * n)) hcmp).trans hi'.1))
    have hslot := hi.2.symm.trans ((congrArg (· % (n * n)) hcmp).trans hi'.2)
    have hj := unpack (i - 1) k n hpos h.2.2
    have hj' := unpack (p - 1) q n hpos h'.2.2
    have hip := hj.1.symm.trans ((congrArg (· / n) hslot).trans hj'.1)
    have hkq := hj.2.symm.trans ((congrArg (· % n) hslot).trans hj'.2)
    have hi := h.1
    have hpp := h'.1
    exact ⟨rfl, by omega, hkq, prefixCode_eq.mp hprefix⟩
  · rintro ⟨rfl, rfl, rfl, hpre⟩
    simp only [treeQuotientIndex, prefixCode_eq.mpr hpre]

theorem treeQuotientIndex_ordered (α : Branch) {n i k m p q : ℕ}
    (h : Scheduled n i k) (h' : Scheduled m p q)
    (hord : n < m ∨ (n = m ∧ (i < p ∨ (i = p ∧ k < q)))) :
    treeQuotientIndex α n i k < treeQuotientIndex α m p q := by
  rcases hord with hnm | ⟨rfl, hip | ⟨rfl, hkq⟩⟩
  · exact index_lt_of_level_lt α α h hnm
  · have hi := h.1
    have hk := h.2.2
    have hm := Nat.mul_le_mul_right n (show i - 1 + 1 ≤ p - 1 by omega)
    rw [Nat.add_mul, one_mul] at hm
    unfold treeQuotientIndex
    omega
  · unfold treeQuotientIndex
    omega

/-- A prescribed positive dimension for each list position fixes a common request sequence. -/
theorem exists_ACRun_for_tree (h21 : ScalarPlusNuclear.Lemma21)
    (dimEntry : ℕ → ℕ → ℕ) (hentry : ∀ i k, 0 < dimEntry i k) :
    ∃ r : ACRun, ∀ (α : Branch) (n i k : ℕ), Scheduled n i k →
      r.dim (treeQuotientIndex α n i k) = dimEntry i k := by
  classical
  let P := fun j (a : Branch × ℕ × ℕ × ℕ) =>
    Scheduled a.2.1 a.2.2.1 a.2.2.2 ∧
      treeQuotientIndex a.1 a.2.1 a.2.2.1 a.2.2.2 = j
  let d (j : ℕ) : ℕ := if h : ∃ a, P j a then dimEntry h.choose.2.2.1 h.choose.2.2.2 else 1
  have hd (j : ℕ) : 0 < d j := by
    unfold d
    split
    · exact hentry _ _
    · exact Nat.one_pos
  obtain ⟨κ, M, hκ, hM, select, hselect⟩ := h21
  refine ⟨⟨κ, M, hκ, hM, d, hd, fun j => select ((List.range j).map d) (d j), hselect d hd⟩, ?_⟩
  intro α n i k hs
  change d (treeQuotientIndex α n i k) = dimEntry i k
  have h : ∃ a, P (treeQuotientIndex α n i k) a := ⟨(α,n,i,k), hs, rfl⟩
  have he := h.choose_spec
  obtain ⟨_, hi, hk, _⟩ := (treeQuotientIndex_eq_iff _ _ he.1 hs).1 he.2
  simp only [d, dif_pos h, hi, hk]

theorem exists_small_quotient_parameter (r : ACRun) :
    ∃ η : ℝ, 0 < η ∧ (1 + r.M) * (2 * η / r.κ) ≤ 1 / 2 := by
  have hM : 0 < 1 + r.M := by linarith [r.M_ge]
  let η := r.κ / (4 * (1 + r.M))
  refine ⟨η, div_pos r.κ_pos (mul_pos (by norm_num) hM), ?_⟩
  have h : (1 + r.M) * (2 * η / r.κ) = 1 / 2 := by
    dsimp [η]
    field_simp [hM.ne', r.κ_pos.ne']
    ring
  exact h.le

end ScalarPlusNuclear.Proofs

end

-- ConstructionAssembly
noncomputable section

namespace ScalarPlusNuclear.Proofs

def nextChart (stage : ℕ → ℕ) (step : ℕ → ℕ → ℕ → ℕ) (n i k : ℕ) : ℕ :=
  if k + 1 < n then step n i (k + 1)
  else if i < n then step n (i + 1) 0
  else stage (n + 1)

/-- Local data on one branch, before embedding the charts in their common completion. -/
structure ConstructionCharts (r : ACRun) (A : ℕ → Space ℝ)
    (f : ∀ i j, i ≤ j → (A i).carrier →ₗᵢ[ℝ] (A j).carrier) where
  η : ℝ
  η_pos : 0 < η
  small : (1 + r.M) * (2 * η / r.κ) ≤ 1 / 2
  stage : ℕ → ℕ
  step : ℕ → ℕ → ℕ → ℕ
  idx : ℕ → ℕ → ℕ → ℕ
  initial : ∀ x : (A (stage 1)).carrier, x = 0
  finiteStage : ∀ n, 0 < n → FiniteDimensional ℝ (A (stage n)).carrier
  cofinal : ∀ j, ∃ n, 0 < n ∧ j ≤ stage n
  stage_le_first : ∀ n, stage n ≤ step n 1 0
  step_le_next : ∀ n i k, Scheduled n i k → step n i k ≤ nextChart stage step n i k
  entry_le_next : ∀ n i k, Scheduled n i k → stage i ≤ nextChart stage step n i k
  hilbert_le_next : ∀ n i k, Scheduled n i k → step i 1 0 ≤ nextChart stage step n i k
  J : ∀ n, Hilb ℝ (2 * n) →L[ℝ] (A (step n 1 0)).carrier
  entries : ∀ n, ℕ → Entry (A (stage n)).carrier n
  hilbertSum : ∀ n, 0 < n → ∀ x h,
    ‖f (stage n) (step n 1 0) (stage_le_first n) x + J n h‖ = ‖x‖ + ‖h‖
  first : ∀ n, 0 < n →
    LinearMap.range (f (stage n) (step n 1 0) (stage_le_first n)).toLinearMap ⊔
      LinearMap.range (J n).toLinearMap = ⊤
  lists : ∀ n, 0 < n → StageList ⊤ (entries n)
  ordered : ∀ n i k m p q, Scheduled n i k → Scheduled m p q →
    (n < m ∨ (n = m ∧ (i < p ∨ (i = p ∧ k < q)))) → idx n i k < idx m p q
  agreement : ∀ n i k, Scheduled n i k → r.dim (idx n i k) = (entries i k).d
  quotient : ∀ n i k (h : Scheduled n i k),
    QuotientStep η (cast (congrArg ACBlock (agreement n i k h)) (r.block (idx n i k)))
      ((entryMap (f (stage i) (nextChart stage step n i k) (entry_le_next n i k h))
        (entries i k)).operator
        ((f (step i 1 0) (nextChart stage step n i k)
          (hilbert_le_next n i k h)).toContinuousLinearMap.comp (J i)))
      (LinearMap.range (f (step n i k) (nextChart stage step n i k)
        (step_le_next n i k h)).toLinearMap) ⊤

/-- Realize all local quotient and Hilbert sum steps in the completion of a branch. -/
theorem exists_construction_of_charts {r : ACRun} {A : ℕ → Space ℝ}
    {f : ∀ i j, i ≤ j → (A i).carrier →ₗᵢ[ℝ] (A j).carrier}
    [DirectedSystem (fun i => (A i).carrier) (fun i j h => f i j h)]
    (a : ConstructionCharts r A f) :
    ∃ (X : Space ℝ) (c : Construction r X.carrier), c.idx = a.idx := by
  obtain ⟨X, I, hI, hdense⟩ := exists_isometric_completion A f
  let chart (j : ℕ) : Submodule ℝ X.carrier := (⊤ : Submodule ℝ (A j).carrier).map
    (I j).toLinearMap
  let E (n : ℕ) := chart (a.stage n)
  let P (n i k : ℕ) := chart (a.step n i k)
  let J (n : ℕ) := (I (a.step n 1 0)).toContinuousLinearMap.comp (a.J n)
  let entries (n k : ℕ) := entryMap (I (a.stage n)) (a.entries n k)
  have hrange {i j} (h : i ≤ j) :
      (LinearMap.range (f i j h).toLinearMap).map (I j).toLinearMap = chart i := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, Submodule.mem_top, (hI i j h x).symm⟩
    · rintro ⟨x, _, rfl⟩
      exact ⟨f i j h x, ⟨x, rfl⟩, hI i j h x⟩
  have hop {i j t n} (hit : i ≤ t) (hjt : j ≤ t) (e : Entry (A i).carrier n)
      (L : Hilb ℝ (2 * n) →L[ℝ] (A j).carrier) :
      (I t).toContinuousLinearMap.comp
        ((entryMap (f i t hit) e).operator ((f j t hjt).toContinuousLinearMap.comp L)) =
      (entryMap (I i) e).operator ((I j).toContinuousLinearMap.comp L) := by
    obtain ⟨d, D, U⟩ := e
    cases U with
    | none =>
      ext x
      exact hI i t hit (D x)
    | some U =>
      ext x
      change I t (f i t hit (D x) + f j t hjt (L (U x))) = I i (D x) + I j (L (U x))
      rw [map_add, hI, hI]
  have hnext (n i k : ℕ) : chart (nextChart a.stage a.step n i k) = NextSpace E P n i k := by
    unfold nextChart NextSpace E P
    split_ifs <;> rfl
  let c : Construction r X.carrier := {
    η := a.η
    η_pos := a.η_pos
    small := a.small
    E := E
    J := J
    entries := entries
    P := P
    idx := a.idx
    initial := ?_
    finiteStage := ?_
    dense := ?_
    hilbertSum := ?_
    first := ?_
    lists := ?_
    ordered := a.ordered
    agreement := a.agreement
    quotient := ?_ }
  exact ⟨X, c, rfl⟩
  · apply le_antisymm ?_ bot_le
    rintro _ ⟨x, _, rfl⟩
    simp [a.initial x]
  · intro n hn
    let _ := a.finiteStage n hn
    change FiniteDimensional ℝ
      ((⊤ : Submodule ℝ (A (a.stage n)).carrier).map (I _).toLinearMap)
    rw [Submodule.map_top]
    exact LinearMap.finiteDimensional_range _
  · apply hdense.mono
    rintro _ ⟨j, x, rfl⟩
    obtain ⟨n, hn, h⟩ := a.cofinal j
    exact ⟨n, hn, f j (a.stage n) h x, Submodule.mem_top, hI j (a.stage n) h x⟩
  · rintro n hn _ ⟨x, _, rfl⟩ y
    change ‖I (a.stage n) x + I (a.step n 1 0) (a.J n y)‖ = ‖I (a.stage n) x‖ + ‖y‖
    rw [← hI (a.stage n) (a.step n 1 0) (a.stage_le_first n) x, ← map_add]
    simp only [LinearIsometry.norm_map, a.hilbertSum n hn]
  · intro n hn
    change (⊤ : Submodule ℝ (A (a.step n 1 0)).carrier).map (I _).toLinearMap =
      E n ⊔ LinearMap.range (J n).toLinearMap
    rw [← a.first n hn, Submodule.map_sup, hrange]
    congr 1
    exact (LinearMap.range_comp _ _).symm
  · intro n hn
    exact stageList_map (I (a.stage n)) (a.lists n hn)
  · intro n i k h
    have hs := quotientStep_map (I (nextChart a.stage a.step n i k)) (a.quotient n i k h)
    rw [hrange] at hs
    rw [← hnext]
    erw [hop (a.entry_le_next n i k h) (a.hilbert_le_next n i k h) (a.entries i k) (a.J i)] at hs
    exact hs

theorem branchConstructions_of_charts (r : ACRun) (A : Branch → ℕ → Space ℝ)
    (f : ∀ α i j, i ≤ j → (A α i).carrier →ₗᵢ[ℝ] (A α j).carrier)
    (hf : ∀ α, DirectedSystem (fun i => (A α i).carrier) (fun i j h => f α i j h))
    (a : ∀ α, ConstructionCharts r (A α) (f α))
    (ha : ∀ α, (a α).idx = treeQuotientIndex α) : BranchConstructions := by
  have h α := by
    letI := hf α
    exact exists_construction_of_charts (a α)
  choose X c hc using h
  refine ⟨r, X, c, ?_⟩
  intro α β n i k m p q hs ht
  rw [hc α, hc β, ha α, ha β]
  exact treeQuotientIndex_eq_iff α β hs ht

end ScalarPlusNuclear.Proofs

end

-- ChartTimes
namespace ScalarPlusNuclear.Proofs

theorem hilbertTime_one : hilbertTime 1 = 0 := rfl

theorem hilbertTime_succ_of_pos {n : ℕ} (hn : 0 < n) :
    hilbertTime (n + 1) = hilbertTime n + (1 + n * n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rfl

theorem hilbertTime_cofinal (j : ℕ) : ∃ n, 0 < n ∧ j ≤ hilbertTime n := by
  refine ⟨j + 1, Nat.succ_pos j, ?_⟩
  induction j with
  | zero => omega
  | succ j ih =>
    change j ≤ hilbertTime j.succ at ih
    rw [hilbertTime_succ_of_pos (Nat.succ_pos j)]
    omega

theorem quotientTime_first (n : ℕ) : quotientTime n 1 0 = hilbertTime n + 1 := by
  simp [quotientTime]

theorem hilbertTime_le_first (n : ℕ) : hilbertTime n ≤ quotientTime n 1 0 := by
  rw [quotientTime_first]
  exact Nat.le_succ _

theorem nextChart_eq_quotientTime_succ {n i k : ℕ} (h : Scheduled n i k) :
    nextChart hilbertTime quotientTime n i k = quotientTime n i k + 1 := by
  obtain ⟨hi, hin, hkn⟩ := h
  have hn := hi.trans_le hin
  unfold nextChart
  by_cases hnext : k + 1 < n
  · simp [hnext, quotientTime, Nat.add_assoc]
  · have hk : k + 1 = n := by omega
    have hrow : (i - 1) * n + n = i * n := by
      calc
        _ = (i - 1 + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
        _ = i * n := by rw [Nat.sub_add_cancel hi]
    by_cases hrowNext : i < n
    · simp [hnext, hrowNext, quotientTime]
      omega
    · have hlast : i = n := by omega
      simp [hnext, hrowNext]
      rw [hilbertTime_succ_of_pos hn, quotientTime]
      rw [hlast] at hrow ⊢
      omega

theorem quotientTime_le_nextChart {n i k : ℕ} (h : Scheduled n i k) :
    quotientTime n i k ≤ nextChart hilbertTime quotientTime n i k := by
  rw [nextChart_eq_quotientTime_succ h]
  exact Nat.le_succ _

theorem originTime_le_nextChart {n i k : ℕ} (h : Scheduled n i k) :
    hilbertTime i ≤ nextChart hilbertTime quotientTime n i k :=
  (hilbertTime_lt_quotientTime_origin h).le.trans (quotientTime_le_nextChart h)

theorem firstTime_le_quotientTime {n i k : ℕ} (h : Scheduled n i k) :
    quotientTime i 1 0 ≤ quotientTime n i k := by
  rw [quotientTime_first]
  exact hilbertTime_lt_quotientTime_origin h

theorem firstTime_le_nextChart {n i k : ℕ} (h : Scheduled n i k) :
    quotientTime i 1 0 ≤ nextChart hilbertTime quotientTime n i k :=
  (firstTime_le_quotientTime h).trans (quotientTime_le_nextChart h)

end ScalarPlusNuclear.Proofs

-- ChartSlot
namespace ScalarPlusNuclear.Proofs

theorem chartSlot_location (t : ℕ) :
    (∃ n, 0 < n ∧ hilbertTime n = t) ∨
      ∃ n i k, Scheduled n i k ∧ quotientTime n i k = t := by
  rcases constructionChain_location t with ⟨n, hn, ht⟩ | ⟨n, i, k, hs, ht⟩
  · exact Or.inl ⟨n, hn, ht.symm⟩
  · exact Or.inr ⟨n, i, k, hs, ht.symm⟩

private theorem hilbertTime_strictMono_succ : StrictMono (fun n : ℕ => hilbertTime (n + 1)) := by
  apply strictMono_nat_of_lt_succ
  intro a
  change hilbertTime (a + 1) < hilbertTime ((a + 1) + 1)
  rw [hilbertTime_succ_of_pos (n := a + 1) (by omega)]
  exact Nat.lt_add_of_pos_right (by omega)

private theorem hilbertTime_lt_of_pos_of_lt {n m : ℕ} (hn : 0 < n) (h : n < m) :
    hilbertTime n < hilbertTime m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hn.trans h).ne'
  exact hilbertTime_strictMono_succ (show n < m by omega)

private theorem hilbertTime_le_of_pos_of_le {n m : ℕ} (hn : 0 < n) (h : n ≤ m) :
    hilbertTime n ≤ hilbertTime m := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact (hilbertTime_lt_of_pos_of_lt hn h).le
  · exact le_rfl

theorem hilbertTime_inj_of_pos {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ht : hilbertTime n = hilbertTime m) : n = m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact congrArg Nat.succ (hilbertTime_strictMono_succ.injective ht)

theorem quotientTime_lt_next_hilbertTime {n i k : ℕ} (h : Scheduled n i k) :
    quotientTime n i k < hilbertTime (n + 1) := by
  obtain ⟨hi, hin, hkn⟩ := h
  have hrow := Nat.mul_le_mul_right n (show i - 1 + 1 ≤ n by omega)
  rw [Nat.add_mul, Nat.one_mul] at hrow
  rw [quotientTime, hilbertTime_succ_of_pos (hi.trans_le hin)]
  omega

theorem hilbertTime_ne_quotientTime {n m i k : ℕ} (hn : 0 < n) (hs : Scheduled m i k) :
    hilbertTime n ≠ quotientTime m i k := by
  intro ht
  by_cases h : n ≤ m
  · have hnle := hilbertTime_le_of_pos_of_le hn h
    have hmq : hilbertTime m < quotientTime m i k := by
      unfold quotientTime
      omega
    exact (hnle.trans_lt hmq).ne ht
  · have hmn := hilbertTime_le_of_pos_of_le (Nat.succ_pos m) (show m + 1 ≤ n by omega)
    exact ((quotientTime_lt_next_hilbertTime hs).trans_le hmn).ne ht.symm

theorem quotientTime_inj_of_scheduled {n i k m p q : ℕ}
    (hs : Scheduled n i k) (ht : Scheduled m p q)
    (heq : quotientTime n i k = quotientTime m p q) : n = m ∧ i = p ∧ k = q := by
  have hnm : n = m := by
    rcases lt_trichotomy n m with hnm | hnm | hmn
    · exact ((quotientTime_lt_of_lex hs ht (Or.inl hnm)).ne heq).elim
    · exact hnm
    · exact ((quotientTime_lt_of_lex ht hs (Or.inl hmn)).ne heq.symm).elim
  subst m
  have hip : i = p := by
    rcases lt_trichotomy i p with hip | hip | hpi
    · exact ((quotientTime_lt_of_lex hs ht (Or.inr ⟨rfl, Or.inl hip⟩)).ne heq).elim
    · exact hip
    · exact ((quotientTime_lt_of_lex ht hs (Or.inr ⟨rfl, Or.inl hpi⟩)).ne heq.symm).elim
  subst p
  refine ⟨rfl, rfl, ?_⟩
  unfold quotientTime at heq
  omega

end ScalarPlusNuclear.Proofs

-- SequentialIsometries
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable (A : ℕ → Space ℝ) (f : ∀ n, (A n).carrier →ₗᵢ[ℝ] (A (n + 1)).carrier)

/-- Compose an isometric sequence from one level to a later level. -/
def sequentialIsometry {i j : ℕ} (h : i ≤ j) : (A i).carrier →ₗᵢ[ℝ] (A j).carrier :=
  Nat.leRecOn h (fun {n} e => (f n).comp e)
    (LinearIsometry.id : (A i).carrier →ₗᵢ[ℝ] (A i).carrier)

@[simp]
theorem sequentialIsometry_self (i : ℕ) :
    sequentialIsometry A f (le_rfl : i ≤ i) = LinearIsometry.id := by
  rw [sequentialIsometry, Nat.leRecOn_self]

theorem sequentialIsometry_succ {i j : ℕ} (h : i ≤ j) :
    sequentialIsometry A f (h.trans (Nat.le_succ j)) =
      (f j).comp (sequentialIsometry A f h) := by
  simp only [sequentialIsometry, Nat.leRecOn_succ h]

@[simp]
theorem sequentialIsometry_adjacent (n : ℕ) :
    sequentialIsometry A f (Nat.le_succ n) = f n := by
  rw [sequentialIsometry_succ A f le_rfl, sequentialIsometry_self]
  rfl

theorem sequentialIsometry_trans {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    (sequentialIsometry A f h').comp (sequentialIsometry A f h) =
      sequentialIsometry A f (h.trans h') := by
  induction k, h' using Nat.le_induction with
  | base => simp
  | succ k h' ih =>
    rw [sequentialIsometry_succ A f h', sequentialIsometry_succ A f (h.trans h')]
    exact congrArg ((f k).comp) ih

instance sequentialIsometry_directed :
    DirectedSystem (fun i => (A i).carrier)
      (fun i j h => sequentialIsometry A f (i := i) (j := j) h) where
  map_self i x := by rw [sequentialIsometry_self]; rfl
  map_map _ _ _ hij hjk x :=
    DFunLike.congr_fun (sequentialIsometry_trans A f hij hjk) x

theorem exists_sequential_completion :
    ∃ (X : Space ℝ) (I : ∀ n, (A n).carrier →ₗᵢ[ℝ] X.carrier),
      (∀ n x, I (n + 1) (f n x) = I n x) ∧
      Dense {z : X.carrier | ∃ n x, I n x = z} := by
  obtain ⟨X, I, hI, hdense⟩ := exists_isometric_completion A
    (fun i j h => sequentialIsometry A f (i := i) (j := j) h)
  exact ⟨X, I, fun n x => by simpa using hI n (n + 1) (Nat.le_succ n) x, hdense⟩

end ScalarPlusNuclear.Proofs

end

-- FiniteChartHistory
noncomputable section

namespace ScalarPlusNuclear.Proofs

/-- Finite models of the charts, with their isometric inclusions in order. -/
structure FiniteChartHistory (n : ℕ) where
  model : Fin (n + 1) → Space ℝ
  finite : ∀ i, FiniteDimensional ℝ (model i).carrier
  adjacent : ∀ i : Fin n, (model i.castSucc).carrier →ₗᵢ[ℝ] (model i.succ).carrier

namespace FiniteChartHistory

def chartIsometryCast {A B C D : Space ℝ} (h₁ : A = C) (h₂ : B = D)
    (f : A.carrier →ₗᵢ[ℝ] B.carrier) : C.carrier →ₗᵢ[ℝ] D.carrier := by
  cases h₁
  cases h₂
  exact f

theorem chartIsometryCast_heq {A B C D : Space ℝ} (h₁ : A = C) (h₂ : B = D)
    (f : A.carrier →ₗᵢ[ℝ] B.carrier) : HEq (chartIsometryCast h₁ h₂ f) f := by
  cases h₁
  cases h₂
  rfl

def initial (A : Space ℝ) (hA : FiniteDimensional ℝ A.carrier) : FiniteChartHistory 0 where
  model := fun _ => A
  finite := fun _ => hA
  adjacent := Fin.elim0

private def appendModel {n : ℕ} (a : FiniteChartHistory n) (B : Space ℝ) :
    Fin (n + 2) → Space ℝ :=
  Fin.lastCases B a.model

@[simp] private theorem appendModel_earlier {n : ℕ} (a : FiniteChartHistory n)
    (B : Space ℝ) (i : Fin (n + 1)) : appendModel a B i.castSucc = a.model i := by
  exact Fin.lastCases_castSucc i

@[simp] private theorem appendModel_last {n : ℕ} (a : FiniteChartHistory n)
    (B : Space ℝ) : appendModel a B (Fin.last (n + 1)) = B := by
  exact Fin.lastCases_last

def append {n : ℕ} (a : FiniteChartHistory n) (B : Space ℝ)
    (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last n)).carrier →ₗᵢ[ℝ] B.carrier) : FiniteChartHistory (n + 1) where
  model := appendModel a B
  finite i := Fin.lastCases
    (motive := fun i => FiniteDimensional ℝ (appendModel a B i).carrier)
    (cast (congrArg (fun C : Space ℝ => FiniteDimensional ℝ C.carrier)
      (appendModel_last a B).symm) hB)
    (fun i => cast (congrArg (fun C : Space ℝ => FiniteDimensional ℝ C.carrier)
      (appendModel_earlier a B i).symm) (a.finite i)) i
  adjacent i := Fin.lastCases
    (motive := fun i => (appendModel a B i.castSucc).carrier →ₗᵢ[ℝ]
      (appendModel a B i.succ).carrier)
    (chartIsometryCast (appendModel_earlier a B (Fin.last n)).symm
      (appendModel_last a B).symm e)
    (fun i => chartIsometryCast (appendModel_earlier a B i.castSucc).symm
      (appendModel_earlier a B i.succ).symm (a.adjacent i)) i

@[simp]
theorem append_model_earlier {n : ℕ} (a : FiniteChartHistory n) (B : Space ℝ)
    (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last n)).carrier →ₗᵢ[ℝ] B.carrier) (i : Fin (n + 1)) :
    (a.append B hB e).model i.castSucc = a.model i := appendModel_earlier a B i

@[simp]
theorem append_model_last {n : ℕ} (a : FiniteChartHistory n) (B : Space ℝ)
    (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last n)).carrier →ₗᵢ[ℝ] B.carrier) :
    (a.append B hB e).model (Fin.last (n + 1)) = B := appendModel_last a B

theorem append_adjacent_earlier {n : ℕ} (a : FiniteChartHistory n) (B : Space ℝ)
    (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last n)).carrier →ₗᵢ[ℝ] B.carrier) (i : Fin n) :
    HEq ((a.append B hB e).adjacent i.castSucc) (a.adjacent i) := by
  unfold append
  simp only [Fin.lastCases_castSucc]
  exact chartIsometryCast_heq _ _ _

theorem append_adjacent_last {n : ℕ} (a : FiniteChartHistory n) (B : Space ℝ)
    (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last n)).carrier →ₗᵢ[ℝ] B.carrier) :
    HEq ((a.append B hB e).adjacent (Fin.last n)) e := by
  unfold append
  simp only [Fin.lastCases_last]
  exact chartIsometryCast_heq _ _ _

end FiniteChartHistory

end ScalarPlusNuclear.Proofs

end

-- ConstructQuotient
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
/-- Realize a single quotient step on a finite-dimensional space with its normalized norm. -/
theorem exists_quotient_step [FiniteDimensional ℝ E] {d : ℕ} (b : ACBlock d)
    (D : Hilb ℝ d →L[ℝ] E) (hD : ‖D‖ ≤ 2) {κ η : ℝ}
    (hκ : 0 < κ) (hη : 0 ≤ η) (hsmall : 2 * η / κ ≤ 1) (hb : b.admissible κ) :
    ∃ (X : Space ℝ) (J : E →ₗᵢ[ℝ] X.carrier),
      FiniteDimensional ℝ X.carrier ∧
      QuotientStep η b (J.toContinuousLinearMap.comp D) (LinearMap.range J.toLinearMap) ⊤ := by
  let N := (b.N : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr b.positive
  let L := PiLp 1 (fun _ : Fin b.N => ℝ)
  let A := η • (D.toLinearMap.comp ((blockAdjointLinear b).comp b.V.subtype))
  let scale : Coordinates b.N ≃ₗ[ℝ] L :=
    (LinearEquiv.smulOfNeZero ℝ (Coordinates b.N) N⁻¹ (inv_ne_zero hN.ne')).trans
      (WithLp.linearEquiv 1 ℝ (Coordinates b.N)).symm
  let pack := (LinearEquiv.refl ℝ E).prodCongr scale |>.trans
    (WithLp.linearEquiv 1 ℝ (E × L)).symm
  have hpack (x : E) (y : Coordinates b.N) : ‖pack (x, y)‖ = ‖x‖ + meanL1 y := by
    rw [WithLp.prod_norm_eq_of_L1]
    change ‖x‖ + ‖scale y‖ = _
    rw [PiLp.norm_eq_of_L1, meanL1]
    congr 1
    have hscale (t : Fin b.N) : ‖scale y t‖ = |y t| / N := by
      change |N⁻¹ * y t| = _
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN.le), div_eq_inv_mul]
    simp only [hscale, ← Finset.sum_div, N]
  let R := pack.toLinearMap.comp (A.prod (-b.V.subtype))
  let G := LinearMap.range R
  let _ : FiniteDimensional ℝ G := LinearMap.finiteDimensional_range R
  let _ : IsClosed (G : Set (WithLp 1 (E × L))) := Submodule.closed_of_finiteDimensional G
  let F := WithLp 1 (E × L) ⧸ G
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let q : WithLp 1 (E × L) →ₗ[ℝ] F := G.mkQ
  let J₀ := q.comp (pack.toLinearMap.comp (LinearMap.inl ℝ E (Coordinates b.N)))
  let C := q.comp (pack.toLinearMap.comp (LinearMap.inr ℝ E (Coordinates b.N)))
  have hsum (x : E) (y : Coordinates b.N) : J₀ x + C y = q (pack (x, y)) := by
    change q (pack (x, 0)) + q (pack (0, y)) = _
    rw [← map_add, ← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  have hnorm (x : E) (y : Coordinates b.N) :
      ‖q (pack (x, y))‖ = ⨅ v : b.V, ‖x - A v‖ + meanL1 (y + v.val) := by
    have hdist (v : b.V) :
        dist (pack (x, y)) (R v) = ‖x - A v‖ + meanL1 (y + v.val) := by
      change dist (pack (x, y)) (pack (A v, -v.val)) = _
      rw [dist_eq_norm, ← map_sub]
      exact hpack _ _ |>.trans (by simp only [sub_neg_eq_add])
    have hq : ‖q (pack (x, y))‖ = Metric.infDist (pack (x, y)) (G : Set _) :=
      QuotientAddGroup.norm_mk (pack (x, y))
    rw [hq, Metric.infDist_eq_iInf]
    have hn (v : b.V) : 0 ≤ ‖x - A v‖ + meanL1 (y + v.val) :=
      add_nonneg (norm_nonneg _) (div_nonneg
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _))
    let f := fun w : G => dist (pack (x, y)) w.val
    have hbelow : BddBelow (Set.range f) :=
      ⟨0, by rintro _ ⟨w, rfl⟩; exact dist_nonneg⟩
    apply le_antisymm
    · apply le_ciInf
      intro v
      rw [← hdist]
      exact ciInf_le hbelow ⟨R v, ⟨v, rfl⟩⟩
    · apply le_ciInf
      rintro ⟨z, v, rfl⟩
      rw [hdist]
      exact ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact hn v⟩ v
  have hA (v : b.V) : ‖A v‖ ≤ meanL1 v.val := by
    have hv := adjoint_le_meanL1_div b hb hκ v.property
    change ‖η • D (b.adjoint v.val)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hη]
    have hy : 0 ≤ meanL1 v.val :=
      div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
    calc
      η * ‖D (b.adjoint v.val)‖ ≤ η * (‖D‖ * ‖b.adjoint v.val‖) :=
        mul_le_mul_of_nonneg_left (D.le_opNorm _) hη
      _ ≤ η * (2 * (meanL1 v.val / κ)) := by gcongr
      _ = (2 * η / κ) * meanL1 v.val := by ring
      _ ≤ meanL1 v.val := mul_le_of_le_one_left hy hsmall
  have hJ₀ (x : E) : ‖J₀ x‖ = ‖x‖ := by
    change ‖q (pack (x, 0))‖ = _
    rw [hnorm]
    simp only [zero_add]
    apply le_antisymm
    · refine (ciInf_le ⟨0, ?_⟩ (0 : b.V)).trans_eq ?_
      · rintro _ ⟨v, rfl⟩
        exact (norm_nonneg _).trans ((hA v).trans (le_add_of_nonneg_left (norm_nonneg _)))
      · simp [meanL1]
    · apply le_ciInf
      intro v
      calc
        ‖x‖ = ‖x - A v + A v‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - A v‖ + ‖A v‖ := norm_add_le _ _
        _ ≤ ‖x - A v‖ + meanL1 v.val := add_le_add_right (hA v) _
  let J : E →ₗᵢ[ℝ] F := ⟨J₀, hJ₀⟩
  let X : Space ℝ := { carrier := F }
  refine ⟨X, J, inferInstance, ?_, ?_, C, ?_, ?_, ?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right J.norm_toContinuousLinearMap_le (norm_nonneg D)).trans
        (by simpa using hD))
  · intro v
    exact ⟨D v, rfl⟩
  · symm
    apply eq_top_iff.mpr
    intro z _
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective G z
    obtain ⟨⟨x, y⟩, rfl⟩ := pack.surjective u
    change q (pack (x, y)) ∈ _
    rw [← hsum]
    exact Submodule.mem_sup.2 ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
  · intro v hv
    have hzero : q (R ⟨v, hv⟩) = 0 := (Submodule.Quotient.mk_eq_zero G).mpr ⟨_, rfl⟩
    change q (pack (A ⟨v, hv⟩, -v)) = 0 at hzero
    rw [← hsum, map_neg, ← sub_eq_add_neg, sub_eq_zero] at hzero
    change C v = η • J₀ (D (b.adjoint v))
    rw [← map_smul]
    exact hzero.symm
  · rintro z ⟨x, rfl⟩ y
    change ‖J₀ x + C y‖ = ⨅ v : b.V,
      ‖J₀ x - η • J₀ (D (b.adjoint v.val))‖ + meanL1 (y + v.val)
    rw [hsum, hnorm]
    simp only [← J₀.map_smul, ← map_sub, hJ₀]
    rfl

/-- A finite-dimensional Hilbert addition realizing the prescribed ℓ₁ norm. -/
theorem exists_hilbert_sum [FiniteDimensional ℝ E] (d : ℕ) :
    ∃ (X : Space ℝ) (I : E →ₗᵢ[ℝ] X.carrier) (J : Hilb ℝ d →ₗᵢ[ℝ] X.carrier),
      FiniteDimensional ℝ X.carrier ∧
      LinearMap.range I.toLinearMap ⊔ LinearMap.range J.toLinearMap = ⊤ ∧
      ∀ x h, ‖I x + J h‖ = ‖x‖ + ‖h‖ := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let H := Hilb ℝ d
  let X : Space ℝ := { carrier := WithLp 1 (E × H) }
  let B := (WithLp.linearEquiv 1 ℝ (E × H)).symm
  let I : E →ₗᵢ[ℝ] X.carrier :=
    { toLinearMap := B.toLinearMap.comp (LinearMap.inl ℝ E H)
      norm_map' := fun x => by
        change ‖WithLp.toLp 1 (x, (0 : H))‖ = ‖x‖
        rw [WithLp.prod_norm_eq_of_L1]
        simp }
  let J : H →ₗᵢ[ℝ] X.carrier :=
    { toLinearMap := B.toLinearMap.comp (LinearMap.inr ℝ E H)
      norm_map' := fun h => by
        change ‖WithLp.toLp 1 ((0 : E), h)‖ = ‖h‖
        rw [WithLp.prod_norm_eq_of_L1]
        simp }
  have hsum (x : E) (h : H) : I x + J h = B (x, h) := by
    change B (x, 0) + B (0, h) = _
    rw [← map_add]
    simp
  refine ⟨X, I, J, inferInstance, ?_, ?_⟩
  · apply eq_top_iff.mpr
    intro z _
    obtain ⟨⟨x, h⟩, rfl⟩ := B.surjective z
    rw [← hsum]
    exact Submodule.mem_sup.2 ⟨_, ⟨x, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
  · intro x h
    rw [hsum]
    exact WithLp.prod_norm_eq_of_L1 _

end ScalarPlusNuclear.Proofs

end

-- StageLists
noncomputable section
open scoped RealInnerProductSpace
namespace ScalarPlusNuclear.Proofs
def isometryOfOrthonormal {n m : ℕ} (v : Fin n → Hilb ℝ m)
    (hv : Orthonormal ℝ v) : Hilb ℝ n →ₗᵢ[ℝ] Hilb ℝ m := by
  let F : Hilb ℝ n →L[ℝ] Hilb ℝ m := ∑ i, (EuclideanSpace.proj i).smulRight (v i)
  have hf (x : Hilb ℝ n) : F x = ∑ i, (x i) • v i := by
    simp [F, sum_apply]
  refine F.toLinearMap.isometryOfInner fun x y => ?_
  change ⟪F x, F y⟫ = ⟪x, y⟫
  calc
    _ = ∑ i, (x i) * (y i) := by
      rw [hf x, hf y]
      simp only [sum_inner, real_inner_smul_left, hv.inner_right_fintype]
    _ = _ := by rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]

theorem isometryOfOrthonormal_apply {n m : ℕ} (v : Fin n → Hilb ℝ m)
    (hv : Orthonormal ℝ v) (x : Hilb ℝ n) :
    isometryOfOrthonormal v hv x = ∑ i, (x i) • v i := by
  change (∑ i, (EuclideanSpace.proj i).smulRight (v i)) x = _
  simp [sum_apply]

theorem isometryOfOrthonormal_unitVec {n m : ℕ} (v : Fin n → Hilb ℝ m)
    (hv : Orthonormal ℝ v) (i : Fin n) :
    isometryOfOrthonormal v hv (unitVec ℝ i) = v i := by
  classical
  rw [isometryOfOrthonormal_apply]
  simp [unitVec, EuclideanSpace.single, ite_smul]


variable {n m : ℕ}
theorem padded_orthonormal (e : Fin n ↪ Fin m) :
    Orthonormal ℝ (fun i => unitVec ℝ (e i)) :=
  by simpa only [Function.comp_def, EuclideanSpace.basisFun_apply, unitVec] using
    (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal.comp e e.injective

def padded (e : Fin n ↪ Fin m) : Hilb ℝ n →ₗᵢ[ℝ] Hilb ℝ m :=
  isometryOfOrthonormal _ (padded_orthonormal e)

theorem padded_coord (e : Fin n ↪ Fin m) (x : Hilb ℝ n) (j : Fin m) :
    padded e x j = ∑ i, (if j = e i then x i else 0) := by
  rw [padded, isometryOfOrthonormal_apply]
  simp [unitVec, EuclideanSpace.single, Pi.single_apply, mul_ite]

theorem padded_outside {e : Fin n ↪ Fin m} {j : Fin m}
    (h : j ∉ Set.range e) (x : Hilb ℝ n) : padded e x j = 0 := by
  rw [padded_coord]
  exact Finset.sum_eq_zero fun i _ => if_neg (fun he => h ⟨i,he.symm⟩)

theorem padded_unit (e : Fin n ↪ Fin m) (i : Fin n) :
    padded e (unitVec ℝ i) = unitVec ℝ (e i) :=
  isometryOfOrthonormal_unitVec _ (padded_orthonormal e) i

end ScalarPlusNuclear.Proofs
end

noncomputable section

open TopologicalSpace

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem operator_dist {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A B : E →L[ℝ] F) :
    dist A B = ‖A - B‖ := by
  change ‖-A + B‖ = ‖A - B‖
  rw [← ContinuousLinearMap.opNorm_neg, neg_add, neg_neg, sub_eq_add_neg]

private theorem exists_contraction_pairs (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    (d : ℕ) :
    ∃ L : ℕ → Hilb ℝ d →L[ℝ] E, (∀ k, ‖L k‖ ≤ 1) ∧
      ∀ (T : Hilb ℝ d →L[ℝ] E), ‖T‖ ≤ 1 → ∀ ε > 0, ∃ k, ‖T - L k‖ < ε := by
  let S : Set (Hilb ℝ d →L[ℝ] E) := {T | ‖T‖ ≤ 1}
  have : Nonempty ↥S := ⟨⟨0, ContinuousLinearMap.opNorm_zero.trans_le zero_le_one⟩⟩
  let L := denseSeq ↥S
  refine ⟨fun k => (L k).val, fun k => (L k).property, ?_⟩
  intro T hT ε hε
  have hL : DenseRange L := denseRange_denseSeq ↥S
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hL (⟨T, hT⟩ : ↥S) ε hε
  exact ⟨k, by simpa only [Subtype.dist_eq, operator_dist] using hk⟩

private theorem exists_graph_pairs (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    (d n : ℕ) (hdn : d ≤ 2 * n) :
    ∃ (L : ℕ → Hilb ℝ d →L[ℝ] E) (U : ℕ → Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)),
      (∀ k, ‖L k‖ ≤ 1 ∧ ∀ h, ‖U k h‖ = ‖h‖) ∧
      ∀ (T : Hilb ℝ d →L[ℝ] E) (V : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)),
        ‖T‖ ≤ 1 → (∀ h, ‖V h‖ = ‖h‖) →
        ∀ ε > 0, ∃ k, ‖T - L k‖ < ε ∧ ‖V - U k‖ < ε := by
  let S : Set ((Hilb ℝ d →L[ℝ] E) × (Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n))) := {p |
    ‖p.1‖ ≤ 1 ∧ ∀ h, ‖p.2 h‖ = ‖h‖}
  let V := padded (Fin.castLEEmb hdn)
  have : Nonempty ↥S := ⟨⟨((0 : Hilb ℝ d →L[ℝ] E), V.toContinuousLinearMap),
    ⟨ContinuousLinearMap.opNorm_zero.trans_le zero_le_one, V.norm_map⟩⟩⟩
  let p := denseSeq ↥S
  refine ⟨fun k => (p k).val.1, fun k => (p k).val.2, fun k => (p k).property, ?_⟩
  intro T U hT hU ε hε
  have hp : DenseRange p := denseRange_denseSeq ↥S
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hp (⟨(T, U), hT, hU⟩ : ↥S) ε hε
  change dist (T, U) (p k).val < ε at hk
  rw [Prod.dist_eq] at hk
  change max (dist T (p k).val.1) (dist U (p k).val.2) < ε at hk
  rw [operator_dist, operator_dist] at hk
  exact ⟨k, (le_max_left _ _).trans_lt hk, (le_max_right _ _).trans_lt hk⟩

private def stageMap (E : Submodule ℝ X) {d : ℕ} (D : Hilb ℝ d →L[ℝ] E) :
    Hilb ℝ d →L[ℝ] X :=
  E.subtypeL.comp D

private theorem stageMap_norm (E : Submodule ℝ X) {d : ℕ} (D : Hilb ℝ d →L[ℝ] E) :
    ‖stageMap E D‖ = ‖D‖ :=
  E.subtypeₗᵢ.norm_toContinuousLinearMap_comp

private theorem stageMap_contracts (E : Submodule ℝ X) {d : ℕ} (D : Hilb ℝ d →L[ℝ] E)
    (hD : ‖D‖ ≤ 1) : IsContractionInto E (stageMap E D) :=
  ⟨(stageMap_norm E D).trans_le hD, fun h => (D h).property⟩

private theorem stageMap_sub_norm (E : Submodule ℝ X) {d : ℕ}
    (D T : Hilb ℝ d →L[ℝ] E) : ‖stageMap E D - stageMap E T‖ = ‖D - T‖ := by
  rw [← stageMap_norm E (D - T)]
  rfl

/-- Entry dimensions depend only on the stage and the list position. -/
def stageListDimension (n k : ℕ) : ℕ :=
  match Encodable.decode (α := Bool × ℕ × ℕ) k with
  | some (kind, d, _) => if 0 < d ∧ d ≤ (if kind then 2 * n else n) then d else 1
  | none => 1

theorem stageListDimension_pos (n k : ℕ) : 0 < stageListDimension n k := by
  have hpos (d m : ℕ) : 0 < (if 0 < d ∧ d ≤ m then d else 1) := by
    split
    · exact (‹0 < d ∧ d ≤ m›).1
    · exact Nat.zero_lt_one
  unfold stageListDimension
  split
  · exact hpos _ _
  · exact Nat.zero_lt_one

theorem exists_stage_list_with_dimensions (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    (n : ℕ) (hn : 0 < n) :
    ∃ l : ℕ → Entry X n, StageList E l ∧ ∀ k, (l k).d = stageListDimension n k := by
  classical
  choose f hf hfd using exists_contraction_pairs E
  choose L U hLU hLUd using exists_graph_pairs E
  let entry (kind : Bool) (d k : ℕ) : Entry X n :=
    if kind then
      if h : 0 < d ∧ d ≤ 2 * n then
        ⟨d, stageMap E (L d n h.2 k), some (U d n h.2 k)⟩
      else ⟨1, 0, none⟩
    else if 0 < d ∧ d ≤ n then ⟨d, stageMap E (f d k), none⟩
    else ⟨1, 0, none⟩
  let l := fun k : ℕ => match Encodable.decode (α := Bool × ℕ × ℕ) k with
    | some (kind, d, k') => entry kind d k'
    | none => ⟨1, 0, none⟩
  have hfallback : (⟨1, 0, none⟩ : Entry X n).allowed E := by
    simp [Entry.allowed, IsContractionInto, Nat.succ_le_of_lt hn]
  have hl (kind : Bool) (d k : ℕ) : l (Encodable.encode (kind, d, k)) = entry kind d k := by
    simp [l, Encodable.encodek]
  have hD (d : ℕ) (D : Hilb ℝ d →L[ℝ] X) (h : IsContractionInto E D) :
      ∃ D₀ : Hilb ℝ d →L[ℝ] E, stageMap E D₀ = D ∧ ‖D₀‖ ≤ 1 := by
    let D₀ := D.codRestrict E h.2
    have heq : stageMap E D₀ = D := rfl
    exact ⟨D₀, heq, by rw [← stageMap_norm E D₀, heq]; exact h.1⟩
  refine ⟨l, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    unfold l
    split
    · rename_i kind d j heq
      cases kind
      · by_cases h : 0 < d ∧ d ≤ n
        · have he : entry false d j = ⟨d, stageMap E (f d j), none⟩ := by simp [entry, h]
          rw [he]
          exact ⟨h.1, h.2, stageMap_contracts E (f d j) (hf d j)⟩
        · simpa [entry, h] using hfallback
      · by_cases h : 0 < d ∧ d ≤ 2 * n
        · have hpair := hLU d n h.2 j
          have he : entry true d j =
              ⟨d, stageMap E (L d n h.2 j), some (U d n h.2 j)⟩ := by simp [entry, h]
          rw [he]
          exact ⟨h.1, h.2, stageMap_contracts E _ hpair.1, hpair.2⟩
        · simpa [entry, h] using hfallback
    · exact hfallback
  · intro d D V hg ε hε
    rcases hg with ⟨hd, hdn, hDE, hV⟩
    obtain ⟨D₀, rfl, hD₀⟩ := hD d D hDE
    obtain ⟨j, hDL, hVU⟩ := hLUd d n hdn D₀ V hD₀ hV ε hε
    refine ⟨Encodable.encode (true, d, j), stageMap E (L d n hdn j), U d n hdn j,
      ?_, ?_, hVU⟩
    · rw [hl]
      simp [entry, show 0 < d ∧ d ≤ 2 * n from ⟨hd, hdn⟩]
    · rwa [stageMap_sub_norm]
  · intro d D hd hdn hDE ε hε
    obtain ⟨D₀, rfl, hD₀⟩ := hD d D hDE
    obtain ⟨j, hj⟩ := hfd d D₀ hD₀ ε hε
    refine ⟨Encodable.encode (false, d, j), stageMap E (f d j), ?_, ?_⟩
    · rw [hl]
      simp [entry, show 0 < d ∧ d ≤ n from ⟨hd, hdn⟩]
    · rwa [stageMap_sub_norm]
  · intro k
    unfold l stageListDimension
    split
    · rename_i kind d j heq
      cases kind <;> simp [entry] <;> split <;> rfl
    · rfl

theorem exists_stage_list (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    (n : ℕ) (hn : 0 < n) : ∃ l, StageList (n := n) E l := by
  obtain ⟨l, hl, _⟩ := exists_stage_list_with_dimensions E n hn
  exact ⟨l, hl⟩

end ScalarPlusNuclear.Proofs

end

-- HilbertChartStep
noncomputable section

namespace ScalarPlusNuclear.Proofs

/-- The Hilbert addition at the start of a stage, together with the list born there. -/
structure HilbertChartStep (A : Space ℝ) (n : ℕ) where
  next : Space ℝ
  finite : FiniteDimensional ℝ next.carrier
  I : A.carrier →ₗᵢ[ℝ] next.carrier
  J : Hilb ℝ (2 * n) →L[ℝ] next.carrier
  norm_J : ‖J‖ ≤ 1
  sum : ∀ x h, ‖I x + J h‖ = ‖x‖ + ‖h‖
  spans : LinearMap.range I.toLinearMap ⊔ LinearMap.range J.toLinearMap = ⊤
  entries : ℕ → Entry A.carrier n
  lists : StageList ⊤ entries
  dimensions : ∀ k, (entries k).d = stageListDimension n k

theorem exists_hilbert_chart_step (A : Space ℝ) [FiniteDimensional ℝ A.carrier]
    {n : ℕ} (hn : 0 < n) : Nonempty (HilbertChartStep A n) := by
  obtain ⟨B, I, J, hB, hspan, hsum⟩ := exists_hilbert_sum (E := A.carrier) (2 * n)
  obtain ⟨l, hl, hd⟩ := exists_stage_list_with_dimensions
    (⊤ : Submodule ℝ A.carrier) n hn
  exact ⟨⟨B, hB, I, J.toContinuousLinearMap, J.norm_toContinuousLinearMap_le,
    hsum, hspan, l, hl, hd⟩⟩

/-- Choose the step using only the birth chart and its stage number. -/
def hilbertChartStep (A : Space ℝ) (hA : FiniteDimensional ℝ A.carrier)
    {n : ℕ} (hn : 0 < n) : HilbertChartStep A n :=
  let _ := hA
  Classical.choice (exists_hilbert_chart_step A hn)

end ScalarPlusNuclear.Proofs

end

-- ChartBirths
noncomputable section

namespace ScalarPlusNuclear.Proofs

open FiniteChartHistory

/-- The list and Hilbert map at each earlier stage come from its birth chart. -/
def ChartBirths {t : ℕ} (a : FiniteChartHistory t) : Prop :=
  ∀ n (hn : 0 < n) (ht : hilbertTime n < t),
    let i : Fin (t + 1) := ⟨hilbertTime n, by omega⟩
    let j : Fin (t + 1) := ⟨hilbertTime n + 1, by omega⟩
    (hilbertChartStep (a.model i) (a.finite i) hn).next = a.model j

theorem hilbertChartStep_next_congr {A B : Space ℝ} (h : A = B)
    (hA : FiniteDimensional ℝ A.carrier) (hB : FiniteDimensional ℝ B.carrier)
    {n : ℕ} (hn : 0 < n) :
    (hilbertChartStep A hA hn).next = (hilbertChartStep B hB hn).next := by
  subst B
  rfl

theorem chartBirths_initial (A : Space ℝ) (hA : FiniteDimensional ℝ A.carrier) :
    ChartBirths (initial A hA) := by
  intro n hn ht
  omega

theorem chartBirths_append {t : ℕ} {a : FiniteChartHistory t} (ha : ChartBirths a)
    (B : Space ℝ) (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last t)).carrier →ₗᵢ[ℝ] B.carrier)
    (hnew : ∀ n (hn : 0 < n), hilbertTime n = t →
      (hilbertChartStep (a.model (Fin.last t)) (a.finite (Fin.last t)) hn).next = B) :
    ChartBirths (a.append B hB e) := by
  intro n hn ht
  dsimp only
  by_cases hold : hilbertTime n < t
  · let i : Fin (t + 1) := ⟨hilbertTime n, by omega⟩
    let j : Fin (t + 1) := ⟨hilbertTime n + 1, by omega⟩
    change (hilbertChartStep ((a.append B hB e).model i.castSucc) _ hn).next =
      (a.append B hB e).model j.castSucc
    exact (hilbertChartStep_next_congr (a.append_model_earlier B hB e i) _ _ hn).trans
      ((ha n hn hold).trans (a.append_model_earlier B hB e j).symm)
  · have heq : hilbertTime n = t := by omega
    have hi : (⟨hilbertTime n, by omega⟩ : Fin (t + 2)) = (Fin.last t).castSucc := Fin.ext heq
    have hj : (⟨hilbertTime n + 1, by omega⟩ : Fin (t + 2)) = Fin.last (t + 1) :=
      Fin.ext (congrArg (· + 1) heq)
    have hm : (a.append B hB e).model ⟨hilbertTime n, by omega⟩ = a.model (Fin.last t) :=
      (congrArg (a.append B hB e).model hi).trans (a.append_model_earlier B hB e _)
    have hp : (a.append B hB e).model ⟨hilbertTime n + 1, by omega⟩ = B :=
      (congrArg (a.append B hB e).model hj).trans (a.append_model_last B hB e)
    exact (hilbertChartStep_next_congr hm _ _ hn).trans ((hnew n hn heq).trans hp.symm)

end ScalarPlusNuclear.Proofs

end

-- FiniteChartPath
noncomputable section

namespace ScalarPlusNuclear.Proofs

namespace FiniteChartHistory

variable {n : ℕ} (a : FiniteChartHistory n)

/-- Extend a finite history by repeating its final chart indefinitely. -/
def paddedModel (j : ℕ) : Space ℝ :=
  a.model ⟨min j n, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem paddedModel_of_le {j : ℕ} (hj : j ≤ n) :
    a.paddedModel j = a.model ⟨j, Nat.lt_succ_of_le hj⟩ :=
  congrArg a.model (Fin.ext (min_eq_left hj))

theorem paddedModel_of_ge {j : ℕ} (hj : n ≤ j) :
    a.paddedModel j = a.model (Fin.last n) :=
  congrArg a.model (Fin.ext (min_eq_right hj))

def paddedAdjacent (j : ℕ) : (a.paddedModel j).carrier →ₗᵢ[ℝ]
    (a.paddedModel (j + 1)).carrier :=
  if hj : j < n then
    chartIsometryCast (a.paddedModel_of_le hj.le).symm
      (a.paddedModel_of_le (Nat.succ_le_of_lt hj)).symm (a.adjacent ⟨j, hj⟩)
  else
    chartIsometryCast (a.paddedModel_of_ge (Nat.le_of_not_gt hj)).symm
      (a.paddedModel_of_ge (by omega)).symm LinearIsometry.id

theorem paddedAdjacent_of_lt {j : ℕ} (hj : j < n) :
    HEq (a.paddedAdjacent j) (a.adjacent ⟨j, hj⟩) := by
  rw [paddedAdjacent, dif_pos hj]
  exact chartIsometryCast_heq _ _ _

def paddedPath {i j : ℕ} (h : i ≤ j) :
    (a.paddedModel i).carrier →ₗᵢ[ℝ] (a.paddedModel j).carrier :=
  sequentialIsometry a.paddedModel a.paddedAdjacent h

@[simp]
theorem paddedPath_self (j : ℕ) :
    a.paddedPath (le_rfl : j ≤ j) = LinearIsometry.id :=
  sequentialIsometry_self _ _ _

theorem paddedPath_succ {i j : ℕ} (h : i ≤ j) :
    a.paddedPath (h.trans (Nat.le_succ j)) = (a.paddedAdjacent j).comp (a.paddedPath h) :=
  sequentialIsometry_succ _ _ h

theorem paddedPath_adjacent_of_lt {j : ℕ} (hj : j < n) :
    HEq (a.paddedPath (Nat.le_succ j)) (a.adjacent ⟨j, hj⟩) := by
  change HEq (sequentialIsometry a.paddedModel a.paddedAdjacent (Nat.le_succ j)) _
  rw [sequentialIsometry_adjacent]
  exact a.paddedAdjacent_of_lt hj

/-- The path between original charts, with both endpoints bounded by the history. -/
def boundedPath {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) :
    (a.model ⟨i, Nat.lt_succ_of_le (h.trans hj)⟩).carrier →ₗᵢ[ℝ]
      (a.model ⟨j, Nat.lt_succ_of_le hj⟩).carrier :=
  Nat.leRecOn (C := fun k => ∀ hk : k ≤ n,
    (a.model ⟨i, Nat.lt_succ_of_le (h.trans hj)⟩).carrier →ₗᵢ[ℝ]
      (a.model ⟨k, Nat.lt_succ_of_le hk⟩).carrier) h
    (fun {k} f hk => (a.adjacent ⟨k, Nat.lt_of_succ_le hk⟩).comp
      (f ((Nat.le_succ k).trans hk))) (fun _ => LinearIsometry.id) hj

@[simp]
theorem boundedPath_self {j : ℕ} (hj : j ≤ n) :
    a.boundedPath (le_rfl : j ≤ j) hj = LinearIsometry.id := by
  rw [boundedPath, Nat.leRecOn_self]

theorem boundedPath_succ {i j : ℕ} (h : i ≤ j) (hj : j < n) :
    a.boundedPath (h.trans (Nat.le_succ j)) (Nat.succ_le_of_lt hj) =
      (a.adjacent ⟨j, hj⟩).comp (a.boundedPath h hj.le) := by
  rw [boundedPath, Nat.leRecOn_succ h]
  rfl

@[simp]
theorem boundedPath_adjacent {j : ℕ} (hj : j < n) :
    a.boundedPath (Nat.le_succ j) (Nat.succ_le_of_lt hj) = a.adjacent ⟨j, hj⟩ := by
  rw [boundedPath_succ a le_rfl hj, boundedPath_self]
  rfl

theorem chartIsometryComp_heq {A B C A' B' C' : Space ℝ}
    (hA : A = A') (hB : B = B') (hC : C = C')
    {g : B.carrier →ₗᵢ[ℝ] C.carrier} {f : A.carrier →ₗᵢ[ℝ] B.carrier}
    {g' : B'.carrier →ₗᵢ[ℝ] C'.carrier} {f' : A'.carrier →ₗᵢ[ℝ] B'.carrier}
    (hg : HEq g g') (hf : HEq f f') : HEq (g.comp f) (g'.comp f') := by
  subst A' B' C'
  cases hg
  cases hf
  rfl

theorem chartIsometryId_heq {A B : Space ℝ} (h : A = B) :
    HEq (LinearIsometry.id : A.carrier →ₗᵢ[ℝ] A.carrier)
      (LinearIsometry.id : B.carrier →ₗᵢ[ℝ] B.carrier) := by
  cases h
  rfl

theorem paddedPath_heq_boundedPath {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) :
    HEq (a.paddedPath h) (a.boundedPath h hj) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [paddedPath_self, boundedPath_self]
    exact chartIsometryId_heq (a.paddedModel_of_le hj)
  | succ j h ih =>
    have hj' : j < n := Nat.lt_of_succ_le hj
    rw [paddedPath_succ a h, boundedPath_succ a h hj']
    exact chartIsometryComp_heq (a.paddedModel_of_le (h.trans hj'.le)) (a.paddedModel_of_le hj'.le)
      (a.paddedModel_of_le hj) (a.paddedAdjacent_of_lt hj') (ih hj'.le)

theorem boundedPath_append_earlier (B : Space ℝ) (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last n)).carrier →ₗᵢ[ℝ] B.carrier) {i j : ℕ}
    (h : i ≤ j) (hj : j ≤ n) :
    HEq ((a.append B hB e).boundedPath h (hj.trans (Nat.le_succ n))) (a.boundedPath h hj) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [boundedPath_self, boundedPath_self]
    exact chartIsometryId_heq (a.append_model_earlier B hB e ⟨i, Nat.lt_succ_of_le hj⟩)
  | succ j h ih =>
    have hj' : j < n := Nat.lt_of_succ_le hj
    rw [boundedPath_succ _ h (hj'.trans (Nat.lt_succ_self n)), boundedPath_succ a h hj']
    exact chartIsometryComp_heq
      (a.append_model_earlier B hB e ⟨i, Nat.lt_succ_of_le (h.trans hj'.le)⟩)
      (a.append_model_earlier B hB e ⟨j, Nat.lt_succ_of_le hj'.le⟩)
      (a.append_model_earlier B hB e ⟨j + 1, Nat.lt_succ_of_le hj⟩)
      (a.append_adjacent_earlier B hB e ⟨j, hj'⟩) (ih hj'.le)

theorem boundedPath_append_last (B : Space ℝ) (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last n)).carrier →ₗᵢ[ℝ] B.carrier) {i : ℕ} (hi : i ≤ n) :
    HEq ((a.append B hB e).boundedPath (hi.trans (Nat.le_succ n)) le_rfl)
      (e.comp (a.boundedPath hi le_rfl)) := by
  rw [boundedPath_succ _ hi (Nat.lt_succ_self n)]
  exact chartIsometryComp_heq (a.append_model_earlier B hB e ⟨i, Nat.lt_succ_of_le hi⟩)
    (a.append_model_earlier B hB e (Fin.last n)) (a.append_model_last B hB e)
    (a.append_adjacent_last B hB e) (a.boundedPath_append_earlier B hB e hi le_rfl)

end FiniteChartHistory

end ScalarPlusNuclear.Proofs

end

-- LocalQuotientStep
noncomputable section

namespace ScalarPlusNuclear.Proofs

theorem exists_construction_scale (r : ACRun) :
    ∃ η : ℝ, 0 < η ∧ (1 + r.M) * (2 * η / r.κ) ≤ 1 / 2 ∧ 2 * η / r.κ ≤ 1 := by
  let η := r.κ / (4 * (1 + r.M))
  have hM : 0 < 1 + r.M := by linarith [r.M_ge]
  have hη : 0 < η := div_pos r.κ_pos (mul_pos (by norm_num) hM)
  have hbound : (1 + r.M) * (2 * η / r.κ) = 1 / 2 := by
    dsimp [η]
    field_simp [r.κ_pos.ne', hM.ne']
    norm_num
  refine ⟨η, hη, hbound.le, ?_⟩
  have hM' : 0 ≤ r.M := by linarith [r.M_ge]
  have hp : 0 ≤ 2 * η / r.κ := div_nonneg (by positivity) r.κ_pos.le
  nlinarith [mul_nonneg hM' hp]

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A listed contraction or graph yields a map of norm at most two. -/
theorem entryMap_operator_norm_le_two {n : ℕ} (e : Entry E n)
    (he : e.allowed ⊤) (A : E →ₗᵢ[ℝ] P)
    (B : Hilb ℝ (2 * n) →L[ℝ] P) (hB : ‖B‖ ≤ 1) :
    ‖(entryMap A e).operator B‖ ≤ 2 := by
  obtain ⟨d, D, U⟩ := e
  cases U with
  | none =>
    change 0 < d ∧ d ≤ n ∧ IsContractionInto ⊤ D at he
    change ‖A.toContinuousLinearMap.comp D‖ ≤ 2
    rw [A.norm_toContinuousLinearMap_comp]
    exact he.2.2.1.trans (by norm_num)
  | some U =>
    change GraphPair (n := n) ⊤ D U at he
    obtain ⟨_, _, hD, hU⟩ := he
    have hU' : ‖U‖ ≤ 1 := U.opNorm_le_bound (by norm_num) (fun x => by rw [hU, one_mul])
    have hBU : ‖B.comp U‖ ≤ 1 := by
      calc
        _ ≤ ‖B‖ * ‖U‖ := B.opNorm_comp_le U
        _ ≤ 1 * 1 := mul_le_mul hB hU' (norm_nonneg U) zero_le_one
        _ = 1 := one_mul 1
    change ‖A.toContinuousLinearMap.comp D + B.comp U‖ ≤ 2
    calc
      _ ≤ ‖A.toContinuousLinearMap.comp D‖ + ‖B.comp U‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (A.norm_toContinuousLinearMap_comp.trans_le hD.1) hBU
      _ = 2 := by norm_num

/-- Realize the next space when the entry's maps have been transported into the current chart. -/
theorem exists_local_quotient_step [FiniteDimensional ℝ P] {n : ℕ} (e : Entry E n)
    (he : e.allowed ⊤) (A : E →ₗᵢ[ℝ] P)
    (B : Hilb ℝ (2 * n) →L[ℝ] P) (hB : ‖B‖ ≤ 1)
    (b : ACBlock e.d) {κ η : ℝ}
    (hκ : 0 < κ) (hη : 0 ≤ η) (hsmall : 2 * η / κ ≤ 1) (hb : b.admissible κ) :
    ∃ (Q : Space ℝ) (I : P →ₗᵢ[ℝ] Q.carrier), FiniteDimensional ℝ Q.carrier ∧
      QuotientStep η b
        ((entryMap (I.comp A) e).operator (I.toContinuousLinearMap.comp B))
        (LinearMap.range I.toLinearMap) ⊤ := by
  obtain ⟨Q, I, hQ, hs⟩ := exists_quotient_step b ((entryMap A e).operator B)
    (entryMap_operator_norm_le_two e he A B hB) hκ hη hsmall hb
  have hcomp :
      (entryMap (I.comp A) e).operator (I.toContinuousLinearMap.comp B) =
        I.toContinuousLinearMap.comp ((entryMap A e).operator B) :=
    entryMap_operator I (entryMap A e) B
  exact ⟨Q, I, hQ, hcomp.symm ▸ hs⟩

end ScalarPlusNuclear.Proofs

end

-- QuotientChartStep
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}

/-- The local quotient chart and the inclusion of its predecessor. -/
structure QuotientChartStep (e : Entry E n) (A : E →ₗᵢ[ℝ] P)
    (B : Hilb ℝ (2 * n) →L[ℝ] P) (η : ℝ) (b : ACBlock e.d) where
  next : Space ℝ
  finite : FiniteDimensional ℝ next.carrier
  I : P →ₗᵢ[ℝ] next.carrier
  quotient : QuotientStep η b
    ((entryMap (I.comp A) e).operator (I.toContinuousLinearMap.comp B))
    (LinearMap.range I.toLinearMap) ⊤

/-- Choose the next chart using its local data and the block prescribed by the run. -/
def quotientChartStep [FiniteDimensional ℝ P] (e : Entry E n)
    (he : e.allowed ⊤) (A : E →ₗᵢ[ℝ] P) (B : Hilb ℝ (2 * n) →L[ℝ] P)
    (hB : ‖B‖ ≤ 1) (b : ACBlock e.d) {κ η : ℝ}
    (hκ : 0 < κ) (hη : 0 ≤ η) (hsmall : 2 * η / κ ≤ 1) (hb : b.admissible κ) :
    QuotientChartStep e A B η b :=
  Classical.choice (by
    obtain ⟨Q, I, hQ, hstep⟩ := exists_local_quotient_step e he A B hB b hκ hη hsmall hb
    exact ⟨⟨Q, hQ, I, hstep⟩⟩)

end ScalarPlusNuclear.Proofs

end

-- ChartRecursion
noncomputable section

namespace ScalarPlusNuclear.Proofs

open FiniteChartHistory

inductive ChartSlotAt (t : ℕ) where
  | hilbert (n : ℕ) (hn : 0 < n) (ht : hilbertTime n = t)
  | quotient (n i k : ℕ) (hs : Scheduled n i k) (ht : quotientTime n i k = t)

def chartSlotAt (t : ℕ) : ChartSlotAt t := Classical.choice (by
  rcases chartSlot_location t with ⟨n, hn, ht⟩ | ⟨n, i, k, hs, ht⟩
  · exact ⟨.hilbert n hn ht⟩
  · exact ⟨.quotient n i k hs ht⟩)

theorem chartSlotAt_hilbert (n : ℕ) (hn : 0 < n) :
    chartSlotAt (hilbertTime n) = .hilbert n hn rfl := by
  generalize chartSlotAt (hilbertTime n) = s
  cases s with
  | hilbert m hm heq =>
    obtain rfl := hilbertTime_inj_of_pos hm hn heq
    rfl
  | quotient m i k hs heq =>
    exact (hilbertTime_ne_quotientTime hn hs heq.symm).elim

theorem chartSlotAt_quotient {n i k : ℕ} (hs : Scheduled n i k) :
    chartSlotAt (quotientTime n i k) = .quotient n i k hs rfl := by
  generalize chartSlotAt (quotientTime n i k) = s
  cases s with
  | hilbert m hm heq =>
    exact (hilbertTime_ne_quotientTime hm hs heq).elim
  | quotient m p q hq heq =>
    obtain ⟨rfl, rfl, rfl⟩ := quotientTime_inj_of_scheduled hq hs heq
    rfl

def chartMapCast {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B : Space ℝ} (h : A = B) (J : V →L[ℝ] A.carrier) : V →L[ℝ] B.carrier := by
  cases h
  exact J

@[simp] theorem chartMapCast_norm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B : Space ℝ} (h : A = B) (J : V →L[ℝ] A.carrier) : ‖chartMapCast h J‖ = ‖J‖ := by
  cases h
  rfl

/-- Data fixed before forming the normed quotients of one branch. -/
structure BranchChartParameters (r : ACRun) (α : Branch) where
  η : ℝ
  η_pos : 0 < η
  small : (1 + r.M) * (2 * η / r.κ) ≤ 1 / 2
  small_quotient : 2 * η / r.κ ≤ 1
  dimensions : ∀ n i k, Scheduled n i k →
    r.dim (treeQuotientIndex α n i k) = stageListDimension i k

def chartZero : Space ℝ := { carrier := Hilb ℝ 0 }

theorem chartZero_eq_zero (x : chartZero.carrier) : x = 0 := by
  apply (WithLp.equiv 2 (Fin 0 → ℝ)).injective
  funext i
  exact Fin.elim0 i

theorem chartZero_finite : FiniteDimensional ℝ chartZero.carrier := by
  change FiniteDimensional ℝ (Hilb ℝ 0)
  infer_instance

structure ChartAppend {t : ℕ} (a : FiniteChartHistory t) where
  next : Space ℝ
  finite : FiniteDimensional ℝ next.carrier
  I : (a.model (Fin.last t)).carrier →ₗᵢ[ℝ] next.carrier

def ChartAppend.history {t : ℕ} {a : FiniteChartHistory t} (s : ChartAppend a) :
    FiniteChartHistory (t + 1) := a.append s.next s.finite s.I

section Quotient

variable {n i k : ℕ} (hs : Scheduled n i k)
  (a : FiniteChartHistory (quotientTime n i k))

def quotientOrigin : Fin (quotientTime n i k + 1) :=
  ⟨hilbertTime i, (hilbertTime_lt_quotientTime_origin hs).trans_le (Nat.le_succ _)⟩

def quotientBirth : Fin (quotientTime n i k + 1) :=
  ⟨hilbertTime i + 1, Nat.succ_lt_succ (hilbertTime_lt_quotientTime_origin hs)⟩

def quotientOriginStep : HilbertChartStep (a.model (quotientOrigin hs)) i :=
  hilbertChartStep (a.model (quotientOrigin hs)) (a.finite (quotientOrigin hs)) hs.1

def quotientOriginMap :=
  a.boundedPath (hilbertTime_lt_quotientTime_origin hs).le le_rfl

def quotientBirthMap (ha : ChartBirths a) :
    Hilb ℝ (2 * i) →L[ℝ] (a.model (Fin.last (quotientTime n i k))).carrier :=
  let birthPath := a.boundedPath (hilbertTime_lt_quotientTime_origin hs) le_rfl
  let hbirth : (quotientOriginStep hs a).next = a.model (quotientBirth hs) :=
    ha i hs.1 (hilbertTime_lt_quotientTime_origin hs)
  birthPath.toContinuousLinearMap.comp (chartMapCast hbirth (quotientOriginStep hs a).J)

def quotientEntry := (quotientOriginStep hs a).entries k

theorem quotientBirthMap_norm (ha : ChartBirths a) : ‖quotientBirthMap hs a ha‖ ≤ 1 := by
  let I := a.boundedPath (hilbertTime_lt_quotientTime_origin hs) le_rfl
  let hb : (quotientOriginStep hs a).next = a.model (quotientBirth hs) :=
    ha i hs.1 (hilbertTime_lt_quotientTime_origin hs)
  exact I.norm_toContinuousLinearMap_comp.trans_le
    ((chartMapCast_norm hb _).trans_le (quotientOriginStep hs a).norm_J)

theorem quotientDimension {r : ACRun} {α : Branch} (p : BranchChartParameters r α) :
    r.dim (treeQuotientIndex α n i k) = (quotientEntry hs a).d :=
  (p.dimensions n i k hs).trans ((quotientOriginStep hs a).dimensions k).symm

def quotientChosenBlock {r : ACRun} {α : Branch} (p : BranchChartParameters r α) :
    ACBlock (quotientEntry hs a).d :=
  cast (congrArg ACBlock (quotientDimension hs a p)) (r.block (treeQuotientIndex α n i k))

private theorem castBlockAdmissible {d e : ℕ} (h : d = e) (b : ACBlock d)
    {κ : ℝ} (hb : b.admissible κ) : (cast (congrArg ACBlock h) b).admissible κ := by
  subst e
  exact hb

def quotientAt {r : ACRun} {α : Branch} (p : BranchChartParameters r α) (ha : ChartBirths a) :
    QuotientChartStep (quotientEntry hs a) (quotientOriginMap hs a)
      (quotientBirthMap hs a ha) p.η (quotientChosenBlock hs a p) :=
  let _ : FiniteDimensional ℝ (a.model ⟨quotientTime n i k, Nat.lt_succ_self _⟩).carrier :=
    a.finite _
  quotientChartStep (quotientEntry hs a) ((quotientOriginStep hs a).lists.1 k)
    (quotientOriginMap hs a) (quotientBirthMap hs a ha) (quotientBirthMap_norm hs a ha)
    (quotientChosenBlock hs a p) r.κ_pos p.η_pos.le p.small_quotient
    (castBlockAdmissible (quotientDimension hs a p) _ (r.valid.1 (treeQuotientIndex α n i k)))

end Quotient

def appendAt {r : ACRun} {α : Branch} (p : BranchChartParameters r α)
    {t : ℕ} (a : FiniteChartHistory t) (ha : ChartBirths a) (s : ChartSlotAt t) :
    {b : ChartAppend a // ChartBirths b.history} := by
  cases s with
  | hilbert n hn ht =>
    let b := hilbertChartStep (a.model (Fin.last t)) (a.finite (Fin.last t)) hn
    refine ⟨⟨b.next, b.finite, b.I⟩, chartBirths_append ha _ _ _ ?_⟩
    intro m hm heq
    obtain rfl := hilbertTime_inj_of_pos hm hn (heq.trans ht.symm)
    rfl
  | quotient n i k hs ht =>
    subst t
    let b := quotientAt hs a p ha
    refine ⟨⟨b.next, b.finite, b.I⟩, chartBirths_append ha _ _ _ ?_⟩
    intro m hm heq
    exact (hilbertTime_ne_quotientTime hm hs heq).elim

/-- The finite construction at a time, with the earlier Hilbert births retained. -/
def branchChartHistory {r : ACRun} {α : Branch} (p : BranchChartParameters r α) :
    ∀ t : ℕ, {a : FiniteChartHistory t // ChartBirths a}
  | 0 => ⟨initial chartZero chartZero_finite, chartBirths_initial chartZero _⟩
  | t + 1 =>
    let previous := branchChartHistory p t
    let step := appendAt p previous.1 previous.2 (chartSlotAt t)
    ⟨step.1.history, step.2⟩

end ScalarPlusNuclear.Proofs

end

-- ChartTransport
noncomputable section

namespace ScalarPlusNuclear.Proofs

theorem acBlock_cast_heq {d d' : ℕ} (h : d = d') (b : ACBlock d) :
    HEq (cast (congrArg ACBlock h) b) b := by
  cases h
  rfl

theorem chartMap_cast_heq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B : Space ℝ} (h : A = B) (J : V →L[ℝ] A.carrier) :
    HEq (h ▸ J : V →L[ℝ] B.carrier) J := by
  cases h
  rfl

theorem chartIsometry_comp_continuous_heq {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {A B A' B' : Space ℝ}
    (hA : A = A') (hB : B = B')
    {I : A.carrier →ₗᵢ[ℝ] B.carrier} {I' : A'.carrier →ₗᵢ[ℝ] B'.carrier}
    {J : V →L[ℝ] A.carrier} {J' : V →L[ℝ] A'.carrier}
    (hI : HEq I I') (hJ : HEq J J') :
    HEq (I.toContinuousLinearMap.comp J) (I'.toContinuousLinearMap.comp J') := by
  subst A' B'
  cases hI
  cases hJ
  rfl

theorem chartStageList_transport {A A' : Space ℝ} {n : ℕ} (hA : A = A')
    {entries : ℕ → Entry A.carrier n} {entries' : ℕ → Entry A'.carrier n}
    (he : ∀ k, HEq (entries k) (entries' k)) (hl : StageList ⊤ entries) :
    StageList ⊤ entries' := by
  subst A'
  have h : entries = entries' := funext (fun k => eq_of_heq (he k))
  exact h ▸ hl

theorem chartHilbertSum_transport {A B A' B' : Space ℝ} {d : ℕ}
    (hA : A = A') (hB : B = B')
    {I : A.carrier →ₗᵢ[ℝ] B.carrier} {I' : A'.carrier →ₗᵢ[ℝ] B'.carrier}
    {J : Hilb ℝ d →L[ℝ] B.carrier} {J' : Hilb ℝ d →L[ℝ] B'.carrier}
    (hI : HEq I I') (hJ : HEq J J')
    (hsum : ∀ x y, ‖I x + J y‖ = ‖x‖ + ‖y‖)
    (hspan : LinearMap.range I.toLinearMap ⊔ LinearMap.range J.toLinearMap = ⊤) :
    (∀ x y, ‖I' x + J' y‖ = ‖x‖ + ‖y‖) ∧
      LinearMap.range I'.toLinearMap ⊔ LinearMap.range J'.toLinearMap = ⊤ := by
  subst A' B'
  cases hI
  cases hJ
  exact ⟨hsum, hspan⟩

theorem chartQuotientStep_transport_maps {E P Q E' P' Q' : Space ℝ} {n : ℕ} {η : ℝ}
    (hE : E = E') (hP : P = P') (hQ : Q = Q')
    {e : Entry E.carrier n} {e' : Entry E'.carrier n}
    {b : ACBlock e.d} {b' : ACBlock e'.d}
    {A : E.carrier →ₗᵢ[ℝ] Q.carrier} {A' : E'.carrier →ₗᵢ[ℝ] Q'.carrier}
    {I : P.carrier →ₗᵢ[ℝ] Q.carrier} {I' : P'.carrier →ₗᵢ[ℝ] Q'.carrier}
    {J : Hilb ℝ (2 * n) →L[ℝ] Q.carrier} {J' : Hilb ℝ (2 * n) →L[ℝ] Q'.carrier}
    (hA : HEq A A') (hI : HEq I I') (hJ : HEq J J') (he : HEq e e') (hb : HEq b b')
    (hs : QuotientStep η b ((entryMap A e).operator J)
      (LinearMap.range I.toLinearMap) ⊤) :
    QuotientStep η b' ((entryMap A' e').operator J')
      (LinearMap.range I'.toLinearMap) ⊤ := by
  subst E' P' Q'
  cases hA
  cases hI
  cases hJ
  cases he
  cases hb
  exact hs

theorem chartQuotientStep_transport {E P Q E' P' Q' : Space ℝ} {n : ℕ} {η : ℝ}
    (hE : E = E') (hP : P = P') (hQ : Q = Q')
    {e : Entry E.carrier n} {e' : Entry E'.carrier n}
    {b : ACBlock e.d} {b' : ACBlock e'.d}
    {A : E.carrier →ₗᵢ[ℝ] P.carrier} {A' : E'.carrier →ₗᵢ[ℝ] P'.carrier}
    {I : P.carrier →ₗᵢ[ℝ] Q.carrier} {I' : P'.carrier →ₗᵢ[ℝ] Q'.carrier}
    {J : Hilb ℝ (2 * n) →L[ℝ] P.carrier} {J' : Hilb ℝ (2 * n) →L[ℝ] P'.carrier}
    (hA : HEq A A') (hI : HEq I I') (hJ : HEq J J') (he : HEq e e') (hb : HEq b b')
    (hs : QuotientStep η b
      ((entryMap (I.comp A) e).operator (I.toContinuousLinearMap.comp J))
      (LinearMap.range I.toLinearMap) ⊤) :
    QuotientStep η b'
      ((entryMap (I'.comp A') e').operator (I'.toContinuousLinearMap.comp J'))
      (LinearMap.range I'.toLinearMap) ⊤ := by
  have hIA : HEq (I.comp A) (I'.comp A') := by
    subst E' P' Q'
    cases hA
    cases hI
    rfl
  exact chartQuotientStep_transport_maps hE hP hQ hIA hI
    (chartIsometry_comp_continuous_heq hP hQ hI hJ) he hb hs

end ScalarPlusNuclear.Proofs

end

-- GlobalChartHistory
noncomputable section

namespace ScalarPlusNuclear.Proofs

/-- A sequence of finite chart histories, each formed by extending the preceding one. -/
structure ChartSequence where
  history : ∀ t, FiniteChartHistory t
  next : ℕ → Space ℝ
  nextFinite : ∀ t, FiniteDimensional ℝ (next t).carrier
  inclusion : ∀ t, ((history t).model (Fin.last t)).carrier →ₗᵢ[ℝ] (next t).carrier
  extend_eq : ∀ t, history (t + 1) = (history t).append (next t) (nextFinite t) (inclusion t)

namespace ChartSequence

open FiniteChartHistory

variable (s : ChartSequence)

def model (j : ℕ) : Space ℝ := (s.history j).model (Fin.last j)

theorem finite (j : ℕ) : FiniteDimensional ℝ (s.model j).carrier :=
  (s.history j).finite (Fin.last j)

theorem model_succ_eq_next (j : ℕ) : s.model (j + 1) = s.next j := by
  unfold model
  rw [s.extend_eq j]
  exact (s.history j).append_model_last _ _ _

private theorem history_model_succ {j t : ℕ} (h : j ≤ t) :
    (s.history (t + 1)).model ⟨j, Nat.lt_succ_of_le (h.trans (Nat.le_succ t))⟩ =
      (s.history t).model ⟨j, Nat.lt_succ_of_le h⟩ := by
  rw [s.extend_eq t]
  exact (s.history t).append_model_earlier _ _ _ ⟨j, Nat.lt_succ_of_le h⟩

theorem history_model_eq {j t : ℕ} (h : j ≤ t) :
    (s.history t).model ⟨j, Nat.lt_succ_of_le h⟩ = s.model j := by
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t h ih => exact (s.history_model_succ h).trans ih

def adj (j : ℕ) : (s.model j).carrier →ₗᵢ[ℝ] (s.model (j + 1)).carrier :=
  chartIsometryCast rfl (s.model_succ_eq_next j).symm (s.inclusion j)

theorem adj_heq_inclusion (j : ℕ) : HEq (s.adj j) (s.inclusion j) :=
  chartIsometryCast_heq _ _ _

private theorem history_adjacent_last (j : ℕ) :
    HEq ((s.history (j + 1)).adjacent (Fin.last j)) (s.inclusion j) := by
  rw [s.extend_eq j]
  exact (s.history j).append_adjacent_last _ _ _

private theorem history_adjacent_succ {j t : ℕ} (h : j < t) :
    HEq ((s.history (t + 1)).adjacent ⟨j, h.trans (Nat.lt_succ_self t)⟩)
      ((s.history t).adjacent ⟨j, h⟩) := by
  rw [s.extend_eq t]
  exact (s.history t).append_adjacent_earlier _ _ _ ⟨j, h⟩

theorem history_adjacent_heq {j t : ℕ} (h : j < t) :
    HEq ((s.history t).adjacent ⟨j, h⟩) (s.adj j) := by
  change j + 1 ≤ t at h
  induction t, h using Nat.le_induction with
  | base => exact (s.history_adjacent_last j).trans (s.adj_heq_inclusion j).symm
  | succ t h ih => exact (s.history_adjacent_succ (Nat.lt_of_succ_le h)).trans ih

def path {i j : ℕ} (h : i ≤ j) : (s.model i).carrier →ₗᵢ[ℝ] (s.model j).carrier :=
  sequentialIsometry s.model s.adj h

instance path_directed :
    DirectedSystem (fun i => (s.model i).carrier) (fun i j h => s.path (i := i) (j := j) h) :=
  sequentialIsometry_directed s.model s.adj

@[simp] theorem path_self (j : ℕ) : s.path (le_rfl : j ≤ j) = LinearIsometry.id :=
  sequentialIsometry_self _ _ _

theorem path_succ {i j : ℕ} (h : i ≤ j) :
    s.path (h.trans (Nat.le_succ j)) = (s.adj j).comp (s.path h) :=
  sequentialIsometry_succ _ _ h

@[simp] theorem path_adjacent (j : ℕ) : s.path (Nat.le_succ j) = s.adj j :=
  sequentialIsometry_adjacent _ _ j

theorem history_path_heq {i j t : ℕ} (h : i ≤ j) (hj : j ≤ t) :
    HEq ((s.history t).boundedPath h hj) (s.path h) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [boundedPath_self, path_self]
    exact chartIsometryId_heq (s.history_model_eq hj)
  | succ j h ih =>
    have hj' : j < t := Nat.lt_of_succ_le hj
    rw [boundedPath_succ _ h hj', s.path_succ h]
    exact chartIsometryComp_heq (s.history_model_eq (h.trans hj'.le))
      (s.history_model_eq hj'.le) (s.history_model_eq hj)
      (s.history_adjacent_heq hj') (ih hj'.le)

end ChartSequence

end ScalarPlusNuclear.Proofs

end

-- BranchCharts
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {r : ACRun} {α : Branch} (p : BranchChartParameters r α)

def branchAppend (t : ℕ) : ChartAppend (branchChartHistory p t).1 :=
  (appendAt p (branchChartHistory p t).1 (branchChartHistory p t).2 (chartSlotAt t)).1

def branchChartSequence : ChartSequence where
  history t := (branchChartHistory p t).1
  next t := (branchAppend p t).next
  nextFinite t := (branchAppend p t).finite
  inclusion t := (branchAppend p t).I
  extend_eq _ := rfl

private abbrev seq := branchChartSequence p

def branchHilbertStep {n : ℕ} (hn : 0 < n) : HilbertChartStep ((seq p).model (hilbertTime n)) n :=
  hilbertChartStep ((seq p).model (hilbertTime n)) ((seq p).finite (hilbertTime n)) hn

private theorem branchAppend_hilbert {n : ℕ} (hn : 0 < n) :
    branchAppend p (hilbertTime n) = ⟨(branchHilbertStep p hn).next,
      (branchHilbertStep p hn).finite, (branchHilbertStep p hn).I⟩ := by
  unfold branchAppend
  rw [chartSlotAt_hilbert n hn]
  rfl

private theorem branchHilbert_next {n : ℕ} (hn : 0 < n) :
    (branchHilbertStep p hn).next = (seq p).model (hilbertTime n + 1) :=
  (((seq p).model_succ_eq_next (hilbertTime n)).trans
    (congrArg ChartAppend.next (branchAppend_hilbert p hn))).symm

private theorem branchHilbert_first {n : ℕ} (hn : 0 < n) :
    (branchHilbertStep p hn).next = (seq p).model (quotientTime n 1 0) :=
  (branchHilbert_next p hn).trans (congrArg (seq p).model (quotientTime_first n).symm)

def branchEntries (n : ℕ) : ℕ → Entry ((seq p).model (hilbertTime n)).carrier n :=
  if h : 0 < n then (branchHilbertStep p h).entries else fun _ => ⟨1, 0, none⟩

def branchJ (n : ℕ) : Hilb ℝ (2 * n) →L[ℝ] ((seq p).model (quotientTime n 1 0)).carrier :=
  if h : 0 < n then chartMapCast (branchHilbert_first p h) (branchHilbertStep p h).J else 0

theorem chartMapCast_heq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B : Space ℝ} (h : A = B) (J : V →L[ℝ] A.carrier) : HEq (chartMapCast h J) J := by
  cases h
  rfl

private theorem branchJ_heq {n : ℕ} (hn : 0 < n) :
    HEq ((branchHilbertStep p hn).J) (branchJ p n) := by
  rw [branchJ, dif_pos hn]
  exact (chartMapCast_heq _ _).symm

theorem chartSequencePath_congr (s : ChartSequence) {i j k l : ℕ}
    (hsource : i = k) (htarget : j = l) (h : i ≤ j) (h' : k ≤ l) :
    HEq (s.path h) (s.path h') := by
  subst k l
  rfl

private theorem branchHilbert_path {n : ℕ} (hn : 0 < n) :
    HEq (branchHilbertStep p hn).I ((seq p).path (hilbertTime_le_first n)) := by
  have h : HEq ((seq p).inclusion (hilbertTime n)) (branchHilbertStep p hn).I := by
    change HEq (branchAppend p (hilbertTime n)).I _
    rw [branchAppend_hilbert p hn]
    rfl
  have h' := chartSequencePath_congr (seq p) rfl (quotientTime_first n).symm
    (Nat.le_succ (hilbertTime n)) (hilbertTime_le_first n)
  rw [(seq p).path_adjacent] at h'
  exact (h.symm.trans ((seq p).adj_heq_inclusion _).symm).trans h'

private theorem branchHilbertGeometry {n : ℕ} (hn : 0 < n) :
    (∀ x y, ‖(seq p).path (hilbertTime_le_first n) x + branchJ p n y‖ = ‖x‖ + ‖y‖) ∧
      LinearMap.range ((seq p).path (hilbertTime_le_first n)).toLinearMap ⊔
        LinearMap.range (branchJ p n).toLinearMap = ⊤ :=
  chartHilbertSum_transport rfl (branchHilbert_first p hn) (branchHilbert_path p hn)
    (branchJ_heq p hn) (branchHilbertStep p hn).sum (branchHilbertStep p hn).spans

private theorem branchEntries_list {n : ℕ} (hn : 0 < n) : StageList ⊤ (branchEntries p n) := by
  rw [branchEntries, dif_pos hn]
  exact (branchHilbertStep p hn).lists

private theorem branchEntry_dim {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (branchEntries p n k).d = stageListDimension n k := by
  rw [branchEntries, dif_pos hn]
  exact (branchHilbertStep p hn).dimensions k

private theorem hilbertStep_entry_heq {A B : Space ℝ} (h : A = B)
    (hA : FiniteDimensional ℝ A.carrier) (hB : FiniteDimensional ℝ B.carrier)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    HEq ((hilbertChartStep A hA hn).entries k) ((hilbertChartStep B hB hn).entries k) := by
  subst B
  rfl

private theorem hilbertStep_J_heq {A B : Space ℝ} (h : A = B)
    (hA : FiniteDimensional ℝ A.carrier) (hB : FiniteDimensional ℝ B.carrier)
    {n : ℕ} (hn : 0 < n) :
    HEq (hilbertChartStep A hA hn).J (hilbertChartStep B hB hn).J := by
  subst B
  rfl

private abbrev quotientHistory (n i k : ℕ) := (branchChartHistory p (quotientTime n i k)).1

private abbrev branchQuotient {n i k : ℕ} (hs : Scheduled n i k) :=
  quotientAt hs (quotientHistory p n i k) p (branchChartHistory p (quotientTime n i k)).2

private theorem branchAppend_quotient {n i k : ℕ} (hs : Scheduled n i k) :
    branchAppend p (quotientTime n i k) = ⟨(branchQuotient p hs).next,
      (branchQuotient p hs).finite, (branchQuotient p hs).I⟩ := by
  unfold branchAppend
  rw [chartSlotAt_quotient hs]
  rfl

private theorem branchQuotient_path {n i k : ℕ} (hs : Scheduled n i k) :
    HEq (branchQuotient p hs).I ((seq p).path (quotientTime_le_nextChart hs)) := by
  have h : HEq ((seq p).inclusion (quotientTime n i k)) (branchQuotient p hs).I := by
    change HEq (branchAppend p (quotientTime n i k)).I _
    rw [branchAppend_quotient p hs]
  have h' := chartSequencePath_congr (seq p) rfl (nextChart_eq_quotientTime_succ hs).symm
    (Nat.le_succ (quotientTime n i k)) (quotientTime_le_nextChart hs)
  rw [(seq p).path_adjacent] at h'
  exact (h.symm.trans ((seq p).adj_heq_inclusion _).symm).trans h'

private theorem branchQuotient_next {n i k : ℕ} (hs : Scheduled n i k) :
    (branchQuotient p hs).next = (seq p).model (nextChart hilbertTime quotientTime n i k) :=
  (congrArg ChartAppend.next (branchAppend_quotient p hs)).symm.trans
    (((seq p).model_succ_eq_next (quotientTime n i k)).symm.trans
      (congrArg (seq p).model (nextChart_eq_quotientTime_succ hs).symm))

private theorem branchQuotient_entry {n i k : ℕ} (hs : Scheduled n i k) :
    HEq (quotientEntry hs (quotientHistory p n i k)) (branchEntries p i k) := by
  rw [branchEntries, dif_pos hs.1]
  exact hilbertStep_entry_heq ((seq p).history_model_eq (hilbertTime_lt_quotientTime_origin hs).le)
    _ _ hs.1 k

private theorem branchQuotient_J {n i k : ℕ} (hs : Scheduled n i k) :
    HEq (quotientBirthMap hs (quotientHistory p n i k) (branchChartHistory p (quotientTime n i k)).2)
      (((seq p).path (firstTime_le_quotientTime hs)).toContinuousLinearMap.comp (branchJ p i)) := by
  let h₁ := hilbertTime_lt_quotientTime_origin hs
  have hA := (seq p).history_model_eq h₁
  have hB := congrArg (seq p).model (quotientTime_first i).symm
  have hpath := ((seq p).history_path_heq h₁ le_rfl).trans
    (chartSequencePath_congr (seq p) (quotientTime_first i).symm rfl h₁
      (firstTime_le_quotientTime hs))
  unfold quotientBirthMap
  dsimp only
  exact chartIsometry_comp_continuous_heq (hA.trans hB) rfl hpath
    ((chartMapCast_heq _ _).trans
      ((hilbertStep_J_heq ((seq p).history_model_eq h₁.le) _ _ hs.1).trans
        (branchJ_heq p hs.1)))

private theorem chartPath_comp_next (s : ChartSequence) {i t u : ℕ} (hnext : u = t + 1)
    (hcur : t ≤ u) (hprev : i ≤ t) (hend : i ≤ u) :
    (s.path hcur).comp (s.path hprev) = s.path hend := by
  subst u
  rw [s.path_adjacent]
  exact (s.path_succ hprev).symm

private theorem chartPath_comp_next_map (s : ChartSequence) {i t u : ℕ} (hnext : u = t + 1)
    (hcur : t ≤ u) (hprev : i ≤ t) (hend : i ≤ u) {d : ℕ}
    (J : Hilb ℝ d →L[ℝ] (s.model i).carrier) :
    (s.path hcur).toContinuousLinearMap.comp ((s.path hprev).toContinuousLinearMap.comp J) =
      (s.path hend).toContinuousLinearMap.comp J := by
  ext x
  exact DFunLike.congr_fun (chartPath_comp_next s hnext hcur hprev hend) (J x)

private theorem branchAgreement {n i k : ℕ} (hs : Scheduled n i k) :
    r.dim (treeQuotientIndex α n i k) = (branchEntries p i k).d :=
  (p.dimensions n i k hs).trans (branchEntry_dim p hs.1 k).symm

private theorem branchQuotientGeometry {n i k : ℕ} (hs : Scheduled n i k) :
    QuotientStep p.η (cast (congrArg ACBlock (branchAgreement p hs)) (r.block (treeQuotientIndex α n i k)))
      ((entryMap ((seq p).path (originTime_le_nextChart hs)) (branchEntries p i k)).operator
        (((seq p).path (firstTime_le_nextChart hs)).toContinuousLinearMap.comp (branchJ p i)))
      (LinearMap.range ((seq p).path (quotientTime_le_nextChart hs)).toLinearMap) ⊤ := by
  have hE := (seq p).history_model_eq (hilbertTime_lt_quotientTime_origin hs).le
  have hA := (seq p).history_path_heq (hilbertTime_lt_quotientTime_origin hs).le le_rfl
  have hb := (acBlock_cast_heq (quotientDimension hs (quotientHistory p n i k) p) _).trans
    (acBlock_cast_heq (branchAgreement p hs) (r.block (treeQuotientIndex α n i k))).symm
  have h := chartQuotientStep_transport hE rfl (branchQuotient_next p hs) hA
    (branchQuotient_path p hs) (branchQuotient_J p hs) (branchQuotient_entry p hs) hb
    (branchQuotient p hs).quotient
  erw [chartPath_comp_next (seq p) (nextChart_eq_quotientTime_succ hs)
      (quotientTime_le_nextChart hs) (hilbertTime_lt_quotientTime_origin hs).le (originTime_le_nextChart hs),
    chartPath_comp_next_map (seq p) (nextChart_eq_quotientTime_succ hs)
      (quotientTime_le_nextChart hs) (firstTime_le_quotientTime hs) (firstTime_le_nextChart hs) (branchJ p i)] at h
  exact h

/-- The recursively chosen local charts have the exact data used by the completion. -/
def branchConstructionCharts : ConstructionCharts r (seq p).model (fun _ _ h => (seq p).path h) where
  η := p.η
  η_pos := p.η_pos
  small := p.small
  stage := hilbertTime
  step := quotientTime
  idx := treeQuotientIndex α
  initial := by
    rw [hilbertTime_one]
    exact chartZero_eq_zero
  finiteStage n _ := (seq p).finite (hilbertTime n)
  cofinal := hilbertTime_cofinal
  stage_le_first := hilbertTime_le_first
  step_le_next _ _ _ := quotientTime_le_nextChart
  entry_le_next _ _ _ := originTime_le_nextChart
  hilbert_le_next _ _ _ := firstTime_le_nextChart
  J := branchJ p
  entries := branchEntries p
  hilbertSum _ hn := (branchHilbertGeometry p hn).1
  first _ hn := (branchHilbertGeometry p hn).2
  lists _ hn := branchEntries_list p hn
  ordered _ _ _ _ _ _ := treeQuotientIndex_ordered α
  agreement _ _ _ := branchAgreement p
  quotient _ _ _ := branchQuotientGeometry p

/-- One run with the scheduled dimensions suffices to realize all branches. -/
theorem branchConstructions_of_run (r : ACRun)
    (hdim : ∀ (α : Branch) (n i k : ℕ), Scheduled n i k →
      r.dim (treeQuotientIndex α n i k) = stageListDimension i k) : BranchConstructions := by
  obtain ⟨η, hη, hsmall, hq⟩ := exists_construction_scale r
  let p (α : Branch) : BranchChartParameters r α := ⟨η, hη, hsmall, hq, hdim α⟩
  exact branchConstructions_of_charts r (fun α => (seq (p α)).model)
    (fun α _ _ h => (seq (p α)).path h) (fun α => (seq (p α)).path_directed)
    (fun α => branchConstructionCharts (p α)) (fun _ => rfl)

/-- The adaptive finite-block lemma provides the common scheduled run. -/
theorem branchConstructions_of_lemma21 (h21 : Lemma21) : BranchConstructions := by
  obtain ⟨r, hdim⟩ := exists_ACRun_for_tree h21 stageListDimension stageListDimension_pos
  exact branchConstructions_of_run r hdim

end ScalarPlusNuclear.Proofs

end

-- ChainOperators
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A uniformly bounded sequence of compatible restrictions determines a map on the completion. -/
theorem extend_operator_along_chain (U : ℕ → Submodule ℝ X) (hU : Monotone U)
    (hdense : Dense (↑(⨆ n, U n) : Set X)) (B : ℝ)
    (f : U 0 →L[ℝ] Y) (hf : ‖f‖ ≤ B)
    (step : ∀ (n : ℕ) (A : U n →L[ℝ] Y), ‖A‖ ≤ B →
      ∃ A' : U (n + 1) →L[ℝ] Y, ‖A'‖ ≤ B ∧
        ∀ x, A' (Submodule.inclusion (hU (Nat.le_succ n)) x) = A x) :
    ∃ F : X →L[ℝ] Y, ‖F‖ ≤ B ∧ ∀ x : U 0, F x.val = f x := by
  classical
  have hB := (norm_nonneg f).trans hf
  let A : (n : ℕ) → {A : U n →L[ℝ] Y // ‖A‖ ≤ B} :=
    Nat.rec ⟨f, hf⟩ fun n x => ⟨(step n x.val x.property).choose,
      (step n x.val x.property).choose_spec.1⟩
  have hA (n : ℕ) (x : U n) :
      (A (n + 1)).val (Submodule.inclusion (hU (Nat.le_succ n)) x) = (A n).val x :=
    (step n (A n).val (A n).property).choose_spec.2 x
  have heq {n m : ℕ} (hm : n ≤ m) (x : U n) :
      (A m).val (Submodule.inclusion (hU hm) x) = (A n).val x := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      exact (hA m (Submodule.inclusion (hU hm) x)).trans ih
  let V := ⨆ n, U n
  have hex (x : V) : ∃ n, x.val ∈ U n :=
    (Submodule.mem_iSup_of_directed U hU.directed_le).mp x.property
  let value (x : V) := (A (hex x).choose).val ⟨x.val, (hex x).choose_spec⟩
  have value_eq (x : V) (n : ℕ) (hx : x.val ∈ U n) : value x = (A n).val ⟨x.val, hx⟩ := by
    exact (heq (le_max_left (hex x).choose n) ⟨x.val, (hex x).choose_spec⟩).symm.trans
      (heq (le_max_right (hex x).choose n) ⟨x.val, hx⟩)
  let L : V →ₗ[ℝ] Y := {
    toFun := value
    map_add' x y := by
      obtain ⟨i, hi⟩ := hex x
      obtain ⟨j, hj⟩ := hex y
      have hx := hU (le_max_left i j) hi
      have hy := hU (le_max_right i j) hj
      rw [value_eq (x + y) (max i j) ((U _).add_mem hx hy),
        value_eq x (max i j) hx, value_eq y (max i j) hy]
      exact map_add (A (max i j)).val ⟨x.val, hx⟩ ⟨y.val, hy⟩
    map_smul' a x := by
      obtain ⟨i, hi⟩ := hex x
      rw [value_eq (a • x) i ((U i).smul_mem a hi), value_eq x i hi]
      exact map_smul (A i).val a ⟨x.val, hi⟩ }
  have hL (x : V) : ‖L x‖ ≤ B * ‖V.subtype x‖ :=
    (A (hex x).choose).val.le_of_opNorm_le (A (hex x).choose).property
      ⟨x.val, (hex x).choose_spec⟩
  have hd : DenseRange V.subtype := by
    apply hdense.mono
    intro x hx
    exact ⟨⟨x, hx⟩, rfl⟩
  let F := L.extendOfNorm V.subtype
  refine ⟨F, LinearMap.opNorm_extendOfNorm_le hd hB hL, ?_⟩
  intro x
  let x' : V := ⟨x.val, le_iSup U 0 x.property⟩
  exact (LinearMap.extendOfNorm_eq (f := L) hd ⟨B, hL⟩ x').trans (value_eq x' 0 x.property)

end ScalarPlusNuclear.Proofs

end

-- BranchEstimates
noncomputable section

namespace ScalarPlusNuclear.Proofs

theorem trace_eq_sum_coordinates {d : ℕ} (A : Hilb ℝ d →L[ℝ] Hilb ℝ d) :
    LinearMap.trace ℝ (Hilb ℝ d) A.toLinearMap =
      ∑ a : Fin d, A (unitVec ℝ a) a := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, unitVec]
  rfl

def assembleCoordinates {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d : ℕ} (f : Fin d → Dual ℝ Y) : Y →L[ℝ] Hilb ℝ d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi f)

@[simp]
theorem assembleCoordinates_apply {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d : ℕ} (f : Fin d → Dual ℝ Y) (y : Y) (i : Fin d) :
    assembleCoordinates f y i = f i y := rfl

theorem coordinateBound_assemble {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d : ℕ} (f : Fin d → Dual ℝ Y) (hf : (∑ i, ‖f i‖ ^ 2) ≤ 1) :
    CoordinateBound (assembleCoordinates f) := by
  have heq (i : Fin d) : (EuclideanSpace.proj i).comp (assembleCoordinates f) = f i := by
    ext y
    rfl
  simpa only [CoordinateBound, heq] using hf

theorem exists_coordinate_test {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d : ℕ} (y : Fin d → Y) :
    ∃ F : Y →L[ℝ] Hilb ℝ d, CoordinateBound F ∧
      (∑ a : Fin d, F (y a) a) = Real.sqrt (∑ a : Fin d, ‖y a‖ ^ 2) := by
  classical
  let B := Real.sqrt (∑ a : Fin d, ‖y a‖ ^ 2)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hs : B ^ 2 = ∑ a : Fin d, ‖y a‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_cases hz : B = 0
  · exact ⟨0, by simp [CoordinateBound], by simpa only [zero_apply,
      PiLp.zero_apply, Finset.sum_const_zero] using hz.symm⟩
  have hp : 0 < B := lt_of_le_of_ne hB (Ne.symm hz)
  choose g hg hg' using fun a : Fin d => exists_dual_vector'' ℝ (y a)
  let f : Fin d → Dual ℝ Y := fun a => (‖y a‖ / B) • g a
  have hn (a : Fin d) : ‖f a‖ ≤ ‖y a‖ / B := by
    have hw : 0 ≤ ‖y a‖ / B := div_nonneg (norm_nonneg _) hB
    simp only [f, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
    exact mul_le_of_le_one_right hw (hg a)
  refine ⟨assembleCoordinates f, coordinateBound_assemble f ?_, ?_⟩
  · calc
      (∑ a, ‖f a‖ ^ 2) ≤ ∑ a, (‖y a‖ / B) ^ 2 :=
        Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hn a) 2
      _ = 1 := by simp_rw [div_pow, ← Finset.sum_div, ← hs, div_self (pow_ne_zero _ hz)]
  · simp only [assembleCoordinates_apply, f, smul_apply, smul_eq_mul, hg']
    calc
      (∑ a : Fin d, ‖y a‖ / B * ‖y a‖) = (∑ a : Fin d, ‖y a‖ ^ 2) / B := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => by ring
      _ = B := by rw [← hs, sq, mul_div_cancel_right₀ _ hz]

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem column_bound_of_traceBound {d : ℕ} (D : Hilb ℝ d →L[ℝ] X)
    (T : X →L[ℝ] Y) (K : ℝ)
    (ht : ∀ (F : Y →L[ℝ] Hilb ℝ d), CoordinateBound F → TraceBound D T F K) :
    Real.sqrt (∑ a : Fin d, ‖T (D (unitVec ℝ a))‖ ^ 2) ≤ K * ‖T‖ := by
  obtain ⟨F, hF, htest⟩ := exists_coordinate_test (fun a : Fin d => T (D (unitVec ℝ a)))
  have h := ht F hF
  rw [TraceBound, trace_eq_sum_coordinates] at h
  change |∑ a : Fin d, F (T (D (unitVec ℝ a))) a| ≤ K * ‖T‖ at h
  exact htest ▸ (le_abs_self _).trans h

theorem infinite_skipped_occurrences {r : ACRun} {spaces : Branch → Space ℝ}
    {c : ∀ α, Construction r (spaces α).carrier} (hc : TreeIndices (X := spaces) c)
    {α β : Branch} (hab : α ≠ β) (i k : ℕ) (hi : 0 < i) :
    Set.Infinite {j | (c β).skips j ∧ ∃ n, Scheduled n i k ∧ (c α).idx n i k = j} := by
  classical
  obtain ⟨l, hl⟩ : ∃ l, α l ≠ β l := by
    by_contra! hn
    exact hab (funext hn)
  let n := fun t : ℕ => max (max i (k + 1)) (l + 1) + t
  let φ := fun t => (c α).idx (n t) i k
  have hsch (t : ℕ) : Scheduled (n t) i k := by
    dsimp [Scheduled, n]
    omega
  have hl' (t : ℕ) : l < n t := by
    dsimp [n]
    omega
  have hmono : StrictMono φ := by
    intro t u htu
    have hlt : n t < n u := Nat.add_lt_add_left htu _
    exact (c α).ordered _ _ _ _ _ _ (hsch t) (hsch u) (Or.inl hlt)
  apply Set.infinite_of_injective_forall_mem hmono.injective
  intro t
  refine ⟨?_, n t, hsch t, rfl⟩
  intro m p q hmpq heq
  exact hl ((hc α β _ _ _ _ _ _ (hsch t) hmpq).1 heq.symm |>.2.2.2 l (hl' t))

end ScalarPlusNuclear.Proofs

end

-- TraceReduction
noncomputable section

open Filter Topology

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem coordinate_trace_eq {N : ℕ} (A : Module.End ℝ (Coordinates N)) :
    LinearMap.trace ℝ (Coordinates N) A = ∑ t : Fin N, A (Pi.single t 1) t := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin N))]
  simp [Matrix.trace, Matrix.diag]

theorem adjoint_trace_identity {d : ℕ} {κ : ℝ} (b : ACBlock d) (hb : b.admissible κ)
    (D : Hilb ℝ d →L[ℝ] X) (T : X →L[ℝ] Y) (L : Y →L[ℝ] b.V)
    (C : Coordinates b.N →ₗ[ℝ] X) (η : ℝ)
    (hW : ∀ w ∈ b.W, C w = 0) (hI : ∀ x, C (b.I x) = η • D x) :
    let A := b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp C))
    let H := (blockAdjointLinear b).comp
      (b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp D.toLinearMap)))
    LinearMap.trace ℝ _ A = η * LinearMap.trace ℝ _ H := by
  dsimp only
  let A := b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp C))
  let L₁ := (blockAdjointLinear b).comp A
  let H₁ := b.I.comp L₁
  let W₁ := (A - H₁).codRestrict b.W
    (fun x => block_sub_I_adjoint_mem_W b hb (L (T (C x))).property)
  have hAW : A - H₁ = b.W.subtype.comp W₁ := rfl
  have hW₁ : W₁.comp b.W.subtype = 0 := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    have hw := hW w.1 w.2
    change (A - H₁) w.1 = 0
    simp [A, H₁, L₁, hw]
  have htr : LinearMap.trace ℝ _ (A - H₁) = 0 := by
    rw [hAW, LinearMap.trace_comp_comm', hW₁, map_zero]
  change LinearMap.trace ℝ _ A = _
  rw [map_sub, sub_eq_zero] at htr
  rw [htr, LinearMap.trace_comp_comm']
  have hL₁ : L₁.comp b.I =
      η • ((blockAdjointLinear b).comp
        (b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp D.toLinearMap)))) := by
    ext x
    simp [L₁, A, hI]
  rw [hL₁, map_smul, smul_eq_mul]

theorem coordinate_trace_bound {d : ℕ} (b : ACBlock d)
    (T : X →L[ℝ] Y) (L : Y →L[ℝ] b.V)
    (C : Coordinates b.N →ₗ[ℝ] X)
    (hC : ∀ z, ‖C z‖ ≤ meanL1 z) :
    |LinearMap.trace ℝ _ (b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp C)))|
      ≤ ‖L‖ * ‖T‖ := by
  classical
  rw [coordinate_trace_eq]
  have hs (t : Fin b.N) : meanL1 (Pi.single t (1 : ℝ)) = 1 / (b.N : ℝ) := by
    simp [meanL1, Pi.single_apply, apply_ite abs]
  have hle (t : Fin b.N) :
      |((b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp C))) (Pi.single t 1)) t|
      ≤ ‖L‖ * ‖T‖ * (1 / (b.N : ℝ)) := by
    let z : Coordinates b.N := Pi.single t 1
    calc
      |(L (T (C z))).val t| ≤ ‖L (T (C z))‖ := by
        change _ ≤ ‖(L (T (C z))).val‖
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (L (T (C z))).val t
      _ ≤ ‖L‖ * ‖T (C z)‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (‖T‖ * ‖C z‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg L)
      _ ≤ ‖L‖ * (‖T‖ * (1 / (b.N : ℝ))) := by
        gcongr
        exact (hC z).trans_eq (hs t)
      _ = _ := (mul_assoc _ _ _).symm
  calc
    |∑ t, ((b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp C))) (Pi.single t 1)) t|
      ≤ ∑ t, |((b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp C))) (Pi.single t 1)) t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin b.N, ‖L‖ * ‖T‖ * (1 / (b.N : ℝ)) :=
      Finset.sum_le_sum fun t _ => hle t
    _ = ‖L‖ * ‖T‖ := by
      have hn : (b.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.positive.ne'
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

theorem quotient_coordinate_bounds {d : ℕ} {κ η : ℝ} (b : ACBlock d) (hb : b.admissible κ)
    (D : Hilb ℝ d →L[ℝ] X) (P Q : Submodule ℝ X) (h : QuotientStep η b D P Q) :
    ∃ C : Coordinates b.N →ₗ[ℝ] X, (∀ z, ‖C z‖ ≤ meanL1 z) ∧
      (∀ w ∈ b.W, C w = 0) ∧ (∀ x, C (b.I x) = η • D x) := by
  obtain ⟨_, _, C, _, hcompat, hnorm⟩ := h
  refine ⟨C, ?_, ?_, ?_⟩
  · intro z
    have hz := hnorm 0 P.zero_mem z
    rw [zero_add] at hz
    rw [hz]
    have hbelow : BddBelow (Set.range (fun v : b.V =>
        ‖(0 : X) - η • D (b.adjoint v.val)‖ + meanL1 (z + v.val))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨v, rfl⟩
      exact add_nonneg (norm_nonneg _) (div_nonneg
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _))
    refine (ciInf_le hbelow 0).trans_eq ?_
    have hadj : b.adjoint 0 = 0 := (blockAdjointLinear b).map_zero
    simp [hadj]
  · intro w hw
    rw [hcompat w (Submodule.mem_sup_left hw), block_adjoint_zero_on_W b hb hw, map_zero, smul_zero]
  · intro x
    rw [hcompat _ (Submodule.mem_sup_right (LinearMap.mem_range_self _ x)),
      block_adjoint_is_leftInverse b hb]

theorem traceBound_of_block_lifts {d : ℕ} {κ η B : ℝ} (hη : 0 < η)
    (b : ℕ → ACBlock d) (hb : ∀ j, (b j).admissible κ)
    (D : Hilb ℝ d →L[ℝ] X) (T : X →L[ℝ] Y) (F : Y →L[ℝ] Hilb ℝ d)
    (P Q : ℕ → Submodule ℝ X) (hStep : ∀ j, QuotientStep η (b j) D (P j) (Q j))
    (L : ∀ j, Y →L[ℝ] (b j).V) (hL : ∀ j, ‖L j‖ ≤ B)
    (hlim : ∀ y, Tendsto (fun j => (b j).adjoint (L j y).val) atTop (𝓝 (F y))) :
    TraceBound D T F (B / η) := by
  let τ := fun j => ∑ a : Fin d, (b j).adjoint (L j (T (D (unitVec ℝ a)))).val a
  have htend : Tendsto τ atTop (𝓝 (LinearMap.trace ℝ _ (F.comp (T.comp D)).toLinearMap)) := by
    rw [trace_eq_sum_coordinates]
    apply tendsto_finsetSum
    intro a _
    exact (EuclideanSpace.proj a).continuous.tendsto _ |>.comp (hlim _)
  apply le_of_tendsto (f := fun j => |τ j|) htend.abs
  apply Eventually.of_forall
  intro j
  obtain ⟨C, hC, hW, hI⟩ := quotient_coordinate_bounds (b j) (hb j) D (P j) (Q j) (hStep j)
  have h := coordinate_trace_bound (b j) T (L j) C hC
  rw [adjoint_trace_identity (b j) (hb j) D T (L j) C η hW hI, abs_mul, abs_of_pos hη] at h
  have heq : LinearMap.trace ℝ _
      ((blockAdjointLinear (b j)).comp ((b j).V.subtype.comp
        ((L j).toLinearMap.comp (T.toLinearMap.comp D.toLinearMap)))) = τ j := by
    let A := ((blockAdjointLinear (b j)).comp ((b j).V.subtype.comp
        ((L j).toLinearMap.comp (T.toLinearMap.comp D.toLinearMap))))
    let A' := LinearMap.toContinuousLinearMap A
    exact trace_eq_sum_coordinates A'
  rw [heq] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hη, mul_comm _ η]
  exact h.trans (mul_le_mul_of_nonneg_right (hL j) (norm_nonneg _))

end ScalarPlusNuclear.Proofs

end

-- ExtendBlockOperators
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem extend_operator_over_hilbert_sum {d : ℕ}
    (P Q : Submodule ℝ X) (hPQ : P ≤ Q) (J : Hilb ℝ d →L[ℝ] X)
    (hspan : Q = P ⊔ LinearMap.range J.toLinearMap)
    (hnorm : ∀ x ∈ P, ∀ h, ‖x + J h‖ = ‖x‖ + ‖h‖)
    (F : P →L[ℝ] Y) {B : ℝ} (hF : ‖F‖ ≤ B) :
    ∃ F' : Q →L[ℝ] Y, ‖F'‖ ≤ B ∧ ∀ x : P, F' (Submodule.inclusion hPQ x) = F x := by
  have hB := (norm_nonneg F).trans hF
  obtain ⟨F', hF', hres⟩ := assemble_operator_on_sum J.toLinearMap hspan F.toLinearMap 0 hB
    (fun x z => by
      change ‖F x + (0 : Hilb ℝ d →ₗ[ℝ] Y) z‖ ≤ B * ‖x.val + J z‖
      rw [LinearMap.zero_apply, add_zero, hnorm x.val x.property]
      exact (F.le_of_opNorm_le hF x).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg z)) hB))
  refine ⟨F', hF', ?_⟩
  intro x
  have hx : x.val + J.toLinearMap 0 ∈ Q := by simpa using hPQ x.property
  have heq : (⟨x.val + J.toLinearMap 0, hx⟩ : Q) = Submodule.inclusion hPQ x :=
    Subtype.ext (by simp)
  have h := hres x 0 hx
  rw [heq, map_zero, add_zero] at h
  exact h

theorem extend_operator_over_later_block {d e : ℕ} (b : ACBlock d) (a : ACBlock e)
    {κ M η B : ℝ} (hb : b.admissible κ) (hκ : 0 < κ)
    (hη : 0 ≤ η) (_hM : 0 ≤ M) (hsmall : M * (2 * η / κ) ≤ 1)
    (hExt : ACBlock.extension b.V a.V M)
    (D : Hilb ℝ d →L[ℝ] X) (P Q : Submodule ℝ X) (hPQ : P ≤ Q)
    (hquot : QuotientStep η b D P Q) (F : P →L[ℝ] a.V) (hF : ‖F‖ ≤ B) :
    ∃ F' : Q →L[ℝ] a.V, ‖F'‖ ≤ B ∧ ∀ x : P, F' (Submodule.inclusion hPQ x) = F x := by
  have hB : 0 ≤ B := (norm_nonneg F).trans hF
  obtain ⟨hD, hDP, C, hspan, hcomp, hnorm⟩ := hquot
  let D₀ := D.codRestrict P hDP
  let G : b.V →ₗ[ℝ] a.V :=
    (η • F.toLinearMap.comp (D₀.toLinearMap.comp (blockAdjointLinear b))).comp b.V.subtype
  have hcoef : 0 ≤ B * (2 * η / κ) :=
    mul_nonneg hB (div_nonneg (mul_nonneg (by norm_num) hη) hκ.le)
  have hG (v : b.V) : ‖G v‖ ≤ (B * (2 * η / κ)) * meanL1 v.val := by
    change ‖η • F (D₀ (b.adjoint v.val))‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hη]
    calc
      η * ‖F (D₀ (b.adjoint v.val))‖ ≤ η * (B * ‖D (b.adjoint v.val)‖) :=
        mul_le_mul_of_nonneg_left (F.le_of_opNorm_le hF _) hη
      _ ≤ η * (B * (2 * (meanL1 v.val / κ))) := by
        apply mul_le_mul_of_nonneg_left _ hη
        apply mul_le_mul_of_nonneg_left _ hB
        exact (D.le_of_opNorm_le hD _).trans
          (mul_le_mul_of_nonneg_left (adjoint_le_meanL1_div b hb hκ v.property) (by norm_num))
      _ = _ := by ring
  obtain ⟨p, hp, hpB⟩ := hExt G (B * (2 * η / κ)) hcoef hG
  have hpB' (z : Coordinates b.N) : ‖p z‖ ≤ B * meanL1 z := by
    refine (hpB z).trans ?_
    have hmul := mul_le_mul_of_nonneg_left hsmall hB
    rw [mul_one] at hmul
    apply mul_le_mul_of_nonneg_right _ (meanL1_nonneg z)
    calc
      M * (B * (2 * η / κ)) = B * (M * (2 * η / κ)) := by ring
      _ ≤ B := hmul
  have hglue (v : b.V) (hv : C v.val ∈ P) : p v.val = F ⟨C v.val, hv⟩ := by
    rw [hp]
    change η • F (D₀ (b.adjoint v.val)) = _
    rw [← map_smul]
    congr 1
    apply Subtype.ext
    exact (hcomp _ v.property).symm
  obtain ⟨F', hF', hres⟩ := glue_quotient_operator C hspan hDP hcomp hnorm F p hF hpB' hglue
  refine ⟨F', hF', ?_⟩
  intro x
  have hx : x.val + C 0 ∈ Q := by simpa using hPQ x.property
  have heq : (⟨x.val + C 0, hx⟩ : Q) = Submodule.inclusion hPQ x :=
    Subtype.ext (by simp)
  have h := hres x 0 hx
  rw [heq, map_zero, add_zero] at h
  exact h

theorem extend_operator_over_annihilated_block {d : ℕ} (b : ACBlock d) {η B : ℝ}
    (D : Hilb ℝ d →L[ℝ] X) (P Q : Submodule ℝ X) (hPQ : P ≤ Q)
    (hquot : QuotientStep η b D P Q) (F : P →L[ℝ] Y) (hF : ‖F‖ ≤ B)
    (hzero : KillsRange D F) :
    ∃ F' : Q →L[ℝ] Y, ‖F'‖ ≤ B ∧ ∀ x : P, F' (Submodule.inclusion hPQ x) = F x := by
  have hB := (norm_nonneg F).trans hF
  obtain ⟨_, hDP, C, hspan, hcomp, hnorm⟩ := hquot
  let D₀ := D.codRestrict P hDP
  have hglue (v : b.V) (hv : C v.val ∈ P) :
      (0 : Coordinates b.N →ₗ[ℝ] Y) v.val = F ⟨C v.val, hv⟩ := by
    have heq : (⟨C v.val, hv⟩ : P) = η • D₀ (b.adjoint v.val) := by
      apply Subtype.ext
      exact hcomp _ v.property
    rw [heq, map_smul, hzero _ ⟨b.adjoint v.val, rfl⟩, smul_zero, LinearMap.zero_apply]
  obtain ⟨F', hF', hres⟩ := glue_quotient_operator C hspan hDP hcomp hnorm F 0 hF
    (fun y => by simpa using mul_nonneg hB (meanL1_nonneg y)) hglue
  refine ⟨F', hF', ?_⟩
  intro x
  have hx : x.val + C 0 ∈ Q := by simpa using hPQ x.property
  have heq : (⟨x.val + C 0, hx⟩ : Q) = Submodule.inclusion hPQ x :=
    Subtype.ext (by simp)
  have h := hres x 0 hx
  rw [heq, map_zero, add_zero] at h
  exact h

end ScalarPlusNuclear.Proofs

end

-- TraceExtension
noncomputable section

open Filter Topology

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ACRun}

private theorem extend_at_later_quotient (c : Construction r X)
    {j n i k : ℕ} (hs : Scheduled n i k) (hj : j < c.idx n i k)
    (hPQ : c.P n i k ≤ NextSpace c.E c.P n i k)
    (A : c.P n i k →L[ℝ] (r.block j).V) (hA : ‖A‖ ≤ r.B) :
    ∃ F : NextSpace c.E c.P n i k →L[ℝ] (r.block j).V, ‖F‖ ≤ r.B ∧
      ∀ x, F (Submodule.inclusion hPQ x) = A x := by
  let l := c.idx n i k
  have h := c.agreement n i k hs
  let b := cast (congrArg ACBlock h) (r.block l)
  have hb : b.admissible r.κ ∧ ACBlock.extension b.V (r.block j).V r.M := by
    have hbk := r.valid.1 l
    have hext := (r.valid.2 j l hj).2
    have lift {d e : ℕ} (h : d = e) (b₀ : ACBlock d) :
        b₀.admissible r.κ → ACBlock.extension b₀.V (r.block j).V r.M →
          (cast (congrArg ACBlock h) b₀).admissible r.κ ∧
            ACBlock.extension (cast (congrArg ACBlock h) b₀).V (r.block j).V r.M := by
      subst e
      exact And.intro
    exact lift h _ hbk hext
  have hM : 0 ≤ r.M := zero_le_one.trans r.M_ge
  have hsmall : r.M * (2 * c.η / r.κ) ≤ 1 := by
    have ha : 0 ≤ 2 * c.η / r.κ :=
      div_nonneg (mul_nonneg (by norm_num) c.η_pos.le) r.κ_pos.le
    have hs := c.small
    nlinarith
  exact extend_operator_over_later_block b (r.block j) hb.1 r.κ_pos c.η_pos.le
    hM hsmall hb.2 _ _ _ hPQ (c.quotient n i k hs) A hA

theorem extend_lift_from_firstFrom (c : Construction r X) {j n i k : ℕ}
    (hs : c.firstFrom j n i k) (A : c.P n i k →L[ℝ] (r.block j).V)
    (hA : ‖A‖ ≤ r.B)
    (hzero : j = c.idx n i k → KillsRange ((c.entries i k).operator (c.J i)) A) :
    ∃ F : X →L[ℝ] (r.block j).V, ‖F‖ ≤ r.B ∧ ∀ x : c.P n i k, F x.val = A x := by
  let t₀ := quotientTime n i k
  have hpre := constructionChain_before_quotient c hs.1
  have hpost := constructionChain_after_quotient c hs.1
  have hPQ : c.P n i k ≤ NextSpace c.E c.P n i k := by
    rw [← hpre, ← hpost]
    exact constructionChain_monotone c (Nat.le_succ _)
  have hmid : ∃ F : NextSpace c.E c.P n i k →L[ℝ] (r.block j).V, ‖F‖ ≤ r.B ∧
      ∀ x, F (Submodule.inclusion hPQ x) = A x := by
    rcases hs.2.1.eq_or_lt with he | hlt
    · exact extend_operator_over_annihilated_block _ _ _ _ hPQ (c.quotient n i k hs.1)
        A hA (hzero he)
    · exact extend_at_later_quotient c hs.1 hlt hPQ A hA
  obtain ⟨A₁, hA₁, hres₁⟩ := hmid
  let U := fun m => constructionChain c (t₀ + 1 + m)
  have hU : Monotone U := fun _ _ h => constructionChain_monotone c (Nat.add_le_add_left h _)
  have hd : Dense (↑(⨆ m, U m) : Set X) := by
    apply (constructionChain_dense c).mono
    intro x hx
    obtain ⟨m, hm⟩ := (Submodule.mem_iSup_of_directed _ (constructionChain_monotone c).directed_le).mp hx
    exact Submodule.mem_iSup_of_mem m (constructionChain_monotone c (Nat.le_add_left _ _) hm)
  have hq : U 0 = NextSpace c.E c.P n i k := hpost
  let inc : U 0 →ₗᵢ[ℝ] NextSpace c.E c.P n i k :=
    { toLinearMap := Submodule.inclusion hq.le
      norm_map' := fun _ => rfl }
  let A₀ := A₁.comp inc.toContinuousLinearMap
  have hA₀ : ‖A₀‖ ≤ r.B := by
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg A₁) inc.norm_toContinuousLinearMap_le).trans hA₁)
  have hstep (t : ℕ) (ht : t₀ < t) :
      ∀ (hle : constructionChain c t ≤ constructionChain c (t + 1))
        (F : constructionChain c t →L[ℝ] (r.block j).V), ‖F‖ ≤ r.B →
        ∃ F' : constructionChain c (t + 1) →L[ℝ] (r.block j).V, ‖F'‖ ≤ r.B ∧
          ∀ x, F' (Submodule.inclusion hle x) = F x := by
    rcases constructionChain_location t with ⟨m, hm, rfl⟩ | ⟨m, p, q, hsch, rfl⟩
    · rw [constructionChain_before_hilbert c hm, constructionChain_after_hilbert c hm]
      intro hle F hF
      exact extend_operator_over_hilbert_sum _ _ hle (c.J m) (c.first m hm)
        (c.hilbertSum m hm) F hF
    · have hj : j < c.idx m p q := hs.2.1.trans_lt (quotientIndex_lt_of_time_lt c hs.1 hsch ht)
      rw [constructionChain_before_quotient c hsch, constructionChain_after_quotient c hsch]
      exact fun hle F hF => extend_at_later_quotient c hsch hj hle F hF
  have hstepU (m : ℕ) (F : U m →L[ℝ] (r.block j).V) (hF : ‖F‖ ≤ r.B) :
      ∃ F' : U (m + 1) →L[ℝ] (r.block j).V, ‖F'‖ ≤ r.B ∧
        ∀ x, F' (Submodule.inclusion (hU (Nat.le_succ m)) x) = F x :=
    hstep (t₀ + 1 + m) (by omega) _ F hF
  let _ : CompleteSpace (r.block j).V := FiniteDimensional.complete ℝ _
  obtain ⟨F, hF, hres⟩ := extend_operator_along_chain U hU hd r.B A₀ hA₀ hstepU
  refine ⟨F, hF, ?_⟩
  intro x
  have hx : x.val ∈ U 0 := hq.ge (hPQ x.property)
  exact (hres ⟨x.val, hx⟩).trans (hres₁ x)

end ScalarPlusNuclear.Proofs

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem tendsto_apply_of_dense_eventual_agreement (S : Set X) (hd : Dense S)
    (A : ℕ → X →L[ℝ] Y) (F : X →L[ℝ] Y) {B : ℝ} (hB : ∀ n, ‖A n‖ ≤ B)
    (heq : ∀ x ∈ S, ∀ᶠ n in atTop, A n x = F x) (x : X) :
    Tendsto (fun n => A n x) atTop (𝓝 (F x)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hB₀ := (norm_nonneg (A 0)).trans (hB 0)
  let C := B + ‖F‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hd x) (ε / C) (div_pos hε hC)
  have hclose : ‖x - y‖ * C < ε := (lt_div_iff₀ hC).1 (by rwa [dist_eq_norm] at hxy)
  filter_upwards [heq y hy] with n hn
  rw [dist_eq_norm]
  have ha : A n x - F x = A n (x - y) + F (y - x) := by
    rw [map_sub, map_sub, hn]
    abel
  calc
    ‖A n x - F x‖ = ‖A n (x - y) + F (y - x)‖ := congrArg norm ha
    _ ≤ ‖A n (x - y)‖ + ‖F (y - x)‖ := norm_add_le _ _
    _ ≤ B * ‖x - y‖ + ‖F‖ * ‖y - x‖ :=
      add_le_add ((A n).le_of_opNorm_le (hB n) _) (F.le_opNorm _)
    _ ≤ ‖x - y‖ * C := by rw [norm_sub_rev y x]; dsimp [C]; nlinarith [norm_nonneg (x - y)]
    _ < ε := hclose

end ScalarPlusNuclear.Proofs

end

-- LiftingSchedule
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ACRun}

private def inclusionCLM {P Q : Submodule ℝ X} (h : P ≤ Q) : P →L[ℝ] Q :=
  P.subtypeL.codRestrict Q fun x => h x.prop

private theorem inclusionCLM_norm_le {P Q : Submodule ℝ X} (h : P ≤ Q) :
    ‖inclusionCLM h‖ ≤ 1 := by
  refine (inclusionCLM h).opNorm_le_bound zero_le_one fun x => ?_
  change ‖x‖ ≤ 1 * ‖x‖
  rw [one_mul]

private theorem cast_block_admissible {d e : ℕ} (h : d = e) (b : ACBlock d)
    {κ : ℝ} (hb : b.admissible κ) : (cast (congrArg ACBlock h) b).admissible κ := by
  subst e
  exact hb

private theorem cast_block_extend {d e f : ℕ} (h : d = e)
    (b : ACBlock d) (a : ACBlock f) {M : ℝ} (hExt : ACBlock.extension a.S b.R M) :
    ACBlock.extension a.S (cast (congrArg ACBlock h) b).R M := by
  subst e
  exact hExt

private theorem split_stage_maps (c : Construction r X) {m : ℕ} (hm : 0 < m)
    {P Q : Submodule ℝ X} (hP : P = c.E m) (hQ : Q = c.P m 1 0) :
    ∃ (I : P →L[ℝ] Q) (J : Hilb ℝ (2 * m) →L[ℝ] Q),
      (∀ x : P, (I x).val = x.val) ∧ (∀ h, (J h).val = c.J m h) ∧
      (∀ (x : P) h, ‖I x + J h‖ = ‖x‖ + ‖h‖) ∧
      ∀ q : Q, ∃ x h, I x + J h = q := by
  have hs : Q = P ⊔ LinearMap.range (c.J m).toLinearMap := by rw [hP, hQ, c.first m hm]
  have hPQ : P ≤ Q := le_sup_left.trans hs.ge
  let I := inclusionCLM hPQ
  let J := (c.J m).codRestrict Q fun h =>
    (show LinearMap.range (c.J m).toLinearMap ≤ Q from le_sup_right.trans hs.ge)
      (LinearMap.mem_range_self _ _)
  refine ⟨I,J,fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro x h
    exact c.hilbertSum m hm x.val (hP.le x.prop) h
  · intro q
    have hq : q.val ∈ P ⊔ LinearMap.range (c.J m).toLinearMap := hs.le q.prop
    obtain ⟨x,hx,_,⟨h,rfl⟩,heq⟩ := Submodule.mem_sup.mp hq
    exact ⟨⟨x,hx⟩, h, Subtype.ext heq⟩

private theorem reindex_graph {n d d' : ℕ} (hd : d = d') {E : Submodule ℝ X}
    (L : Hilb ℝ d' →L[ℝ] X) (U : Hilb ℝ d' →L[ℝ] Hilb ℝ (2 * n))
    (J : Hilb ℝ (2 * n) →L[ℝ] X) (hG : GraphPair E L U) :
    ∃ (L' : Hilb ℝ d →L[ℝ] X) (U' : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)),
      GraphPair E L' U' ∧ Set.range (L + J.comp U) = Set.range (L' + J.comp U') := by
  subst d
  exact ⟨L,U,hG,rfl⟩

private theorem lift_before (c : Construction r X) {j n i k d : ℕ}
    (hfirst : c.firstFrom j n i k)
    (b : ACBlock d) (hb : b.admissible r.κ)
    (hex : ∀ l, l < j → ACBlock.extension b.S (r.block l).R r.M)
    (F : c.P n i k →L[ℝ] Hilb ℝ d) (hF : CoordinateBound F)
    (G : Set X) (active : Prop)
    (hGraph : active → ∃ (L : Hilb ℝ d →L[ℝ] X) (U : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * i)),
      GraphPair (c.E i) L U ∧ G = Set.range (L + (c.J i).comp U))
    (hFzero : active → ∀ x : c.P n i k, x.val ∈ G → F x = 0) :
    ∃ A : c.P n i k →L[ℝ] b.V, (∀ x, b.adjoint (A x).val = F x) ∧
      ‖A‖ ≤ r.B ∧ (active → ∀ x : c.P n i k, x.val ∈ G → A x = 0) := by
  classical
  let T := quotientTime n i k
  let t₀ := hilbertTime i
  let B₀ := 2 * r.M / r.κ
  let bound (t : ℕ) := if active ∧ t₀ < t then B₀ + r.κ⁻¹ else B₀
  have hm : 0 ≤ r.M := zero_le_one.trans r.M_ge
  have hB₀ : 0 ≤ B₀ := div_nonneg (mul_nonneg (by norm_num) hm) r.κ_pos.le
  have hinv : 0 ≤ r.κ⁻¹ := inv_nonneg.mpr r.κ_pos.le
  have hBmin (t : ℕ) : B₀ ≤ bound t := by
    unfold bound
    split <;> linarith
  have hinvB (t : ℕ) : r.κ⁻¹ ≤ bound t := by
    refine le_trans ?_ (hBmin t)
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [r.M_ge]) r.κ_pos.le
  have hBmax (t : ℕ) : bound t ≤ r.B := by
    have hmax : B₀ + r.κ⁻¹ ≤ r.B := by
      unfold B₀ ACRun.B
      rw [inv_eq_one_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) r.κ_pos.le
    unfold bound
    split
    · exact hmax
    · linarith
  have hT : constructionChain c T = c.P n i k := constructionChain_before_quotient c hfirst.1
  have htarget {t : ℕ} (ht : t ≤ T) : constructionChain c t ≤ c.P n i k :=
    (constructionChain_monotone c ht).trans hT.le
  let Ft (t : ℕ) (ht : t ≤ T) := F.comp (inclusionCLM (htarget ht))
  have hFt (t : ℕ) (ht : t ≤ T) : CoordinateBound (Ft t ht) :=
    coordinateBound_comp_contraction hF (inclusionCLM_norm_le _)
  have hGmem (ha : active) {t : ℕ} (ht : t₀ < t) {x : X} (hx : x ∈ G) :
      x ∈ constructionChain c t := by
    obtain ⟨L,U,hLU,rfl⟩ := hGraph ha
    rcases hx with ⟨u,rfl⟩
    apply constructionChain_monotone c (Nat.succ_le_of_lt ht)
    rw [constructionChain_after_hilbert c hfirst.1.1, c.first i hfirst.1.1, Submodule.mem_sup]
    exact ⟨L u, hLU.2.2.1.2 u, c.J i (U u), ⟨U u,rfl⟩, rfl⟩
  have hbase : constructionChain c 0 = ⊥ := by
    have hh : hilbertTime 1 = 0 := rfl
    exact (hh ▸ constructionChain_before_hilbert c (n := 1) (by decide)).trans c.initial
  have hrun (t : ℕ) (ht : t ≤ T) :
      ∃ A : constructionChain c t →L[ℝ] b.V,
        ‖A‖ ≤ bound t ∧ (∀ x, b.adjoint (A x).val = Ft t ht x) ∧
        (active → t₀ < t → ∀ x : constructionChain c t, x.val ∈ G → A x = 0) := by
    induction t with
    | zero =>
      refine ⟨(0 : constructionChain c 0 →L[ℝ] b.V), ?_, ?_, fun _ ht' => (Nat.not_lt_zero _ ht').elim⟩
      · exact ContinuousLinearMap.opNorm_zero.trans_le (hB₀.trans (hBmin 0))
      · intro x
        have hx : x = 0 := Subtype.ext (by simpa [hbase] using x.prop)
        rw [hx, map_zero, map_zero]
        exact (blockAdjointLinear b).map_zero
    | succ t ih =>
      have ht' := Nat.le_of_succ_le ht
      obtain ⟨A,hA,hAadj,hAg⟩ := ih ht'
      have hPQ : constructionChain c t ≤ constructionChain c (t + 1) :=
        constructionChain_monotone c (Nat.le_succ t)
      have hrest (x : constructionChain c t) (hx : x.val ∈ constructionChain c (t + 1)) :
          b.adjoint (A x).val = Ft (t + 1) ht ⟨x.val,hx⟩ := hAadj x
      by_cases hs : active ∧ t = t₀
      · obtain ⟨hactive,rfl⟩ := hs
        obtain ⟨L,U,hLU,hGR⟩ := hGraph hactive
        have hi := hfirst.1.1
        have hP := constructionChain_before_hilbert c hi
        have hQ := constructionChain_after_hilbert c hi
        obtain ⟨I,J,hI,hJ,hN,hS⟩ := split_stage_maps c hi hP hQ
        let L₀ := L.codRestrict (constructionChain c t₀) (fun x => hP.ge (hLU.2.2.1.2 x))
        have hL₀ : ‖L₀‖ ≤ 1 := L₀.opNorm_le_bound zero_le_one
          fun x => L.le_of_opNorm_le hLU.2.2.1.1 x
        have hKA x : Ft (t₀ + 1) ht (I (L₀ x) + J (U x)) = 0 := by
          apply hFzero hactive
          change (I (L₀ x) + J (U x)).val ∈ G
          rw [Submodule.coe_add, hI,hJ,hGR]
          exact ⟨x,rfl⟩
        have hAa (x : constructionChain c t₀) :
            b.adjoint (A x).val = Ft (t₀ + 1) ht (I x) := by
          have he : I x = ⟨x.val,hPQ x.prop⟩ := Subtype.ext (hI x)
          rw [he]
          exact hrest x _
        have hAB : ‖A‖ ≤ B₀ := by simpa only [bound, lt_irrefl, and_false, ite_false] using hA
        obtain ⟨W,hW,hWadj,_,hWzero⟩ :=
          extend_graph_hilbert_sum_lift hb r.κ_pos I J hN hS (Ft (t₀ + 1) ht)
            (hFt _ ht) A hAa L₀ hL₀ U hLU.2.2.2 hKA hAB
        refine ⟨W, ?_, hWadj, fun _ _ x hx => ?_⟩
        · simpa only [bound, hactive, true_and, Nat.lt_succ_self, ite_true] using hW
        · rw [hGR] at hx
          obtain ⟨u,hu⟩ := hx
          have he : I (L₀ u) + J (U u) = x := by
            apply Subtype.ext
            rw [Submodule.coe_add, hI,hJ]
            exact hu
          rw [← he]
          exact hWzero u
      · have hkeep : active → t₀ < t + 1 → t₀ < t := by
          intro ha ht₀
          by_contra! hn'
          have ht₀' : t = t₀ := by omega
          exact hs ⟨ha,ht₀'⟩
        have hsB : bound (t + 1) = bound t := by
          unfold bound
          have he : (active ∧ t₀ < t + 1) ↔ (active ∧ t₀ < t) :=
            ⟨fun h => ⟨h.1,hkeep h.1 h.2⟩, fun h => ⟨h.1,h.2.trans (Nat.lt_succ_self _)⟩⟩
          simp only [he]
        have done (W : constructionChain c (t + 1) →L[ℝ] b.V)
            (hw : ‖W‖ ≤ bound t)
            (hwadj : ∀ q, b.adjoint (W q).val = Ft (t + 1) ht q)
            (hwres : ∀ (x : constructionChain c t)
              (hx : x.val ∈ constructionChain c (t + 1)), W ⟨x.val,hx⟩ = A x) :
            ∃ A' : constructionChain c (t + 1) →L[ℝ] b.V, ‖A'‖ ≤ bound (t + 1) ∧
              (∀ x, b.adjoint (A' x).val = Ft (t + 1) ht x) ∧
              (active → t₀ < t + 1 → ∀ x : constructionChain c (t + 1),
                x.val ∈ G → A' x = 0) := by
          refine ⟨W, by rwa [hsB], hwadj, fun ha hlt x hx => ?_⟩
          let x₀ : constructionChain c t := ⟨x.val,hGmem ha (hkeep ha hlt) hx⟩
          have he : x = ⟨x₀.val,x.prop⟩ := Subtype.ext rfl
          rw [he, hwres x₀ x.prop]
          exact hAg ha (hkeep ha hlt) x₀ hx
        rcases constructionChain_location t with ⟨m,hm,htm⟩ | ⟨m,p,q,hsched,htm⟩
        · have hP : constructionChain c t = c.E m := htm ▸ constructionChain_before_hilbert c hm
          have hQ : constructionChain c (t + 1) = c.P m 1 0 :=
            htm ▸ constructionChain_after_hilbert c hm
          obtain ⟨I,J,hI,_,hN,hS⟩ := split_stage_maps c hm hP hQ
          have hAa (x : constructionChain c t) :
              b.adjoint (A x).val = Ft (t + 1) ht (I x) := by
            have he : I x = ⟨x.val,hPQ x.prop⟩ := Subtype.ext (hI x)
            rw [he]
            exact hrest x _
          obtain ⟨W,hW,hWadj,hWres⟩ :=
            extend_hilbert_sum_lift hb r.κ_pos I J hN hS (Ft (t + 1) ht)
              (hFt _ ht) A hAa hA (hinvB t)
          exact done W hW hWadj fun x hx =>
            (congrArg W (Subtype.ext (hI x).symm : ⟨x.val,hx⟩ = I x)).trans (hWres x)
        · have hlt : c.idx m p q < j := quotientIndex_lt_before_firstFrom c hfirst hsched
            (by rw [← htm]; exact Nat.lt_of_succ_le ht)
          let b' := cast (congrArg ACBlock (c.agreement m p q hsched)) (r.block (c.idx m p q))
          let D' := (c.entries p q).operator (c.J p)
          have hb' : b'.admissible r.κ := cast_block_admissible (c.agreement m p q hsched) _ (r.valid.1 _)
          have hExt' : ACBlock.extension b.S b'.R r.M := cast_block_extend (c.agreement m p q hsched) _ _ (hex _ hlt)
          have hquot : QuotientStep c.η b' D' (constructionChain c t)
              (constructionChain c (t + 1)) := by
            rw [htm, constructionChain_before_quotient c hsched,
              constructionChain_after_quotient c hsched]
            exact c.quotient m p q hsched
          obtain ⟨W,hW,hWadj,hWres⟩ := extend_earlier_quotient_lift b' b hb' hb r.κ_pos
            hm c.η_pos.le c.small (hBmin t) hExt' hquot (Ft (t + 1) ht)
            (hFt _ ht) A hA hrest
          exact done W hW hWadj hWres
  obtain ⟨A,hA,hAadj,hAg⟩ := hrun T le_rfl
  let res := A.comp (inclusionCLM hT.ge)
  refine ⟨res, ?_, ?_, fun ha x hx => ?_⟩
  · intro x
    have h := hAadj (inclusionCLM hT.ge x)
    have he : inclusionCLM (htarget (show T ≤ T from le_rfl)) (inclusionCLM hT.ge x) = x :=
      Subtype.ext rfl
    change b.adjoint (res x).val = _
    exact h.trans (congrArg F he)
  · exact ((A.opNorm_comp_le _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (inclusionCLM_norm_le _))).trans (hA.trans (hBmax T))
  · exact hAg ha (hilbertTime_lt_quotientTime_origin hfirst.1) (inclusionCLM hT.ge x) hx

theorem lemma41 : ScalarPlusNuclear.Lemma41 := by
  intro r X _ _ _ c j n i k hfirst F hF
  let e := c.entries i k
  let D := e.operator (c.J i)
  let G := Set.range D
  let active := c.idx n i k = j ∧ e.U.isSome = true ∧ KillsRange D F
  have hGraph : active → ∃ (L : Hilb ℝ (r.dim j) →L[ℝ] X)
      (U : Hilb ℝ (r.dim j) →L[ℝ] Hilb ℝ (2 * i)),
      GraphPair (c.E i) L U ∧ G = Set.range (L + (c.J i).comp U) := by
    intro ha
    have hd : r.dim j = e.d := by rw [← ha.1]; exact c.agreement n i k hfirst.1
    have ha' := ha.2.1
    have hallowed := (c.lists i hfirst.1.1).1 k
    change e.allowed (c.E i) at hallowed
    cases hU : e.U with
    | none => simp [hU] at ha'
    | some U =>
      have hGp : GraphPair (c.E i) e.L U := by simpa only [Entry.allowed, hU] using hallowed
      have hG : G = Set.range (e.L + (c.J i).comp U) := by simp only [G,D,Entry.operator,hU]
      rw [hG]
      exact reindex_graph hd e.L U (c.J i) hGp
  obtain ⟨A,hA,hAfilled,hAg⟩ := lift_before c hfirst (r.block j) (r.valid.1 j)
    (fun l hl => (r.valid.2 l j hl).1) F hF G active hGraph (fun ha => ha.2.2)
  exact ⟨A,hA,hAfilled, fun hij hsome hzero => hAg ⟨hij,hsome,hzero⟩⟩

end ScalarPlusNuclear.Proofs

end

-- GraphDistances
noncomputable section

open Metric
namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem distance_from_trace {d : ℕ} (D : Hilb ℝ d →L[ℝ] X)
    (T : X →L[ℝ] X) (K : ℝ)
    (ht : ∀ F : X →L[ℝ] Hilb ℝ d, CoordinateBound F → F.comp D = 0 → TraceBound D T F K) :
    Real.sqrt (∑ a : Fin d, infDist (T (D (unitVec ℝ a))) (Set.range D) ^ 2) ≤ K * ‖T‖ := by
  let G := LinearMap.range D.toLinearMap
  have : FiniteDimensional ℝ G := by dsimp [G]; infer_instance
  have : IsClosed (G : Set X) := G.closed_of_finiteDimensional
  let Q : X →L[ℝ] X ⧸ G := G.mkQL
  have hQ : ‖Q‖ ≤ 1 := Q.opNorm_le_bound zero_le_one fun x =>
    (Submodule.Quotient.norm_mk_le G x).trans_eq (one_mul _).symm
  have hnorm (x : X) : ‖Q x‖ = infDist x (Set.range D) :=
    QuotientAddGroup.norm_mk x
  obtain ⟨F, hF, htest⟩ := exists_coordinate_test
    (fun a : Fin d => Q (T (D (unitVec ℝ a))))
  have hbound : CoordinateBound (F.comp Q) := by
    refine (Finset.sum_le_sum fun a _ => ?_).trans hF
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [← ContinuousLinearMap.comp_assoc]
    exact (((EuclideanSpace.proj a).comp F).opNorm_comp_le Q).trans
      (mul_le_of_le_one_right (norm_nonneg _) hQ)
  have hkill : (F.comp Q).comp D = 0 := by
    ext x
    have hz : Q (D x) = 0 := (Submodule.Quotient.mk_eq_zero G).mpr ⟨x, rfl⟩
    simp [hz]
  have h := ht (F.comp Q) hbound hkill
  rw [TraceBound, trace_eq_sum_coordinates] at h
  change |∑ a : Fin d, F (Q (T (D (unitVec ℝ a)))) a| ≤ K * ‖T‖ at h
  rw [htest] at h
  simpa only [hnorm, abs_of_nonneg (Real.sqrt_nonneg _)] using h

private theorem infDist_range_le_norm {d : ℕ} (D : Hilb ℝ d →L[ℝ] X) (x : X) :
    infDist x (Set.range D) ≤ ‖x‖ := by
  rw [← dist_zero_right]
  apply infDist_le_dist_of_mem
  exact ⟨0, map_zero _⟩

private theorem graphDist_compare {d : ℕ} (D D' : Hilb ℝ d →L[ℝ] X)
    (hD' : ∀ h, ‖h‖ ≤ ‖D' h‖) (x x' : X) :
    infDist x (Set.range D) ≤
      infDist x' (Set.range D') + ‖x - x'‖ + ‖D - D'‖ * (2 * ‖x'‖) := by
  have hδ : 0 < 1 + ‖D - D'‖ := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / (1 + ‖D - D'‖)
  have hδpos : 0 < δ := div_pos hε hδ
  obtain ⟨_, ⟨h,rfl⟩, hnear⟩ := (infDist_lt_iff
    (show (Set.range D').Nonempty from ⟨D' 0, 0, rfl⟩)).mp
      (lt_add_of_pos_right (infDist x' (Set.range D')) hδpos)
  rw [dist_eq_norm] at hnear
  have hhl : ‖h‖ ≤ 2 * ‖x'‖ + δ := by
    have H := norm_sub_le x' (x' - D' h)
    rw [sub_sub_cancel] at H
    linarith [hD' h, infDist_range_le_norm D' x']
  have h1 := norm_sub_le (x - D' h) (D h - D' h)
  rw [sub_sub_sub_cancel_right] at h1
  have h2 := norm_sub_le (x - x') (D' h - x')
  rw [sub_sub_sub_cancel_right, norm_sub_rev (D' h)] at h2
  have h3 : ‖D h - D' h‖ ≤ ‖D - D'‖ * (2 * ‖x'‖ + δ) := by
    have H := (D - D').le_opNorm h
    change ‖D h - D' h‖ ≤ _ at H
    exact H.trans (mul_le_mul_of_nonneg_left hhl (norm_nonneg _))
  have h4 : δ * (1 + ‖D - D'‖) = ε := div_mul_cancel₀ _ hδ.ne'
  have h5 := infDist_le_dist_of_mem (show D h ∈ Set.range D from ⟨h,rfl⟩)
    (x := x)
  rw [dist_eq_norm] at h5
  nlinarith

private theorem unitVec_norm {d : ℕ} (a : Fin d) : ‖unitVec ℝ a‖ = 1 := by
  simp [unitVec]

private theorem graph_bounds {r : ACRun} (c : Construction r X) {n d : ℕ} (hn : 0 < n)
    {L : Hilb ℝ d →L[ℝ] X} {U : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)}
    (hG : GraphPair (c.E n) L U) :
    let D := L + (c.J n).comp U
    ‖D‖ ≤ 2 ∧ ∀ h, ‖h‖ ≤ ‖D h‖ := by
  dsimp only
  have hnorm (h : Hilb ℝ d) : ‖(L + (c.J n).comp U) h‖ = ‖L h‖ + ‖h‖ := by
    change ‖L h + c.J n (U h)‖ = _
    rw [c.hilbertSum n hn _ (hG.2.2.1.2 h), hG.2.2.2]
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h => ?_, fun h => ?_⟩
  · rw [hnorm]
    linarith [L.le_of_opNorm_le hG.2.2.1.1 h]
  · rw [hnorm]
    exact le_add_of_nonneg_left (norm_nonneg _)

private theorem graph_dist_bound {d : ℕ} (D : Hilb ℝ d →L[ℝ] X) (hD : ‖D‖ ≤ 2)
    (T : X →L[ℝ] X) (i : Fin d) :
    infDist (T (D (unitVec ℝ i))) (Set.range D) ≤ 2 * ‖T‖ := by
  refine (infDist_range_le_norm _ _).trans ((T.le_opNorm _).trans ?_)
  have h := D.le_of_opNorm_le hD (unitVec ℝ i)
  rw [unitVec_norm, mul_one] at h
  simpa only [mul_comm (‖T‖) (2 : ℝ)] using mul_le_mul_of_nonneg_left h (norm_nonneg T)

theorem corollary52_of_lemma51 (h51 : ScalarPlusNuclear.Lemma51) :
    ScalarPlusNuclear.Corollary52 := by
  intro r X _ _ _ c n d L U hn hG T
  let D := L + (c.J n).comp U
  change Real.sqrt (∑ a : Fin d, infDist (T (D (unitVec ℝ a))) (Set.range D) ^ 2) ≤ _
  have hK : 0 ≤ c.K := by
    unfold Construction.K ACRun.B
    have := r.M_ge
    have := r.κ_pos
    have := c.η_pos
    positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hK (norm_nonneg _), le_of_forall_pos_le_add fun ε hε => ?_⟩
  let B := 1 + 40 * (d : ℝ) * ‖T‖ ^ 2
  have hB : 0 < B := by unfold B; positivity
  let δ := ε / B
  have hδ : 0 < δ := div_pos hε hB
  obtain ⟨k, L', U', hk, hL', hU'⟩ := (c.lists n hn).2.1 d L U hG δ hδ
  let D' := L' + (c.J n).comp U'
  have hG' : GraphPair (c.E n) L' U' := by
    have H := (c.lists n hn).1 k
    rw [hk] at H
    exact H
  have htrace := (h51 r X c n k hn).1
  have hlisted : ∀ F : X →L[ℝ] Hilb ℝ d, CoordinateBound F →
      F.comp D' = 0 → TraceBound D' T F c.K := by
    rw [hk] at htrace
    exact htrace rfl T
  have hsum := (Real.sqrt_le_iff.mp (distance_from_trace D' T c.K hlisted)).2
  have hJ : ‖c.J n‖ ≤ 1 := (c.J n).opNorm_le_bound zero_le_one fun h => by
    simpa using (c.hilbertSum n hn 0 (c.E n).zero_mem h).le
  have hDdif : ‖D - D'‖ ≤ 2 * δ := by
    have heq : D - D' = (L - L') + (c.J n).comp (U - U') := by
      ext x
      change L x + c.J n (U x) - (L' x + c.J n (U' x)) =
        L x - L' x + c.J n (U x - U' x)
      rw [map_sub]
      abel
    rw [heq]
    have h := ((c.J n).opNorm_comp_le (U - U')).trans
      (mul_le_of_le_one_left (norm_nonneg _) hJ)
    linarith [norm_add_le (L - L') ((c.J n).comp (U - U'))]
  have hD := (graph_bounds c hn hG).1
  obtain ⟨hD'norm, hD'lower⟩ := graph_bounds c hn hG'
  let t := ‖T‖
  let distD (a : Fin d) := infDist (T (D (unitVec ℝ a))) (Set.range D)
  let distD' (a : Fin d) := infDist (T (D' (unitVec ℝ a))) (Set.range D')
  have hcomp (a : Fin d) : distD a ≤ distD' a + 10 * t * δ := by
    let e := unitVec ℝ a
    have hcol : ‖T (D e) - T (D' e)‖ ≤ t * ‖D - D'‖ := by
      rw [← map_sub]
      apply (T.le_opNorm _).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [sub_apply, e, unitVec_norm, mul_one] using
        (D - D').le_opNorm e
    have hz' : ‖T (D' e)‖ ≤ 2 * t := by
      refine (T.le_opNorm _).trans ?_
      have h := D'.le_of_opNorm_le hD'norm e
      have he : ‖e‖ = 1 := unitVec_norm a
      rw [he, mul_one] at h
      simpa only [t, mul_comm (‖T‖) (2 : ℝ)] using
        mul_le_mul_of_nonneg_left h (norm_nonneg T)
    have hlast := mul_le_mul (show ‖D - D'‖ ≤ 2 * δ from hDdif)
      (show 2 * ‖T (D' e)‖ ≤ 4 * t by linarith) (by positivity) (by positivity)
    have hcol' := hcol.trans (mul_le_mul_of_nonneg_left hDdif (norm_nonneg T))
    have h := graphDist_compare D D' hD'lower (T (D e)) (T (D' e))
    change distD a ≤ distD' a + _ + _ at h
    nlinarith
  have hsq (a : Fin d) : distD a ^ 2 ≤ distD' a ^ 2 + 40 * t ^ 2 * δ := by
    have ha : 0 ≤ distD a := infDist_nonneg
    have ha' : 0 ≤ distD' a := infDist_nonneg
    have hsum_upper : distD a + distD' a ≤ 4 * t := by
      linarith [graph_dist_bound D hD T a, graph_dist_bound D' hD'norm T a]
    have hgap : distD a - distD' a ≤ 10 * t * δ := by linarith [hcomp a]
    have hmul := mul_le_mul hgap hsum_upper (add_nonneg ha ha') (by positivity)
    nlinarith
  have heps : 40 * (d : ℝ) * t ^ 2 * δ ≤ ε := by
    have heq : δ * B = ε := div_mul_cancel₀ _ hB.ne'
    dsimp only [B, t] at heq ⊢
    nlinarith
  change ∑ a : Fin d, distD a ^ 2 ≤ _
  calc
    (∑ a : Fin d, distD a ^ 2) ≤ ∑ a : Fin d, (distD' a ^ 2 + 40 * t ^ 2 * δ) :=
      Finset.sum_le_sum fun a _ => hsq a
    _ = (∑ a : Fin d, distD' a ^ 2) + 40 * (d : ℝ) * t ^ 2 * δ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    _ ≤ (c.K * ‖T‖) ^ 2 + ε := add_le_add hsum heps

end ScalarPlusNuclear.Proofs

end

-- ScalarReduction
noncomputable section

open Filter Topology

namespace ScalarPlusNuclear.Proofs

def columnNorm {d : ℕ} (f : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, f i ^ 2)

private theorem columnNorm_eq {d : ℕ} (f : Fin d → ℝ) :
    columnNorm f = ‖(WithLp.toLp 2 f : Hilb ℝ d)‖ := by
  unfold columnNorm
  rw [← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 f : Hilb ℝ d)]
  exact Real.sqrt_sq (norm_nonneg _)

theorem columnNorm_mono {d : ℕ} {f g : Fin d → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    columnNorm f ≤ columnNorm g := by
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
    (sq_le_sq₀ (hf i) ((hf i).trans (hfg i))).2 (hfg i))

theorem columnNorm_add_le {d : ℕ} (f g : Fin d → ℝ) :
    columnNorm (f + g) ≤ columnNorm f + columnNorm g := by
  simp only [columnNorm_eq]
  exact norm_add_le (WithLp.toLp 2 f : Hilb ℝ d) (WithLp.toLp 2 g : Hilb ℝ d)

private theorem columnNorm_mul {d : ℕ} (t : ℝ) (ht : 0 ≤ t) (f : Fin d → ℝ) :
    columnNorm (t • f) = t * columnNorm f := by
  simp only [columnNorm_eq]
  exact (norm_smul t (WithLp.toLp (2 : ENNReal) f : Hilb ℝ d)).trans
    (congrArg (· * _) (Real.norm_of_nonneg ht))

private theorem sum_sq_embedding_le {d m : ℕ} (e : Fin d ↪ Fin m) (f : Fin m → ℝ) :
    ∑ i, (f (e i)) ^ 2 ≤ ∑ i, (f i) ^ 2 := by
  rw [← Finset.sum_map Finset.univ e (fun i => (f i) ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _

private theorem extendByZero_value {d m : ℕ} (e : Fin d ↪ Fin m) (x : Hilb ℝ d)
    (i : Fin d) : (padded e x) (e i) = x i := by
  rw [padded_coord]
  simp [e.injective.eq_iff]

private theorem norm_le_of_disjoint_embeddings {d m : ℕ} (e₁ e₂ : Fin d ↪ Fin m)
    (he : ∀ i, e₁ i ∉ Set.range e₂) (h₁ h₂ : Hilb ℝ d) :
    ‖h₁‖ ≤ ‖padded e₁ h₁ -
      padded e₂ h₂‖ := by
  let x := padded e₁ h₁ -
    padded e₂ h₂
  have hx : ∀ i, x (e₁ i) = h₁ i := by
    intro i
    change (padded e₁ h₁) (e₁ i) -
      (padded e₂ h₂) (e₁ i) = _
    rw [extendByZero_value, padded_outside (he i), sub_zero]
  change ‖h₁‖ ≤ ‖x‖
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simpa only [hx] using sum_sq_embedding_le e₁ (WithLp.ofLp x)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem norm_le_infDistances {d : ℕ} (D₁ D₂ : Hilb ℝ d →L[ℝ] X)
    (hsep : ∀ h₁ h₂, ‖D₁ h₁‖ ≤ 2 * ‖D₁ h₁ - D₂ h₂‖) (x : X) :
    ‖x‖ ≤ 3 * Metric.infDist x (Set.range D₁) + 2 * Metric.infDist x (Set.range D₂) := by
  let a := Metric.infDist x (Set.range D₁)
  let b := Metric.infDist x (Set.range D₂)
  have hdist (h₁ h₂ : Hilb ℝ d) : ‖x‖ ≤ 3 * dist x (D₁ h₁) + 2 * dist x (D₂ h₂) := by
    have h₁' : ‖x‖ ≤ ‖x - D₁ h₁‖ + ‖D₁ h₁‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - D₁ h₁) (D₁ h₁)
    have h₂' : ‖D₁ h₁ - D₂ h₂‖ ≤ ‖x - D₁ h₁‖ + ‖x - D₂ h₂‖ := by
      simpa only [← dist_eq_norm] using dist_triangle_left (D₁ h₁) (D₂ h₂) x
    rw [dist_eq_norm, dist_eq_norm]
    linarith [hsep h₁ h₂]
  have hfirst (h₂ : Hilb ℝ d) : (‖x‖ - 2 * dist x (D₂ h₂)) / 3 ≤ a := by
    refine (Metric.le_infDist (Set.range_nonempty D₁)).2 ?_
    rintro _ ⟨h₁, rfl⟩
    linarith [hdist h₁ h₂]
  have hsecond : (‖x‖ - 3 * a) / 2 ≤ b := by
    refine (Metric.le_infDist (Set.range_nonempty D₂)).2 ?_
    rintro _ ⟨h₂, rfl⟩
    linarith [hfirst h₂]
  change ‖x‖ ≤ 3 * a + 2 * b
  linarith

private theorem shifted_graph_distance {d : ℕ} (L B : Hilb ℝ d →L[ℝ] X)
    (T : X →L[ℝ] X) (a : ℝ) (u : Hilb ℝ d) :
    let S := T - a • ContinuousLinearMap.id ℝ X
    let D := L + B
    Metric.infDist (S (L u)) (Set.range D) ≤
      Metric.infDist (T (D u)) (Set.range D) + ‖S (B u)‖ := by
  dsimp only
  let S := T - a • ContinuousLinearMap.id ℝ X
  let D := L + B
  let x := S (L u)
  change Metric.infDist x (Set.range D) ≤ Metric.infDist (T (D u)) (Set.range D) + ‖S (B u)‖
  have h : Metric.infDist x (Set.range D) - ‖S (B u)‖ ≤ Metric.infDist (T (D u)) (Set.range D) := by
    refine (Metric.le_infDist (Set.range_nonempty D)).2 ?_
    rintro z ⟨v, rfl⟩
    have hs : x - D (v - a • u) = (T (D u) - D v) - S (B u) := by
      simp only [x, D, S, map_sub, map_smul, add_apply,
        sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        map_add, smul_add]
      abel
    have h₁ := Metric.infDist_le_dist_of_mem (Set.mem_range_self (v - a • u) (f := D))
      (x := x)
    rw [dist_eq_norm, hs] at h₁
    rw [dist_eq_norm]
    linarith [norm_sub_le (T (D u) - D v) (S (B u))]
  linarith

/-- The scalar estimate on a Hilbert summand controls all contractions into the same stage. -/
theorem summing_bound_at_stage [CompleteSpace X] (h52 : ScalarPlusNuclear.Corollary52)
    {r : ACRun} (c : Construction r X) (T : X →L[ℝ] X) {n : ℕ} (hn : 0 < n)
    {a : ℝ}
    (ha : Real.sqrt (∑ i : Fin (2 * n), ‖(T - a • ContinuousLinearMap.id ℝ X)
      (c.J n (unitVec ℝ i))‖ ^ 2) ≤ 17 * c.K * ‖T‖)
    {d : ℕ} (hd : d ≤ n) (L : Hilb ℝ d →L[ℝ] X) (hL : IsContractionInto (c.E n) L) :
    Real.sqrt (∑ i : Fin d, ‖(T - a • ContinuousLinearMap.id ℝ X) (L (unitVec ℝ i))‖ ^ 2) ≤
      90 * c.K * ‖T‖ := by
  have hK : 0 ≤ c.K := by
    unfold Construction.K ACRun.B
    have hM := r.M_ge
    have hκ := r.κ_pos
    have hη := c.η_pos
    positivity
  by_cases hd₀ : d = 0
  · subst d
    simp
    positivity
  let e₁ : Fin d ↪ Fin (2 * n) := Fin.castLEEmb (by omega)
  let e₂ : Fin d ↪ Fin (2 * n) :=
    ⟨fun i => ⟨i.val + n, by have := i.isLt; omega⟩,
      fun i j h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))⟩
  let U (e : Fin d ↪ Fin (2 * n)) := padded e
  let B (e : Fin d ↪ Fin (2 * n)) := (c.J n).comp (U e).toContinuousLinearMap
  let D (e : Fin d ↪ Fin (2 * n)) := L + B e
  let S := T - a • ContinuousLinearMap.id ℝ X
  let x := fun i : Fin d => S (L (unitVec ℝ i))
  let δ (e : Fin d ↪ Fin (2 * n)) := fun i : Fin d => Metric.infDist (x i) (Set.range (D e))
  have hsep (h₁ h₂ : Hilb ℝ d) : ‖D e₁ h₁‖ ≤ 2 * ‖D e₁ h₁ - D e₂ h₂‖ := by
    have he (i : Fin d) : e₁ i ∉ Set.range e₂ := by
      rintro ⟨j, hj⟩
      have hj' : j.val + n = i.val := congrArg Fin.val hj
      have hi := i.isLt
      omega
    have hUd := norm_le_of_disjoint_embeddings e₁ e₂ he h₁ h₂
    have hloc : D e₁ h₁ - D e₂ h₂ = L (h₁ - h₂) + c.J n (U e₁ h₁ - U e₂ h₂) := by
      simp only [D, B, add_apply, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, map_sub]
      abel
    rw [hloc, c.hilbertSum n hn _ (hL.2 _)]
    change ‖L h₁ + c.J n (U e₁ h₁)‖ ≤ 2 * (‖L (h₁ - h₂)‖ + ‖U e₁ h₁ - U e₂ h₂‖)
    rw [c.hilbertSum n hn _ (hL.2 _), (U e₁).norm_map]
    have hcon : ‖L h₁‖ ≤ ‖h₁‖ :=
      (L.le_opNorm h₁).trans (by simpa using mul_le_mul_of_nonneg_right hL.1 (norm_nonneg h₁))
    linarith [norm_nonneg (L (h₁ - h₂))]
  have hδ (e : Fin d ↪ Fin (2 * n)) : columnNorm (δ e) ≤ 18 * c.K * ‖T‖ := by
    have hg : GraphPair (c.E n) L (U e).toContinuousLinearMap :=
      ⟨Nat.pos_of_ne_zero hd₀, by omega, hL, (U e).norm_map⟩
    let p (i : Fin d) := Metric.infDist (T (D e (unitVec ℝ i))) (Set.range (D e))
    let q (i : Fin d) := ‖S (B e (unitVec ℝ i))‖
    have hp : columnNorm p ≤ c.K * ‖T‖ := h52 r X c n d L (U e).toContinuousLinearMap hn hg T
    have hq : columnNorm q ≤ 17 * c.K * ‖T‖ := by
      have he (i : Fin d) : U e (unitVec ℝ i) = unitVec ℝ (e i) :=
        padded_unit e i
      apply le_trans _ ha
      apply Real.sqrt_le_sqrt
      simpa only [q, B, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, he]
        using sum_sq_embedding_le e (fun i : Fin (2 * n) => ‖S (c.J n (unitVec ℝ i))‖)
    have hmono : columnNorm (δ e) ≤ columnNorm (p + q) :=
      columnNorm_mono (fun _ => Metric.infDist_nonneg)
        (fun i => shifted_graph_distance L (B e) T a (unitVec ℝ i))
    linarith [columnNorm_add_le p q]
  have hfinal : columnNorm (fun i => ‖x i‖) ≤ columnNorm ((3 : ℝ) • δ e₁ + (2 : ℝ) • δ e₂) :=
    columnNorm_mono (fun _ => norm_nonneg _) (fun i => norm_le_infDistances _ _ hsep (x i))
  change columnNorm (fun i => ‖x i‖) ≤ _
  have := columnNorm_add_le ((3 : ℝ) • δ e₁) ((2 : ℝ) • δ e₂)
  rw [columnNorm_mul 3 (by norm_num), columnNorm_mul 2 (by norm_num)] at this
  linarith [hδ e₁, hδ e₂]

end ScalarPlusNuclear.Proofs

end

-- CutAverages
noncomputable section

namespace ScalarPlusNuclear.Proofs

private def toggle {ι : Type} [DecidableEq ι] (i : ι) : (ι → Bool) ≃ (ι → Bool) := by
  let flip (f : ι → Bool) (j : ι) := if j = i then !f j else f j
  have hflip : Function.Involutive flip := by
    intro f
    funext j
    by_cases h : j = i <;> simp [flip, h]
  exact ⟨flip, flip, hflip, hflip⟩

/-- The squared entries across a uniformly chosen cut count each off-diagonal entry
once among the four assignments of signs to its two indices. -/
theorem off_diagonal_le_four_mul_cut_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℝ) {C : ℝ}
    (hC : ∀ f : ι → Bool, (∑ k, ∑ i, if f i = true ∧ f k = false then A k i else 0) ≤ C) :
    (∑ k, ∑ i, if i = k then 0 else A k i) ≤ 4 * C := by
  classical
  let N : ℝ := Fintype.card (ι → Bool)
  let cut (k i : ι) (f : ι → Bool) := if f i = true ∧ f k = false then A k i else 0
  have hentry (k i : ι) :
      4 * (∑ f, cut k i f) = N * (if i = k then 0 else A k i) := by
    by_cases e : i = k
    · subst i
      simp [cut]
    · let a := toggle i
      let b := toggle k
      let F := cut k i
      have h₁ : (∑ f, F (a f)) = ∑ f, F f := a.sum_comp F
      have h₂ : (∑ f, F (b f)) = ∑ f, F f := b.sum_comp F
      have h₃ : (∑ f, F (a (b f))) = ∑ f, F f := (b.trans a).sum_comp F
      have h₄ (f : ι → Bool) : F f + F (a f) + F (b f) + F (a (b f)) = A k i := by
        cases hi : f i <;> cases hk : f k <;>
          simp [F, cut, a, b, toggle, e, Ne.symm e, hi, hk]
      rw [if_neg e]
      change 4 * (∑ f, F f) = _
      calc
        _ = (∑ f, F f) + (∑ f, F (a f)) + (∑ f, F (b f)) + ∑ f, F (a (b f)) := by
          rw [h₁, h₂, h₃]
          ring
        _ = ∑ f : ι → Bool, A k i := by simp_rw [← Finset.sum_add_distrib, h₄]
        _ = N * A k i := by simp [N, nsmul_eq_mul]
  have hcount :
      N * (∑ k, ∑ i, if i = k then 0 else A k i) = 4 * (∑ f, ∑ k, ∑ i, cut k i f) := by
    calc
      _ = ∑ k, ∑ i, N * (if i = k then 0 else A k i) := by simp_rw [Finset.mul_sum]
      _ = ∑ k, ∑ i, 4 * (∑ f, cut k i f) := by simp_rw [hentry]
      _ = 4 * (∑ k, ∑ i, ∑ f, cut k i f) := by simp_rw [Finset.mul_sum]
      _ = 4 * (∑ k, ∑ f, ∑ i, cut k i f) := by
        congr 1
        exact Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
      _ = 4 * (∑ f, ∑ k, ∑ i, cut k i f) := congrArg (4 * ·) Finset.sum_comm
  have hcuts : (∑ f, ∑ k, ∑ i, cut k i f) ≤ N * C := by
    simpa [N, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (ι → Bool))) (fun f _ => hC f)
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ)
    exact_mod_cast Fintype.card_pos (α := ι → Bool)
  apply le_of_mul_le_mul_left ?_ hN
  rw [hcount]
  calc
    _ ≤ 4 * (N * C) := mul_le_mul_of_nonneg_left hcuts (by norm_num)
    _ = N * (4 * C) := by ring

end ScalarPlusNuclear.Proofs

end

-- DiagonalApproximation
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem exists_nearest_coordinate {m : ℕ} (J : Hilb ℝ m →ₗᵢ[ℝ] X) (x : X) :
    ∃ y, ‖y‖ ≤ 2 * ‖x‖ ∧ ‖x - J y‖ = Metric.infDist x (Set.range J) := by
  let K := J '' Metric.closedBall (0 : Hilb ℝ m) (2 * ‖x‖)
  have hK : IsCompact K := (isCompact_closedBall _ _).image J.continuous
  have h0 : (0 : X) ∈ K := ⟨0, by simp [Metric.mem_closedBall, dist_self], map_zero _⟩
  obtain ⟨z, ⟨y, hy, rfl⟩, hdist⟩ := hK.exists_infDist_eq_dist ⟨0, h0⟩ x
  have hy' : ‖y‖ ≤ 2 * ‖x‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  refine ⟨y, hy', ?_⟩
  rw [← dist_eq_norm, ← hdist]
  refine le_antisymm ?_ (Metric.infDist_le_infDist_of_subset (Set.image_subset_range _ _) ⟨0, h0⟩)
  refine (Metric.le_infDist (Set.range_nonempty J)).2 ?_
  rintro _ ⟨v, rfl⟩
  by_cases hv : ‖v‖ ≤ 2 * ‖x‖
  · exact Metric.infDist_le_dist_of_mem ⟨v, by simpa [Metric.mem_closedBall, dist_eq_norm] using hv, rfl⟩
  · have hx : Metric.infDist x K ≤ ‖x‖ := by
      simpa only [dist_zero_right] using Metric.infDist_le_dist_of_mem h0 (x := x)
    have hJv : ‖v‖ ≤ dist x (J v) + ‖x‖ := by
      rw [← J.norm_map, dist_eq_norm, norm_sub_rev]
      simpa only [sub_add_cancel] using norm_add_le (J v - x) x
    linarith

private theorem partial_sq_le {m : ℕ} (s : Fin m → Bool) (x y : Hilb ℝ m)
    (hy : ∀ k, s k = false → y k = 0) :
    Real.sqrt (∑ k, if s k = false then (x k) ^ 2 else 0) ≤ ‖x - y‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (x - y)), EuclideanSpace.real_norm_sq_eq]
  apply Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_)
  by_cases hs : s k = false
  · simp [hs, hy k hs]
  · simp only [if_neg hs]
    exact sq_nonneg _

/-- The graph estimates for coordinate subspaces force a diagonal approximation
on each stage Hilbert space, with the column error bounded by (5K|T|). -/
theorem diagonal_approx_at_stage [CompleteSpace X] (h52 : ScalarPlusNuclear.Corollary52)
    {r : ACRun} (c : Construction r X) (T : X →L[ℝ] X) {n : ℕ} (hn : 0 < n) :
    ∃ a : Fin (2 * n) → ℝ, (∀ i, |a i| ≤ 2 * ‖T‖) ∧
      columnNorm (fun i => ‖T (c.J n (unitVec ℝ i)) - a i • c.J n (unitVec ℝ i)‖) ≤
        5 * c.K * ‖T‖ := by
  classical
  let J : Hilb ℝ (2 * n) →ₗᵢ[ℝ] X :=
    ⟨(c.J n).toLinearMap, fun h => by simpa using c.hilbertSum n hn 0 (c.E n).zero_mem h⟩
  let u := fun i : Fin (2 * n) => J (unitVec ℝ i)
  let b := c.K * ‖T‖
  have hb : 0 ≤ b := by
    dsimp [b, Construction.K, ACRun.B]
    have hM := r.M_ge
    have hκ := r.κ_pos
    have hη := c.η_pos
    positivity
  choose A hA hAr using fun i => exists_nearest_coordinate J (T (u i))
  let v := fun i : Fin (2 * n) => ‖T (u i) - J (A i)‖
  have hv : columnNorm v ≤ b := by
    let I := ContinuousLinearMap.id ℝ (Hilb ℝ (2 * n))
    have hp : GraphPair (c.E n) 0 I := ⟨by omega, le_rfl, ⟨by simp, by simp⟩, by simp [I]⟩
    have h52' := h52 r X c n (2 * n) 0 I hn hp T
    rw [columnNorm]
    simp only [v, hAr]
    simpa only [zero_add, ContinuousLinearMap.comp_id, I] using! h52'
  have hcut (s : Fin (2 * n) → Bool) :
      (∑ k, ∑ i, if s i = true ∧ s k = false then ((A i) k) ^ 2 else 0) ≤ (2 * b) ^ 2 := by
    let σ := {i : Fin (2 * n) // s i = true}
    let d := Fintype.card σ
    let e₀ := (Fintype.equivFin σ).symm
    let e : Fin d ↪ Fin (2 * n) := e₀.toEmbedding.trans (Function.Embedding.subtype _)
    let U : Hilb ℝ d →ₗᵢ[ℝ] Hilb ℝ (2 * n) := padded e
    let D := J.toContinuousLinearMap.comp U.toContinuousLinearMap
    let q (i : Fin (2 * n)) := Real.sqrt (∑ k, if s k = false then ((A i) k) ^ 2 else 0)
    have hq_nonneg (i : Fin (2 * n)) :
        0 ≤ ∑ k, if s k = false then ((A i) k) ^ 2 else 0 :=
      Finset.sum_nonneg (fun k _ => by split <;> positivity)
    have hd : d ≤ 2 * n := by simpa [d, σ] using Fintype.card_subtype_le (fun i => s i = true)
    have hD (j : Fin d) : D (unitVec ℝ j) = u (e j) := by
      change J (U (unitVec ℝ j)) = _
      exact congrArg J (padded_unit e j)
    have hp (j : Fin d) : q (e j) ≤ Metric.infDist (T (u (e j))) (Set.range D) + v (e j) := by
      have hpart : q (e j) ≤ Metric.infDist (J (A (e j))) (Set.range D) := by
        refine (Metric.le_infDist (Set.range_nonempty D)).2 ?_
        rintro _ ⟨h, rfl⟩
        rw [dist_eq_norm]
        change q (e j) ≤ ‖J (A (e j)) - J (U h)‖
        rw [← map_sub, J.norm_map]
        refine partial_sq_le s (A (e j)) (U h) fun k hk => ?_
        apply padded_outside
        rintro ⟨i, rfl⟩
        have hsi : s (e i) = true := (e₀ i).2
        simp [hsi] at hk
      apply hpart.trans
      have hh := Metric.infDist_le_infDist_add_dist (x := J (A (e j)))
        (y := T (u (e j))) (s := Set.range D)
      rw [dist_eq_norm, norm_sub_rev] at hh
      exact hh
    let f (j : Fin d) := Metric.infDist (T (u (e j))) (Set.range D)
    let v' (j : Fin d) := v (e j)
    have hf : columnNorm f ≤ b := by
      by_cases hd₀ : d = 0
      · have hzero : (∑ i : Fin d, f i ^ 2) = 0 :=
          Finset.sum_eq_zero fun i _ => False.elim (by have := i.isLt; omega)
        rw [columnNorm, hzero, Real.sqrt_zero]
        exact hb
      · have hgp : GraphPair (c.E n) 0 U.toContinuousLinearMap :=
          ⟨Nat.pos_of_ne_zero hd₀, hd, ⟨by simp, by simp⟩, U.norm_map⟩
        have h := h52 r X c n d 0 U.toContinuousLinearMap hn hgp T
        simp only [zero_add] at h
        change columnNorm (fun j => Metric.infDist (T (D (unitVec ℝ j))) (Set.range D)) ≤ b at h
        simpa only [hD, f] using h
    have hv' : columnNorm v' ≤ b := by
      apply le_trans _ hv
      apply Real.sqrt_le_sqrt
      change (∑ i, (v (e i)) ^ 2) ≤ ∑ i, (v i) ^ 2
      rw [← Finset.sum_map Finset.univ e (fun i => (v i) ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    have hq : columnNorm (q ∘ e) ≤ 2 * b := by
      have hmono : columnNorm (q ∘ e) ≤ columnNorm (f + v') :=
        columnNorm_mono (fun _ => Real.sqrt_nonneg _) hp
      linarith [columnNorm_add_le f v']
    have hsum :
        (∑ j : Fin d, (q (e j)) ^ 2) =
          ∑ k, ∑ i, if s i = true ∧ s k = false then ((A i) k) ^ 2 else 0 := by
      have hs₁ : (∑ j : Fin d, (q (e j)) ^ 2) = ∑ j : σ, (q j.val) ^ 2 :=
        Equiv.sum_comp e₀ (fun j : σ => (q j.val) ^ 2)
      rw [hs₁, Finset.sum_comm]
      simp_rw [q, Real.sq_sqrt (hq_nonneg _)]
      calc
        _ = ∑ i with s i = true, ∑ k, if s k = false then ((A i) k) ^ 2 else 0 :=
          (Finset.sum_subtype _ (by simp) _).symm
        _ = ∑ i, if s i = true then (∑ k, if s k = false then ((A i) k) ^ 2 else 0) else 0 :=
          Finset.sum_filter _ _
        _ = _ := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases h : s i = true <;> simp [h]
    exact hsum ▸ ((Real.sqrt_le_iff).mp hq).2
  have hoff := off_diagonal_le_four_mul_cut_bound (fun k i => ((A i) k) ^ 2) hcut
  let a (i : Fin (2 * n)) := A i i
  let v' (i : Fin (2 * n)) := ‖A i - a i • unitVec ℝ i‖
  have hv' : columnNorm v' ≤ 4 * b := by
    have hs (i : Fin (2 * n)) : v' i ^ 2 = ∑ k, if i = k then 0 else ((A i) k) ^ 2 := by
      dsimp only [v']
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      change ((A i) k - a i * (unitVec ℝ i) k) ^ 2 = _
      by_cases hk : i = k
      · subst k
        simp [a, unitVec, EuclideanSpace.single]
      · simp [a, hk, unitVec, EuclideanSpace.single]
    unfold columnNorm
    simp_rw [hs]
    rw [Finset.sum_comm]
    exact (Real.sqrt_le_iff).2 ⟨by positivity, by linarith only [hoff]⟩
  refine ⟨a, fun i => ?_, ?_⟩
  · have hau : |a i| ≤ ‖A i‖ := by simpa only [a, Real.norm_eq_abs] using PiLp.norm_apply_le (A i) i
    have hui : ‖u i‖ = 1 := by simp [u, unitVec, EuclideanSpace.single]
    exact hau.trans ((hA i).trans (by linarith [(T.le_opNorm (u i)).trans_eq (by rw [hui, mul_one])]))
  · let w (i : Fin (2 * n)) := ‖T (u i) - a i • u i‖
    have hmono : columnNorm w ≤ columnNorm (v + v') := by
      refine columnNorm_mono (fun _ => norm_nonneg _) fun i => ?_
      change ‖T (u i) - a i • u i‖ ≤ ‖T (u i) - J (A i)‖ + ‖A i - a i • unitVec ℝ i‖
      rw [← J.norm_map (A i - a i • unitVec ℝ i), map_sub, map_smul]
      simpa only [← dist_eq_norm] using dist_triangle (T (u i)) (J (A i)) (a i • u i)
    change columnNorm w ≤ _
    dsimp only [b] at hv hv'
    linarith [columnNorm_add_le v v']

end ScalarPlusNuclear.Proofs

end

-- PairGeometry
noncomputable section

open scoped RealInnerProductSpace

namespace ScalarPlusNuclear.Proofs

private theorem unit_inner {d : ℕ} (i j : Fin d) :
    ⟪unitVec ℝ i, unitVec ℝ j⟫ = if i = j then 1 else 0 := by
  simpa only [EuclideanSpace.basisFun_apply, unitVec] using
    (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal i j)

private def pairFactor : ℝ := (Real.sqrt 2)⁻¹

private theorem pairFactor_pos : 0 < pairFactor := by unfold pairFactor; positivity

private theorem pairFactor_sq : pairFactor ^ 2 = 1 / 2 := by
  rw [pairFactor, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem pair_sums_sq_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x y : X) : ‖pairFactor • (x + y)‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h₁ : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (norm_add_le x y)
  rw [norm_smul, Real.norm_of_nonneg pairFactor_pos.le, mul_pow, pairFactor_sq]
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private theorem orthonormal_pairs {n m : ℕ} (l r : Fin n ↪ Fin m) (h : ∀ i j, l i ≠ r j) :
    let plus (i : Fin n) := pairFactor • (unitVec ℝ (l i) + unitVec ℝ (r i))
    let minus (i : Fin n) := pairFactor • (unitVec ℝ (l i) - unitVec ℝ (r i))
    Orthonormal ℝ plus ∧ Orthonormal ℝ minus ∧ ∀ i j, ⟪minus i, plus j⟫ = 0 := by
  have hl : ∀ i j, (l i = l j) ↔ i = j := fun _ _ => l.injective.eq_iff
  have hr : ∀ i j, (r i = r j) ↔ i = j := fun _ _ => r.injective.eq_iff
  have h' (i j : Fin n) : r i ≠ l j := Ne.symm (h j i)
  dsimp only
  refine ⟨orthonormal_iff_ite.mpr (fun i j => ?_), orthonormal_iff_ite.mpr (fun i j => ?_), ?_⟩
  · simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      unit_inner, hl, hr, if_neg (h i j), if_neg (h' i j)]
    split <;> nlinarith [pairFactor_sq]
  · simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      unit_inner, hl, hr, if_neg (h i j), if_neg (h' i j)]
    split <;> nlinarith [pairFactor_sq]
  · intro i j
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_add_right,
      unit_inner, hl, hr, if_neg (h i j), if_neg (h' i j)]
    ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A matching of coordinate vectors bounds the pairwise differences of the
diagonal scalars by the graph estimate and their column errors. -/
theorem squared_differences_of_pairs {n m : ℕ} (J : Hilb ℝ m →ₗᵢ[ℝ] X)
    (T : X →L[ℝ] X) (a : Fin m → ℝ) (l r : Fin n ↪ Fin m)
    (hlr : ∀ i j, l i ≠ r j) {B₁ B₂ : ℝ}
    (hgraph : ∀ U : Hilb ℝ n →ₗᵢ[ℝ] Hilb ℝ m,
      columnNorm (fun i => Metric.infDist (T (J (U (unitVec ℝ i))))
        (Set.range (J.comp U))) ≤ B₁)
    (hverr : ∑ i : Fin n, (‖T (J (unitVec ℝ (l i))) - a (l i) • J (unitVec ℝ (l i))‖ ^ 2 +
      ‖T (J (unitVec ℝ (r i))) - a (r i) • J (unitVec ℝ (r i))‖ ^ 2) ≤ B₂ ^ 2)
    (hB₂ : 0 ≤ B₂) :
    (∑ i : Fin n, (a (l i) - a (r i)) ^ 2) ≤ (2 * (B₁ + B₂)) ^ 2 := by
  let plus (i : Fin n) := pairFactor • (unitVec ℝ (l i) + unitVec ℝ (r i))
  let minus (i : Fin n) := pairFactor • (unitVec ℝ (l i) - unitVec ℝ (r i))
  let y (i : Fin n) := pairFactor •
    (a (l i) • unitVec ℝ (l i) + a (r i) • unitVec ℝ (r i))
  obtain ⟨hp, hm, hmp⟩ := orthonormal_pairs l r hlr
  change ∀ i j, ⟪minus i, plus j⟫ = 0 at hmp
  let U := isometryOfOrthonormal plus hp
  let D := J.comp U
  let p (i : Fin n) := Metric.infDist (T (D (unitVec ℝ i))) (Set.range D)
  let q (i : Fin n) := ‖T (D (unitVec ℝ i)) - J (y i)‖
  let s (i : Fin n) := |a (l i) - a (r i)| / 2
  have hu (i : Fin n) : U (unitVec ℝ i) = plus i := isometryOfOrthonormal_unitVec plus hp i
  have hinner (i : Fin n) : ⟪minus i, y i⟫ = (a (l i) - a (r i)) / 2 := by
    simp only [minus, y, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_add_right, unit_inner, ite_true,
      if_neg (hlr i i), if_neg (Ne.symm (hlr i i))]
    calc
      _ = pairFactor ^ 2 * (a (l i) - a (r i)) := by ring
      _ = _ := by rw [pairFactor_sq]; ring
  have hdist (i : Fin n) : s i ≤ Metric.infDist (J (y i)) (Set.range D) := by
    refine (Metric.le_infDist (Set.range_nonempty D)).2 ?_
    rintro _ ⟨h, rfl⟩
    rw [dist_eq_norm]
    change s i ≤ ‖J (y i) - J (U h)‖
    rw [← map_sub, J.norm_map]
    have hz : ⟪minus i, U h⟫ = 0 := by
      change ⟪minus i, isometryOfOrthonormal plus hp h⟫ = 0
      simp only [isometryOfOrthonormal_apply, inner_sum, real_inner_smul_right, hmp, mul_zero,
        Finset.sum_const_zero]
    have hh := abs_real_inner_le_norm (minus i) (y i - U h)
    rw [inner_sub_right, hz, sub_zero, hinner, hm.1 i, one_mul, abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))] at hh
    exact hh
  have hmono : columnNorm s ≤ columnNorm (p + q) := by
    refine columnNorm_mono (fun _ => by dsimp [s]; positivity) fun i => ?_
    have hi := Metric.infDist_le_infDist_add_dist (x := J (y i)) (y := T (D (unitVec ℝ i)))
      (s := Set.range D)
    rw [dist_comm (J (y i)), dist_eq_norm] at hi
    exact (hdist i).trans hi
  have hq : columnNorm q ≤ B₂ := by
    unfold columnNorm
    refine (Real.sqrt_le_iff).2 ⟨hB₂, le_trans ?_ hverr⟩
    apply Finset.sum_le_sum
    intro i _
    have h := pair_sums_sq_le
      (T (J (unitVec ℝ (l i))) - a (l i) • J (unitVec ℝ (l i)))
      (T (J (unitVec ℝ (r i))) - a (r i) • J (unitVec ℝ (r i)))
    have heq : T (D (unitVec ℝ i)) - J (y i) =
      pairFactor • ((T (J (unitVec ℝ (l i))) - a (l i) • J (unitVec ℝ (l i))) +
        (T (J (unitVec ℝ (r i))) - a (r i) • J (unitVec ℝ (r i)))) := by
      change T (J (U (unitVec ℝ i))) - J (y i) = _
      simp only [hu, plus, y, map_smul, map_add, smul_sub, smul_add]
      abel
    simpa only [q, heq] using h
  have hs : columnNorm s ≤ B₁ + B₂ := by
    have hgp : columnNorm p ≤ B₁ := hgraph U
    linarith [hmono, columnNorm_add_le p q]
  have hh := ((Real.sqrt_le_iff).mp hs).2
  simp only [s, div_pow, sq_abs, ← Finset.sum_div] at hh
  nlinarith

end ScalarPlusNuclear.Proofs

end

-- ShiftAverages
noncomputable section

namespace ScalarPlusNuclear.Proofs

/-- A cyclic shift joins each index in the first half with one index in the
second half. Averaging bounds the variance around the overall mean. -/
theorem exists_center_of_shift_bounds {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ)
    {B C : ℝ} (ha : ∀ i, |a i| ≤ B) (hb : ∀ i, |b i| ≤ B)
    (hshift : ∀ s : Fin n, (∑ i, (a i - b (i + s)) ^ 2) ≤ C) :
    ∃ μ : ℝ, |μ| ≤ B ∧ (∑ i, (a i - μ) ^ 2) + (∑ i, (b i - μ) ^ 2) ≤ C := by
  have : NeZero n := ⟨hn.ne'⟩
  let N : ℝ := n
  have hN : 0 < N := by positivity
  let μ : ℝ := ((∑ i, a i) + (∑ i, b i)) / (2 * N)
  have hbound (f : Fin n → ℝ) (hf : ∀ i, |f i| ≤ B) : |∑ i, f i| ≤ N * B := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa [N, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => hf i)
  have habs : |μ| ≤ B := by
    dsimp only [μ]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * N), div_le_iff₀ (by positivity)]
    linarith [abs_add_le (∑ i, a i) (∑ i, b i), hbound a ha, hbound b hb]
  let p (i : Fin n) := a i - μ
  let q (i : Fin n) := b i - μ
  have hzero : (∑ i, p i) + (∑ j, q j) = 0 := by
    simp only [p, q, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← show N = (n : ℝ) from rfl]
    have hl : μ * (2 * N) = (∑ i, a i) + (∑ i, b i) := by
      dsimp only [μ]
      exact div_mul_cancel₀ _ (by positivity)
    linarith
  have hrot (i : Fin n) : (∑ s, (a i - b (i + s)) ^ 2) = ∑ j, (a i - b j) ^ 2 :=
    Equiv.sum_comp (Equiv.addLeft i) (fun j => (a i - b j) ^ 2)
  have hadd : (∑ i, ∑ j, (a i - b j) ^ 2) ≤ N * C := by
    calc
      _ = ∑ i, ∑ s, (a i - b (i + s)) ^ 2 := Finset.sum_congr rfl fun i _ => (hrot i).symm
      _ = ∑ s, ∑ i, (a i - b (i + s)) ^ 2 := Finset.sum_comm
      _ ≤ N * C := by
        simpa [N, nsmul_eq_mul] using
          Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun s _ => hshift s)
  have hform :
      (∑ i, ∑ j, (a i - b j) ^ 2) =
        N * ((∑ i, (p i) ^ 2) + ∑ j, (q j) ^ 2) - 2 * (∑ i, p i) * (∑ j, q j) := by
    calc
      _ = ∑ i, ∑ j, ((p i) ^ 2 + (q j) ^ 2 - (2 * p i) * q j) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
        dsimp [p, q]
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hcross :
            (∑ i, ∑ j, (2 * p i) * q j) = (2 * ∑ i, p i) * ∑ j, q j := by
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [hcross, ← Finset.mul_sum]
        dsimp only [N]
        ring
  have hprod : (∑ i, p i) * (∑ j, q j) ≤ 0 := by
    have hh : ∑ i, p i = -(∑ j, q j) := by linarith
    rw [hh, neg_mul]
    exact neg_nonpos.mpr (mul_self_nonneg _)
  exact ⟨μ, habs, le_of_mul_le_mul_left (by linarith [hadd, hform]) hN⟩

end ScalarPlusNuclear.Proofs

end

-- StageDensity
noncomputable section

open Filter Topology

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Contractions from a fixed finite Euclidean space can be approximated in operator norm
by contractions with image in a single positive stage. -/
theorem finite_stage_contractions_dense {r : ACRun} (c : Construction r X)
    {d : ℕ} (L : Hilb ℝ d →L[ℝ] X) (hL : ‖L‖ ≤ 1) :
    L ∈ closure {M : Hilb ℝ d →L[ℝ] X | ∃ n, 0 < n ∧ IsContractionInto (c.E n) M} := by
  classical
  have hseq (i : Fin d) := mem_closure_iff_seq_limit.mp (c.dense (L (unitVec ℝ i)))
  choose y hy hlim using hseq
  let A (k : ℕ) : Hilb ℝ d →L[ℝ] X :=
    ∑ i, ContinuousLinearMap.smulRightL ℝ (Hilb ℝ d) X (EuclideanSpace.proj i) (y i k)
  have hA : Tendsto A atTop (𝓝 L) := by
    have hsum := tendsto_finsetSum Finset.univ (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
      (ContinuousLinearMap.smulRightL ℝ (Hilb ℝ d) X (EuclideanSpace.proj i)).continuous.tendsto
        (L (unitVec ℝ i)) |>.comp (hlim i))
    have hrepr :
        (∑ i : Fin d,
          ContinuousLinearMap.smulRightL ℝ (Hilb ℝ d) X (EuclideanSpace.proj i)
            (L (unitVec ℝ i))) = L := by
      ext x
      simp only [sum_apply, ContinuousLinearMap.smulRightL_apply_apply]
      change ∑ i : Fin d, x i • L (unitVec ℝ i) = L x
      have hx : ∑ i : Fin d, x i • unitVec ℝ i = x := by
        simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, unitVec] using
          (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
      simpa only [map_smul, map_sum] using congrArg L hx
    rw [hrepr] at hsum
    exact hsum
  let b (k : ℕ) : ℝ := max ‖A k‖ 1
  have hb : Tendsto b atTop (𝓝 1) := by
    simpa only [b, max_eq_right hL] using
      hA.norm.max (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop))
  let M (k : ℕ) : Hilb ℝ d →L[ℝ] X := (b k)⁻¹ • A k
  have hM : Tendsto M atTop (𝓝 L) := by
    simpa only [M, Function.comp_apply, inv_one, one_smul] using
      ((tendsto_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).comp hb).smul hA
  refine mem_closure_of_tendsto hM (Eventually.of_forall fun k => ?_)
  have hstage : ∀ i : Fin d, ∃ n : ℕ, y i k ∈ c.E (n + 1) := by
    intro i
    obtain ⟨n, hn, hmem⟩ := hy i k
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact ⟨n, hmem⟩
  choose n hn using hstage
  let N := Finset.univ.sup n
  refine ⟨N + 1, Nat.succ_pos _, ?_, ?_⟩
  · have hAk : ‖A k‖ ≤ b k := le_max_left _ _
    have hbk : 0 < b k := zero_lt_one.trans_le (le_max_right _ _)
    calc
      ‖M k‖ = (b k)⁻¹ * ‖A k‖ := norm_smul _ _ |>.trans
        (congrArg (· * ‖A k‖) (Real.norm_of_nonneg (inv_nonneg.mpr hbk.le)))
      _ ≤ (b k)⁻¹ * b k := mul_le_mul_of_nonneg_left hAk (inv_nonneg.mpr hbk.le)
      _ = 1 := inv_mul_cancel₀ hbk.ne'
  · intro u
    change ((b k)⁻¹ • A k) u ∈ c.E (N + 1)
    rw [smul_apply]
    apply Submodule.smul_mem
    simp only [A, sum_apply, ContinuousLinearMap.smulRightL_apply_apply]
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (construction_stages_monotone c (Finset.le_sup hi) (hn i))

end ScalarPlusNuclear.Proofs

end

-- SummingReduction
noncomputable section

open Filter Topology

namespace ScalarPlusNuclear.Proofs

/-- Lemma 6.1 provides one bounded sequence of stage scalars. A convergent subsequence
gives a single scalar valid for all finite-dimensional tests in Proposition 6.2. -/
theorem proposition62_of_scalar_and_graph_bounds (h61 : ScalarPlusNuclear.Lemma61)
    (h52 : ScalarPlusNuclear.Corollary52) : ScalarPlusNuclear.Proposition62 := by
  intro r X _ _ _ c T
  choose a hbound hcol using fun n : ℕ => h61 r X c T (n + 1) (Nat.succ_pos n)
  have ha (n : ℕ) : a n ∈ Set.Icc (-(2 * ‖T‖)) (2 * ‖T‖) :=
    abs_le.mp (hbound n)
  obtain ⟨limit, _, σ, hσmono, hσ⟩ := isCompact_Icc.tendsto_subseq ha
  refine ⟨limit, ?_, ?_⟩
  · have hK : 0 ≤ c.K := by
      unfold Construction.K ACRun.B
      have hM := r.M_ge
      have hκ := r.κ_pos
      have hη := c.η_pos
      positivity
    positivity
  intro d L hL
  let F (t : ℝ) (M : Hilb ℝ d →L[ℝ] X) :=
    Real.sqrt (∑ i : Fin d, ‖(T - t • ContinuousLinearMap.id ℝ X) (M (unitVec ℝ i))‖ ^ 2)
  have hcont (M : Hilb ℝ d →L[ℝ] X) : Continuous (fun t => F t M) := by
    unfold F
    fun_prop
  have hStage (M : Hilb ℝ d →L[ℝ] X) (n : ℕ) (hn : 0 < n)
      (hM : IsContractionInto (c.E n) M) : F limit M ≤ 90 * c.K * ‖T‖ := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have ht : Tendsto (fun k => F (a (σ k)) M) atTop (𝓝 (F limit M)) :=
      (hcont M).continuousAt.tendsto.comp hσ
    refine le_of_tendsto ht ?_
    filter_upwards [(tendsto_atTop.mp hσmono.tendsto_atTop) (max n d)] with k hk
    have hn' : n ≤ σ k := (le_max_left n d).trans hk
    have hd' : d ≤ σ k + 1 := (le_max_right n d).trans (hk.trans (Nat.le_succ _))
    exact summing_bound_at_stage h52 c T (Nat.succ_pos _) (hcol (σ k)) hd' M
      ⟨hM.1, fun u => construction_stages_monotone c hn' (hM.2 u)⟩
  have hClosed : IsClosed {M : Hilb ℝ d →L[ℝ] X | F limit M ≤ 90 * c.K * ‖T‖} :=
    isClosed_le (by unfold F; fun_prop) continuous_const
  apply closure_minimal _ hClosed (finite_stage_contractions_dense c L hL)
  intro M hM
  obtain ⟨n, hn, hM⟩ := hM
  exact hStage M n hn hM



end ScalarPlusNuclear.Proofs

end

-- ScalarEstimate
noncomputable section

namespace ScalarPlusNuclear.Proofs

/-- Corollary 5.2 implies the scalar estimate of Lemma 6.1, by testing
coordinate cuts and cyclic pairings of the two halves. -/
theorem lemma61_of_corollary52 (h52 : ScalarPlusNuclear.Corollary52) : ScalarPlusNuclear.Lemma61 := by
  intro r X _ _ _ c T n hn
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨a, ha, hdiag⟩ := diagonal_approx_at_stage h52 c T hn
  let J : Hilb ℝ (2 * n) →ₗᵢ[ℝ] X :=
    ⟨(c.J n).toLinearMap, fun h => by simpa using c.hilbertSum n hn 0 (c.E n).zero_mem h⟩
  let u (i : Fin (2 * n)) := J (unitVec ℝ i)
  let v (i : Fin (2 * n)) := ‖T (u i) - a i • u i‖
  let b := c.K * ‖T‖
  have hb : 0 ≤ b := by
    dsimp [b, Construction.K, ACRun.B]
    have hM := r.M_ge
    have hκ := r.κ_pos
    have hη := c.η_pos
    positivity
  have hv : columnNorm v ≤ 5 * b := by
    simpa [v, u, J, b, mul_assoc] using hdiag
  let e := finCongr (show n + n = 2 * n by omega)
  let l : Fin n ↪ Fin (2 * n) := (Fin.castAddEmb n).trans e.toEmbedding
  let k : Fin n ↪ Fin (2 * n) := (Fin.natAddEmb n).trans e.toEmbedding
  have hsplit (f : Fin (2 * n) → ℝ) : (∑ i, f (l i)) + (∑ i, f (k i)) = ∑ i, f i := by
    exact (Fin.sum_univ_add (fun i => f (e i))).symm.trans (Equiv.sum_comp e f)
  have hlk (i j : Fin n) : l i ≠ k j := by
    intro hij
    have h := congrArg Fin.val (e.injective hij)
    change i.val = n + j.val at h
    have := i.isLt
    omega
  have hgraph (U : Hilb ℝ n →ₗᵢ[ℝ] Hilb ℝ (2 * n)) :
      columnNorm (fun i => Metric.infDist (T (J (U (unitVec ℝ i))))
        (Set.range (J.comp U))) ≤ b := by
    have h : GraphPair (c.E n) 0 U.toContinuousLinearMap :=
      ⟨hn, by omega, ⟨by simp, by simp⟩, U.norm_map⟩
    unfold columnNorm
    simpa only [zero_add] using! h52 r X c n n 0 U.toContinuousLinearMap hn h T
  have hpair (s : Fin n) : (∑ i, (a (l i) - a (k (i + s))) ^ 2) ≤ (12 * b) ^ 2 := by
    let ks := (Equiv.addRight s).toEmbedding.trans k
    have hsum :
        (∑ i : Fin n, ((v (l i)) ^ 2 + (v (ks i)) ^ 2)) = ∑ i : Fin (2 * n), (v i) ^ 2 := by
      rw [Finset.sum_add_distrib]
      have hs : (∑ i, (v (ks i)) ^ 2) = ∑ i, (v (k i)) ^ 2 :=
        Equiv.sum_comp (Equiv.addRight s) (fun i => (v (k i)) ^ 2)
      rw [hs]
      exact hsplit (fun i => (v i) ^ 2)
    have hh : (∑ i : Fin n, ((v (l i)) ^ 2 + (v (ks i)) ^ 2)) ≤ (5 * b) ^ 2 := by
      rw [hsum]
      exact ((Real.sqrt_le_iff).mp hv).2
    have ht := squared_differences_of_pairs J T a l ks (fun i j => hlk i (j + s)) hgraph hh
      (show 0 ≤ 5 * b by positivity)
    change (∑ i, (a (l i) - a (k (i + s))) ^ 2) ≤ _ at ht
    convert ht using 1
    ring
  obtain ⟨μ, hμ, hvar⟩ := exists_center_of_shift_bounds hn (a ∘ l) (a ∘ k)
    (fun i => ha (l i)) (fun i => ha (k i)) hpair
  let δ (i : Fin (2 * n)) := |a i - μ|
  have hδ : columnNorm δ ≤ 12 * b := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    simp only [δ, sq_abs]
    change (∑ i, (a (l i) - μ) ^ 2) + (∑ i, (a (k i) - μ) ^ 2) ≤ _ at hvar
    rwa [hsplit (fun i => (a i - μ) ^ 2)] at hvar
  let w (i : Fin (2 * n)) := ‖(T - μ • ContinuousLinearMap.id ℝ X) (u i)‖
  have hmono : columnNorm w ≤ columnNorm (v + δ) := by
    refine columnNorm_mono (fun _ => norm_nonneg _) ?_
    intro i
    have hnorm : ‖u i‖ = 1 := by simp [u, unitVec, EuclideanSpace.single]
    have hcomp : (T - μ • ContinuousLinearMap.id ℝ X) (u i) =
        (T (u i) - a i • u i) + (a i - μ) • u i := by
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, sub_smul]
      abel
    change ‖(T - μ • ContinuousLinearMap.id ℝ X) (u i)‖ ≤ v i + δ i
    rw [hcomp]
    simpa only [v, δ, norm_smul, hnorm, mul_one, Real.norm_eq_abs] using
      norm_add_le (T (u i) - a i • u i) ((a i - μ) • u i)
  refine ⟨μ, hμ, ?_⟩
  change columnNorm w ≤ _
  dsimp only [b] at hv hδ
  linarith [columnNorm_add_le v δ]

theorem proposition62_of_corollary52 (h52 : ScalarPlusNuclear.Corollary52) :
    ScalarPlusNuclear.Proposition62 :=
  proposition62_of_scalar_and_graph_bounds (lemma61_of_corollary52 h52) h52


end ScalarPlusNuclear.Proofs

end

-- TraceEstimate
noncomputable section

open Filter Topology

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {r : ACRun}

private theorem lift_for_trace (h41 : ScalarPlusNuclear.Lemma41) (c : Construction r Y)
    {j n i k d : ℕ} (hs : c.firstFrom j n i k) (hd : r.dim j = d)
    (F : Y →L[ℝ] Hilb ℝ d) (hF : CoordinateBound F)
    (hgraph : j = c.idx n i k →
      (c.entries i k).U.isSome = true ∧ ∀ x, F ((c.entries i k).operator (c.J i) x) = 0) :
    let b := cast (congrArg ACBlock hd) (r.block j)
    ∃ A : Y →L[ℝ] b.V, ‖A‖ ≤ r.B ∧
      ∀ x ∈ c.P n i k, b.adjoint (A x).val = F x := by
  subst d
  let V := c.P n i k
  let F₀ := F.comp V.subtypeL
  have hV : ‖V.subtypeL‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  obtain ⟨A, hcoord, hA, hkill⟩ :=
    h41 r Y c j n i k hs F₀ (coordinateBound_comp_contraction hF hV)
  have hz (he : j = c.idx n i k) : KillsRange ((c.entries i k).operator (c.J i)) A := by
    apply hkill he.symm (hgraph he).1
    rintro x ⟨h, heq⟩
    change F x.val = 0
    rw [← heq]
    exact (hgraph he).2 h
  obtain ⟨L, hL, heq⟩ := extend_lift_from_firstFrom c hs A hA hz
  exact ⟨L, hL, fun x hx => by rw [heq ⟨x,hx⟩]; exact hcoord ⟨x,hx⟩⟩

omit [CompleteSpace Y] in
private theorem stage_le_prequotient (c : Construction r Y) {j n i k m : ℕ}
    (hs : c.firstFrom j n i k) (hm : 0 < m) (hj : c.idx m 1 0 < j) :
    c.E m ≤ c.P n i k := by
  have hsch : Scheduled m 1 0 := ⟨Nat.one_pos, hm, hm⟩
  have ht := quotientTime_lt_of_index_lt c hsch hs.1 (hj.trans_le hs.2.1)
  have hm' : hilbertTime m < quotientTime m 1 0 := by simp [quotientTime]
  have ht' := hm'.trans ht
  rw [← constructionChain_before_hilbert c hm, ← constructionChain_before_quotient c hs.1]
  exact constructionChain_monotone c ht'.le

omit [CompleteSpace X] in
private theorem trace_along_occurrences (h41 : ScalarPlusNuclear.Lemma41)
    (c : Construction r X) (c' : Construction r Y) (i k : ℕ)
    (T : X →L[ℝ] Y) (F : Y →L[ℝ] Hilb ℝ (c.entries i k).d) (hF : CoordinateBound F)
    (u : ℕ → ℕ) (hu : StrictMono u)
    (hocc : ∀ l, ∃ n, Scheduled n i k ∧ c.idx n i k = u l)
    (hgraph : ∀ (l n' i' k' : ℕ), c'.firstFrom (u l) n' i' k' →
      u l = c'.idx n' i' k' → (c'.entries i' k').U.isSome = true ∧
        ∀ x, F ((c'.entries i' k').operator (c'.J i') x) = 0) :
    TraceBound ((c.entries i k).operator (c.J i)) T F c.K := by
  classical
  choose n hn he using hocc
  have hd (l : ℕ) : r.dim (u l) = (c.entries i k).d := he l ▸ c.agreement (n l) i k (hn l)
  let b := fun l => cast (congrArg ACBlock (hd l)) (r.block (u l))
  have hb (l : ℕ) : (b l).admissible r.κ := by
    have hp {s t : ℕ} (h : s = t) (a : ACBlock s) (ha : a.admissible r.κ) :
        (cast (congrArg ACBlock h) a).admissible r.κ := by subst t; exact ha
    exact hp (hd l) _ (r.valid.1 (u l))
  have hquot (l : ℕ) : QuotientStep c.η (b l) ((c.entries i k).operator (c.J i))
      (c.P (n l) i k) (NextSpace c.E c.P (n l) i k) := by
    have hsource := c.quotient (n l) i k (hn l)
    have hcoh {a a' : ℕ} (h : a = a') {d : ℕ} (e : r.dim a = d) (e' : r.dim a' = d) :
        cast (congrArg ACBlock e) (r.block a) = cast (congrArg ACBlock e') (r.block a') := by
      subst a'
      rfl
    have hEq : cast (congrArg ACBlock (c.agreement (n l) i k (hn l)))
        (r.block (c.idx (n l) i k)) = b l :=
      hcoh (he l) (c.agreement (n l) i k (hn l)) (hd l)
    exact hEq ▸ hsource
  choose n' i' k' hs using fun l => exists_firstFrom c' (u l)
  choose L hL hres using fun l =>
    lift_for_trace h41 c' (hs l) (hd l) F hF (hgraph l _ _ _ (hs l))
  let G (l : ℕ) : Y →L[ℝ] Hilb ℝ (c.entries i k).d :=
    ((LinearMap.toContinuousLinearMap (blockAdjointLinear (b l))).comp (b l).V.subtypeL).comp (L l)
  have hG (l : ℕ) : ‖G l‖ ≤ r.B := by
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (L l)).trans (hL l))
    intro x
    exact (adjoint_le_supNorm (b l) (hb l) _).trans ((L l).le_of_opNorm_le (hL l) x)
  have hg (y : Y) : Tendsto (fun l => (b l).adjoint (L l y).val) atTop (𝓝 (F y)) := by
    apply tendsto_apply_of_dense_eventual_agreement _ c'.dense G F hG _ y
    rintro x ⟨m, hm, hxm⟩
    have hlate : ∀ᶠ l in atTop, c'.idx m 1 0 < u l :=
      hu.tendsto_atTop.eventually (eventually_gt_atTop _)
    filter_upwards [hlate] with l hl
    exact hres l x (stage_le_prequotient c' (hs l) hm hl hxm)
  exact traceBound_of_block_lifts c.η_pos b hb _ T F _ _ hquot L hL hg

omit [CompleteSpace X] in
private theorem same_position_of_same_index (c : Construction r X) {n i k m p q : ℕ}
    (h : Scheduled n i k) (h' : Scheduled m p q) (he : c.idx n i k = c.idx m p q) :
    n = m ∧ i = p ∧ k = q := by
  have hn : n = m := le_antisymm
    (le_of_not_gt fun hlt => (ne_of_gt (c.ordered _ _ _ _ _ _ h' h (Or.inl hlt))) he)
    (le_of_not_gt fun hlt => (ne_of_lt (c.ordered _ _ _ _ _ _ h h' (Or.inl hlt))) he)
  subst m
  have hi : i = p := le_antisymm
    (le_of_not_gt fun hlt => (ne_of_gt (c.ordered _ _ _ _ _ _ h' h
      (Or.inr ⟨rfl, Or.inl hlt⟩))) he)
    (le_of_not_gt fun hlt => (ne_of_lt (c.ordered _ _ _ _ _ _ h h'
      (Or.inr ⟨rfl, Or.inl hlt⟩))) he)
  subst p
  have hk : k = q := le_antisymm
    (le_of_not_gt fun hlt => (ne_of_gt (c.ordered _ _ _ _ _ _ h' h
      (Or.inr ⟨rfl, Or.inr ⟨rfl, hlt⟩⟩))) he)
    (le_of_not_gt fun hlt => (ne_of_lt (c.ordered _ _ _ _ _ _ h h'
      (Or.inr ⟨rfl, Or.inr ⟨rfl, hlt⟩⟩))) he)
  exact ⟨rfl, rfl, hk⟩

private theorem strictMono_sequence_in_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ n, u n ∈ S := by
  classical
  have h (n : ℕ) : ∃ m ∈ S, n < m := by
    by_contra! hn
    exact hS.not_bddAbove ⟨n, hn⟩
  let u : ℕ → ℕ := Nat.rec (h 0).choose (fun _ n => (h n).choose)
  refine ⟨u, strictMono_nat_of_lt_succ (fun n => (h (u n)).choose_spec.2), ?_⟩
  intro n
  cases n with
  | zero => exact (h 0).choose_spec.1
  | succ n => exact (h (u n)).choose_spec.1

theorem lemma51_of_lemma41 (h41 : ScalarPlusNuclear.Lemma41) : ScalarPlusNuclear.Lemma51 := by
  intro r X _ _ _ c i k hi
  dsimp only
  constructor
  · intro hU T F hF hD
    let n := fun l : ℕ => max i (k + 1) + l
    let u := fun l => c.idx (n l) i k
    have hs (l : ℕ) : Scheduled (n l) i k := by
      unfold Scheduled n
      omega
    have hu : StrictMono u := by
      intro s t hst
      exact c.ordered _ _ _ _ _ _ (hs s) (hs t) (Or.inl (Nat.add_lt_add_left hst _))
    apply trace_along_occurrences h41 c c i k T F hF u hu (fun l => ⟨n l, hs l, rfl⟩)
    intro l n' i' k' hfirst he
    obtain ⟨_, rfl, rfl⟩ := same_position_of_same_index c (hs l) hfirst.1 he
    exact ⟨hU, fun h => congrArg
      (fun G : Hilb ℝ (c.entries i k).d →L[ℝ] Hilb ℝ (c.entries i k).d => G h) hD⟩
  · intro Y _ _ _ c' hiocc T F hF
    obtain ⟨u, hu, hs⟩ := strictMono_sequence_in_infinite hiocc
    apply trace_along_occurrences h41 c c' i k T F hF u hu (fun l => (hs l).2)
    intro l n' i' k' hfirst he
    exact False.elim ((hs l).1 n' i' k' hfirst.1 he.symm)

theorem lemma51 : ScalarPlusNuclear.Lemma51 := lemma51_of_lemma41 lemma41

theorem corollary52 : ScalarPlusNuclear.Corollary52 := corollary52_of_lemma51 lemma51

theorem lemma61 : ScalarPlusNuclear.Lemma61 := lemma61_of_corollary52 corollary52

theorem proposition62 : ScalarPlusNuclear.Proposition62 := proposition62_of_corollary52 corollary52


end ScalarPlusNuclear.Proofs

end

namespace ScalarPlusNuclear.Proofs

/-- 用任意有限族的弱平方和控制其合成算子，再应用欧氏空间测试界。 -/
theorem weak_family_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] X) {C : ℝ} (h : PiTwoBound T C)
    {d : ℕ} (x : Fin d → X) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∑ i, f (x i) ^ 2 ≤ M) :
    ∑ i, ‖T (x i)‖ ^ 2 ≤ C ^ 2 * M := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let L : Hilb ℝ d →L[ℝ] X := LinearMap.toContinuousLinearMap (b.constr ℝ x)
  have hLi (i : Fin d) : L (unitVec ℝ i) = x i := by
    rw [show unitVec ℝ i = b i from (EuclideanSpace.basisFun_apply (𝕜 := ℝ) (Fin d) i).symm]
    exact b.constr_basis ℝ x i
  have hbound : ‖L‖ ≤ Real.sqrt M := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro z
    obtain ⟨f,hf,hfz⟩ := exists_dual_vector'' ℝ (L z)
    have hs : ‖f.comp L‖ ^ 2 ≤ M := by
      rw [(EuclideanSpace.basisFun (Fin d) ℝ).norm_dual (f.comp L)]
      simpa only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.comp_apply,
        ← show ∀ i : Fin d, unitVec ℝ i = EuclideanSpace.single i 1 from fun _ => rfl,
        hLi, Real.norm_eq_abs, sq_abs] using hw f hf
    have hn : ‖f.comp L‖ ≤ Real.sqrt M := by
      simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hs
    calc
      _ = ‖f (L z)‖ := by rw [hfz]; simp
      _ ≤ _ := ((f.comp L).le_opNorm z).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hhom : Real.sqrt (∑ i, ‖T (x i)‖ ^ 2) ≤ C * ‖L‖ := by
    by_cases hz : L = 0
    · simp [← hLi, hz]
    have hn := norm_pos_iff.mpr hz
    have hh := h.2 d (‖L‖⁻¹ • L) (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne'])
    simp only [ContinuousLinearMap.smul_apply, hLi, map_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hn.le), mul_pow, ← Finset.mul_sum,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hn.le)] at hh
    simpa only [mul_comm ‖L‖ C] using (inv_mul_le_iff₀ hn).mp hh
  have hsq := (Real.sqrt_le_iff.mp (hhom.trans (mul_le_mul_of_nonneg_left hbound h.1))).2
  rwa [mul_pow, Real.sq_sqrt hM] at hsq

theorem build_from_blocks
    (construct : Lemma21 → BranchConstructions) (estimate : Proposition62) :
    OMA.R_mo_13394_R2.H2 := by
  rintro ⟨κ,M,hκ,hM,f,hf⟩
  have input : Lemma21 := by
    refine ⟨κ,M,hκ,hM,fun p n =>
      ⟨(f p n).1.val,(f p n).1.property,(f p n).2.1,(f p n).2.2.1,(f p n).2.2.2⟩,?_⟩
    exact hf
  obtain ⟨r,Y,c,_⟩ := construct input
  let α : Branch := fun _ => false
  let X := (Y α).carrier
  refine ⟨X, inferInstance, inferInstance, inferInstance,
    construction_infiniteDimensional (c α), ?_⟩
  intro A
  obtain ⟨a,ha⟩ := estimate r X (c α) A
  refine ⟨a, (90 * (c α).K * ‖A‖)^2, sq_nonneg _, ?_⟩
  intro ι s x N hN hw
  let e : ↥s ≃ Fin s.card := s.equivFin
  let y : Fin s.card → X := fun j => x (e.symm j).1
  have he (g : X → ℝ) : (∑ j, g (y j)) = ∑ i ∈ s, g (x i) := by
    calc
      _ = ∑ u : ↥s, g (x u.1) := Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      _ = _ := Finset.sum_coe_sort s (fun i => g (x i))
  rw [← he (fun z => ‖A z - a • z‖ ^ 2)]
  apply weak_family_bound (A - a • ContinuousLinearMap.id ℝ X) ha y hN
  intro g hg
  rw [he (fun z => g z ^ 2)]
  exact hw g hg

end ScalarPlusNuclear.Proofs

open ScalarPlusNuclear.Proofs

theorem h2_sol : OMA.R_mo_13394_R2.H2 :=
  build_from_blocks branchConstructions_of_lemma21 proposition62
end OMAWrapH2

namespace OMAWrapH3

/-!
改编自上游 proofs/mo-13394.R1.H2.lean。 Pietsch factorization at p = 2.

Statement: a bounded operator L : X -> Y between real Banach spaces that is absolutely
2-summing factors as L = p o q through a real Hilbert space H, where q : X -> H has dense
range and is itself 2-summing.

Proof (measure free version of the Pietsch domination theorem).
Let B be the closed unit ball of the dual of X and E the Banach space of bounded continuous
real functions on B. For x, y in X let ev2 x y in E be the function t |-> t x * t y.
* P = functions bounded below by a positive constant: an open convex set.
* S = functions of the form sum_i (|L x_i|^2 - C * (t x_i)^2): a convex cone, disjoint
  from P by the 2-summing hypothesis.
The geometric Hahn-Banach theorem gives a continuous linear functional f on E that is
negative on P and nonnegative on S. Then -f is a positive functional, and
b(x, y) = -f (ev2 x y) is a positive semidefinite symmetric bilinear form on X with
|L x|^2 * (-f 1) <= C * b(x, x) and sum_i b(x_i, x_i) <= (-f 1) * sup_t sum_i (t x_i)^2.
H is the Hausdorff completion of X with the seminorm of b, q is the canonical map and
p is the extension of L by continuity.
-/

namespace A9Pietsch

/-- Elementary: from a^2 <= D * b^2 deduce a <= (D + 1) * b. -/
theorem le_of_sq_le (a b D : ℝ) (_ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (h : a ^ 2 ≤ D * b ^ 2) : a ≤ (D + 1) * b := by
  by_contra hcon
  have hlt : (D + 1) * b < a := not_le.mp hcon
  have h1 : 0 ≤ (D + 1) * b := mul_nonneg (by linarith) hb
  have h2 : ((D + 1) * b) ^ 2 < a ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 hlt) (lt_of_le_of_lt h1 hlt),
      mul_nonneg h1 (sub_nonneg.2 hlt.le)]
  have h3 : D * b ^ 2 ≤ ((D + 1) * b) ^ 2 := by
    nlinarith [mul_nonneg hD (sq_nonneg b), sq_nonneg b,
      mul_nonneg (mul_nonneg hD hD) (sq_nonneg b)]
  linarith

/-- Hilbert space attached to a positive semidefinite form, with the factorization of a
linear map dominated by the form. -/
theorem factor_core (V Y : Type) [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (c : PreInnerProductSpace.Core ℝ V) (L : V →ₗ[ℝ] Y) (D : ℝ) (hD : 0 ≤ D)
    (hL : ∀ v, ‖L v‖ ^ 2 ≤ D * c.inner v v) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (j : V →ₗ[ℝ] H) (p : H →L[ℝ] Y),
      DenseRange j ∧ (∀ v, p (j v) = L v) ∧ ∀ v, ‖j v‖ ^ 2 = c.inner v v := by
  let _i1 : SeminormedAddCommGroup V :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ) (F := V) (c := c)
  let _i2 : InnerProductSpace ℝ V := InnerProductSpace.ofCore c
  have hn : ∀ v : V, ‖v‖ ^ 2 = c.inner v v := fun v => by
    have h := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) v
    exact h
  let Lc : V →L[ℝ] Y := L.mkContinuous (D + 1) (fun v => by
    apply le_of_sq_le _ _ D (norm_nonneg _) (norm_nonneg _) hD
    rw [hn v]
    exact hL v)
  let e : V →L[ℝ] UniformSpace.Completion V := UniformSpace.Completion.toComplL
  have he1 : DenseRange e :=
    show DenseRange ((↑) : V → UniformSpace.Completion V) from
      UniformSpace.Completion.denseRange_coe
  have he2 : IsUniformInducing e :=
    show IsUniformInducing ((↑) : V → UniformSpace.Completion V) from
      UniformSpace.Completion.isUniformInducing_coe V
  refine ⟨UniformSpace.Completion V, inferInstance, inferInstance, inferInstance,
    (e : V →ₗ[ℝ] UniformSpace.Completion V), Lc.extend e, he1, ?_, ?_⟩
  · intro v
    exact ContinuousLinearMap.extend_eq Lc he1 he2 v
  · intro v
    show ‖(v : UniformSpace.Completion V)‖ ^ 2 = _
    rw [UniformSpace.Completion.norm_coe, hn]

/-- The closed unit ball of the dual, as a type. -/
abbrev Ball (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Type :=
  {f : X →L[ℝ] ℝ // ‖f‖ ≤ 1}

section basics

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem ball_abs_le (t : Ball X) (x : X) : |t.1 x| ≤ ‖x‖ := by
  have h := t.1.le_opNorm x
  rw [Real.norm_eq_abs] at h
  calc |t.1 x| ≤ ‖t.1‖ * ‖x‖ := h
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right t.2 (norm_nonneg x)
    _ = ‖x‖ := one_mul _

theorem ball_mul_le (t : Ball X) (x : X) : t.1 x * t.1 x ≤ ‖x‖ ^ 2 := by
  have h := abs_le.mp (ball_abs_le t x)
  nlinarith [mul_nonneg (sub_nonneg.2 h.2) (by linarith [h.1] : (0 : ℝ) ≤ ‖x‖ + t.1 x)]

/-- The bounded continuous function t |-> t x * t y on the dual ball. -/
noncomputable def ev2 (x y : X) : BoundedContinuousFunction (Ball X) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t : Ball X => t.1 x * t.1 y)
    (by fun_prop)
    (‖x‖ * ‖y‖)
    (fun t => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (ball_abs_le t x) (ball_abs_le t y) (abs_nonneg _) (norm_nonneg _))

theorem ev2_apply (x y : X) (t : Ball X) : ev2 x y t = t.1 x * t.1 y := rfl

theorem ev2_comm (x y : X) : ev2 x y = ev2 y x := by
  ext t
  rw [ev2_apply, ev2_apply, mul_comm]

theorem ev2_add_left (x y z : X) : ev2 (x + y) z = ev2 x z + ev2 y z := by
  ext t
  show t.1 (x + y) * t.1 z = t.1 x * t.1 z + t.1 y * t.1 z
  rw [map_add]
  ring

theorem ev2_smul_left (r : ℝ) (x y : X) : ev2 (r • x) y = r • ev2 x y := by
  ext t
  show t.1 (r • x) * t.1 y = r * (t.1 x * t.1 y)
  rw [map_smul, smul_eq_mul]
  ring

/-- Evaluation at a point of the ball, as a linear map. -/
noncomputable def evl (t : Ball X) : BoundedContinuousFunction (Ball X) ℝ →ₗ[ℝ] ℝ where
  toFun g := g t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sum_ev2_apply {ι : Type} (s : Finset ι) (x : ι → X) (t : Ball X) :
    (∑ i ∈ s, ev2 (x i) (x i)) t = ∑ i ∈ s, (t.1 (x i)) ^ 2 := by
  show evl t (∑ i ∈ s, ev2 (x i) (x i)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    show t.1 (x i) * t.1 (x i) = _
    ring)

variable (X) in
/-- The constant function one. -/
noncomputable def one1 : BoundedContinuousFunction (Ball X) ℝ :=
  BoundedContinuousFunction.const (Ball X) (1 : ℝ)

variable (X) in
/-- Functions bounded below by a positive constant. -/
abbrev Pset : Set (BoundedContinuousFunction (Ball X) ℝ) :=
  {g | ∃ ε : ℝ, 0 < ε ∧ ∀ t : Ball X, ε ≤ g t}

theorem Pset_convex : Convex ℝ (Pset X) := by
  rintro g ⟨ε₁, hε₁, h1⟩ k ⟨ε₂, hε₂, h2⟩ a b ha hb hab
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t => ?_⟩
  show min ε₁ ε₂ ≤ a * g t + b * k t
  have e : min ε₁ ε₂ = a * min ε₁ ε₂ + b * min ε₁ ε₂ := by rw [← add_mul, hab, one_mul]
  have i1 : a * min ε₁ ε₂ ≤ a * g t :=
    mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (h1 t)) ha
  have i2 : b * min ε₁ ε₂ ≤ b * k t :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (h2 t)) hb
  linarith

theorem Pset_isOpen : IsOpen (Pset X) := by
  rw [Metric.isOpen_iff]
  rintro g ⟨ε, hε, h1⟩
  refine ⟨ε / 2, half_pos hε, fun k hk => ?_⟩
  refine ⟨ε / 2, half_pos hε, fun t => ?_⟩
  have hd : dist (k t) (g t) ≤ dist k g := BoundedContinuousFunction.dist_coe_le_dist t
  rw [Real.dist_eq] at hd
  have hlt : dist k g < ε / 2 := Metric.mem_ball.mp hk
  have h3 := abs_le.mp (hd.trans hlt.le)
  linarith [h1 t, h3.1]

theorem one_mem_P : one1 X ∈ Pset X :=
  ⟨1, one_pos, fun _ => by
    show (1 : ℝ) ≤ 1
    exact le_refl _⟩

end basics

section cone

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) (C : ℝ)

/-- The test function attached to a finite family. -/
noncomputable def gfam (ι : Type) (s : Finset ι) (x : ι → X) :
    BoundedContinuousFunction (Ball X) ℝ :=
  ∑ i ∈ s, (‖L (x i)‖ ^ 2 • one1 X - C • ev2 (x i) (x i))

/-- The convex cone of test functions. -/
abbrev Sset : Set (BoundedContinuousFunction (Ball X) ℝ) :=
  {g | ∃ (ι : Type) (s : Finset ι) (x : ι → X), g = gfam L C ι s x}

theorem gfam_apply (ι : Type) (s : Finset ι) (x : ι → X) (t : Ball X) :
    gfam L C ι s x t = ∑ i ∈ s, (‖L (x i)‖ ^ 2 - C * (t.1 (x i) * t.1 (x i))) := by
  show evl t (gfam L C ι s x) = _
  unfold gfam
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  show ‖L (x i)‖ ^ 2 * 1 - C * (t.1 (x i) * t.1 (x i)) = _
  ring

theorem zero_mem_S : (0 : BoundedContinuousFunction (Ball X) ℝ) ∈ Sset L C :=
  ⟨Empty, ∅, fun e => e.elim, by
    unfold gfam
    rw [Finset.sum_empty]⟩

theorem S_smul {r : ℝ} (hr : 0 ≤ r) {g : BoundedContinuousFunction (Ball X) ℝ}
    (hg : g ∈ Sset L C) : r • g ∈ Sset L C := by
  obtain ⟨ι, s, x, rfl⟩ := hg
  refine ⟨ι, s, fun i => Real.sqrt r • x i, ?_⟩
  unfold gfam
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ext t
  show r * (‖L (x i)‖ ^ 2 * 1 - C * (t.1 (x i) * t.1 (x i))) =
    ‖L (Real.sqrt r • x i)‖ ^ 2 * 1 -
      C * (t.1 (Real.sqrt r • x i) * t.1 (Real.sqrt r • x i))
  have h2 : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr
  have h3 : ‖L (Real.sqrt r • x i)‖ ^ 2 = r * ‖L (x i)‖ ^ 2 := by
    rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr]
  have h4 : t.1 (Real.sqrt r • x i) = Real.sqrt r * t.1 (x i) := by
    rw [map_smul, smul_eq_mul]
  rw [h3, h4]
  linear_combination (C * (t.1 (x i) * t.1 (x i))) * h2

theorem S_add {g k : BoundedContinuousFunction (Ball X) ℝ}
    (hg : g ∈ Sset L C) (hk : k ∈ Sset L C) : g + k ∈ Sset L C := by
  obtain ⟨ι₁, s₁, x₁, rfl⟩ := hg
  obtain ⟨ι₂, s₂, x₂, rfl⟩ := hk
  refine ⟨ι₁ ⊕ ι₂, s₁.disjSum s₂, Sum.elim x₁ x₂, ?_⟩
  unfold gfam
  simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]

theorem Sset_convex : Convex ℝ (Sset L C) := by
  intro g hg k hk a b ha hb _
  exact S_add L C (S_smul L C ha hg) (S_smul L C hb hk)

theorem PS_disjoint (hC : 0 < C)
    (hsum : ∀ (ι : Type) (s : Finset ι) (x : ι → X) (M : ℝ), 0 ≤ M →
      (∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∑ i ∈ s, (f (x i)) ^ 2 ≤ M) →
        ∑ i ∈ s, ‖L (x i)‖ ^ 2 ≤ C * M) :
    Disjoint (Pset X) (Sset L C) := by
  rw [Set.disjoint_left]
  rintro g ⟨ε, hε, h1⟩ ⟨ι, s, x, rfl⟩
  have key : ∀ t : Ball X,
      ε ≤ (∑ i ∈ s, ‖L (x i)‖ ^ 2) - C * ∑ i ∈ s, (t.1 (x i)) ^ 2 := by
    intro t
    have h := h1 t
    rw [gfam_apply, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    have e : ∑ i ∈ s, t.1 (x i) * t.1 (x i) = ∑ i ∈ s, (t.1 (x i)) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => (sq _).symm)
    rw [e] at h
    exact h
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ i ∈ s, ‖L (x i)‖ ^ 2 := ⟨_, rfl⟩
  rw [← hA] at key
  obtain ⟨t0, ht0⟩ : ∃ t0 : Ball X, t0.1 = 0 := ⟨⟨0, by simp⟩, rfl⟩
  have h0 : ε ≤ A := by
    have h := key t0
    have hz : ∑ i ∈ s, (t0.1 (x i)) ^ 2 = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [ht0]; simp)
    rw [hz, mul_zero, sub_zero] at h
    exact h
  have hC0 : C ≠ 0 := hC.ne'
  have hM : 0 ≤ (A - ε) / C := div_nonneg (by linarith) hC.le
  have hle := hsum ι s x ((A - ε) / C) hM (fun f hf => by
    have h : ε ≤ A - C * ∑ i ∈ s, (f (x i)) ^ 2 := key ⟨f, hf⟩
    rw [le_div_iff₀ hC]
    linarith)
  rw [← hA] at hle
  have hCM : C * ((A - ε) / C) = A - ε := by
    field_simp
  rw [hCM] at hle
  linarith

end cone

/-- Pietsch factorization, with a positive 2-summing constant. -/
theorem pietsch_core (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (L : X →L[ℝ] Y)
    (C : ℝ) (hC : 0 < C)
    (hsum : ∀ (ι : Type) (s : Finset ι) (x : ι → X) (M : ℝ), 0 ≤ M →
      (∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∑ i ∈ s, (f (x i)) ^ 2 ≤ M) →
        ∑ i ∈ s, ‖L (x i)‖ ^ 2 ≤ C * M) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (q : X →L[ℝ] H) (p : H →L[ℝ] Y), DenseRange q ∧ L = p.comp q ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type) (s : Finset ι) (x : ι → X) (M : ℝ), 0 ≤ M →
        (∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∑ i ∈ s, (f (x i)) ^ 2 ≤ M) →
          ∑ i ∈ s, ‖q (x i)‖ ^ 2 ≤ K * M := by
  obtain ⟨f, u, hfP, hfS⟩ := geometric_hahn_banach_open (Pset_convex (X := X))
    (Pset_isOpen (X := X)) (Sset_convex L C) (PS_disjoint L C hC hsum)
  have hu : u ≤ 0 := by
    have h := hfS 0 (zero_mem_S L C)
    rwa [map_zero] at h
  have hone : f (one1 X) < 0 := lt_of_lt_of_le (hfP _ one_mem_P) hu
  have hS0 : ∀ b ∈ Sset L C, 0 ≤ f b := by
    intro b hb
    by_contra hcon
    have hneg : f b < 0 := not_le.mp hcon
    have hne : f b ≠ 0 := hneg.ne
    have hr : 0 ≤ u / f b + 1 := by
      have h5 := div_nonneg_of_nonpos hu hneg.le
      linarith
    have h := hfS _ (S_smul L C hr hb)
    rw [map_smul, smul_eq_mul] at h
    have h3 : (u / f b + 1) * f b = u + f b := by
      rw [add_mul, one_mul, div_mul_cancel₀ u hne]
    linarith
  have hpos : ∀ g : BoundedContinuousFunction (Ball X) ℝ, (∀ t, 0 ≤ g t) → f g ≤ 0 := by
    intro g hg
    by_contra hcon
    have hneg : 0 < f g := not_le.mp hcon
    have hne2 : (2 * (-(f (one1 X)))) ≠ 0 := (by linarith : (0 : ℝ) < 2 * (-(f (one1 X)))).ne'
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = f g / (2 * (-(f (one1 X)))) := ⟨_, rfl⟩
    have hεpos : 0 < ε := by
      rw [hε]
      exact div_pos hneg (by linarith)
    have hmul : ε * (2 * (-(f (one1 X)))) = f g := by
      rw [hε]
      exact div_mul_cancel₀ _ hne2
    have hmem : g + ε • one1 X ∈ Pset X := ⟨ε, hεpos, fun t => by
      show ε ≤ g t + ε * 1
      linarith [hg t]⟩
    have h := hfP _ hmem
    rw [map_add, map_smul, smul_eq_mul] at h
    linarith
  have hnn : ∀ x : X, 0 ≤ -(f (ev2 x x)) := fun x => by
    have h := hpos (ev2 x x) (fun t => by
      rw [ev2_apply]
      exact mul_self_nonneg _)
    linarith
  obtain ⟨c, hc⟩ : ∃ c : PreInnerProductSpace.Core ℝ X,
      ∀ x y : X, c.inner x y = -(f (ev2 x y)) :=
    ⟨{ inner := fun x y => -(f (ev2 x y))
       conj_inner_symm := fun x y => by
         show (starRingEnd ℝ) (-(f (ev2 y x))) = -(f (ev2 x y))
         rw [conj_trivial, ev2_comm]
       re_inner_nonneg := fun x => by
         show 0 ≤ RCLike.re (-(f (ev2 x x)))
         rw [RCLike.re_to_real]
         exact hnn x
       add_left := fun x y z => by
         show -(f (ev2 (x + y) z)) = -(f (ev2 x z)) + -(f (ev2 y z))
         rw [ev2_add_left, map_add]
         ring
       smul_left := fun x y r => by
         show -(f (ev2 (r • x) y)) = (starRingEnd ℝ) r * -(f (ev2 x y))
         rw [ev2_smul_left, map_smul, smul_eq_mul, conj_trivial]
         ring }, fun _ _ => rfl⟩
  have hdom : ∀ x : X, ‖L x‖ ^ 2 * (-(f (one1 X))) ≤ C * (-(f (ev2 x x))) := by
    intro x
    have hmem : (‖L x‖ ^ 2 • one1 X - C • ev2 x x) ∈ Sset L C :=
      ⟨Unit, {()}, fun _ => x, by
        unfold gfam
        rw [Finset.sum_singleton]⟩
    have h := hS0 _ hmem
    simp only [map_sub, map_smul, smul_eq_mul] at h
    linarith
  have hfone : (0 : ℝ) < -(f (one1 X)) := by linarith
  have hD : 0 ≤ C / (-(f (one1 X))) := div_nonneg hC.le hfone.le
  have hL : ∀ v : X, ‖(L : X →ₗ[ℝ] Y) v‖ ^ 2 ≤ C / (-(f (one1 X))) * c.inner v v := by
    intro v
    rw [hc, div_mul_eq_mul_div, le_div_iff₀ hfone]
    exact hdom v
  obtain ⟨H, instH1, instH2, instH3, j, p, hdense, hpj, hnorm⟩ :=
    factor_core X Y c (L : X →ₗ[ℝ] Y) (C / (-(f (one1 X)))) hD hL
  have hbd : ∀ x : X, -(f (ev2 x x)) ≤ (-(f (one1 X))) * ‖x‖ ^ 2 := by
    intro x
    have h := hpos (‖x‖ ^ 2 • one1 X - ev2 x x) (fun t => by
      show 0 ≤ ‖x‖ ^ 2 * 1 - t.1 x * t.1 x
      linarith [ball_mul_le t x])
    simp only [map_sub, map_smul, smul_eq_mul] at h
    linarith
  have hN2 : ∀ (ι : Type) (s : Finset ι) (x : ι → X) (M : ℝ),
      (∀ t : Ball X, ∑ i ∈ s, (t.1 (x i)) ^ 2 ≤ M) →
      ∑ i ∈ s, -(f (ev2 (x i) (x i))) ≤ (-(f (one1 X))) * M := by
    intro ι s x M hM
    have h := hpos (M • one1 X - ∑ i ∈ s, ev2 (x i) (x i)) (fun t => by
      show 0 ≤ M * 1 - (∑ i ∈ s, ev2 (x i) (x i)) t
      rw [sum_ev2_apply]
      linarith [hM t])
    simp only [map_sub, map_smul, map_sum, smul_eq_mul] at h
    rw [Finset.sum_neg_distrib]
    linarith
  let q : X →L[ℝ] H := j.mkContinuous (-(f (one1 X)) + 1) (fun x =>
    le_of_sq_le _ _ _ (norm_nonneg _) (norm_nonneg _) hfone.le (by
      rw [hnorm, hc]
      exact hbd x))
  refine ⟨H, instH1, instH2, instH3, q, p, hdense, ?_, -(f (one1 X)), hfone.le, ?_⟩
  · ext x
    show L x = p (j x)
    exact (hpj x).symm
  · intro ι s x M _ hx
    calc ∑ i ∈ s, ‖q (x i)‖ ^ 2 = ∑ i ∈ s, -(f (ev2 (x i) (x i))) :=
          Finset.sum_congr rfl (fun i _ => by
            show ‖j (x i)‖ ^ 2 = _
            rw [hnorm, hc])
      _ ≤ (-(f (one1 X))) * M := hN2 ι s x M (fun t => hx t.1 t.2)

end A9Pietsch

theorem h3_sol : OMA.R_mo_13394_R2.H3 := by
  intro X Y instX1 instX2 instX3 instY1 instY2 instY3 L hL
  obtain ⟨C, hC, hsum⟩ := hL
  exact A9Pietsch.pietsch_core X Y L (C + 1) (by linarith)
    (fun ι s x M hM hf => (hsum ι s x M hM hf).trans
      (mul_le_mul_of_nonneg_right (by linarith) hM))
end OMAWrapH3

theorem OMA.solution : type_of% @OMA.S_mo_13394.main :=
  OMA.R_mo_13394_R2.main OMAWrapH1.h1_sol OMAWrapH2.h2_sol OMAWrapH3.h3_sol
